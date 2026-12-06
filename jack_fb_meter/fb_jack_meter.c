#define _DEFAULT_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <jack/jack.h>
#include <jack/midiport.h>
#include <linux/fb.h>
#include <linux/kd.h>
#include <math.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <unistd.h>

#define MAX_VOICES 8

static volatile sig_atomic_t keep_running = 1;
static int tty_fd = -1;

static jack_port_t *in_port_l    = NULL;
static jack_port_t *in_port_r    = NULL;
static jack_port_t *out_port_l   = NULL;
static jack_port_t *out_port_r   = NULL;
static jack_port_t *midi_in_port = NULL;
static jack_client_t *client     = NULL;

/* Lock-free atomic peak storage for Input and Output stages */
static atomic_uint in_peak_bits_l  = 0;
static atomic_uint in_peak_bits_r  = 0;
static atomic_uint out_peak_bits_l = 0;
static atomic_uint out_peak_bits_r = 0;

/* Lock-free MIDI note velocity state (0 = released, 1..127 = pressed) */
static atomic_uchar note_vel[128];

/* Lock-free MIDI CC 7 (Master Synth Volume, 0..127, default 100) */
static atomic_uchar cc7_volume;

/* Metronome MIDI controls */
static atomic_uchar cc12_tempo;
static atomic_uchar cc13_volume;

/* Metronome state - owned by JACK RT thread */
static double metro_samples_until_beat = 0.0;
static double metro_phase = 0.0;
static double metro_phase_inc = 0.0;

static float metro_env = 0.0f;
static float metro_gain = 0.0f;
static float metro_freq = 1800.0f;

static int metro_beat_count = 0;

/* MIDI note looper: channel 10, note 30 toggles recording/playback. */
#define MIDI_LOOP_BARS 8
#define MIDI_LOOP_BEATS (MIDI_LOOP_BARS * 4)
#define MIDI_LOOP_MAX_EVENTS 8192

typedef struct {
    double beat;       /* Position within the 8-bar loop, in quarter notes */
    uint8_t note;
    uint8_t velocity;  /* 1..127 = note-on, 0 = note-off */
} MidiLoopEvent;

typedef enum {
    LOOP_IDLE = 0,
    LOOP_WAITING_FOR_BAR,
    LOOP_RECORDING,
    LOOP_PLAYING
} MidiLoopState;

/* All looper data below is owned by the JACK real-time thread. */
static MidiLoopEvent midi_loop_events[MIDI_LOOP_MAX_EVENTS];
static uint32_t midi_loop_event_count = 0;
static uint32_t midi_loop_play_index = 0;
static MidiLoopState midi_loop_state = LOOP_IDLE;
static uint64_t metro_total_beats = 0;
static double metro_beat_fraction = 0.0;
static double metro_current_samples_per_beat = 24000.0;
static int metro_clock_started = 0;
static uint64_t midi_loop_record_start_beat = 0;
static uint64_t midi_loop_play_start_beat = 0;

/* --- Virtual Analog Polysynth State (Owned exclusively by JACK RT thread) --- */
typedef enum {
    ENV_IDLE = 0,
    ENV_ATTACK,
    ENV_DECAY,
    ENV_SUSTAIN,
    ENV_RELEASE
} EnvStage;

typedef struct {
    int active;
    int note;
    float velocity;
    double phase;
    double phase_inc;
    float env;
    EnvStage stage;
    uint64_t age;
} SynthVoice;

static SynthVoice voices[MAX_VOICES];
static uint64_t voice_age_counter = 0;
static double sample_rate = 48000.0;
static float pitch_bend_mult = 1.0f;
static float smoothed_vol_gain = 0.0f;

static inline double midi_note_to_freq(int note) {
    return 440.0 * pow(2.0, ((double)note - 69.0) / 12.0);
}

/* PolyBLEP residual for band-limited anti-aliased sawtooth */
static inline double poly_blep(double t, double dt) {
    if (t < dt) {
        t /= dt;
        return t + t - t * t - 1.0;
    } else if (t > 1.0 - dt) {
        t = (t - 1.0) / dt;
        return t * t + t + t + 1.0;
    }
    return 0.0;
}

static void synth_note_on(int note, int vel) {
    if (vel <= 0) {
        for (int i = 0; i < MAX_VOICES; i++) {
            if (voices[i].active && voices[i].note == note && voices[i].stage != ENV_RELEASE) {
                voices[i].stage = ENV_RELEASE;
            }
        }
        return;
    }

    int chosen = -1;

    /* 1. Retrigger same note if already playing */
    for (int i = 0; i < MAX_VOICES; i++) {
        if (voices[i].active && voices[i].note == note) {
            chosen = i;
            break;
        }
    }

    /* 2. Find an idle voice */
    if (chosen < 0) {
        for (int i = 0; i < MAX_VOICES; i++) {
            if (!voices[i].active || voices[i].stage == ENV_IDLE) {
                chosen = i;
                break;
            }
        }
    }

    /* 3. Steal oldest releasing voice, or oldest active voice */
    if (chosen < 0) {
        uint64_t oldest_age = UINT64_MAX;
        int found_release = 0;
        for (int i = 0; i < MAX_VOICES; i++) {
            int is_rel = (voices[i].stage == ENV_RELEASE);
            if (is_rel && !found_release) {
                found_release = 1;
                oldest_age = voices[i].age;
                chosen = i;
            } else if (is_rel == found_release && voices[i].age < oldest_age) {
                oldest_age = voices[i].age;
                chosen = i;
            }
        }
    }

    if (chosen < 0) chosen = 0;

    SynthVoice *v = &voices[chosen];
    v->active    = 1;
    v->note      = note;
    v->velocity  = (float)vel / 127.0f;
    v->phase     = 0.0;
    v->phase_inc = midi_note_to_freq(note) / sample_rate;
    v->env       = 0.0f;
    v->stage     = ENV_ATTACK;
    v->age       = ++voice_age_counter;
}

static void synth_note_off(int note) {
    for (int i = 0; i < MAX_VOICES; i++) {
        if (voices[i].active && voices[i].note == note && voices[i].stage != ENV_RELEASE) {
            voices[i].stage = ENV_RELEASE;
        }
    }
}

static void synth_all_notes_off(void) {
    for (int i = 0; i < MAX_VOICES; i++) {
        if (voices[i].active) {
            voices[i].stage = ENV_RELEASE;
        }
    }
}

static void sig_handler(int sig) {
    (void)sig;
    keep_running = 0;
}

static inline uint32_t float_to_bits(float f) {
    uint32_t u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static inline float bits_to_float(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline void update_atomic_peak(atomic_uint *target, float val) {
    uint32_t prev = atomic_load_explicit(target, memory_order_relaxed);
    while (val > bits_to_float(prev) &&
           !atomic_compare_exchange_weak_explicit(
               target, &prev, float_to_bits(val),
               memory_order_relaxed, memory_order_relaxed)) {
    }
}

static void set_tty_graphics_mode(int enable) {
    if (enable) {
        tty_fd = open("/dev/tty", O_RDWR);
        if (tty_fd < 0) {
            tty_fd = open("/dev/tty1", O_RDWR);
        }
        if (tty_fd >= 0) {
            const char *hide_seq = "\033[?25l\033[?1c";
            ssize_t w = write(tty_fd, hide_seq, 11);
            (void)w;
            ioctl(tty_fd, KDSETMODE, KD_GRAPHICS);
        }
    } else if (tty_fd >= 0) {
        ioctl(tty_fd, KDSETMODE, KD_TEXT);
        const char *show_seq = "\033[?25h\033[?0c";
        ssize_t w = write(tty_fd, show_seq, 11);
        (void)w;
        close(tty_fd);
        tty_fd = -1;
    }
}

static int jack_srate_cb(jack_nframes_t nframes, void *arg) {
    (void)arg;
    sample_rate = (double)nframes;
    for (int i = 0; i < MAX_VOICES; i++) {
        if (voices[i].active) {
            voices[i].phase_inc = midi_note_to_freq(voices[i].note) / sample_rate;
        }
    }
    return 0;
}

/* Real-time JACK callback: MIDI -> Polysynth + Audio Pass-through + Meters */
static int jack_process(jack_nframes_t nframes, void *arg) {
    (void)arg;

    /* MIDI events are handled sample-accurately inside the audio loop. */
    void *midi_buf = jack_port_get_buffer(midi_in_port, nframes);
    jack_nframes_t event_count = jack_midi_get_event_count(midi_buf);
    jack_nframes_t midi_event_index = 0;

    /* 2. Audio buffers */
    const jack_default_audio_sample_t *in_l =
        (const jack_default_audio_sample_t *)jack_port_get_buffer(in_port_l, nframes);
    const jack_default_audio_sample_t *in_r =
        (const jack_default_audio_sample_t *)jack_port_get_buffer(in_port_r, nframes);

    jack_default_audio_sample_t *out_l =
        (jack_default_audio_sample_t *)jack_port_get_buffer(out_port_l, nframes);
    jack_default_audio_sample_t *out_r =
        (jack_default_audio_sample_t *)jack_port_get_buffer(out_port_r, nframes);

    /* ADSR rates per sample */
    const float attack_step   = 1.0f / (0.012f * (float)sample_rate);
    const float decay_step    = 1.0f / (0.180f * (float)sample_rate);
    const float sustain_level = 0.72f;
    const float release_step  = 1.0f / (0.240f * (float)sample_rate);

    /* Compute target master synth gain from CC 7 (squared audio taper, max 0.35 headroom) */
    uint8_t vol_cc = atomic_load_explicit(&cc7_volume, memory_order_relaxed);
    float vol_norm = (float)vol_cc / 127.0f;
    float target_vol_gain = 0.35f * (vol_norm * vol_norm);
    const float vol_smooth_coeff = 0.002f;

    /* Metronome controls */
    uint8_t tempo_cc = atomic_load_explicit(
					    &cc12_tempo, memory_order_relaxed);

    uint8_t metro_vol_cc = atomic_load_explicit(
						&cc13_volume, memory_order_relaxed);

    /* Map CC 0-127 to 40-240 BPM */
    float bpm = 40.0f + (200.0f * tempo_cc / 127.0f);

    double samples_per_beat =
      sample_rate * 60.0 / (double)bpm;

    /* Metronome volume */
    float metro_vol_norm = (float)metro_vol_cc / 127.0f;
    float metro_target_gain =
      0.20f * metro_vol_norm * metro_vol_norm;

    const float metro_smooth = 0.002f;

    /* Click envelope: approximately 30 ms */
    const float metro_env_step =
      1.0f / (0.030f * (float)sample_rate);    

    float in_max_l = 0.0f, in_max_r = 0.0f;
    float out_max_l = 0.0f, out_max_r = 0.0f;

    for (jack_nframes_t i = 0; i < nframes; i++) {
        /* Advance the shared metronome/looper beat clock at each beat edge. */
        int beat_start = 0;
        if (metro_samples_until_beat <= 0.0) {
            beat_start = 1;
            if (metro_clock_started) {
                metro_total_beats++;
            } else {
                metro_clock_started = 1;
                metro_total_beats = 0;
            }
            metro_beat_fraction = 0.0;
            metro_current_samples_per_beat = samples_per_beat;
        }

        /* The first beat of each bar is the looper's transition point. */
        if (beat_start && metro_beat_count == 0) {
            if (midi_loop_state == LOOP_WAITING_FOR_BAR) {
                midi_loop_event_count = 0;
                midi_loop_play_index = 0;
                midi_loop_record_start_beat = metro_total_beats;
                midi_loop_state = LOOP_RECORDING;

                /* Capture notes already held at the exact start of the take.
                   They become note-ons at loop beat zero, so they are present
                   when the loop plays back from its beginning. */
                for (int note = 0; note < 128; note++) {
                    uint8_t held_vel = atomic_load_explicit(
                        &note_vel[note], memory_order_relaxed);
                    if (held_vel > 0 &&
                        midi_loop_event_count < MIDI_LOOP_MAX_EVENTS) {
                        MidiLoopEvent *le =
                            &midi_loop_events[midi_loop_event_count++];
                        le->beat = 0.0;
                        le->note = (uint8_t)note;
                        le->velocity = held_vel;
                    }
                }
            } else if (midi_loop_state == LOOP_RECORDING &&
                       metro_total_beats - midi_loop_record_start_beat >= MIDI_LOOP_BEATS) {
                midi_loop_state = LOOP_PLAYING;
                midi_loop_play_start_beat = metro_total_beats;
                midi_loop_play_index = 0;
                synth_all_notes_off();
            }
        }

        /* Consume MIDI events at their actual frame offsets in this JACK block. */
        while (midi_event_index < event_count) {
            jack_midi_event_t ev;
            if (jack_midi_event_get(&ev, midi_buf, midi_event_index) != 0) {
                midi_event_index++;
                continue;
            }
            if (ev.time > i) break;
            midi_event_index++;

            if (ev.size < 1) continue;
            uint8_t status = ev.buffer[0] & 0xF0;
            uint8_t channel = ev.buffer[0] & 0x0F;

            if (status == 0x90 && ev.size >= 3) {
                uint8_t note = ev.buffer[1] & 0x7F;
                uint8_t vel  = ev.buffer[2] & 0x7F;

                /* MIDI channel numbers are 1-based: channel 10 has status nibble 9. */
                if (channel == 9 && note == 30 && vel > 0) {
                    if (midi_loop_state == LOOP_IDLE) {
                        /* Arm a fresh 8-bar take; recording begins on the next bar. */
                        midi_loop_state = LOOP_WAITING_FOR_BAR;
                    } else {
                        /* Pad press while armed, recording, or playing stops/cancels. */
                        midi_loop_state = LOOP_IDLE;
                        midi_loop_event_count = 0;
                        midi_loop_play_index = 0;
                        for (int n = 0; n < 128; n++) {
                            atomic_store_explicit(&note_vel[n], 0, memory_order_relaxed);
                        }
                        synth_all_notes_off();
                    }
                    continue; /* The trigger pad itself is not sent to the synth/loop. */
                }

                atomic_store_explicit(&note_vel[note], vel, memory_order_relaxed);
                if (vel > 0) synth_note_on(note, vel);
                else synth_note_off(note);

                if (midi_loop_state == LOOP_RECORDING &&
                    midi_loop_event_count < MIDI_LOOP_MAX_EVENTS) {
                    MidiLoopEvent *le = &midi_loop_events[midi_loop_event_count++];
                    le->beat = (double)(metro_total_beats - midi_loop_record_start_beat)
                             + metro_beat_fraction;
                    le->note = note;
                    le->velocity = vel;
                }
            } else if (status == 0x80 && ev.size >= 2) {
                uint8_t note = ev.buffer[1] & 0x7F;
                atomic_store_explicit(&note_vel[note], 0, memory_order_relaxed);
                synth_note_off(note);

                if (midi_loop_state == LOOP_RECORDING &&
                    midi_loop_event_count < MIDI_LOOP_MAX_EVENTS) {
                    MidiLoopEvent *le = &midi_loop_events[midi_loop_event_count++];
                    le->beat = (double)(metro_total_beats - midi_loop_record_start_beat)
                             + metro_beat_fraction;
                    le->note = note;
                    le->velocity = 0;
                }
            } else if (status == 0xE0 && ev.size >= 3) {
                int bend = ((ev.buffer[2] & 0x7F) << 7) | (ev.buffer[1] & 0x7F);
                float norm = ((float)bend - 8192.0f) / 8192.0f;
                pitch_bend_mult = powf(2.0f, (norm * 2.0f) / 12.0f);
            } else if (status == 0xB0 && ev.size >= 3) {
                uint8_t cc  = ev.buffer[1] & 0x7F;
                uint8_t val = ev.buffer[2] & 0x7F;
                if (cc == 7) {
                    atomic_store_explicit(&cc7_volume, val, memory_order_relaxed);
                } else if (cc == 12) {
                    atomic_store_explicit(&cc12_tempo, val, memory_order_relaxed);
                } else if (cc == 13) {
                    atomic_store_explicit(&cc13_volume, val, memory_order_relaxed);
                } else if (cc == 123 || cc == 120) {
                    for (int n = 0; n < 128; n++) {
                        atomic_store_explicit(&note_vel[n], 0, memory_order_relaxed);
                    }
                    synth_all_notes_off();
                }
            }
        }

        /* Play back recorded notes against the same beat clock as the metronome. */
        if (midi_loop_state == LOOP_PLAYING) {
            uint64_t elapsed_beats = metro_total_beats - midi_loop_play_start_beat;
            if (elapsed_beats >= MIDI_LOOP_BEATS) {
                uint64_t loops_elapsed = elapsed_beats / MIDI_LOOP_BEATS;
                midi_loop_play_start_beat += loops_elapsed * MIDI_LOOP_BEATS;
                midi_loop_play_index = 0;
                synth_all_notes_off();
                elapsed_beats %= MIDI_LOOP_BEATS;
            }

            double play_pos = (double)elapsed_beats + metro_beat_fraction;
            while (midi_loop_play_index < midi_loop_event_count &&
                   midi_loop_events[midi_loop_play_index].beat <= play_pos + 1.0e-12) {
                MidiLoopEvent *le = &midi_loop_events[midi_loop_play_index++];
                if (le->velocity > 0) {
                    atomic_store_explicit(&note_vel[le->note], le->velocity,
                                          memory_order_relaxed);
                    synth_note_on(le->note, le->velocity);
                } else {
                    atomic_store_explicit(&note_vel[le->note], 0, memory_order_relaxed);
                    synth_note_off(le->note);
                }
            }
        }

        float sl = in_l[i];
        float sr = in_r[i];

        float ail = fabsf(sl);
        float air = fabsf(sr);
        if (ail > in_max_l) in_max_l = ail;
        if (air > in_max_r) in_max_r = air;

        /* Render all active polysynth voices */
        float synth_mix = 0.0f;
        for (int v = 0; v < MAX_VOICES; v++) {
            SynthVoice *voice = &voices[v];
            if (!voice->active) continue;

            switch (voice->stage) {
                case ENV_ATTACK:
                    voice->env += attack_step;
                    if (voice->env >= 1.0f) {
                        voice->env = 1.0f;
                        voice->stage = ENV_DECAY;
                    }
                    break;
                case ENV_DECAY:
                    voice->env -= decay_step;
                    if (voice->env <= sustain_level) {
                        voice->env = sustain_level;
                        voice->stage = ENV_SUSTAIN;
                    }
                    break;
                case ENV_SUSTAIN:
                    break;
                case ENV_RELEASE:
                    voice->env -= release_step;
                    if (voice->env <= 0.0f) {
                        voice->env = 0.0f;
                        voice->stage = ENV_IDLE;
                        voice->active = 0;
                        continue;
                    }
                    break;
                case ENV_IDLE:
                default:
                    voice->active = 0;
                    continue;
            }

            double dt = voice->phase_inc * (double)pitch_bend_mult;
            double saw = 2.0 * voice->phase - 1.0;
            saw -= poly_blep(voice->phase, dt);

            voice->phase += dt;
            if (voice->phase >= 1.0) {
                voice->phase -= 1.0;
            }

            synth_mix += (float)saw * voice->env * voice->velocity;
        }

        /* Smooth CC 7 master synth volume per sample to prevent zipper noise */
        smoothed_vol_gain += vol_smooth_coeff * (target_vol_gain - smoothed_vol_gain);
        synth_mix *= smoothed_vol_gain;

	/* ---------------- METRONOME ---------------- */

	/* Trigger the audible click on the same beat edge used by the looper. */
	if (beat_start) {
	  metro_samples_until_beat += samples_per_beat;

	  if (metro_beat_count == 0) {
	    metro_freq = 2200.0f;
	  } else {
	    metro_freq = 1500.0f;
	  }

	  metro_beat_count = (metro_beat_count + 1) % 4;
	  metro_phase = 0.0;
	  metro_env = 1.0f;
	  metro_phase_inc = 2.0 * M_PI * (double)metro_freq / sample_rate;
	}

	/* Advance both beat clocks by one sample. */
	metro_samples_until_beat -= 1.0;
	if (metro_current_samples_per_beat > 0.0) {
	  metro_beat_fraction += 1.0 / metro_current_samples_per_beat;
	  if (metro_beat_fraction >= 1.0) metro_beat_fraction = 0.999999999;
	}

	/* Generate decaying sine click */
	float metro_sample = 0.0f;

	if (metro_env > 0.0f) {

	  metro_sample =
	    (float)sin(metro_phase) * metro_env;

	  metro_phase += metro_phase_inc;

	  if (metro_phase >= 2.0 * M_PI) {
	    metro_phase -= 2.0 * M_PI;
	  }

	  metro_env -= metro_env_step;

	  if (metro_env < 0.0f) {
	    metro_env = 0.0f;
	  }
	}

	/* Smooth volume */
	metro_gain += metro_smooth *
	  (metro_target_gain - metro_gain);

	metro_sample *= metro_gain;	

        /* Sum audio pass-through + polysynth output */

	float ol = sl + synth_mix + metro_sample;
	float or_ = sr + synth_mix + metro_sample;

        if (ol > 1.0f) ol = 1.0f;
        else if (ol < -1.0f) ol = -1.0f;
        if (or_ > 1.0f) or_ = 1.0f;
        else if (or_ < -1.0f) or_ = -1.0f;

        out_l[i] = ol;
        out_r[i] = or_;

        float aol = fabsf(ol);
        float aor = fabsf(or_);
        if (aol > out_max_l) out_max_l = aol;
        if (aor > out_max_r) out_max_r = aor;
    }

    update_atomic_peak(&in_peak_bits_l, in_max_l);
    update_atomic_peak(&in_peak_bits_r, in_max_r);
    update_atomic_peak(&out_peak_bits_l, out_max_l);
    update_atomic_peak(&out_peak_bits_r, out_max_r);

    return 0;
}

static void jack_shutdown_cb(void *arg) {
    (void)arg;
    keep_running = 0;
}

static inline uint32_t pack_color(uint8_t r, uint8_t g, uint8_t b,
                                  const struct fb_var_screeninfo *vinfo) {
    if (vinfo->bits_per_pixel == 16) {
        uint16_t r5 = (r >> 3) & 0x1F;
        uint16_t g6 = (g >> 2) & 0x3F;
        uint16_t b5 = (b >> 3) & 0x1F;
        return (uint32_t)((r5 << 11) | (g6 << 5) | b5);
    }
    return ((uint32_t)r << vinfo->red.offset) |
           ((uint32_t)g << vinfo->green.offset) |
           ((uint32_t)b << vinfo->blue.offset);
}

static void fill_rect(uint8_t *buf, uint32_t line_len, uint32_t bpp,
                      int x, int y, int w, int h, uint32_t color) {
    int bytes_pp = bpp / 8;
    for (int row = y; row < y + h; row++) {
        uint8_t *dst = buf + (size_t)row * line_len + (size_t)x * bytes_pp;
        if (bytes_pp == 4) {
            uint32_t *p32 = (uint32_t *)dst;
            for (int col = 0; col < w; col++) {
                p32[col] = color;
            }
        } else if (bytes_pp == 2) {
            uint16_t *p16 = (uint16_t *)dst;
            uint16_t c16 = (uint16_t)color;
            for (int col = 0; col < w; col++) {
                p16[col] = c16;
            }
        }
    }
}

/* --- Compact 5x7 Bitmap Font Renderer for UI Labels --- */
typedef struct {
    char ch;
    uint8_t rows[7];
} Glyph5x7;

static const Glyph5x7 font5x7[] = {
    {' ', {0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00}},
    {'E', {0x1F, 0x10, 0x10, 0x1E, 0x10, 0x10, 0x1F}},
    {'H', {0x11, 0x11, 0x11, 0x1F, 0x11, 0x11, 0x11}},
    {'I', {0x1F, 0x04, 0x04, 0x04, 0x04, 0x04, 0x1F}},
    {'L', {0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x1F}},
    {'M', {0x11, 0x1B, 0x15, 0x15, 0x11, 0x11, 0x11}},
    {'N', {0x11, 0x19, 0x15, 0x13, 0x11, 0x11, 0x11}},
    {'O', {0x0E, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0E}},
    {'S', {0x0F, 0x10, 0x10, 0x0E, 0x01, 0x01, 0x1E}},
    {'T', {0x1F, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04}},
    {'U', {0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0E}},
    {'V', {0x11, 0x11, 0x11, 0x11, 0x11, 0x0A, 0x04}},
    {'Y', {0x11, 0x11, 0x0A, 0x04, 0x04, 0x04, 0x04}},
    {'0', {0x0E, 0x11, 0x13, 0x15, 0x19, 0x11, 0x0E}},
    {'1', {0x04, 0x0C, 0x04, 0x04, 0x04, 0x04, 0x0E}},
    {'2', {0x0E, 0x11, 0x01, 0x02, 0x04, 0x08, 0x1F}},
    {'3', {0x1F, 0x02, 0x04, 0x02, 0x01, 0x11, 0x0E}},
    {'4', {0x02, 0x06, 0x0A, 0x12, 0x1F, 0x02, 0x02}},
    {'5', {0x1F, 0x10, 0x1E, 0x01, 0x01, 0x11, 0x0E}},
    {'6', {0x06, 0x08, 0x10, 0x1E, 0x11, 0x11, 0x0E}},
    {'7', {0x1F, 0x01, 0x02, 0x04, 0x08, 0x08, 0x08}},
    {'8', {0x0E, 0x11, 0x11, 0x0E, 0x11, 0x11, 0x0E}},
    {'9', {0x0E, 0x11, 0x11, 0x0F, 0x01, 0x02, 0x0C}},
    {'%', {0x19, 0x19, 0x02, 0x04, 0x08, 0x13, 0x13}},
    {':', {0x00, 0x04, 0x04, 0x00, 0x04, 0x04, 0x00}}
};

static const uint8_t *lookup_glyph(char c) {
    if (c >= 'a' && c <= 'z') {
        c = (char)(c - 'a' + 'A');
    }
    size_t count = sizeof(font5x7) / sizeof(font5x7[0]);
    for (size_t i = 0; i < count; i++) {
        if (font5x7[i].ch == c) {
            return font5x7[i].rows;
        }
    }
    return font5x7[0].rows;
}

static int text_pixel_width(const char *str, int scale) {
    int len = (int)strlen(str);
    if (len <= 0) return 0;
    return len * (6 * scale) - scale;
}

static void draw_text(uint8_t *backbuf, uint32_t line_len, uint32_t bpp,
                      int x, int y, const char *str, int scale, uint32_t color) {
    int cursor_x = x;
    for (const char *p = str; *p != '\0'; p++) {
        const uint8_t *rows = lookup_glyph(*p);
        for (int r = 0; r < 7; r++) {
            uint8_t bits = rows[r];
            for (int c = 0; c < 5; c++) {
                if (bits & (1 << (4 - c))) {
                    fill_rect(backbuf, line_len, bpp,
                              cursor_x + c * scale, y + r * scale,
                              scale, scale, color);
                }
            }
        }
        cursor_x += 6 * scale;
    }
}

static void draw_text_centered(uint8_t *backbuf, uint32_t line_len, uint32_t bpp,
                               int center_x, int y, const char *str,
                               int scale, uint32_t color) {
    int w = text_pixel_width(str, scale);
    draw_text(backbuf, line_len, bpp, center_x - (w / 2), y, str, scale, color);
}

static float amp_to_meter(float amp) {
    if (amp <= 0.001f) return 0.0f;
    float db = 20.0f * log10f(amp);
    if (db > 0.0f) db = 0.0f;
    float norm = (db + 60.0f) / 60.0f;
    return norm < 0.0f ? 0.0f : (norm > 1.0f ? 1.0f : norm);
}

static void draw_meter_bar(uint8_t *backbuf, uint32_t line_len,
                           const struct fb_var_screeninfo *vinfo,
                           int x, int y, int w, int h,
                           float level, float hold) {
    const int segments = 28;
    const int gap = 2;
    int seg_h = (h - (segments - 1) * gap) / segments;
    if (seg_h < 2) seg_h = 2;

    uint32_t c_bg     = pack_color(24, 28, 34, vinfo);
    uint32_t c_green  = pack_color(40, 220, 90, vinfo);
    uint32_t c_yellow = pack_color(245, 200, 35, vinfo);
    uint32_t c_red    = pack_color(245, 50, 50, vinfo);
    uint32_t c_hold   = pack_color(255, 255, 255, vinfo);

    int active_segs = (int)(level * segments + 0.5f);
    int hold_seg    = (int)(hold * segments + 0.5f) - 1;

    for (int s = 0; s < segments; s++) {
        int sy = y + h - (s + 1) * (seg_h + gap) + gap;
        float frac = (float)(s + 1) / (float)segments;

        uint32_t color = c_bg;
        if (s < active_segs || s == hold_seg) {
            if (s == hold_seg && hold > 0.02f) {
                color = c_hold;
            } else if (frac > 0.88f) {
                color = c_red;
            } else if (frac > 0.70f) {
                color = c_yellow;
            } else {
                color = c_green;
            }
        }
        fill_rect(backbuf, line_len, vinfo->bits_per_pixel, x, sy, w, seg_h, color);
    }
}

typedef struct {
    float disp_l, disp_r;
    float hold_l, hold_r;
    int hold_timer_l, hold_timer_r;
} MeterState;

static void update_meter_state(MeterState *m, float raw_l, float raw_r) {
    float target_l = amp_to_meter(raw_l);
    float target_r = amp_to_meter(raw_r);

    m->disp_l = (target_l > m->disp_l) ? target_l : (m->disp_l * 0.90f);
    m->disp_r = (target_r > m->disp_r) ? target_r : (m->disp_r * 0.90f);

    if (m->disp_l >= m->hold_l) {
        m->hold_l = m->disp_l;
        m->hold_timer_l = 45;
    } else if (m->hold_timer_l > 0) {
        m->hold_timer_l--;
    } else {
        m->hold_l *= 0.93f;
    }

    if (m->disp_r >= m->hold_r) {
        m->hold_r = m->disp_r;
        m->hold_timer_r = 45;
    } else if (m->hold_timer_r > 0) {
        m->hold_timer_r--;
    } else {
        m->hold_r *= 0.93f;
    }
}

static void draw_stereo_widget(uint8_t *backbuf, uint32_t line_len,
                               const struct fb_var_screeninfo *vinfo,
                               int box_x, int box_y, int pad,
                               int bar_w, int bar_gap, int bar_h,
                               uint32_t c_clear, uint32_t c_border,
                               uint32_t c_label, const char *label,
                               const MeterState *m) {
    int frame_w = bar_w * 2 + bar_gap + pad * 2;
    int frame_h = bar_h + pad * 2;

    fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
              box_x - 2, box_y - 2, frame_w + 4, frame_h + 4, c_border);
    fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
              box_x, box_y, frame_w, frame_h, c_clear);

    int start_x = box_x + pad;
    int start_y = box_y + pad;

    draw_meter_bar(backbuf, line_len, vinfo,
                   start_x, start_y, bar_w, bar_h, m->disp_l, m->hold_l);
    draw_meter_bar(backbuf, line_len, vinfo,
                   start_x + bar_w + bar_gap, start_y, bar_w, bar_h, m->disp_r, m->hold_r);

    if (label && label[0] != '\0') {
        draw_text_centered(backbuf, line_len, vinfo->bits_per_pixel,
                           box_x + frame_w / 2, box_y + frame_h + 8,
                           label, 2, c_label);
    }
}

/* Draw CC 7 Master Synth Volume vertical fader widget with labels */
static void draw_volume_widget(uint8_t *backbuf, uint32_t line_len,
                               const struct fb_var_screeninfo *vinfo,
                               int box_x, int box_y, int pad,
                               int slider_w, int bar_h,
                               uint32_t c_clear, uint32_t c_border,
                               uint32_t c_label, uint8_t vol_cc) {
    int frame_w = slider_w + pad * 2;
    int frame_h = bar_h + pad * 2;

    fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
              box_x - 2, box_y - 2, frame_w + 4, frame_h + 4, c_border);
    fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
              box_x, box_y, frame_w, frame_h, c_clear);

    int track_x = box_x + pad;
    int track_y = box_y + pad;

    uint32_t c_track = pack_color(24, 28, 34, vinfo);
    uint32_t c_fill  = pack_color(45, 175, 255, vinfo);
    uint32_t c_cap   = pack_color(235, 245, 255, vinfo);

    fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
              track_x, track_y, slider_w, bar_h, c_track);

    int fill_h = ((int)vol_cc * bar_h) / 127;
    if (fill_h > 0) {
        int fy = track_y + bar_h - fill_h;
        fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
                  track_x, fy, slider_w, fill_h, c_fill);
        int cap_h = (fill_h >= 4) ? 3 : fill_h;
        fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
                  track_x, fy, slider_w, cap_h, c_cap);
    }

    int center_x = box_x + frame_w / 2;
    draw_text_centered(backbuf, line_len, vinfo->bits_per_pixel,
                       center_x, box_y + frame_h + 8,
                       "SYNTH", 2, c_label);
    draw_text_centered(backbuf, line_len, vinfo->bits_per_pixel,
                       center_x, box_y + frame_h + 26,
                       "VOLUME", 2, c_label);
}

/* Draw a 61-key (C2=36 to C7=96) piano keyboard along the bottom of the screen */
static void draw_piano_keyboard(uint8_t *backbuf, uint32_t line_len,
                                const struct fb_var_screeninfo *vinfo) {
    const int start_note = 36; /* C2 */
    const int end_note   = 96; /* C7 */
    const int num_white  = 36;

    static const int is_black[12] = {0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0};

    int white_w = ((int)vinfo->xres - 40) / num_white;
    if (white_w < 10) white_w = 10;
    int total_w = white_w * num_white;
    int kb_x    = ((int)vinfo->xres - total_w) / 2;
    int white_h = 122;
    int kb_y    = (int)vinfo->yres - white_h - 16;

    int black_w = (white_w * 6) / 10;
    if (black_w < 6) black_w = 6;
    int black_h = (white_h * 62) / 100;

    uint32_t c_frame     = pack_color(55, 65, 80, vinfo);
    uint32_t c_gap       = pack_color(18, 22, 28, vinfo);
    uint32_t c_white     = pack_color(228, 232, 238, vinfo);
    uint32_t c_white_bot = pack_color(195, 202, 212, vinfo);
    uint32_t c_black     = pack_color(22, 25, 30, vinfo);
    uint32_t c_black_hi  = pack_color(48, 54, 64, vinfo);

    fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
              kb_x - 4, kb_y - 4, total_w + 8, white_h + 8, c_frame);
    fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
              kb_x - 2, kb_y - 2, total_w + 4, white_h + 4, c_gap);

    /* Pass 1: White keys */
    int w_idx = 0;
    for (int note = start_note; note <= end_note; note++) {
        if (!is_black[note % 12]) {
            int kx = kb_x + w_idx * white_w;
            uint8_t vel = atomic_load_explicit(&note_vel[note], memory_order_relaxed);

            uint32_t fill = c_white;
            uint32_t lip  = c_white_bot;
            if (vel > 0) {
                uint8_t r = (uint8_t)(25 + (vel * 35) / 127);
                uint8_t g = (uint8_t)(165 + (vel * 75) / 127);
                uint8_t b = 255;
                fill = pack_color(r, g, b, vinfo);
                lip  = pack_color(r / 2, g - 35, 210, vinfo);
            }

            fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
                      kx, kb_y, white_w - 2, white_h, fill);
            fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
                      kx, kb_y + white_h - 6, white_w - 2, 6, lip);
            w_idx++;
        }
    }

    /* Pass 2: Black keys */
    w_idx = 0;
    for (int note = start_note; note <= end_note; note++) {
        if (!is_black[note % 12]) {
            w_idx++;
        } else {
            int bx = kb_x + w_idx * white_w - (black_w / 2) - 1;
            uint8_t vel = atomic_load_explicit(&note_vel[note], memory_order_relaxed);

            uint32_t fill = c_black;
            uint32_t cap  = c_black_hi;
            if (vel > 0) {
                uint8_t r = 255;
                uint8_t g = (uint8_t)(130 + (vel * 95) / 127);
                uint8_t b = (uint8_t)(20 + (vel * 40) / 127);
                fill = pack_color(r, g, b, vinfo);
                cap  = pack_color(255, 235, 160, vinfo);
            }

            fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
                      bx - 1, kb_y, black_w + 2, black_h + 2, c_gap);
            fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
                      bx, kb_y, black_w, black_h, fill);
            fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
                      bx + 2, kb_y + black_h - 8, black_w - 4, 5, cap);
        }
    }
}

int main(void) {
    signal(SIGINT, sig_handler);
    signal(SIGTERM, sig_handler);

    for (int i = 0; i < 128; i++) {
        atomic_init(&note_vel[i], 0);
    }
    atomic_init(&cc7_volume, 100);
    atomic_init(&cc12_tempo, 51);  // Approximately 120 BPM
    atomic_init(&cc13_volume, 0);    
    memset(voices, 0, sizeof(voices));

    /* 1. Open and map /dev/fb0 */
    int fb_fd = open("/dev/fb0", O_RDWR);
    if (fb_fd < 0) {
        perror("open /dev/fb0");
        return 1;
    }

    struct fb_fix_screeninfo finfo;
    struct fb_var_screeninfo vinfo;
    if (ioctl(fb_fd, FBIOGET_FSCREENINFO, &finfo) < 0 ||
        ioctl(fb_fd, FBIOGET_VSCREENINFO, &vinfo) < 0) {
        perror("ioctl fb info");
        close(fb_fd);
        return 1;
    }

    if (vinfo.bits_per_pixel != 16 && vinfo.bits_per_pixel != 32) {
        fprintf(stderr, "Unsupported bpp: %u (expected 16 or 32)\n", vinfo.bits_per_pixel);
        close(fb_fd);
        return 1;
    }

    size_t screensize = (size_t)finfo.line_length * vinfo.yres;
    uint8_t *fbp = (uint8_t *)mmap(NULL, screensize, PROT_READ | PROT_WRITE,
                                   MAP_SHARED, fb_fd, 0);
    if (fbp == MAP_FAILED) {
        perror("mmap /dev/fb0");
        close(fb_fd);
        return 1;
    }

    uint8_t *backbuf = (uint8_t *)calloc(1, screensize);
    if (!backbuf) {
        perror("calloc backbuf");
        munmap(fbp, screensize);
        close(fb_fd);
        return 1;
    }

    /* 2. Initialize JACK client */
    jack_status_t status;
    client = jack_client_open("fb_meter", JackNoStartServer, &status);
    if (!client) {
        fprintf(stderr, "Failed to connect to JACK server (status 0x%x). Is jackd running?\n", status);
        free(backbuf);
        munmap(fbp, screensize);
        close(fb_fd);
        return 1;
    }

    sample_rate = (double)jack_get_sample_rate(client);

    jack_set_process_callback(client, jack_process, NULL);
    jack_set_sample_rate_callback(client, jack_srate_cb, NULL);
    jack_on_shutdown(client, jack_shutdown_cb, NULL);

    in_port_l    = jack_port_register(client, "input_1",  JACK_DEFAULT_AUDIO_TYPE, JackPortIsInput,  0);
    in_port_r    = jack_port_register(client, "input_2",  JACK_DEFAULT_AUDIO_TYPE, JackPortIsInput,  0);
    out_port_l   = jack_port_register(client, "output_1", JACK_DEFAULT_AUDIO_TYPE, JackPortIsOutput, 0);
    out_port_r   = jack_port_register(client, "output_2", JACK_DEFAULT_AUDIO_TYPE, JackPortIsOutput, 0);
    midi_in_port = jack_port_register(client, "midi_in",  JACK_DEFAULT_MIDI_TYPE,  JackPortIsInput,  0);

    if (!in_port_l || !in_port_r || !out_port_l || !out_port_r || !midi_in_port) {
        fprintf(stderr, "Failed to register JACK ports\n");
        jack_client_close(client);
        free(backbuf);
        munmap(fbp, screensize);
        close(fb_fd);
        return 1;
    }

    if (jack_activate(client) != 0) {
        fprintf(stderr, "Failed to activate JACK client\n");
        jack_client_close(client);
        free(backbuf);
        munmap(fbp, screensize);
        close(fb_fd);
        return 1;
    }

    /* 3. Auto-connect hardware audio I/O and JACK MIDI capture ports */
    const char **cap_ports = jack_get_ports(client, NULL, JACK_DEFAULT_AUDIO_TYPE,
                                            JackPortIsPhysical | JackPortIsOutput);
    if (cap_ports) {
        if (cap_ports[0]) jack_connect(client, cap_ports[0], jack_port_name(in_port_l));
        if (cap_ports[1]) jack_connect(client, cap_ports[1], jack_port_name(in_port_r));
        jack_free(cap_ports);
    }

    const char **pb_ports = jack_get_ports(client, NULL, JACK_DEFAULT_AUDIO_TYPE,
                                           JackPortIsPhysical | JackPortIsInput);
    if (pb_ports) {
        if (pb_ports[0]) jack_connect(client, jack_port_name(out_port_l), pb_ports[0]);
        if (pb_ports[1]) jack_connect(client, jack_port_name(out_port_r), pb_ports[1]);
        jack_free(pb_ports);
    }

    const char **midi_ports = jack_get_ports(client, NULL, JACK_DEFAULT_MIDI_TYPE,
                                             JackPortIsOutput);
    if (midi_ports) {
        for (int i = 0; midi_ports[i] != NULL; i++) {
            jack_connect(client, midi_ports[i], jack_port_name(midi_in_port));
        }
        jack_free(midi_ports);
    }

    set_tty_graphics_mode(1);

    /* Compact corner meter & volume fader geometry for 800x480 */
    int margin_x     = 24;
    int margin_y     = 24;
    int pad          = 8;
    int bar_w        = 22;
    int bar_gap      = 8;
    int bar_h        = 170;
    int meter_fw     = bar_w * 2 + bar_gap + pad * 2;
    int vol_slider_w = 22;
    int vol_fw       = vol_slider_w + pad * 2;

    int in_box_x     = margin_x;
    int out_box_x    = (int)vinfo.xres - margin_x - meter_fw;
    int vol_box_x    = out_box_x - 28 - vol_fw;

    uint32_t c_clear  = pack_color(10, 12, 16, &vinfo);
    uint32_t c_border = pack_color(55, 65, 80, &vinfo);
    uint32_t c_label  = pack_color(185, 198, 214, &vinfo);

    MeterState in_meter  = {0};
    MeterState out_meter = {0};

    /* 4. Render loop (~60 Hz) */
    while (keep_running) {
        float in_raw_l  = bits_to_float(atomic_exchange_explicit(&in_peak_bits_l,  0, memory_order_relaxed));
        float in_raw_r  = bits_to_float(atomic_exchange_explicit(&in_peak_bits_r,  0, memory_order_relaxed));
        float out_raw_l = bits_to_float(atomic_exchange_explicit(&out_peak_bits_l, 0, memory_order_relaxed));
        float out_raw_r = bits_to_float(atomic_exchange_explicit(&out_peak_bits_r, 0, memory_order_relaxed));
        uint8_t vol_cc  = atomic_load_explicit(&cc7_volume, memory_order_relaxed);

        update_meter_state(&in_meter,  in_raw_l,  in_raw_r);
        update_meter_state(&out_meter, out_raw_l, out_raw_r);

        fill_rect(backbuf, finfo.line_length, vinfo.bits_per_pixel,
                  0, 0, (int)vinfo.xres, (int)vinfo.yres, c_clear);

        draw_stereo_widget(backbuf, finfo.line_length, &vinfo,
                           in_box_x, margin_y, pad, bar_w, bar_gap, bar_h,
                           c_clear, c_border, c_label, "IN", &in_meter);

        draw_volume_widget(backbuf, finfo.line_length, &vinfo,
                           vol_box_x, margin_y, pad, vol_slider_w, bar_h,
                           c_clear, c_border, c_label, vol_cc);

        draw_stereo_widget(backbuf, finfo.line_length, &vinfo,
                           out_box_x, margin_y, pad, bar_w, bar_gap, bar_h,
                           c_clear, c_border, c_label, "OUT", &out_meter);

        draw_piano_keyboard(backbuf, finfo.line_length, &vinfo);

        memcpy(fbp, backbuf, screensize);
        usleep(16000);
    }

    memset(fbp, 0, screensize);
    set_tty_graphics_mode(0);

    jack_deactivate(client);
    jack_client_close(client);
    free(backbuf);
    munmap(fbp, screensize);
    close(fb_fd);
    return 0;
}
