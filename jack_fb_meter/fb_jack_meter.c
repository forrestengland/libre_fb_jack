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

static volatile sig_atomic_t keep_running = 1;
static int tty_fd = -1;

static jack_port_t *in_port_l   = NULL;
static jack_port_t *in_port_r   = NULL;
static jack_port_t *out_port_l  = NULL;
static jack_port_t *out_port_r  = NULL;
static jack_port_t *midi_in_port = NULL;
static jack_client_t *client    = NULL;

/* Lock-free atomic peak storage for Input and Output stages */
static atomic_uint in_peak_bits_l  = 0;
static atomic_uint in_peak_bits_r  = 0;
static atomic_uint out_peak_bits_l = 0;
static atomic_uint out_peak_bits_r = 0;

/* Lock-free MIDI note velocity state (0 = released, 1..127 = pressed) */
static atomic_uchar note_vel[128];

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

/* Real-time JACK callback: MIDI events + Audio Input/Output metering */
static int jack_process(jack_nframes_t nframes, void *arg) {
  (void)arg;

  /* 1. Process incoming JACK MIDI events */
  void *midi_buf = jack_port_get_buffer(midi_in_port, nframes);
  jack_nframes_t event_count = jack_midi_get_event_count(midi_buf);
  for (jack_nframes_t e = 0; e < event_count; e++) {
    jack_midi_event_t ev;
    if (jack_midi_event_get(&ev, midi_buf, e) == 0 && ev.size >= 1) {
      uint8_t status = ev.buffer[0] & 0xF0;
      if (status == 0x90 && ev.size >= 3) {
	uint8_t note = ev.buffer[1] & 0x7F;
	uint8_t vel  = ev.buffer[2] & 0x7F;
	atomic_store_explicit(&note_vel[note], vel, memory_order_relaxed);
      } else if (status == 0x80 && ev.size >= 2) {
	uint8_t note = ev.buffer[1] & 0x7F;
	atomic_store_explicit(&note_vel[note], 0, memory_order_relaxed);
      } else if (status == 0xB0 && ev.size >= 3) {
	/* CC 123 (All Notes Off) or CC 120 (All Sound Off) */
	uint8_t cc = ev.buffer[1] & 0x7F;
	if (cc == 123 || cc == 120) {
	  for (int n = 0; n < 128; n++) {
	    atomic_store_explicit(&note_vel[n], 0, memory_order_relaxed);
	  }
	}
      }
    }
  }

  /* 2. Process stereo audio pass-through & peak metering */
  const jack_default_audio_sample_t *in_l =
    (const jack_default_audio_sample_t *)jack_port_get_buffer(in_port_l, nframes);
  const jack_default_audio_sample_t *in_r =
    (const jack_default_audio_sample_t *)jack_port_get_buffer(in_port_r, nframes);

  jack_default_audio_sample_t *out_l =
    (jack_default_audio_sample_t *)jack_port_get_buffer(out_port_l, nframes);
  jack_default_audio_sample_t *out_r =
    (jack_default_audio_sample_t *)jack_port_get_buffer(out_port_r, nframes);

  float in_max_l = 0.0f, in_max_r = 0.0f;
  float out_max_l = 0.0f, out_max_r = 0.0f;

  for (jack_nframes_t i = 0; i < nframes; i++) {
    float sl = in_l[i];
    float sr = in_r[i];

    float ail = fabsf(sl);
    float air = fabsf(sr);
    if (ail > in_max_l) in_max_l = ail;
    if (air > in_max_r) in_max_r = air;

    float ol = sl;
    float or_ = sr;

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
}

/* Draw a 61-key (C2=36 to C7=96) piano keyboard along the bottom of the screen */
static void draw_piano_keyboard(uint8_t *backbuf, uint32_t line_len,
				const struct fb_var_screeninfo *vinfo) {
  const int start_note = 36; /* C2 */
				 const int end_note   = 96; /* C7 (61 keys = 36 white + 25 black) */
								const int num_white  = 36;
  /* Semitone lookup within octave: 1 = black key, 0 = white key */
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
  /* Outer housing border */
  fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
	    kb_x - 4, kb_y - 4, total_w + 8, white_h + 8, c_frame);
  fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
	    kb_x - 2, kb_y - 2, total_w + 4, white_h + 4, c_gap);
  /* Pass 1: Draw all white keys */
  int w_idx = 0;
  for (int note = start_note; note <= end_note; note++) {
    if (!is_black[note % 12]) {
      int kx = kb_x + w_idx * white_w;
      uint8_t vel = atomic_load_explicit(&note_vel[note], memory_order_relaxed);
      uint32_t fill = c_white;
      uint32_t lip  = c_white_bot;
      if (vel > 0) {
	/* Velocity-scaled electric cyan highlight */
	uint8_t r = (uint8_t)(25 + (vel * 35) / 127);
	uint8_t g = (uint8_t)(165 + (vel * 75) / 127);
	uint8_t b = 255;
	fill = pack_color(r, g, b, vinfo);
	lip  = pack_color(r / 2, g - 35, 210, vinfo);
      }
      fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
		kx, kb_y, white_w - 2, white_h, fill);
      /* Subtle bottom key-lip shading */
      fill_rect(backbuf, line_len, vinfo->bits_per_pixel,
		kx, kb_y + white_h - 6, white_w - 2, 6, lip);
      w_idx++;
    }
  }
  /* Pass 2: Draw all black keys overlaid between white keys */
  w_idx = 0;
  for (int note = start_note; note <= end_note; note++) {
    if (!is_black[note % 12]) {
      w_idx++;
    } else {
      // Center black key over the boundary between white key (w_idx - 1) and w_idx */
      int bx = kb_x + w_idx * white_w - (black_w / 2) - 1;
      uint8_t vel = atomic_load_explicit(&note_vel[note], memory_order_relaxed);
      uint32_t fill = c_black;
      uint32_t cap  = c_black_hi;
      if (vel > 0) {
	/* Velocity-scaled warm amber/orange highlight */
	uint8_t r = 255;
	uint8_t g = (uint8_t)(130 + (vel * 95) / 127);
	uint8_t b = (uint8_t)(20 + (vel * 40) / 127);
	fill = pack_color(r, g, b, vinfo);
	cap  = pack_color(255, 235, 160, vinfo);
      }
      /* Dark outline around black key so it stands out cleanly against lit white keys */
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
  /* 2. Initialize JACK client with stereo audio I/O + MIDI input */
  jack_status_t status;
  client = jack_client_open("fb_meter", JackNoStartServer, &status);
  if (!client) {
    fprintf(stderr, "Failed to connect to JACK server (status 0x%x). Is jackd running?\n", status);
    free(backbuf);
    munmap(fbp, screensize);
    close(fb_fd);
    return 1;
  }
  jack_set_process_callback(client, jack_process, NULL);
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
  /* 3. Auto-connect hardware audio capture/playback and available MIDI capture ports */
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
  /* Connect all external JACK MIDI output ports (e.g., a2j Minicontrol) into fb_meter:midi_in */
  const char **midi_ports = jack_get_ports(client, NULL, JACK_DEFAULT_MIDI_TYPE,
					   JackPortIsOutput);
  if (midi_ports) {
    for (int i = 0; midi_ports[i] != NULL; i++) {
      jack_connect(client, midi_ports[i], jack_port_name(midi_in_port));
    }
    jack_free(midi_ports);
  }
  set_tty_graphics_mode(1);
  /* Compact corner meter geometry for 800x480 */
  int margin_x = 24;
  int margin_y = 24;
  int pad      = 8;
  int bar_w    = 22;
  int bar_gap  = 8;
  int bar_h    = 170;
  int frame_w  = bar_w * 2 + bar_gap + pad * 2;
  int in_box_x  = margin_x;
  int out_box_x = (int)vinfo.xres - margin_x - frame_w;
  uint32_t c_clear  = pack_color(10, 12, 16, &vinfo);
  uint32_t c_border = pack_color(55, 65, 80, &vinfo);
  MeterState in_meter  = {0};
  MeterState out_meter = {0};
  /* 4. Render loop (~60 Hz) */
  while (keep_running) {
    float in_raw_l  = bits_to_float(atomic_exchange_explicit(&in_peak_bits_l,  0, memory_order_relaxed));
    float in_raw_r  = bits_to_float(atomic_exchange_explicit(&in_peak_bits_r,  0, memory_order_relaxed));
    float out_raw_l = bits_to_float(atomic_exchange_explicit(&out_peak_bits_l, 0, memory_order_relaxed));
    float out_raw_r = bits_to_float(atomic_exchange_explicit(&out_peak_bits_r, 0, memory_order_relaxed));
    update_meter_state(&in_meter,  in_raw_l,  in_raw_r);
    update_meter_state(&out_meter, out_raw_l, out_raw_r);
    /* Clear background */
    fill_rect(backbuf, finfo.line_length, vinfo.bits_per_pixel,
	      0, 0, (int)vinfo.xres, (int)vinfo.yres, c_clear);
    /* Draw Input meter (upper-left) and Output meter (upper-right) */
    draw_stereo_widget(backbuf, finfo.line_length, &vinfo,
		       in_box_x, margin_y, pad, bar_w, bar_gap, bar_h,
		       c_clear, c_border, &in_meter);
    draw_stereo_widget(backbuf, finfo.line_length, &vinfo,
		       out_box_x, margin_y, pad, bar_w, bar_gap, bar_h,
		       c_clear, c_border, &out_meter);
    /* Draw 5-octave piano keyboard along the bottom */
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
