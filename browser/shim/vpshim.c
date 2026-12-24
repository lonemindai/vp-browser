/* VP-B4/B5 window shim: the only non-Lean code of the browser. SDL2 window, display-list blit
   (B5: plus image records), framebuffer read-back, input events as byte records. Trust
   boundary: TRUST-BOUNDARY.md. */
#include <lean/lean.h>
#include <SDL2/SDL.h>
#include <string.h>

static SDL_Window *win;            /* one window per process; NULL when closed */

static lean_obj_res err(const char *what) {
  char msg[256];
  SDL_snprintf(msg, sizeof msg, "vpshim: %s: %s", what, SDL_GetError());
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static uint32_t rd32(const uint8_t *p) {
  return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void wr32(uint8_t *p, uint32_t v) {
  p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24;
}

/* openWin (w h : UInt32) : IO Unit. Window at (0,0), w x h pixels, not resizable. */
LEAN_EXPORT lean_obj_res vp_open(uint32_t w, uint32_t h) {
  if (win) { SDL_SetError("window already open"); return err("open"); }
  if (w == 0 || h == 0 || w > 16384 || h > 16384) { SDL_SetError("bad size"); return err("open"); }
  if (SDL_Init(SDL_INIT_VIDEO) != 0) return err("SDL_Init");
  win = SDL_CreateWindow("vpb4", 0, 0, (int)w, (int)h, SDL_WINDOW_SHOWN);
  if (!win) { lean_obj_res e = err("SDL_CreateWindow"); SDL_Quit(); return e; }
  return lean_io_result_mk_ok(lean_box(0));
}

/* B5 image record: blend the w*h RGBA block at pix[off] onto (x,y), straight alpha, per
   channel (s*a + d*(255-a) + 127)/255. Refused unless it lies inside the surface and the pool. */
static int blend(SDL_Surface *s, uint32_t x, uint32_t y, uint32_t w, uint32_t h,
                 const uint8_t *pix, size_t pn, size_t off) {
  if (s->format->BytesPerPixel != 4 || x + w > (uint32_t)s->w || y + h > (uint32_t)s->h ||
      off > pn || (size_t)w * h * 4 > pn - off) { SDL_SetError("bad image record"); return -1; }
  if (SDL_LockSurface(s) != 0) return -1;
  for (uint32_t j = 0; j < h; j++) {
    Uint32 *row = (Uint32 *)((Uint8 *)s->pixels + (size_t)(y + j) * s->pitch) + x;
    for (uint32_t i = 0; i < w; i++) {
      const uint8_t *p = pix + off + ((size_t)j * w + i) * 4;
      unsigned a = p[3], na = 255 - a;
      Uint8 r, g, b;
      SDL_GetRGB(row[i], s->format, &r, &g, &b);
      row[i] = SDL_MapRGB(s->format, (p[0] * a + r * na + 127) / 255,
                          (p[1] * a + g * na + 127) / 255, (p[2] * a + b * na + 127) / 255);
    }
  }
  SDL_UnlockSurface(s);
  return 0;
}

/* draw (canvas : UInt32) (cmds pix : @& ByteArray) : IO Unit. cmds is a sequence of 20-byte
   records x,y,w,h,rgb (u32 little-endian). Fill with canvas, then each record in order: rgb
   with bit 31 set is an image (blend above, off = rgb & 0x7fffffff into pix), else a rect
   (SDL clips it to the surface); then present. A size that is not a multiple of 20 is refused;
   a record with a field above 16384 is skipped, so SDL's int sums x+w, y+h cannot overflow. */
LEAN_EXPORT lean_obj_res vp_draw(uint32_t canvas, b_lean_obj_arg cmds, b_lean_obj_arg pix) {
  size_t n = lean_sarray_size(cmds);
  const uint8_t *p = lean_sarray_cptr(cmds);
  if (!win) { SDL_SetError("no window"); return err("draw"); }
  if (n % 20 != 0) { SDL_SetError("cmds size %u not a multiple of 20", (unsigned)n); return err("draw"); }
  SDL_Surface *s = SDL_GetWindowSurface(win);
  if (!s) return err("SDL_GetWindowSurface");
  if (SDL_FillRect(s, NULL, SDL_MapRGB(s->format, canvas >> 16, canvas >> 8, canvas)) != 0)
    return err("SDL_FillRect");
  for (size_t i = 0; i < n; i += 20) {
    uint32_t x = rd32(p + i), y = rd32(p + i + 4), w = rd32(p + i + 8), h = rd32(p + i + 12);
    uint32_t c = rd32(p + i + 16);
    if (x > 16384 || y > 16384 || w > 16384 || h > 16384) continue;
    if (c & 0x80000000u) {
      if (blend(s, x, y, w, h, lean_sarray_cptr(pix), lean_sarray_size(pix), c & 0x7fffffffu) != 0)
        return err("image");
      continue;
    }
    SDL_Rect r = { (int)x, (int)y, (int)w, (int)h };
    if (SDL_FillRect(s, &r, SDL_MapRGB(s->format, c >> 16, c >> 8, c)) != 0) return err("SDL_FillRect");
  }
  if (SDL_UpdateWindowSurface(win) != 0) return err("SDL_UpdateWindowSurface");
  return lean_io_result_mk_ok(lean_box(0));
}

/* grab : IO ByteArray. The window surface as packed RGB24, w*h*3 bytes, row-major. */
LEAN_EXPORT lean_obj_res vp_grab(void) {
  if (!win) { SDL_SetError("no window"); return err("grab"); }
  SDL_Surface *s = SDL_GetWindowSurface(win);
  if (!s) return err("SDL_GetWindowSurface");
  size_t n = (size_t)s->w * (size_t)s->h * 3;
  lean_object *out = lean_alloc_sarray(1, n, n);
  if (SDL_LockSurface(s) != 0) { lean_dec(out); return err("SDL_LockSurface"); }
  int rc = SDL_ConvertPixels(s->w, s->h, s->format->format, s->pixels, s->pitch,
                             SDL_PIXELFORMAT_RGB24, lean_sarray_cptr(out), s->w * 3);
  SDL_UnlockSurface(s);
  if (rc != 0) { lean_dec(out); return err("SDL_ConvertPixels"); }
  return lean_io_result_mk_ok(out);
}

/* next (timeoutMs : UInt32) : IO ByteArray. Empty: no event within the timeout. Otherwise a
   16-byte record kind:u8 button:u8 mods:u16 a:u32 x:i32 y:i32, then for kind 3 (text) the
   UTF-8 bytes. Kinds: 1 keydown, 2 keyup (a=keysym), 3 text, 4 motion, 5 button down,
   6 button up, 7 wheel (x,y = scroll amounts), 8 quit, 0 other (a = SDL event type). */
LEAN_EXPORT lean_obj_res vp_next(uint32_t timeoutMs) {
  SDL_Event e;
  uint8_t rec[16] = {0};
  const char *text = "";
  if (!win) { SDL_SetError("no window"); return err("next"); }
  if (!SDL_WaitEventTimeout(&e, (int)(timeoutMs > 600000 ? 600000 : timeoutMs)))
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  switch (e.type) {
  case SDL_KEYDOWN: case SDL_KEYUP:
    rec[0] = e.type == SDL_KEYDOWN ? 1 : 2;
    rec[2] = e.key.keysym.mod; rec[3] = e.key.keysym.mod >> 8;
    wr32(rec + 4, (uint32_t)e.key.keysym.sym); break;
  case SDL_TEXTINPUT:
    rec[0] = 3; text = e.text.text; break;
  case SDL_MOUSEMOTION:
    rec[0] = 4; wr32(rec + 8, (uint32_t)e.motion.x); wr32(rec + 12, (uint32_t)e.motion.y); break;
  case SDL_MOUSEBUTTONDOWN: case SDL_MOUSEBUTTONUP:
    rec[0] = e.type == SDL_MOUSEBUTTONDOWN ? 5 : 6; rec[1] = e.button.button;
    wr32(rec + 8, (uint32_t)e.button.x); wr32(rec + 12, (uint32_t)e.button.y); break;
  case SDL_MOUSEWHEEL:
    rec[0] = 7; wr32(rec + 8, (uint32_t)e.wheel.x); wr32(rec + 12, (uint32_t)e.wheel.y); break;
  case SDL_QUIT:
    rec[0] = 8; break;
  default:
    rec[0] = 0; wr32(rec + 4, e.type);
  }
  size_t tl = 0;
  while (tl < sizeof e.text.text && text[tl]) tl++;
  lean_object *out = lean_alloc_sarray(1, 16 + tl, 16 + tl);
  memcpy(lean_sarray_cptr(out), rec, 16);
  memcpy(lean_sarray_cptr(out) + 16, text, tl);
  return lean_io_result_mk_ok(out);
}

/* close : IO Unit. Destroys the window and shuts SDL down; a no-op when no window is open. */
LEAN_EXPORT lean_obj_res vp_close(void) {
  if (win) { SDL_DestroyWindow(win); win = NULL; SDL_Quit(); }
  return lean_io_result_mk_ok(lean_box(0));
}
