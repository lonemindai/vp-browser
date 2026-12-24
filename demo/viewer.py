#!/usr/bin/env python3
"""VP browser demo viewer (20261208-producer-vp-browser-demo). Not part of the browser.

The browser (`vpb7`, built unchanged from VP-B7, the rung Judge passed on 2026-12-08 at 14:45)
opens its SDL window through the VP-B4 C shim. Abraham runs WSL with guiApplications=false,
so no Linux window can appear on the Windows desktop. This viewer gives the window a place to
live and a way to reach it:

  * the window lives on Xvfb, a virtual X screen of 800x600, the size the browser opens;
  * GET /frame.png serves that screen's pixels, read from Xvfb's -fbdir framebuffer file;
  * POST /input turns the partner's mouse and keys in a web page into real X input events
    through XTEST (the path the VP-B4..B7 input tests use), so the browser's own event loop
    receives them exactly as it would from a physical mouse and keyboard;
  * GET /state returns the last lines the browser printed (EVENT, CLICK, HIT, NAVIGATE, FOCUS,
    BACK, FORWARD ...), so the page can show what the Lean event loop decided.

When the browser exits (Escape, or the window's close request), the viewer starts it again
on the demo home page. Everything binds to 127.0.0.1 only.
"""
import argparse, ctypes, hashlib, io, json, os, struct, subprocess, sys, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import numpy as np
from PIL import Image

X11 = ctypes.CDLL('libX11.so.6')
XTST = ctypes.CDLL('libXtst.so.6')
X11.XOpenDisplay.restype = ctypes.c_void_p
X11.XOpenDisplay.argtypes = [ctypes.c_char_p]
X11.XStringToKeysym.argtypes = [ctypes.c_char_p]
X11.XStringToKeysym.restype = ctypes.c_ulong
X11.XKeysymToKeycode.argtypes = [ctypes.c_void_p, ctypes.c_ulong]
X11.XKeysymToKeycode.restype = ctypes.c_ubyte
X11.XSync.argtypes = [ctypes.c_void_p, ctypes.c_int]
X11.XFlush.argtypes = [ctypes.c_void_p]
XTST.XTestFakeKeyEvent.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_int, ctypes.c_ulong]
XTST.XTestFakeButtonEvent.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_int, ctypes.c_ulong]
XTST.XTestFakeMotionEvent.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_ulong]

W, H = 800, 600
# Browser key names (KeyboardEvent.key) -> X keysym names. Single printable characters are
# passed through XStringToKeysym as themselves.
KEYS = {'Tab': 'Tab', 'Enter': 'Return', 'Backspace': 'BackSpace', 'Escape': 'Escape',
        'ArrowUp': 'Up', 'ArrowDown': 'Down', 'ArrowLeft': 'Left', 'ArrowRight': 'Right',
        'PageUp': 'Prior', 'PageDown': 'Next', 'Home': 'Home', 'End': 'End', ' ': 'space',
        'Shift': 'Shift_L', 'Control': 'Control_L', 'Alt': 'Alt_L', 'Delete': 'Delete'}
# MouseEvent.button -> X button: left, middle, right, back (X button 8), forward (X button 9)
BUTTONS = {0: 1, 1: 2, 2: 3, 3: 8, 4: 9}


def read_xwd(path):
    """Xvfb -fbdir screen file (XWD, ZPixmap, 32 bpp) -> (raw pixel bytes, RGB array)."""
    b = open(path, 'rb').read()
    f = struct.unpack('>25I', b[:100])
    header_size, version, fmt, depth, width, height = f[:6]
    byte_order, bpp, bpl, rmask, gmask, bmask, ncolors = f[7], f[11], f[12], f[14], f[15], f[16], f[19]
    assert version == 7 and fmt == 2 and bpp == 32, (version, fmt, bpp)
    off = header_size + 12 * ncolors
    raw = b[off:off + bpl * height]
    rows = np.frombuffer(raw, dtype=np.uint8).reshape(height, bpl)
    px = rows[:, :width * 4].copy().view('<u4' if byte_order == 0 else '>u4').reshape(height, width)

    def chan(mask):
        shift = (mask & -mask).bit_length() - 1
        return ((px & mask) >> shift).astype(np.uint8)
    return raw, np.stack([chan(rmask), chan(gmask), chan(bmask)], axis=2)


class Demo:
    def __init__(self, a):
        self.a = a
        self.lock = threading.Lock()
        self.d = X11.XOpenDisplay(a.display.encode())
        if not self.d:
            sys.exit(f'viewer: cannot open X display {a.display}')
        self.ptr = (W // 2, H // 2)
        self.log = []            # last lines the browser printed
        self.total = 0           # lines printed so far (the log keeps the last 200)
        self.starts = 0
        self.proc = None
        self.fid, self.fhash, self.png = 0, None, b''
        self.sessionlog = open(a.sessionlog, 'a', buffering=1)

    # --- the browser process --------------------------------------------------------------
    def supervise(self):
        while True:
            self.starts += 1
            note = f'--- viewer: starting vpb7 on the demo home page (start {self.starts}) {time.strftime("%H:%M:%S")}'
            self.add(note)
            env = dict(os.environ, DISPLAY=self.a.display)
            self.proc = subprocess.Popen([self.a.bin, 'run', self.a.home, '--timeout', '86400000'],
                                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env,
                                         text=True, bufsize=1)
            for line in self.proc.stdout:
                self.add(line.rstrip('\n'))
            rc = self.proc.wait()
            self.add(f'--- viewer: vpb7 exited rc={rc}; restarting in 1 s')
            time.sleep(1)

    def add(self, line):
        self.sessionlog.write(line + '\n')
        with self.lock:
            self.log.append(line)
            self.total += 1
            del self.log[:-200]

    # --- X input -------------------------------------------------------------------------
    def motion(self, x, y):
        x, y = max(0, min(W - 1, int(x))), max(0, min(H - 1, int(y)))
        self.ptr = (x, y)
        XTST.XTestFakeMotionEvent(self.d, 0, x, y, 0)

    def handle(self, ev):
        t = ev.get('t')
        with self.lock:
            if t == 'move':
                self.motion(ev['x'], ev['y'])
            elif t in ('down', 'up'):
                b = BUTTONS.get(int(ev.get('b', 0)))
                if b is None:
                    return
                self.motion(ev['x'], ev['y'])
                XTST.XTestFakeButtonEvent(self.d, b, 1 if t == 'down' else 0, 0)
            elif t == 'wheel':
                self.motion(ev['x'], ev['y'])
                b = 4 if ev['dy'] < 0 else 5
                XTST.XTestFakeButtonEvent(self.d, b, 1, 0)
                XTST.XTestFakeButtonEvent(self.d, b, 0, 0)
            elif t in ('kdown', 'kup'):
                k = ev.get('k', '')
                name = KEYS.get(k, k if len(k) == 1 else None)
                if not name:
                    return
                ks = X11.XStringToKeysym(name.encode())
                kc = X11.XKeysymToKeycode(self.d, ks) if ks else 0
                if not kc:
                    return
                # no window manager: keyboard focus follows the pointer, so keep it inside the window
                XTST.XTestFakeMotionEvent(self.d, 0, *self.ptr, 0)
                XTST.XTestFakeKeyEvent(self.d, kc, 1 if t == 'kdown' else 0, 0)
            X11.XSync(self.d, 0)

    # --- frames --------------------------------------------------------------------------
    def frame(self):
        raw, rgb = read_xwd(self.a.fb)
        h = hashlib.blake2b(raw, digest_size=16).digest()
        with self.lock:
            if h != self.fhash:
                buf = io.BytesIO()
                Image.fromarray(rgb[:H, :W]).save(buf, 'PNG', compress_level=1)
                self.fhash, self.png, self.fid = h, buf.getvalue(), self.fid + 1
            return self.fid, self.png


PAGE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'viewer.html'), 'rb').read()


def make_handler(demo):
    class Hd(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def send(self, code, ctype, body, extra=()):
            self.send_response(code)
            self.send_header('Content-Type', ctype)
            self.send_header('Content-Length', str(len(body)))
            self.send_header('Cache-Control', 'no-store')
            for k, v in extra:
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            p = self.path.split('?')[0]
            if p == '/':
                self.send(200, 'text/html; charset=utf-8', PAGE)
            elif p == '/frame.png':
                fid, png = demo.frame()
                self.send(200, 'image/png', png, [('X-Frame-Id', str(fid))])
            elif p == '/state':
                fid, _ = demo.frame()
                with demo.lock:
                    body = json.dumps({'frame': fid, 'starts': demo.starts, 'total': demo.total, 'log': demo.log[-40:]}).encode()
                self.send(200, 'application/json', body)
            else:
                self.send(404, 'text/plain', b'not found')

        def do_POST(self):
            if self.path != '/input':
                return self.send(404, 'text/plain', b'not found')
            n = int(self.headers.get('Content-Length', '0'))
            try:
                evs = json.loads(self.rfile.read(n) or b'[]')
                for ev in evs if isinstance(evs, list) else [evs]:
                    demo.handle(ev)
            except Exception as e:  # a bad event is dropped, the demo keeps running
                return self.send(400, 'text/plain', str(e).encode())
            self.send(204, 'text/plain', b'')
    return Hd


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--bin', required=True)
    ap.add_argument('--home', required=True)
    ap.add_argument('--display', required=True)
    ap.add_argument('--fb', required=True)
    ap.add_argument('--port', type=int, required=True)
    ap.add_argument('--sessionlog', required=True)
    a = ap.parse_args()
    demo = Demo(a)
    threading.Thread(target=demo.supervise, daemon=True).start()
    srv = ThreadingHTTPServer(('127.0.0.1', a.port), make_handler(demo))
    print(f'viewer: serving http://localhost:{a.port}/ (display {a.display})', flush=True)
    srv.serve_forever()


if __name__ == '__main__':
    main()
