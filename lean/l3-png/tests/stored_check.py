"""Measure (not compute) the zlib stream size of our stored path vs our dynamic path for given PngSuite files:
run `pngdec --encode` and `pngdec --encode-stored` on Pillow's RGBA8 (same reference as tests/f1_diff.py) and sum IDAT lengths.
Usage: python3 -P tests/stored_check.py BIN SUITE_DIR WORK_DIR FILE..."""
import os, sys, struct, subprocess
from PIL import Image
import numpy as np
BIN, SUITE, W = sys.argv[1:4]; os.makedirs(W, exist_ok=True)
def ref_rgba(path):
    im = Image.open(path); im.load()
    if im.mode in ("I", "I;16", "I;16B"):
        a = np.asarray(im, dtype=np.int64); g = (a >> 8).astype(np.uint8)
        alpha = np.full(a.shape, 255, np.uint8); t = im.info.get("transparency")
        if t is not None: alpha[a == t] = 0
        return im.size, np.stack([g, g, g, alpha], axis=-1).tobytes()
    return im.size, im.convert("RGBA").tobytes()
def idat_len(p):
    b = open(p, "rb").read(); i, n = 8, 0
    while i < len(b):
        L, t = struct.unpack(">I4s", b[i:i + 8])
        if t == b"IDAT": n += L
        i += 12 + L
    return n
tot = 0
for f in sys.argv[4:]:
    (w, h), px = ref_rgba(os.path.join(SUITE, f)); rp = os.path.join(W, "s.rgba"); open(rp, "wb").write(px)
    d, s = os.path.join(W, "d.png"), os.path.join(W, "s.png")
    subprocess.run([BIN, "--encode", str(w), str(h), rp, d], check=True, capture_output=True)
    subprocess.run([BIN, "--encode-stored", str(w), str(h), rp, s], check=True, capture_output=True)
    a, b = idat_len(d), idat_len(s); tot += max(0, a - b)
    print(f"{f}\tdynamic_idat={a}\tstored_idat={b}\tsaving={a - b}")
print(f"TOTAL saving if the shorter were taken: {tot} bytes")
