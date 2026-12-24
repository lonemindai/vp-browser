"""Check which zlib branch `pngdec --encode` actually took, from the PNG it writes (not via --deflate): concatenate the
IDAT data, skip the 2-byte zlib header, read BFINAL+BTYPE of the first DEFLATE block. BTYPE 2 = dynamic (zlibAuto took
dynZlib), BTYPE 0 = stored fallback. Same reference pixels as tests/f1_diff.py.
Usage: python3 -P tests/branch_check.py BIN SUITE_DIR SPEED_DIR WORK_DIR"""
import os, sys, struct, subprocess
from PIL import Image
import numpy as np
BIN, SUITE, SPEED, W = sys.argv[1:5]; os.makedirs(W, exist_ok=True)
def ref_rgba(path):
    im = Image.open(path); im.load()
    if im.mode in ("I", "I;16", "I;16B"):
        a = np.asarray(im, dtype=np.int64); g = (a >> 8).astype(np.uint8)
        alpha = np.full(a.shape, 255, np.uint8); t = im.info.get("transparency")
        if t is not None: alpha[a == t] = 0
        return im.size, np.stack([g, g, g, alpha], axis=-1).tobytes()
    return im.size, im.convert("RGBA").tobytes()
def idat(p):
    b = open(p, "rb").read(); i, out = 8, b""
    while i < len(b):
        L, t = struct.unpack(">I4s", b[i:i + 8])
        if t == b"IDAT": out += b[i + 8:i + 8 + L]
        i += 12 + L
    return out
files = [os.path.join(SUITE, f) for f in sorted(os.listdir(SUITE)) if f.endswith(".png") and not f.startswith("x") and f != "PngSuite.png"]
files += [os.path.join(SPEED, f) for f in sorted(os.listdir(SPEED)) if f.endswith(".png")]
cnt = {0: 0, 1: 0, 2: 0, 3: 0}
for p in files:
    (w, h), px = ref_rgba(p); rp, op = os.path.join(W, "b.rgba"), os.path.join(W, "b.png")
    open(rp, "wb").write(px); subprocess.run([BIN, "--encode", str(w), str(h), rp, op], check=True, capture_output=True)
    z = idat(op); bt = (z[2] >> 1) & 3; cnt[bt] += 1
    print(f"{os.path.basename(p)}\tBFINAL={z[2] & 1}\tBTYPE={bt}")
print(f"SUMMARY files={len(files)} dynamic(BTYPE2)={cnt[2]} stored(BTYPE0)={cnt[0]} other={cnt[1] + cnt[3]}")
