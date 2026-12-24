"""Side measurement (not a bar): wall time of `pngdec --encode` vs Pillow PNG save (compress_level 6, its own
adaptive filters), min of 3 runs each, on the two largest dl/speed files. Usage: python3 -P tests/encode_speed.py BIN SPEED_DIR"""
import sys, time, subprocess, io
from PIL import Image
BIN, P = sys.argv[1:3]
for f in ["dh-tree.png", "gnupg-module-overview.png"]:
    im = Image.open(f"{P}/{f}").convert("RGBA"); w, h = im.size; open("/tmp/vpl3f_sp.rgba", "wb").write(im.tobytes())
    ts, tp = [], []
    for _ in range(3):
        t = time.time(); subprocess.run([BIN, "--encode", str(w), str(h), "/tmp/vpl3f_sp.rgba", "/tmp/vpl3f_sp.png"], check=True); ts.append(time.time() - t)
    for _ in range(3):
        t = time.time(); b = io.BytesIO(); im.save(b, "PNG", compress_level=6); tp.append(time.time() - t)
    print(f"{f} {w}x{h} ours_encode_min_s={min(ts):.3f} pillow_save_l6_min_s={min(tp):.3f} factor={min(ts)/min(tp):.1f}")
