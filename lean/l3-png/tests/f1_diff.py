"""Bars 2 and 3 (F1 DIFFERENTIAL + F1 RATIO) for the dynamic-Huffman encoder.
Usage: python3 -P tests/f1_diff.py BIN SUITE_DIR SPEED_DIR OUT_DIR
For every PngSuite valid file (name not starting with 'x'), and every dl/speed file:
  1. Reference RGBA8 from Pillow (16-bit grey: high byte, as pillow_ref.py in VP-L3).
  2. Our encoder: BIN --encode W H ref.rgba ours.png
  3. Pillow opens ours.png, converts to RGBA -> must equal ref.rgba byte for byte (bar 2).
     Our own decoder also reads ours.png (extra check, column 'lean').
  4. Ratio (bar 3): the filtered stream the encoder compresses (filter byte 0 + row, per row)
     goes through BIN --deflate (DYN or STORED) and zlib.compress(level 6); sizes compared.
Prints one line per file and a SUMMARY; writes OUT_DIR/f1_table.tsv."""
import sys, os, subprocess, zlib, time, numpy as np
from PIL import Image
BIN, SUITE, SPEED, OUT = sys.argv[1:5]
os.makedirs(OUT, exist_ok=True)
W = os.path.join(OUT, "work"); os.makedirs(W, exist_ok=True)

def ref_rgba(path):
    im = Image.open(path); im.load()
    if im.mode in ("I", "I;16", "I;16B"):
        a = np.asarray(im, dtype=np.int64); g = (a >> 8).astype(np.uint8)
        alpha = np.full(a.shape, 255, np.uint8); t = im.info.get("transparency")
        if t is not None: alpha[a == t] = 0
        return im.size, np.stack([g, g, g, alpha], axis=-1).tobytes()
    return im.size, im.convert("RGBA").tobytes()

files = [("pngsuite", os.path.join(SUITE, f)) for f in sorted(os.listdir(SUITE))
         if f.endswith(".png") and not f.startswith("x") and f != "PngSuite.png"]
files += [("speed", os.path.join(SPEED, f)) for f in sorted(os.listdir(SPEED)) if f.endswith(".png")]
rows = []; n = ok = mism = lean_ok = dyn = 0; tot = {"pngsuite": [0, 0, 0], "speed": [0, 0, 0]}
for grp, p in files:
    name = os.path.basename(p); n += 1
    (w, h), px = ref_rgba(p)
    ri, op = os.path.join(W, "in.rgba"), os.path.join(W, "ours.png")
    open(ri, "wb").write(px)
    t0 = time.time(); r = subprocess.run([BIN, "--encode", str(w), str(h), ri, op], capture_output=True); te = time.time() - t0
    pil = "ERR"
    try:
        im = Image.open(op); im.load(); back = im.convert("RGBA").tobytes()
        pil = "MATCH" if back == px else "MISMATCH"
    except Exception as e:
        pil = "ERR:" + type(e).__name__
    lo = os.path.join(W, "lean.rgba")
    lr = subprocess.run([BIN, op, lo], capture_output=True, text=True)
    lean = "MATCH" if lr.returncode == 0 and open(lo, "rb").read() == px else "MISMATCH"
    ok += pil == "MATCH"; mism += pil != "MATCH"; lean_ok += lean == "MATCH"
    raw = b"".join(b"\x00" + px[y * w * 4:(y + 1) * w * 4] for y in range(h))
    rr, zo = os.path.join(W, "f.raw"), os.path.join(W, "f.zlib")
    open(rr, "wb").write(raw)
    t0 = time.time(); d = subprocess.run([BIN, "--deflate", rr, zo], capture_output=True, text=True); td = time.time() - t0
    kind, _, ours = d.stdout.split()
    ours = int(ours); zl = len(zlib.compress(raw, 6)); dyn += kind == "DYN"
    assert zlib.decompress(open(zo, "rb").read()) == raw, name
    tot[grp][0] += len(raw); tot[grp][1] += ours; tot[grp][2] += zl
    line = f"{grp}\t{name}\t{w}x{h}\t{pil}\t{lean}\t{kind}\t{len(raw)}\t{ours}\t{zl}\t{ours/zl:.3f}\t{td:.2f}"
    rows.append(line); print(line, flush=True)
with open(os.path.join(OUT, "f1_table.tsv"), "w") as f:
    f.write("group\tfile\tsize\tpillow\tlean\tpath\traw_bytes\tours_bytes\tzlib6_bytes\tours/zlib6\tdeflate_s\n")
    f.write("\n".join(rows) + "\n")
for g, (a, b, c) in tot.items():
    print(f"TOTAL {g} raw={a} ours={b} zlib6={c} ratio={b/c:.3f}")
print(f"SUMMARY files={n} pillow_match={ok} pillow_mismatch={mism} lean_match={lean_ok} dyn={dyn} stored={n-dyn}")
