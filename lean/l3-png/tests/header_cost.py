"""Measure the dynamic-block header cost of our encoder's zlib streams (presubmit finding F8 of order
20261206-producer-vp-l3-followups). For every PngSuite valid file: Pillow RGBA8 -> filtered rows (filter 0) ->
`pngdec --deflate` -> parse the stream's dynamic header (BFINAL, BTYPE, HLIT, HDIST, HCLEN, code-length-code
lengths, all literal/length + distance code lengths) and count its bits. Also prints the size of OUR stored
path (zlibStored: 2 + 5*ceil(n/65535) + n + 5 for the final empty block + 4 Adler; n = raw bytes) so the cases where
our own stored form would be smaller are listed.
Usage: python3 -P tests/header_cost.py BIN SUITE_DIR WORK_DIR"""
import os, sys, subprocess
from PIL import Image
import numpy as np

BIN, SUITE, W = sys.argv[1:4]
os.makedirs(W, exist_ok=True)

class Bits:
    def __init__(s, b, pos): s.b, s.p = b, pos
    def get(s, n):
        v = 0
        for i in range(n):
            v |= ((s.b[s.p >> 3] >> (s.p & 7)) & 1) << i; s.p += 1
        return v

def canon(lens):
    # canonical Huffman: returns dict (len, code) -> symbol
    mx = max(lens) if lens else 0; bl = [0] * (mx + 1)
    for l in lens:
        if l: bl[l] += 1
    code, nxt = 0, [0] * (mx + 2)
    for b in range(1, mx + 1):
        code = (code + bl[b - 1]) << 1; nxt[b] = code
    t = {}
    for s_, l in enumerate(lens):
        if l: t[(l, nxt[l])] = s_; nxt[l] += 1
    return t

def sym(br, t):
    c, l = 0, 0
    while True:
        c = (c << 1) | br.get(1); l += 1
        if (l, c) in t: return t[(l, c)]
        if l > 15: raise ValueError("bad code")

def header_bits(z):
    br = Bits(z, 16)
    bfinal, btype = br.get(1), br.get(2)
    if btype != 2: return None
    hlit, hdist, hclen = br.get(5) + 257, br.get(5) + 1, br.get(4) + 4
    order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]
    cl = [0] * 19
    for i in range(hclen): cl[order[i]] = br.get(3)
    t = canon(cl); n = 0
    while n < hlit + hdist:
        s_ = sym(br, t)
        if s_ < 16: n += 1
        elif s_ == 16: n += 3 + br.get(2)
        elif s_ == 17: n += 3 + br.get(3)
        else: n += 11 + br.get(7)
    return br.p - 16, hlit, hdist, hclen

def ref(path):
    im = Image.open(path); im.load()
    if im.mode in ("I", "I;16", "I;16B"):
        # same reference as tests/f1_diff.py ref_rgba: 16-bit grey -> high byte, grey tRNS -> alpha 0
        a = np.asarray(im, dtype=np.int64); g = (a >> 8).astype(np.uint8)
        alpha = np.full(a.shape, 255, np.uint8); t = im.info.get("transparency")
        if t is not None: alpha[a == t] = 0
        return im.size, np.stack([g, g, g, alpha], axis=-1).tobytes()
    return im.size, im.convert("RGBA").tobytes()

files = sorted(f for f in os.listdir(SUITE) if f.endswith(".png") and not f.startswith("x") and f != "PngSuite.png")
hb_all, stored_smaller = [], []
print("file\traw\tours\tstored\theader_bits\theader_bytes\tHLIT\tHDIST\tHCLEN")
for f in files:
    (w, h), px = ref(os.path.join(SUITE, f))
    raw = b"".join(b"\x00" + px[y * w * 4:(y + 1) * w * 4] for y in range(h))
    rr, zo = os.path.join(W, "h.raw"), os.path.join(W, "h.zlib")
    open(rr, "wb").write(raw)
    d = subprocess.run([BIN, "--deflate", rr, zo], capture_output=True, text=True, check=True)
    z = open(zo, "rb").read()
    n = len(raw); stored = 2 + 5 * max(1, -(-n // 65535)) + n + 5 + 4
    r = header_bits(z)
    hb, hl, hd, hc = r
    hb_all.append(hb)
    if stored < len(z): stored_smaller.append((f, n, len(z), stored))
    print(f"{f}\t{n}\t{len(z)}\t{stored}\t{hb}\t{hb/8:.1f}\t{hl}\t{hd}\t{hc}")
hb_all.sort()
print(f"SUMMARY files={len(files)} header_bits min={hb_all[0]} median={hb_all[len(hb_all)//2]} max={hb_all[-1]} "
      f"(bytes {hb_all[0]/8:.1f}/{hb_all[len(hb_all)//2]/8:.1f}/{hb_all[-1]/8:.1f})")
print(f"STORED-SMALLER files={len(stored_smaller)}: " + " ".join(f"{a}({c}>{s})" for a, _, c, s in stored_smaller))
