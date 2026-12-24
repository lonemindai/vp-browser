#!/usr/bin/env python3
"""VP-X1 test set (order 20261206-producer-vp-x1). Deterministic (seed on the command line).

Writes VEC (binary) and EXP (text, one line per record: "<idx> <cat> <len> <ref>") where
ref = 1 iff CPython's strict UTF-8 decoder accepts the bytes (bytes.decode('utf-8', 'strict')),
an independent reference: it shares no code with the spec, the F*, the C or the Lean.

VEC format: magic b"X1VEC001", u32le count, then per record: u8 category, u32le length, bytes.
Categories: 0 = edge (exhaustive / boundary / named), 1 = random, 2 = large (>= 1 MiB).

Usage: gen_vectors.py SEED N_RANDOM VEC EXP
"""
import random, struct, sys

def ref(b):
    try:
        b.decode("utf-8", "strict"); return 1
    except UnicodeDecodeError:
        return 0

def edge_cases():
    out = [("empty", b"")]
    for x in range(256): out.append(("1byte", bytes([x])))
    for x in range(256):                       # every 2-byte sequence (65,536)
        for y in range(256): out.append(("2byte", bytes([x, y])))
    bnd = [0x00, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xFF]
    for a in range(0xE0, 0xF0):                # 3-byte leads x boundary continuation bytes
        for b in bnd:
            for c in bnd: out.append(("3byte-bnd", bytes([a, b, c])))
    for a in range(0xF0, 0xF8):                # 4-byte leads (and F5..F7) x boundary bytes
        for b in bnd:
            for c in bnd:
                for d in bnd: out.append(("4byte-bnd", bytes([a, b, c, d])))
    named = {
        "U+D7FF last before surrogates": "ED 9F BF", "U+D800 surrogate": "ED A0 80", "U+DFFF surrogate": "ED BF BF",
        "U+E000": "EE 80 80", "U+FFFF": "EF BF BF", "U+FFFE": "EF BF BE", "BOM": "EF BB BF",
        "overlong NUL 2": "C0 80", "overlong 2 C1": "C1 BF", "overlong 3": "E0 80 80", "overlong 3 max": "E0 9F BF",
        "U+0800 first 3-byte": "E0 A0 80", "overlong 4": "F0 80 80 80", "overlong 4 max": "F0 8F BF BF",
        "U+10000 first 4-byte": "F0 90 80 80", "U+10FFFF max": "F4 8F BF BF", "U+110000 too big": "F4 90 80 80",
        "F5 lead": "F5 80 80 80", "FF": "FF", "FE": "FE", "truncated euro": "E2 82", "euro": "E2 82 AC",
        "emoji": "F0 9F 98 80", "truncated emoji": "F0 9F 98", "lone continuation": "80",
        "two continuations": "80 80", "ascii then bad": "41 42 43 C3", "ascii then good": "41 C3 A9 42",
        "5-byte old form": "F8 88 80 80 80", "6-byte old form": "FC 84 80 80 80 80",
        "surrogate pair as CESU": "ED A0 BD ED B8 80", "nul": "00", "del": "7F",
    }
    for k, v in named.items(): out.append(("named:" + k, bytes.fromhex(v.replace(" ", ""))))
    return out

RANGES = [(0x00, 0x7F), (0x80, 0x7FF), (0x800, 0xD7FF), (0xE000, 0xFFFF), (0x10000, 0x10FFFF)]

def rand_valid(rng, n):
    cps = []
    for _ in range(n):
        lo, hi = rng.choice(RANGES); cps.append(rng.randint(lo, hi))
    return "".join(map(chr, cps)).encode("utf-8")

def mutate(rng, b):
    b = bytearray(b); kind = rng.randrange(5)
    if kind == 0 and b: b[rng.randrange(len(b))] = rng.randrange(256)
    elif kind == 1: b.insert(rng.randrange(len(b) + 1), rng.randrange(256))
    elif kind == 2 and b: del b[rng.randrange(len(b))]
    elif kind == 3 and b: b = b[: rng.randrange(len(b))]
    else:                                   # splice an encoded surrogate / overlong / out-of-range
        bad = rng.choice([b"\xed\xa0\x80", b"\xc0\xaf", b"\xe0\x80\xaf", b"\xf4\x90\x80\x80", b"\xf8\x88\x80\x80\x80"])
        p = rng.randrange(len(b) + 1); b[p:p] = bad
    return bytes(b)

def random_cases(rng, n):
    out = []
    for k in range(n):
        m = k % 3
        if m == 0: out.append(("rnd-valid", rand_valid(rng, rng.randint(0, 60))))
        elif m == 1: out.append(("rnd-mutated", mutate(rng, rand_valid(rng, rng.randint(0, 60)))))
        else: out.append(("rnd-bytes", bytes(rng.randrange(256) for _ in range(rng.randint(0, 64)))))
    return out

def large_cases(rng):
    big = rand_valid(rng, 400_000)
    while len(big) < (1 << 20): big += rand_valid(rng, 50_000)
    return [("large-valid", big), ("large-bad-at-end", big + b"\xc3"),
            ("large-bad-at-start", b"\xff" + big), ("large-ascii", bytes(rng.randrange(128) for _ in range(1 << 20)))]

def main(seed, n, vec, exp):
    rng = random.Random(seed)
    recs = [(0, t, b) for t, b in edge_cases()] + [(1, t, b) for t, b in random_cases(rng, n)] + [(2, t, b) for t, b in large_cases(rng)]
    with open(vec, "wb") as f, open(exp, "w") as g:
        f.write(b"X1VEC001" + struct.pack("<I", len(recs)))
        for i, (c, t, b) in enumerate(recs):
            f.write(struct.pack("<BI", c, len(b))); f.write(b)
            g.write(f"{i} {c} {len(b)} {ref(b)}\n")
    cnt = {}
    for c, t, b in recs:
        key = (c, t.split(":")[0]); v = cnt.setdefault(key, [0, 0]); v[0] += 1; v[1] += ref(b)
    print(f"records {len(recs)} (seed {seed}, n_random {n})")
    for (c, t), (k, a) in sorted(cnt.items()): print(f"  cat {c} {t}: {k} records, {a} valid by reference")

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4])
