#!/usr/bin/env python3
"""VP-F2 negative controls (order 20261206-producer-vp-f2, bar 5).

Each control is a copy of a verified source file (src/RingBuf.fst or src/TLV.fst) with its module renamed
and ONE edit (exactly-once string replacement, refused otherwise). Kinds:
  unsafe-read / unsafe-write   the edit makes some memory access possibly out of bounds
  lifetime                     the edit touches memory after its lifetime ended (popped frame, freed)
  false-spec                   memory-safe, but the functional contract stated is false
EXPECT names, per control, the line of the control file F* must blame (Error 19 location, or for a
postcondition its "See also" location), given as that line's full text (located in the generated file,
refused unless unique), and a text the error report must contain.
run_all.sh checks rc != 0, Error 19 at that line, the text, and the absence of the discharged banner.
Usage: make_controls.py <src_dir> <out_dir>   (writes <Name>.fst and controls.tsv)
"""
import os
import sys

CONTROLS = [
    ("NC_TLV_HDR", "TLV.fst", "unsafe-read",
     "the 'fewer than 3 bytes left' check is deleted, so the 2 length bytes are read past the end",
     "        else if U32.lt (U32.sub len pos) 3ul then st.(2ul) <- 2ul\n", ""),
    ("NC_TLV_LEN", "TLV.fst", "unsafe-read",
     "the length check forgets the 3 header bytes, so the value read can run 1-3 bytes past the end",
     "          if U32.lt (U32.sub (U32.sub len pos) 3ul) l then st.(2ul) <- 2ul\n",
     "          if U32.lt (U32.sub len pos) l then st.(2ul) <- 2ul\n"),
    ("NC_TLV_XOR", "TLV.fst", "unsafe-read",
     "the value loop reads b[start + i + 1] (off by one)",
     "      = let y = b.(U32.add start i) in\n",
     "      = let y = b.(U32.add (U32.add start i) 1ul) in\n"),
    ("NC_RB_WRAP", "RingBuf.fst", "unsafe-write",
     "push writes at hd + cnt without wrapping round to the start",
     "    let idx = if U32.lt s r.cap then s else U32.sub s r.cap in\n",
     "    let idx = s in\n"),
    ("NC_RB_STACK", "RingBuf.fst", "unsafe-write",
     "the stack ring accepts capacity 65 over its 64-byte stack array",
     "  (requires fun h -> 0 < U32.v cap /\\ U32.v cap <= 64 /\\ B.live h ops /\\ B.live h out /\\\n",
     "  (requires fun h -> 0 < U32.v cap /\\ U32.v cap <= 65 /\\ B.live h ops /\\ B.live h out /\\\n"),
    ("NC_RB_UAF", "RingBuf.fst", "lifetime",
     "test_stack reads its stack ring after pop_frame (use after the frame is gone)",
     "    let e = rb_empty r in\n    pop_frame ();\n",
     "    pop_frame ();\n    let e = rb_empty r in\n"),
    ("NC_RB_DFREE", "RingBuf.fst", "lifetime",
     "run_heap frees the heap ring twice",
     "    rb_free r;\n    let h3 = ST.get () in\n",
     "    rb_free r;\n    rb_free r; (* second free of the same ring *)\n    let h3 = ST.get () in\n"),
    ("NC_RB_SPEC", "RingBuf.fst", "false-spec",
     "pop claims to return the NEWEST byte (LIFO) instead of the oldest",
     "                          x == Seq.index (contents h0 r) 0 /\\\n",
     "                          x == Seq.index (contents h0 r) (Seq.length (contents h0 r) - 1) /\\\n"),
]

# name -> (full text of the line F* must blame, where it is blamed: "error" = the "Error 19 at" location,
#          "seealso" = the "See also" location of that error, expected text in the report)
EXPECT = {
    "NC_TLV_HDR": ("          let hb = b.(U32.add pos 1ul) in", "error", "Assertion failed"),
    "NC_TLV_LEN": ("            let v = xor_buf b start l in", "error", "Assertion failed"),
    "NC_TLV_XOR": ("      = let y = b.(U32.add (U32.add start i) 1ul) in", "error", "Assertion failed"),
    "NC_RB_WRAP": ("    r.data.(idx) <- x;", "error", "Assertion failed"),
    "NC_RB_STACK": ("    let r = { data = B.sub d 0ul cap; st = s; cap = cap } in", "error", "Assertion failed"),
    "NC_RB_UAF": ("    let e = rb_empty r in", "error", "Assertion failed"),
    "NC_RB_DFREE": ("    rb_free r; (* second free of the same ring *)", "error", "Assertion failed"),
    "NC_RB_SPEC": ("                          x == Seq.index (contents h0 r) (Seq.length (contents h0 r) - 1) /\\",
                   "seealso", "Could not prove post-condition"),
}


def main():
    src, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    rows = []
    for name, base, kind, what, old, new in CONTROLS:
        text = open(os.path.join(src, base)).read()
        mod = base[:-4]
        n_old = text.count(old)
        if n_old != 1:
            sys.exit(f"REFUSE {name}: edit anchor occurs {n_old} times in {base}")
        if text.count(f"module {mod}\n") != 1:
            sys.exit(f"REFUSE {name}: module line not found once in {base}")
        edited = text.replace(old, new).replace(f"module {mod}\n", f"module {name}\n", 1)
        line = text[: text.index(old)].count("\n") + 1
        open(os.path.join(out, name + ".fst"), "w").write(edited)
        anchor, where, etext = EXPECT[name]
        hits = [i + 1 for i, ln in enumerate(edited.split("\n")) if ln == anchor]
        if len(hits) != 1:
            sys.exit(f"REFUSE {name}: error anchor line found {len(hits)} times")
        rows.append((name, base, kind, str(line), str(hits[0]), where, etext, what))
    with open(os.path.join(out, "controls.tsv"), "w") as f:
        f.write("name\tsource\tkind\tedit_line\texpect_line\tblamed_as\texpect_text\twhat\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    print(f"wrote {len(rows)} controls to {out}")


if __name__ == "__main__":
    main()
