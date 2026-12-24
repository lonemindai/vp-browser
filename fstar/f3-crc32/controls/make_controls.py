#!/usr/bin/env python3
"""VP-F3 negative controls (order 20261206-producer-vp-f3, bar 6).

Each control is a copy of a verified source file (src/CRC32.Low.fst, src/CRC32.Lemmas.fst or src/CRC32.Check.fst) with its module
renamed and ONE edit (exactly-once string replacement, refused otherwise). Kinds:
  unsafe-read / unsafe-write   the edit makes some memory access possibly out of bounds
  lifetime                     the edit touches memory after its lifetime ended (popped frame)
  false-spec                   memory-safe, but a functional statement made is false
EXPECT names, per control, the line of the control file F* must blame (Error 19 location, or for a
postcondition its "See also" location), given as that line's full text (located in the generated file,
refused unless unique), and a text the error report must contain.
run_all.sh checks rc != 0, Error 19 at that line, the text, and the absence of the discharged banner.
Usage: make_controls.py <src_dir> <out_dir>   (writes <Name>.fst and controls.tsv)
"""
import os
import sys

LOW, LEM, CHK = "CRC32.Low.fst", "CRC32.Lemmas.fst", "CRC32.Check.fst"
CONTROLS = [
    ("NC_IDX_MASK", LOW, "unsafe-read",
     "the table index is masked with 0x1FF instead of 0xFF, so t[idx] can read up to 255 words past the 256-word table",
     "        let idx = U32.logand (U32.logxor c (Cast.uint8_to_uint32 b)) 0xFFul in\n",
     "        let idx = U32.logand (U32.logxor c (Cast.uint8_to_uint32 b)) 0x1FFul in\n"),
    ("NC_BUF_OVER", LOW, "unsafe-read",
     "the byte loop reads buf[i + 1] (off by one: the last step reads one byte past the input)",
     "      = let b = buf.(i) in\n",
     "      = let b = buf.(U32.add i 1ul) in\n"),
    ("NC_TABLE_W", LOW, "unsafe-write",
     "table init writes entry i at t[i + 1] (the last write lands one word past the table)",
     "        t.(i) <- e\n",
     "        t.(U32.add i 1ul) <- e\n"),
    ("NC_UAF", LOW, "lifetime",
     "the one-shot crc32 pops its frame (freeing the stack table) before the table is read",
     "    let r = crc32_update t 0ul buf len in\n    pop_frame ();\n",
     "    pop_frame ();\n    let r = crc32_update t 0ul buf len in\n"),
    ("NC_NO_INIT", LOW, "false-spec",
     "the one-shot crc32 skips table init: memory-safe (the table is zero-filled), but the result is not the CRC",
     "    crc32_init_table t;\n",
     ""),
    ("NC_POLY", LOW, "false-spec",
     "the extracted bit step uses the NON-reflected polynomial 0x04C11DB7, while still claiming to equal the spec step",
     "  if U32.logand c 1ul = 1ul then U32.logxor (U32.shift_right c 1ul) 0xEDB88320ul\n",
     "  if U32.logand c 1ul = 1ul then U32.logxor (U32.shift_right c 1ul) 0x04C11DB7ul\n"),
    ("NC_NO_FINAL_XOR", LOW, "false-spec",
     "crc32_update forgets the final XOR with 0xFFFFFFFF but keeps the postcondition r == crc32_z crc s",
     "    U32.logxor r 0xFFFFFFFFul\n",
     "    r\n"),
    ("NC_SHIFT7", LEM, "false-spec",
     "the table identity is stated with c >> 7 instead of c >> 8 (false); bv_tac must not prove it",
     "  : Lemma (step8m x == logxor #32 (step8m (logand #32 x m255)) (shift_right #32 x 8))\n"
     "  = assert (step8m x == logxor #32 (step8m (logand #32 x m255)) (shift_right #32 x 8))\n",
     "  : Lemma (step8m x == logxor #32 (step8m (logand #32 x m255)) (shift_right #32 x 7))\n"
     "  = assert (step8m x == logxor #32 (step8m (logand #32 x m255)) (shift_right #32 x 7))\n"),
    ("NC_CHECK_VALUE", CHK, "false-spec",
     "the spec-level check value of the 9-byte sequence \"123456789\" is claimed as 0xCBF43927 (off by one)",
     "let check_value_seq () : Lemma (crc32 check_string == 0xCBF43926ul) =\n",
     "let check_value_seq () : Lemma (crc32 check_string == 0xCBF43927ul) =\n"),
]

# name -> (full text of the line F* must blame, "error" = the "Error 19 at" location /
#          "seealso" = the "See also" location of that error, expected text in the report)
EXPECT = {
    "NC_IDX_MASK": ("        let e = t.(idx) in", "error", "Assertion failed"),
    "NC_BUF_OVER": ("      = let b = buf.(U32.add i 1ul) in", "error", "Assertion failed"),
    "NC_TABLE_W": ("        t.(U32.add i 1ul) <- e", "error", "Assertion failed"),
    "NC_UAF": ("    let r = crc32_update t 0ul buf len in", "error", "Assertion failed"),
    "NC_NO_INIT": ("    let r = crc32_update t 0ul buf len in", "error", "Assertion failed"),
    "NC_POLY": ("  if U32.logand c 1ul = 1ul then U32.logxor (U32.shift_right c 1ul) 0x04C11DB7ul", "error",
                "Subtyping check failed"),
    "NC_NO_FINAL_XOR": ("  = let hin = ST.get () in", "error", "Assertion failed"),
    "NC_SHIFT7": ("  = assert (step8m x == logxor #32 (step8m (logand #32 x m255)) (shift_right #32 x 7))", "error",
                  "Could not prove goal #1"),
    "NC_CHECK_VALUE": ("  check_value ()", "error", "Assertion failed"),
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
