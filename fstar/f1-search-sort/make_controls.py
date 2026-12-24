#!/usr/bin/env python3
"""VP-F1 negative controls (order 20261206-producer-vp-f1, bar 3).

Each control is a copy of a verified source file with its module renamed and ONE
edit (exactly-once string replacement, refused otherwise). Kinds:
  false-spec   the code is unchanged; the stated contract is false (counterexample in src/Tests.fst)
  bug          the contract is the true one; the code is wrong (counterexample in src/Tests.fst)
  termination  one recursive call no longer decreases its measure
  test         a non-vacuity test with a wrong expected answer (the tests can fail)
EXPECT names, per control, the line of the control file where F* must report
Error 19 (given as that line's full text, located in the generated file and
refused unless unique) and a text the error report must contain; run_all.sh
checks both.
Usage: make_controls.py <src_dir> <out_dir>   (writes <Name>.fst and controls.tsv)
"""
import os
import sys

CONTROLS = [
    ("NC_BS_A", "BinarySearch.fst", "false-spec",
     "found branch also claims the FIRST occurrence (i = 0 or s[i-1] < k)",
     "  | Some i -> i < length s /\\ index s i == k\n",
     "  | Some i -> i < length s /\\ index s i == k /\\ (i == 0 \\/ index s (i - 1) < k)\n"),
    ("NC_BS_B", "BinarySearch.fst", "false-spec",
     "the sorted-input precondition is dropped from bsearch (contract claimed for unsorted input)",
     "let bsearch (s: seq int{sorted s}) (k: int)",
     "let bsearch (s: seq int) (k: int)"),
    ("NC_BS_T", "BinarySearch.fst", "termination",
     "right-half call keeps mid instead of mid + 1, so hi - lo need not decrease",
     "else if v < k then search s k (mid + 1) hi",
     "else if v < k then search s k mid hi"),
    ("NC_MS_A", "MergeSort.fst", "false-spec",
     "sort also claims no value occurs twice in the output (strictly increasing)",
     "let sort (l: list int) : r: list int {sorted r /\\ permutation l r} =",
     "let sort (l: list int) : r: list int {sorted r /\\ permutation l r /\\ (forall (x: int). count x r <= 1)} ="),
    ("NC_MS_C", "MergeSort.fst", "false-spec",
     "sort also claims the output is one element longer than the input",
     "let sort (l: list int) : r: list int {sorted r /\\ permutation l r} =",
     "let sort (l: list int) : r: list int {sorted r /\\ permutation l r /\\ length r == length l + 1} ="),
    ("NC_MS_B", "MergeSort.fst", "bug",
     "merge drops the right element on a tie (true count spec kept)",
     "    if x <= y then x :: merge xs l2\n",
     "    if x = y then x :: merge xs ys\n    else if x <= y then x :: merge xs l2\n"),
    ("NC_MS_T", "MergeSort.fst", "termination",
     "msort recurses on the whole list l instead of the half a",
     "    merge (msort a) (msort b)\n",
     "    merge (msort l) (msort b)\n"),
    ("NC_TEST", "Tests.fst", "test",
     "a test expects index 0 for 3 3 3 (bsearch returns 1)",
     "let _ = assert (bsearch threes 3 == Some 1)\n",
     "let _ = assert (bsearch threes 3 == Some 0)\n"),
    ("NC_TEST3", "Tests.fst", "test",
     "asserts the NC_BS_B contract on bsearch's own body for the unsorted input 5 1 (it is false)",
     "let _ = assert (~(BinarySearch.found_or_absent five_one 5 (search_plain five_one 5 0 (Seq.length five_one))))\n",
     "let _ = assert (BinarySearch.found_or_absent five_one 5 (search_plain five_one 5 0 (Seq.length five_one)))\n"),
    ("NC_TEST2", "Tests.fst", "test",
     "a test expects sort [3; 1; 2; 1] to be [1; 2; 3] (drops a duplicate)",
     "let _ = assert_norm (sort [3; 1; 2; 1] == [1; 1; 2; 3])\n",
     "let _ = assert_norm (sort [3; 1; 2; 1] == [1; 2; 3])\n"),
]

EXPECT = {
    # name: (anchor = full text of the line where Error 19 must be reported, text the report must contain)
    "NC_BS_A": ("      if v = k then Some mid", "found_or_absent s k"),
    "NC_BS_B": ("  search s k 0 (length s)", "{sorted s}"),
    "NC_BS_T": ("      else if v < k then search s k mid hi", "Could not prove termination of this recursive call"),
    "NC_MS_A": ("  msort l", "count x r <= 1"),
    "NC_MS_C": ("  msort l", "Failed to prove: NC_MS_C.length (NC_MS_C.msort l) == NC_MS_C.length l + 1"),
    "NC_MS_B": ("      if a <= b then merge_count x xs l2", "count x (merge l1 l2) == count x l1 + count x l2"),
    "NC_MS_T": ("    merge (msort l) (msort b)", "Could not prove termination of this recursive call"),
    "NC_TEST": ("let _ = assert (bsearch threes 3 == Some 0)", "BinarySearch.bsearch NC_TEST.threes 3 == FStar.Pervasives.Native.Some 0"),
    "NC_TEST3": ("let _ = assert (BinarySearch.found_or_absent five_one 5 (search_plain five_one 5 0 (Seq.length five_one)))", "Assertion failed"),
    "NC_TEST2": ("let _ = assert_norm (sort [3; 1; 2; 1] == [1; 2; 3])", "Assertion failed"),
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
        # line of the edit (1-based), counted in the edited file
        line = edited[: edited.index(new)].count("\n") + 1
        open(os.path.join(out, name + ".fst"), "w").write(edited)
        anchor, etext = EXPECT[name]
        lines = edited.split("\n")
        hits = [i + 1 for i, ln in enumerate(lines) if ln == anchor]
        if len(hits) != 1:
            sys.exit(f"REFUSE {name}: error anchor line found {len(hits)} times")
        eline = hits[0]
        rows.append((name, base, kind, str(line), str(eline), etext, what))
    with open(os.path.join(out, "controls.tsv"), "w") as f:
        f.write("name\tsource\tkind\tedit_line\texpect_error_line\texpect_text\twhat\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    print(f"wrote {len(rows)} controls to {out}")


if __name__ == "__main__":
    main()
