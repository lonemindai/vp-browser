#!/usr/bin/env bash
# VP-L2 post-run checks (writes logs/build_check.txt). Changes no benchmarked file.
#  1. C++ reference: rebuild bench/map_bench.cpp with the stated flags into scratch_rebuild/ and compare sha256
#     to the benchmarked bench/map_bench; control: -O0 must differ.
#  2. Lean toolchain strings embedded in the benchmarked rb-bench.
#  3. sorry scan over EVERY shipped .lean file (run_proofs.sh scans only the library, driver and axiom check),
#     plus who imports TamperSorry and the lake library roots.
#  4. Controls re-run after the header-comment fix in NegBalance.lean / NegLookup.lean (comment line 3 only;
#     diff against the pre-fix copies), and the NegCex byte-identity check.
set -u; T=$(cd "$(dirname "$0")" && pwd); D=$T/..; cd "$D"; export PATH=$HOME/.elan/bin:$PATH
echo "== $(date -Is) build and binary checks, run after the benchmark (no benchmarked file is changed)"
echo "== 1. C++ reference: rebuild with the stated flags into a scratch path and compare sha256 to the benchmarked bench/map_bench"
mkdir -p scratch_rebuild
echo "cmd: g++ -O2 -std=c++17 -o scratch_rebuild/map_bench bench/map_bench.cpp"
g++ -O2 -std=c++17 -o scratch_rebuild/map_bench bench/map_bench.cpp; echo "rc=$?"
sha256sum bench/map_bench scratch_rebuild/map_bench
a=$(sha256sum < bench/map_bench); b=$(sha256sum < scratch_rebuild/map_bench)
[ "$a" = "$b" ] && echo "C++ REBUILD: IDENTICAL sha256" || echo "C++ REBUILD: DIFFERENT sha256"
echo "control: the same source at -O0 must give a different sha256"
g++ -O0 -std=c++17 -o scratch_rebuild/map_bench_O0 bench/map_bench.cpp; c=$(sha256sum < scratch_rebuild/map_bench_O0)
[ "$a" = "$c" ] && echo "-O0: SAME (control failed)" || echo "-O0: DIFFERENT (control ok)"
echo "== 2. Lean toolchain embedded in the benchmarked rb-bench (strings | grep)"
sha256sum rbtree/.lake/build/bin/rb-bench
strings rbtree/.lake/build/bin/rb-bench | grep -E "^611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9$|reference/4\.36\.0/"
echo "== 3. sorry scan over EVERY shipped .lean file (grep -nw sorry)"
F="RB/Basic.lean RB/Proofs.lean RB.lean Bench.lean AxCheck.lean NegBalance.lean NegLookup.lean NegCex.lean TamperSorry.lean lakefile.lean"
(cd rbtree && grep -nw sorry $F; echo "files with sorry: $(grep -lw sorry $F | tr '\n' ' ')")
echo "who imports TamperSorry: $(cd rbtree && grep -lE '^import .*TamperSorry' *.lean RB/*.lean lakefile.lean | wc -l) files; lake library roots: $(grep -n lean_lib rbtree/lakefile.lean)"
echo "== 4. controls after the header-comment fix (diff vs pre-fix copies, then re-run)"
for f in NegBalance NegLookup; do echo "-- diff scratch_rebuild/pre_comment_fix/$f.lean rbtree/$f.lean"; diff scratch_rebuild/pre_comment_fix/$f.lean rbtree/$f.lean; done
cd rbtree
sha256sum NegBalance.lean NegLookup.lean
lake env lean NegBalance.lean > /tmp/vpl2_nb.txt 2>&1; r1=$?; head -2 /tmp/vpl2_nb.txt; echo "NegBalance rc=$r1 $( [ $r1 -ne 0 ] && grep -q error /tmp/vpl2_nb.txt && echo REJECTED || echo NOT-REJECTED)"
lake env lean NegLookup.lean > /tmp/vpl2_nl.txt 2>&1; r2=$?; head -2 /tmp/vpl2_nl.txt; echo "NegLookup rc=$r2 $( [ $r2 -ne 0 ] && grep -q error /tmp/vpl2_nl.txt && echo REJECTED || echo NOT-REJECTED)"
python3 - <<'PY'
import re
nb=open('NegBalance.lean').read(); nl=open('NegLookup.lean').read(); cx=open('NegCex.lean').read()
b=re.search(r'def balLBad.*?\| c, l, k, v, r => node c l k v r\n', nb, re.S).group(0)
l=re.search(r'def insBad.*?else node c l k v r\n', nl, re.S).group(0)
print("NegCex defs byte-identical to the control defs:", "yes" if (b in cx and l in cx) else "NO")
PY
echo "== done $(date -Is)"
