#!/bin/bash
# Differential test: Lean VRB vs C++ std::map (reference) vs Lean Std.TreeMap, same keys, same queries.
# Compared fields: size, hits, sum (sum of looked-up values over all inserted keys), misshits (hits on the miss-key set).
# Lean VRB rows must also report rb_ok=true bst_ok=true (runtime re-check of the invariants on the built tree).
set -u; T=$(cd "$(dirname "$0")" && pwd); D=$T/..; V=$D/rbtree/.lake/build/bin/rb-bench; C=$D/bench/map_bench; fail=0; cases=0
echo "== $(date -Is) rb-bench $(sha256sum $V|cut -c1-16) map_bench $(sha256sum $C|cut -c1-16)"
f() { echo "$1" | tr ' ' '\n' | grep -E "^($2)=" | tr '\n' ' '; }
for n in 0 1 2 3 10 100 1000 100000 1000000; do for m in 0 7 1000; do
  a=$($V vrb $n $m); b=$($C $n $m); s=$($V std $n $m); cases=$((cases+1))
  K='n|size|hits|sum|misshits'; fa=$(f "$a" $K); fb=$(f "$b" $K); fs=$(f "$s" $K)
  inv=$(f "$a" 'rb_ok|bst_ok')
  if [ "$fa" = "$fb" ] && [ "$fs" = "$fb" ] && [ "$inv" = "rb_ok=true bst_ok=true " ]; then r=AGREE; else r=DIFFER; fail=1; fi
  echo "N=$n mod=$m | cpp: $fb| vrb: $fa$inv$(f "$a" height)| std: $fs| $r"
done; done
echo "cases=$cases"; echo "== VERDICT diff: $([ $fail -eq 0 ] && echo "PASS ($cases/$cases agree)" || echo FAIL)"; exit $fail
