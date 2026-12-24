#!/bin/bash
# VP-L2 bars 1-3: clean build, kernel-checked invariants + lookup theorems, #print axioms (std-3 only), 0 sorry, controls.
set -u; T=$(cd "$(dirname "$0")" && pwd); P=$T/../rbtree; L=$T/../logs; cd $P; export PATH=$HOME/.elan/bin:$PATH; fail=0
echo "== $(date -Is) $(lean --version)"
sha256sum RB/Basic.lean RB/Proofs.lean RB.lean Bench.lean AxCheck.lean NegBalance.lean NegLookup.lean NegCex.lean TamperSorry.lean lakefile.lean lean-toolchain
echo "== lake build (library + rb-bench, from clean)"; rm -rf .lake/build; lake build 2>&1 | grep -v '^trace'; rc=${PIPESTATUS[0]}; echo "lake build rc=$rc"; [ $rc -eq 0 ] || fail=1
echo "rb-bench sha256: $(sha256sum .lake/build/bin/rb-bench | cut -c1-64)"
echo "== #print axioms (AxCheck.lean)"; lake env lean AxCheck.lean > $L/axioms.txt 2>&1; rc=$?; cat $L/axioms.txt; echo "rc=$rc"; [ $rc -eq 0 ] || fail=1
bad=$(grep -E "depends on axioms" $L/axioms.txt | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" | wc -l)
n=$(grep -cE "does not depend on any axioms|depends on axioms" $L/axioms.txt); want=$(grep -c '^#print axioms' AxCheck.lean)
echo "axiom lines: $n (want $want), lines with an axiom outside std-3: $bad"; [ $n -eq $want ] && [ $bad -eq 0 ] || fail=1
echo "== sorry / admit / axiom / extern / implemented_by / unsafe scan of shipped sources (RB/*.lean RB.lean Bench.lean AxCheck.lean)"
hits=$(grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b|@\[extern|implemented_by|\bunsafe\b|native_decide' RB/*.lean RB.lean Bench.lean AxCheck.lean); echo "${hits:-none}"; [ -z "$hits" ] || fail=1
echo "== main theorem statements"; grep -nE -A2 '^theorem (wf_insert|isRB_insert|bst_insert|wf_empty|find_insert|find_insert_self|find_insert_ne|height_log)\b' RB/Proofs.lean
echo "== negative control NegBalance.lean (colour bug in balL; must be rejected)"; lake env lean NegBalance.lean > $L/neg_balance.txt 2>&1; r1=$?; head -4 $L/neg_balance.txt; echo "rc=$r1"
[ $r1 -ne 0 ] && grep -q "error" $L/neg_balance.txt && echo "NegBalance rejected: yes" || { echo "NegBalance rejected: NO"; fail=1; }
echo "== negative control NegLookup.lean (insert keeps old value; must be rejected)"; lake env lean NegLookup.lean > $L/neg_lookup.txt 2>&1; r2=$?; head -4 $L/neg_lookup.txt; echo "rc=$r2"
[ $r2 -ne 0 ] && grep -q "error" $L/neg_lookup.txt && echo "NegLookup rejected: yes" || { echo "NegLookup rejected: NO"; fail=1; }
echo "== counterexamples NegCex.lean (both control statements are false; must be accepted)"
python3 - <<'PY' || fail=1
import re,sys
nb=open('NegBalance.lean').read(); nl=open('NegLookup.lean').read(); cx=open('NegCex.lean').read()
b=re.search(r'def balLBad.*?\| c, l, k, v, r => node c l k v r\n', nb, re.S).group(0)
l=re.search(r'def insBad.*?else node c l k v r\n', nl, re.S).group(0)
ok = b in cx and l in cx
print("NegCex defs byte-identical to the control defs:", "yes" if ok else "NO"); sys.exit(0 if ok else 1)
PY
lake env lean NegCex.lean > $L/neg_cex.txt 2>&1; r3=$?; cat $L/neg_cex.txt; echo "rc=$r3"
cb=$(grep -E "depends on axioms" $L/neg_cex.txt | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" | wc -l)
[ $r3 -eq 0 ] && [ $cb -eq 0 ] && [ $(grep -c 'depends on axioms' $L/neg_cex.txt) -eq 2 ] && echo "counterexamples accepted (std-3): yes" || { echo "counterexamples accepted: NO"; fail=1; }
echo "== tamper control TamperSorry.lean (sorry-closed wf_insert; the same axiom filter must flag it)"
lake env lean TamperSorry.lean > $L/tamper_sorry.txt 2>&1; cat $L/tamper_sorry.txt
tb=$(grep -E "depends on axioms" $L/tamper_sorry.txt | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" | wc -l)
[ $tb -eq 1 ] && echo "sorry tamper flagged by the axiom filter: yes" || { echo "sorry tamper flagged: NO"; fail=1; }
echo "== VERDICT bars1-3: $([ $fail -eq 0 ] && echo PASS || echo FAIL)"; exit $fail
