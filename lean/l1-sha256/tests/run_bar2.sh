#!/bin/bash
# VP-L1 bar 2: the padding theorem kernel-checked; #print axioms; 0 sorry; negative control.
set -u; T=$(cd "$(dirname "$0")" && pwd); P=$T/../sha256lean; cd $P; export PATH=$HOME/.elan/bin:$PATH; fail=0
echo "== $(date -Is) $(lean --version)"
sha256sum Sha256/Padding.lean Sha256/Core.lean Main.lean PadCheck.lean NegControl.lean TamperSorry.lean lakefile.lean lean-toolchain
echo "== lake build (all targets, from clean)"; rm -rf .lake/build; lake build sha256sum-lean padcheck 2>&1 | grep -v '^trace'; rc=${PIPESTATUS[0]}; echo "lake build rc=$rc"; [ $rc -eq 0 ] || fail=1
echo "== #print axioms (PadCheck.lean)"; lake env lean PadCheck.lean > $T/../logs/axioms.txt 2>&1; rc=$?; cat $T/../logs/axioms.txt; echo "rc=$rc"; [ $rc -eq 0 ] || fail=1
bad=$(grep -E "depends on axioms" $T/../logs/axioms.txt | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" | wc -l)
n=$(grep -cE "does not depend on any axioms|depends on axioms" $T/../logs/axioms.txt); echo "axiom lines: $n (want 12), lines with an axiom outside std-3: $bad"; [ $n -eq 12 ] && [ $bad -eq 0 ] || fail=1
echo "== sorry / admit / axiom / extern / implemented_by scan of shipped sources"
hits=$(grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b|@\[extern|implemented_by|unsafe' Sha256/*.lean Sha256.lean Main.lean PadCheck.lean | grep -v '^\S*:[0-9]*:\s*--' ); echo "${hits:-none}"; [ -z "$hits" ] || fail=1
echo "== theorem statements"; grep -nE '^theorem' Sha256/Padding.lean
echo "== negative control NegControl.lean (must be rejected)"; lake env lean NegControl.lean > $T/../logs/negcontrol.txt 2>&1; nrc=$?; head -5 $T/../logs/negcontrol.txt; echo "negcontrol rc=$nrc"
[ $nrc -ne 0 ] && grep -q "omega could not prove the goal" $T/../logs/negcontrol.txt && echo "negative control rejected: yes (omega)" || { echo "negative control rejected: NO"; fail=1; }
echo "== tamper control TamperSorry.lean (sorry-closed copy; the same axiom filter must flag it)"
lake env lean TamperSorry.lean > $T/../logs/tamper_sorry.txt 2>&1; cat $T/../logs/tamper_sorry.txt
tb=$(grep -E "depends on axioms" $T/../logs/tamper_sorry.txt | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" | wc -l)
[ $tb -eq 1 ] && echo "sorry tamper flagged by the axiom filter: yes" || { echo "sorry tamper flagged: NO"; fail=1; }
echo "== padcheck exe (concrete sizes)"; .lake/build/bin/padcheck
echo "== VERDICT bar2: $([ $fail -eq 0 ] && echo PASS || echo FAIL)"; exit $fail
