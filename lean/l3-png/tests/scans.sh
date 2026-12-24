#!/bin/bash
# Reproduce the static scans cited in REPORT.md: runs/source_grep.log, runs/theorem_scan.log, runs/natfix_def.log.
# Usage: bash tests/scans.sh OUTDIR   (then diff OUTDIR/*.log against runs/*.log)
set -u; O=${1:?outdir}; mkdir -p "$O"; T=$(cd "$(dirname "$0")/.." && pwd); P=$T/png
SRC="$P/Png/Lemmas.lean $P/Png/Bits.lean $P/Png/Fields.lean $P/Png/DynProof.lean $P/Png/DynZlib.lean $P/Png/RoundTrip.lean $P/Png/Decode.lean $P/Png/Encode.lean $P/Main.lean $P/Png.lean"
{ echo "== grep sorry/admit/axiom/native_decide in proof and program sources (Axioms.lean and Closure.lean are generated/audit files)"
  grep -nwE 'sorry|admit|axiom|native_decide' $SRC >/dev/null; echo "grep rc=$? (1 = no match)"
  echo "== theorems declared per file (grep '^(@[simp] )?theorem')"
  for f in Lemmas Bits Fields DynProof DynZlib RoundTrip; do echo "$f $(grep -cE '^(@\[simp\] )?theorem ' $P/Png/$f.lean)"; done
  echo "== declared theorem names vs #print axioms names"
  a=$(for f in Lemmas Bits Fields DynProof DynZlib RoundTrip; do grep -oE '^(@\[simp\] )?theorem [A-Za-z0-9_'"'"'.]+' $P/Png/$f.lean | awk '{print "Png."$NF}'; done | sort)
  b=$(sed -nE "s/^'(Png\.[^ ]+)' (depends|does not depend).*/\1/p" $T/runs/axioms.log | sort)
  [ "$a" = "$b" ] && echo "NAMES IDENTICAL: $(echo "$a" | wc -l) theorems" || { echo "NAMES DIFFER"; diff <(echo "$a") <(echo "$b"); }
} > "$O/source_grep.log"
{ echo "== broad declaration scan (any indentation; attributes; private/protected/noncomputable; theorem or lemma) over png/Png/*.lean except Axioms/Closure"
  RE='^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|noncomputable)[[:space:]]+)*(theorem|lemma)[[:space:]]+'
  for f in $P/Png/*.lean; do case $f in *Axioms.lean|*Closure.lean) continue;; esac; n=$(grep -cE "$RE" $f); [ "$n" -gt 0 ] && printf '%7d png/Png/%s\n' $n "$(basename $f)"; done
  broad=$(for f in $P/Png/*.lean; do case $f in *Axioms.lean|*Closure.lean) continue;; esac; grep -E "$RE" $f | sed -E "s/$RE//" | awk '{print "Png."$1}'; done | sort)
  echo "total broad: $(echo "$broad" | wc -l)"
  for f in $(find $P/Png -name '*.lean' | sort); do echo "lemma|private|protected|indented count png/Png/$(basename $f):$(grep -cE '^[[:space:]]+(theorem|lemma)[[:space:]]|^[[:space:]]*(@\[[^]]*\][[:space:]]*)*lemma[[:space:]]|(private|protected)[[:space:]]+theorem' $f)"; done
  ax=$(grep -oE '^#print axioms [^ ]+' $P/Png/Axioms.lean | awk '{print $3}' | sort)
  echo "in broad scan but not in Axioms.lean: $(comm -23 <(echo "$broad") <(echo "$ax") | grep -c .)"
  echo "in Axioms.lean but not in broad scan: $(comm -13 <(echo "$broad") <(echo "$ax") | grep -c .)"
} > "$O/theorem_scan.log"
W=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean/Init/WF.lean
{ echo "== Nat.fix in the pinned toolchain: $W (sha256 $(sha256sum $W | cut -c1-16)…)"; sed -n 480,501p $W | nl -ba -v480
  echo "== enclosing namespace (so the constant's full name is WellFounded.Nat.fix, the name in runs/closure_summary.log:9)"
  sed -n 470p $W | nl -ba -v470; sed -n 519p $W | nl -ba -v519; } > "$O/natfix_def.log"
echo "wrote $O/source_grep.log $O/theorem_scan.log $O/natfix_def.log"
