#!/bin/bash
# VP-F1 full verification run (order 20261206-producer-vp-f1). Usage: run_all.sh [log_dir]
# 1 pins (vs tools/fstar/PINS.md)  2 forbidden-word scan  3 positive modules, fresh cache
# 4 negative controls (regenerated, must fail with Error 19 at the named line and text)
# Exit 0 only if every check passes; the last line is "ALL: PASS" or "ALL: FAIL (n)".
set -u
D=$(cd "$(dirname "$0")" && pwd)
L=${1:-$D/logs}; mkdir -p "$L"
SRC=$D/src; NC=$D/controls
FS=fstar.exe
PIN_FSTAR_SHA=86f44d4e38123047c1fc5a04f9c317923970e33d4e0ac90ed4077e3107e61b51
PIN_FSTAR_COMMIT=1c953b0d3d8f72dd1387ab8fdf1d1239f66fab3e
PIN_Z3_VER=5.3.0
PIN_Z3_SHA=269b159f6e6a1d2d69fae19c5fa81c369d80ce663baac2410fffd754159dee48
FLAGS=(--z3version $PIN_Z3_VER --report_assumes error)   # report_assumes: any assume/admit in a checked module is an ERROR
fails=0
fail() { echo "FAIL: $*"; fails=$((fails+1)); }
pass() { echo "PASS: $*"; }

exec > >(tee "$L/run_all.log") 2>&1
echo "== VP-F1 run_all.sh start $(date -Is) host=$(hostname) cwd=$D"
echo "== command-line flags given to every graded fstar.exe call (steps 3 and 4): ${FLAGS[*]} (+ --cache_dir/--cache_checked_modules/--include/--query_stats as shown); the step-5 tamper self-test drops them on purpose, on copies, in its own log"

# ---------- 1. pins ----------
echo; echo "== 1. pins (tools/fstar/PINS.md)"
fbin=$(readlink -f "$(command -v $FS)")
$FS --version
fsha=$(sha256sum "$fbin" | cut -d' ' -f1)
echo "fstar.exe -> $fbin sha256 $fsha"
[ "$fsha" = "$PIN_FSTAR_SHA" ] && pass "fstar.exe sha256 = PINS.md" || fail "fstar.exe sha256 $fsha != PINS.md $PIN_FSTAR_SHA"
$FS --version | grep -q "commit=$PIN_FSTAR_COMMIT" && pass "F* commit $PIN_FSTAR_COMMIT" || fail "F* commit differs from PINS.md"
zdef=$($FS --help | grep -A1 z3version | tail -1 | grep -o '[0-9.]*$')
echo "F* default --z3version: $zdef (passed explicitly: $PIN_Z3_VER)"
[ "$zdef" = "$PIN_Z3_VER" ] && pass "default z3 version = $PIN_Z3_VER" || fail "default z3 version $zdef"
z3=$($FS --locate_z3 $PIN_Z3_VER); zrc=$?
[ $zrc -eq 0 ] || fail "--locate_z3 rc=$zrc"
echo "z3 $PIN_Z3_VER -> $z3"; "$z3" --version
zsha=$(sha256sum "$z3" | cut -d' ' -f1); echo "z3 sha256 $zsha"
[ "$zsha" = "$PIN_Z3_SHA" ] && pass "z3 sha256 = PINS.md" || fail "z3 sha256 $zsha != PINS.md $PIN_Z3_SHA"
PINS=$(cd "$D/../.." && pwd)/tools/fstar/PINS.md
mkdir -p "$D/evidence"; cp "$PINS" "$D/evidence/PINS.md"
echo "PINS.md of record: $PINS sha256 $(sha256sum "$PINS" | cut -d' ' -f1) (verbatim copy: evidence/PINS.md)"
for v in $PIN_FSTAR_SHA $PIN_FSTAR_COMMIT $PIN_Z3_SHA "Z3 $PIN_Z3_VER"; do
  n=$(grep -c -F "$v" "$PINS"); echo "  '$v' lines in PINS.md: $n"
  [ "$n" -ge 1 ] && pass "pin '$v' is written in PINS.md" || fail "pin '$v' not in PINS.md"
done
command -v z3 >/dev/null && echo "note: a z3 is on PATH: $(command -v z3) (F* uses --locate_z3 path above)" || echo "no z3 on PATH (F* uses its bundled one)"

# ---------- 2. forbidden-word scan ----------
echo; echo "== 2. forbidden-word scan of the verified sources (src/*.fst) and of this script's F* flags"
pat='admit|assume|admit_smt_queries|admit_except|--lax|\blax\b|unsafe_tactic_exec|#set-options|#push-options|#reset-options|--z3rlimit|--fuel|--ifuel'
for f in "$SRC"/*.fst; do
  n=$(grep -c -E "$pat" "$f"); grc=$?
  echo "$(basename "$f") sha256 $(sha256sum "$f" | cut -d' ' -f1) forbidden-pattern lines: $n (grep rc $grc)"
  [ "$n" = 0 ] && [ $grc -eq 1 ] && pass "$(basename "$f") has no forbidden pattern" || { grep -n -E "$pat" "$f"; fail "$(basename "$f") forbidden pattern"; }
done
echo "${FLAGS[*]}" | grep -q -E 'admit|--lax' && fail "forbidden flag in FLAGS" || pass "no forbidden flag in FLAGS"

# ---------- 2b. the NC_BS_B counterexample runs bsearch's own body ----------
echo; echo "== 2b. search_plain (src/Tests.fst) is search's body (src/BinarySearch.fst) with only the refinements removed"
body() { awk '/= if lo = hi then None/{on=1} on{print} /else search(_plain)? s k lo mid/{if(on) exit}' "$1" | sed 's/search_plain/search/g; s/^ *//'; }
body "$SRC/BinarySearch.fst" > /tmp/vpf1_body_a.$$; body "$SRC/Tests.fst" > /tmp/vpf1_body_b.$$
nb=$(wc -l < /tmp/vpf1_body_a.$$); echo "body lines: $nb"
[ "$nb" -eq 7 ] && cmp -s /tmp/vpf1_body_a.$$ /tmp/vpf1_body_b.$$ && pass "the two bodies are identical text ($nb lines) after renaming search_plain" || { diff /tmp/vpf1_body_a.$$ /tmp/vpf1_body_b.$$; fail "search_plain body differs from search"; }
rm -f /tmp/vpf1_body_a.$$ /tmp/vpf1_body_b.$$

# ---------- 3. positive modules ----------
echo; echo "== 3. positive modules, fresh empty cache, one fstar.exe call per module in dependency order"
echo "   (Tests loads BinarySearch and MergeSort from the .checked files the two calls before it wrote in this cache, so their goals are counted in pos_BinarySearch.log and pos_MergeSort.log, not in pos_Tests.log)"
C=$(mktemp -d /tmp/vpf1-cache.XXXXXX); echo "cache dir $C (empty at start: $(ls -A "$C" | wc -l) files)"
for m in BinarySearch MergeSort Tests; do
  t0=$(date +%s.%N)
  ( cd "$SRC" && $FS "${FLAGS[@]}" --cache_dir "$C" --cache_checked_modules --query_stats $m.fst ) > "$L/pos_$m.log" 2>&1
  rc=$?
  t1=$(date +%s.%N)
  ok=$(grep -c "All verification conditions discharged successfully" "$L/pos_$m.log")
  # F* retries a failed SMT attempt with more fuel/ifuel (its default escalation, no option given here).
  # A goal counts as proven only if its LAST attempt succeeded; unproven goals must be 0.
  read nq nretry nf < <(grep -o -P 'Query-stats \(\K[^)]*\)\tgoal [0-9]+ (succeeded|failed)' "$L/pos_$m.log" \
     | awk '{st=$NF; $NF=""; k=$0; if(st=="failed") r++; last[k]=st} END{n=0;f=0; for(k in last){n++; if(last[k]!="succeeded") f++} print n, r+0, f}')
  ne=$(grep -c -E "^\* (Error|Warning)" "$L/pos_$m.log")
  na=$(grep -v "^TOTAL TIME" "$L/pos_$m.log" | grep -c -i -E "admit|assum")   # TOTAL TIME echoes the command line (--report_assumes)
  printf '%s rc=%s time=%.1fs smt_goals=%s retried_attempts=%s goals_unproven_at_last_attempt=%s errors_or_warnings=%s forbidden_word_mentions=%s\n' $m $rc "$(echo "$t1 - $t0" | bc)" $nq $nretry $nf $ne $na
  tail -2 "$L/pos_$m.log"
  if [ $rc -eq 0 ] && [ "$ok" = 1 ] && [ "$nf" = 0 ] && [ "$ne" = 0 ] && [ "$na" = 0 ] && [ "$nq" -gt 0 ]; then pass "$m verified"; else fail "$m"; fi
done
ls -l "$C" | grep -E "(BinarySearch|MergeSort|Tests)\.fst\.checked" | awk '{print "checked file:", $NF, $5, "bytes"}'

# ---------- 4. negative controls ----------
echo; echo "== 4. negative controls (regenerated from src/ by make_controls.py; each must be REJECTED)"
python3 "$D/make_controls.py" "$SRC" "$NC" || fail "make_controls.py"
printf 'name\trc\terror19_at_line\texpect_text_found\tdischarged_banner\tverdict\n' > "$L/controls_result.tsv"
tail -n +2 "$NC/controls.tsv" | while IFS=$'\t' read -r name base kind eline xline xtext what; do
  echo "-- $name ($kind, from $base): $what"
  diff -u "$SRC/$base" "$NC/$name.fst" | grep -E '^[-+][^-+]'
  ( cd "$NC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$SRC" $name.fst ) > "$L/nc_$name.log" 2>&1
  rc=$?
  at=$(grep -c "^\* Error 19 at $name.fst($xline," "$L/nc_$name.log")
  tx=$(grep -c -F "$xtext" "$L/nc_$name.log")
  dis=$(grep -c "All verification conditions discharged successfully" "$L/nc_$name.log")
  grep -E "^\* Error|^  - (Subtyping|Could not|Assertion|The SMT|Failed to prove)" "$L/nc_$name.log" | head -6
  if [ $rc -ne 0 ] && [ "$at" -ge 1 ] && [ "$tx" -ge 1 ] && [ "$dis" = 0 ]; then v=REJECTED; else v=NOT-REJECTED; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' $name $rc $at $tx $dis $v >> "$L/controls_result.tsv"
  echo "$name rc=$rc error19_at_line_$xline=$at expect_text=$tx discharged_banner=$dis -> $v"
done
nrej=$(grep -c "REJECTED$" "$L/controls_result.tsv"); nnot=$(grep -c "NOT-REJECTED$" "$L/controls_result.tsv")
ntot=$(($(wc -l < "$NC/controls.tsv") - 1))
echo "controls: $((nrej - nnot)) rejected as expected / $ntot"
[ "$nnot" = 0 ] && [ $((nrej - nnot)) = "$ntot" ] && pass "all $ntot controls rejected" || fail "$nnot controls not rejected"

# ---------- 5. tamper self-test of the clean-log gate (lesson einstein#444: a gate must be able to fail) ----------
# It plants forbidden constructs in COPIES, so its output goes to its own log, tamper_selftest.log, and run_all.log stays free of them.
echo; echo "== 5. tamper self-test of the clean-log gate (copies only; full output in tamper_selftest.log)"
f0=$fails
{
echo "== tamper self-test $(date -Is): an admit planted in a COPY must be caught by the step-2 scan and by the step-3 log check"
T=$(mktemp -d /tmp/vpf1-tamper.XXXXXX)
sed 's/^module BinarySearch$/module TamperBS/' "$SRC/BinarySearch.fst" > "$T/TamperBS.fst"
printf '\nlet planted_false () : Lemma (1 == 2) = admit ()\n' >> "$T/TamperBS.fst"
ns=$(grep -c -E "$pat" "$T/TamperBS.fst")
( cd "$T" && $FS "${FLAGS[@]}" TamperBS.fst ) > "$L/tamper_admit.log" 2>&1; trc=$?
ta=$(grep -v "^TOTAL TIME" "$L/tamper_admit.log" | grep -c -i -E "admit|assum")
echo "tampered copy: scan hits=$ns; fstar.exe (with --report_assumes error) rc=$trc; admit/assume mentions in its log=$ta"
grep -E "^\* (Warning|Error)|admit" "$L/tamper_admit.log" | head -4
[ "$ns" -ge 1 ] && pass "scan catches planted admit" || fail "scan missed planted admit"
[ $trc -ne 0 ] && [ "$ta" -ge 1 ] && pass "F* --report_assumes error rejects planted admit (rc=$trc) and the step-3 log check would see it" || fail "planted admit not rejected by F* (rc=$trc, mentions=$ta)"
( cd "$T" && $FS --z3version $PIN_Z3_VER TamperBS.fst ) > "$L/tamper_admit_noreport.log" 2>&1; nrc=$?
echo "same copy WITHOUT --report_assumes: rc=$nrc, admit mentions in log=$(grep -c -i admit "$L/tamper_admit_noreport.log"), discharged banner=$(grep -c 'All verification conditions discharged' "$L/tamper_admit_noreport.log") (why the flag is set)"
( cd "$NC" && $FS --z3version $PIN_Z3_VER --cache_dir "$C" --include "$SRC" --admit_smt_queries true NC_BS_A.fst ) > "$L/tamper_admitsmt.log" 2>&1; arc=$?
echo "NC_BS_A (false spec) under --admit_smt_queries true: rc=$arc, '$(grep -c "All verification conditions discharged" "$L/tamper_admitsmt.log")' discharged banner(s): why the flag is banned"
( cd "$NC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$SRC" --admit_smt_queries true NC_BS_A.fst ) > "$L/tamper_admitsmt_report.log" 2>&1; brc=$?
e335=$(grep -c "Every use of this option triggers an error: admit_smt_queries" "$L/tamper_admitsmt_report.log")
echo "same, WITH --report_assumes error: rc=$brc, Error-335 option lines=$e335"
[ $brc -ne 0 ] && [ "$e335" -ge 1 ] && pass "--report_assumes error also refuses --admit_smt_queries" || fail "--admit_smt_queries not refused under --report_assumes error"
rm -rf "$T"
} > "$L/tamper_selftest.log" 2>&1
echo "tamper self-test checks: $(grep -c '^PASS' "$L/tamper_selftest.log") passed, $(grep -c '^FAIL' "$L/tamper_selftest.log") failed (tamper_selftest.log)"
[ $fails -eq $f0 ] && [ "$(grep -c '^PASS' "$L/tamper_selftest.log")" = 3 ] && pass "tamper self-test: the gate catches each planted construct" || fail "tamper self-test"

rm -rf "$C"
echo; echo "== end $(date -Is)"
if [ $fails -eq 0 ]; then echo "ALL: PASS"; exit 0; else echo "ALL: FAIL ($fails)"; exit 1; fi
