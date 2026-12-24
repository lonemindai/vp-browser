#!/bin/bash
# VP-F2 full run (order 20261206-producer-vp-f2): Low* ring buffer + TLV parser, verified, extracted, fuzzed.
# Usage: run_all.sh [log_dir] [fuzz_n_per_target]
#  1 pins (vs tools/fstar/PINS.md)            2 forbidden-word scan (admit / assume / admit_smt_queries ...)
#  3 verify RingBuf + TLV (+ C.Loops, Spec.Loops) from an empty cache, --report_assumes error
#  4 extract (F* -> .krml -> KaRaMeL C) under --report_assumes error, no --cmi; compare with the delivered out/ C byte for byte
#  5 gcc -Wall -Wextra -Werror (-O2, ASan/UBSan -O1, valgrind -O0)
#  6 fuzz: plain, ASan+UBSan, valgrind; each run >= 10,000 inputs, harness compares with a reference
#  7 tool liveness: a precondition-breaking call, and a mutant of the extracted C, MUST be caught by ASan / valgrind
#  8 negative controls: 8 edited copies of the F* sources MUST be rejected (Error 19 at the named line)
#  9 tamper self-test of the clean-log gate (planted admit / assume in copies; own log)
# 10 sha256 of every delivered file
# Exit 0 only if every check passes; the last line is "ALL: PASS" or "ALL: FAIL (n)".
set -u
ulimit -c 0   # sanitizer aborts in step 7 are expected; no core files
D=$(cd "$(dirname "$0")" && pwd)
L=${1:-$D/logs}; mkdir -p "$L"; L=$(cd "$L" && pwd)
N=${2:-12000}
SRC=$D/src; H=$D/harness
FS=fstar-lowstar.exe
KH=/home/openclaw/.local/opt/fstar-v2026.11.29/fstar
K=$KH/lib/krml
PIN_FSTAR_SHA=bc3dc01150287851aec179687344b26cc6e2fed18a0ae7eaeefcb81f7239a03b
PIN_FSTAR_COMMIT=70671ffb81fa30aba09b9d6e2af275dfbccaa8f8
PIN_Z3_VER=4.13.3
PIN_Z3_SHA=cac7d29f2e42da8afcbd704bda0dd0ba2893b3ef814fcfd92a42727d0819421d
PIN_KRML_SHA=894a30d7092cfedb8e40b65d6ddb8ff505e01dc310e7c4a3c80b97b4a2f34455
PIN_KRML_COMMIT=6bd5918c7c518adbb973f75f23cdd0900acb7526
PIN_CLOOPS_SHA=d3fc34e9523a4e0103a73da6fe130742b9885651ced95baaef109a3761e7bf16
PIN_SLOOPS_SHA=adba5ca5d5c54e1b9c0f1a10c4e98f58667d2021141c85d10fe2738501b8bb60
PIN_KRMLLIB_H_SHA=5eed136b644f93c9e11da6abd5938947f7b41b72d6de1d0eab193d8f5ae92005
PIN_VALGRIND_SHA=4652774bd116cb49951ef74115ad4237cad5021b2bd4d80002f09d986ec438b9
FLAGS=(--z3version $PIN_Z3_VER --report_assumes error)   # report_assumes error: any admit/assume/--admit_smt_queries is an ERROR
INC=(-I "$KH/include/krml" -I "$KH/lib/krml/dist/minimal")
CW=(-Wall -Wextra -Werror)
fails=0
fail() { echo "FAIL: $*"; fails=$((fails+1)); }
pass() { echo "PASS: $*"; }
T=$(mktemp -d /tmp/vpf2-run.XXXXXX)

exec > >(tee "$L/run_all.log") 2>&1
echo "== VP-F2 run_all.sh start $(date -Is) host=$(hostname) cwd=$D fuzz_n_per_target=$N"
echo "== flags on every graded $FS call (steps 3, 4, 8): ${FLAGS[*]} (+ --cache_dir/--cache_checked_modules/--include/--codegen as shown); step 9 drops them on purpose, on copies, in its own log"

# ---------- 1. pins ----------
echo; echo "== 1. pins (tools/fstar/PINS.md)"
fbin=$(readlink -f "$(command -v $FS)"); $FS --version
fsha=$(sha256sum "$fbin" | cut -d' ' -f1); echo "$FS -> $fbin sha256 $fsha"
[ "$fsha" = "$PIN_FSTAR_SHA" ] && pass "$FS sha256 = PINS.md" || fail "$FS sha256 $fsha"
$FS --version | grep -q "commit=$PIN_FSTAR_COMMIT" && pass "F* commit $PIN_FSTAR_COMMIT" || fail "F* commit differs"
z3=$($FS --locate_z3 $PIN_Z3_VER); echo "z3 $PIN_Z3_VER -> $z3"; "$z3" --version
zsha=$(sha256sum "$z3" | cut -d' ' -f1); echo "z3 sha256 $zsha"
[ "$zsha" = "$PIN_Z3_SHA" ] && pass "z3 sha256 = PINS.md" || fail "z3 sha256 $zsha"
kbin=$(readlink -f "$(command -v krml)"); ksha=$(sha256sum "$kbin" | cut -d' ' -f1); echo "krml -> $kbin sha256 $ksha"
[ "$ksha" = "$PIN_KRML_SHA" ] && pass "krml sha256 = PINS.md" || fail "krml sha256 $ksha"
for p in "C.Loops.fst $PIN_CLOOPS_SHA $K/C.Loops.fst" "Spec.Loops.fst $PIN_SLOOPS_SHA $K/Spec.Loops.fst" "krmllib.h $PIN_KRMLLIB_H_SHA $KH/include/krml/krmllib.h" "valgrind $PIN_VALGRIND_SHA /usr/bin/valgrind"; do
  set -- $p; s=$(sha256sum "$3" | cut -d' ' -f1); echo "$1 $3 sha256 $s"
  [ "$s" = "$2" ] && pass "$1 sha256 = PINS.md" || fail "$1 sha256 $s"
done
gcc --version | head -1; valgrind --version
PINS=$(cd "$D/../.." && pwd)/tools/fstar/PINS.md
mkdir -p "$D/evidence"; cp "$PINS" "$D/evidence/PINS.md"
echo "PINS.md of record: $PINS sha256 $(sha256sum "$PINS" | cut -d' ' -f1) (verbatim copy: evidence/PINS.md)"
for v in $PIN_FSTAR_SHA $PIN_FSTAR_COMMIT $PIN_Z3_SHA $PIN_KRML_SHA $PIN_CLOOPS_SHA $PIN_SLOOPS_SHA $PIN_KRMLLIB_H_SHA $PIN_VALGRIND_SHA; do
  n=$(grep -c -F "$v" "$PINS"); [ "$n" -ge 1 ] && pass "pin $v is written in PINS.md" || fail "pin $v not in PINS.md"
done

# ---------- 2. forbidden-word scan ----------
echo; echo "== 2. forbidden-word scan: src/*.fst and the two krmllib modules they use"
pat='admit|assume|admit_smt_queries|admit_except|--lax|\blax\b|unsafe_tactic_exec'
for f in "$SRC"/RingBuf.fst "$SRC"/TLV.fst "$K/C.Loops.fst" "$K/Spec.Loops.fst"; do
  n=$(grep -c -E "$pat" "$f"); grc=$?
  echo "$f sha256 $(sha256sum "$f" | cut -d' ' -f1) forbidden-pattern lines: $n (grep rc $grc)"
  [ "$n" = 0 ] && [ $grc -eq 1 ] && pass "$(basename "$f") has no forbidden pattern" || { grep -n -E "$pat" "$f"; fail "$(basename "$f") forbidden pattern"; }
done
echo "${FLAGS[*]}" | grep -q -E 'admit|--lax' && fail "forbidden flag in FLAGS" || pass "no forbidden flag in FLAGS"

# ---------- 3. verify ----------
echo; echo "== 3. verify from an empty cache ($T/cache): krmllib Spec.Loops and C.Loops first (checked here, not loaded), then RingBuf and TLV; F* ulib (LowStar.*, FStar.*) is loaded from the release's own .checked files"
C=$T/cache; mkdir -p "$C"
for mf in "Spec.Loops:$K/Spec.Loops.fst" "C.Loops:$K/C.Loops.fst" "RingBuf:$SRC/RingBuf.fst" "TLV:$SRC/TLV.fst"; do
  m=${mf%%:*}; f=${mf#*:}
  ( cd "$SRC" && $FS "${FLAGS[@]}" --cache_dir "$C" --cache_checked_modules --include "$K" "$f" ) > "$L/verify_$m.log" 2>&1; rc=$?
  ok=$(grep -c "All verification conditions discharged successfully" "$L/verify_$m.log")
  bad=$(grep -v "^TOTAL TIME" "$L/verify_$m.log" | grep -c -i -E "admit|assum|^\* Error|^\* Warning")
  echo "$m: rc=$rc; discharged banners=$ok; Error/Warning/forbidden-word lines=$bad"; grep -E "^Verified module|discharged" "$L/verify_$m.log"
  [ $rc -eq 0 ] && [ "$ok" -ge 1 ] && [ "$bad" = 0 ] && pass "$m verified (log verify_$m.log)" || { cat "$L/verify_$m.log"; fail "$m"; }
done
ls "$C" | grep -E "Loops|RingBuf|TLV" | sed 's/^/  checked in this run: /'

# ---------- 4. extract ----------
echo; echo "== 4. extract to C (F* --codegen krml, then krml), compare with delivered out/"
X=$T/x; mkdir -p "$X/rb" "$X/tlv"
for p in "RingBuf rb" "TLV tlv"; do
  set -- $p
  # graded flags here too, and NO --cmi: with --cmi, F* re-reads ulib implementation files for cross-module inlining, and
  # 4 of them (FStar.IntN line 81, around `of_string`) carry an admit_smt_queries push that --report_assumes error rejects
  # (Error 335). Without --cmi the C is byte-identical (checked below) and the extraction is clean under the flag.
  ( cd "$SRC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" --codegen krml --extract "$1 C.Loops" --odir "$X/$2" $1.fst ) > "$L/extract_$2.log" 2>&1; erc=$?
  ebad=$(grep -c -i -E "admit|assum|^\* Error|^\* Warning" "$L/extract_$2.log")
  ( cd "$X" && krml -tmpdir $2 -skip-compilation -bundle "$1=C.Loops" $2/out.krml ) > "$L/krml_$2.log" 2>&1; krc=$?
  echo "$1: F* extract (${FLAGS[*]}, no --cmi) rc=$erc, Error/Warning/forbidden-word lines=$ebad; krml rc=$krc; krml warnings: $(grep -c -i warning "$L/krml_$2.log")"
  [ "$ebad" = 0 ] && pass "$1 extraction clean under --report_assumes error" || { cat "$L/extract_$2.log"; fail "$1 extraction not clean"; }
  [ $erc -eq 0 ] && [ $krc -eq 0 ] && pass "$1 extracted" || { cat "$L/extract_$2.log" "$L/krml_$2.log"; fail "$1 extraction"; }
  for f in $1.c $1.h; do
    cmp -s "$X/$2/$f" "$D/out/$2/$f" && pass "$2/$f regenerated byte-identical to out/$2/$f (sha256 $(sha256sum "$X/$2/$f" | cut -d' ' -f1))" || { diff "$X/$2/$f" "$D/out/$2/$f" | head; fail "$2/$f differs from out/"; }
  done
done
echo "-- calls to heap allocation / free in the extracted C:"; grep -n -E "CALLOC|MALLOC|FREE|alloca" "$X"/rb/RingBuf.c "$X"/tlv/TLV.c
echo "-- stack arrays in the extracted C:"; grep -n -E "^\s+uint(8|32)_t [a-z]+\[" "$X"/rb/RingBuf.c "$X"/tlv/TLV.c

# ---------- 5. build ----------
echo; echo "== 5. gcc $(gcc -dumpfullversion) ${CW[*]} on the extracted C + harness"
B=$T/b; mkdir -p "$B"
CS=("$X/rb/RingBuf.c" "$X/tlv/TLV.c")
XI=(-I "$X/rb" -I "$X/tlv" "${INC[@]}")
build() { local out=$1; shift; echo "\$ gcc ${CW[*]} $* -o $out"; gcc "${CW[@]}" "$@" "${XI[@]}" -o "$B/$out" 2>&1; local r=$?; echo "rc=$r"; return $r; }
for f in "${CS[@]}"; do gcc "${CW[@]}" -O2 "${XI[@]}" -c "$f" -o "$B/$(basename "$f" .c).o" > "$L/gcc_$(basename "$f" .c).log" 2>&1; r=$?
  echo "gcc ${CW[*]} -O2 -c $(basename "$f"): rc=$r, diagnostics lines=$(wc -l < "$L/gcc_$(basename "$f" .c).log")"
  [ $r -eq 0 ] && [ ! -s "$L/gcc_$(basename "$f" .c).log" ] && pass "$(basename "$f") compiles with -Wall -Wextra -Werror, no diagnostics" || { cat "$L/gcc_$(basename "$f" .c).log"; fail "$(basename "$f") build"; }
done
build fuzz_plain -O2 "${CS[@]}" "$H/fuzz.c" && pass "fuzz_plain built" || fail "fuzz_plain build"
SAN=(-O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all)
build fuzz_asan "${SAN[@]}" "${CS[@]}" "$H/fuzz.c" && pass "fuzz_asan built" || fail "fuzz_asan build"
build fuzz_vg -O0 -g "${CS[@]}" "$H/fuzz.c" && pass "fuzz_vg built" || fail "fuzz_vg build"

# ---------- 6. fuzz ----------
echo; echo "== 6. fuzz: $N inputs per target (TLV parser, ring buffer) = $((2*N)) per run; each run a different seed"
export ASAN_OPTIONS=detect_leaks=1:abort_on_error=1:detect_stack_use_after_return=1:strict_string_checks=1:check_initialization_order=1
export UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1
echo "ASAN_OPTIONS=$ASAN_OPTIONS"; echo "UBSAN_OPTIONS=$UBSAN_OPTIONS"
chk_fuzz() { # name rc stdout stderr
  local inp; inp=$(grep -o "^total inputs=[0-9]*" "$3" | cut -d= -f2)
  echo "$1: rc=$2 total inputs=$inp $(grep -o 'mismatches=[0-9]*' "$3") $(grep '^RESULT' "$3") stderr bytes=$(wc -c < "$4")"
  [ $2 -eq 0 ] && grep -q "^RESULT PASS" "$3" && [ "${inp:-0}" -ge 10000 ] && pass "$1: $inp inputs, 0 mismatches, rc 0" || fail "$1 fuzz"
}
s=$(date +%s.%N); "$B/fuzz_plain" 1 "$N" > "$L/fuzz_plain.out" 2> "$L/fuzz_plain.err"; r=$?; e=$(date +%s.%N)
cat "$L/fuzz_plain.out"; echo "wall $(echo "$e - $s" | bc) s"; chk_fuzz fuzz_plain $r "$L/fuzz_plain.out" "$L/fuzz_plain.err"
[ ! -s "$L/fuzz_plain.err" ] || fail "fuzz_plain stderr not empty"
s=$(date +%s.%N); "$B/fuzz_asan" 2 "$N" > "$L/fuzz_asan.out" 2> "$L/fuzz_asan.err"; r=$?; e=$(date +%s.%N)
cat "$L/fuzz_asan.out"; echo "wall $(echo "$e - $s" | bc) s"; chk_fuzz fuzz_asan $r "$L/fuzz_asan.out" "$L/fuzz_asan.err"
na=$(grep -c -E "ERROR: AddressSanitizer|runtime error:|LeakSanitizer" "$L/fuzz_asan.err")
echo "ASan/UBSan/LSan reports in fuzz_asan.err: $na (stderr bytes $(wc -c < "$L/fuzz_asan.err"))"
[ "$na" = 0 ] && [ ! -s "$L/fuzz_asan.err" ] && pass "ASan+UBSan+LSan: 0 errors, stderr empty" || { head -40 "$L/fuzz_asan.err"; fail "sanitizer errors"; }
VG=(valgrind --error-exitcode=99 --leak-check=full --show-leak-kinds=all --errors-for-leak-kinds=all --track-origins=yes)
s=$(date +%s.%N); "${VG[@]}" "$B/fuzz_vg" 3 "$N" > "$L/fuzz_valgrind.out" 2> "$L/fuzz_valgrind.err"; r=$?; e=$(date +%s.%N)
cat "$L/fuzz_valgrind.out"; echo "wall $(echo "$e - $s" | bc) s"; chk_fuzz fuzz_valgrind $r "$L/fuzz_valgrind.out" "$L/fuzz_valgrind.err"
grep -E "ERROR SUMMARY|in use at exit|total heap usage|All heap blocks" "$L/fuzz_valgrind.err"
grep -q "ERROR SUMMARY: 0 errors from 0 contexts" "$L/fuzz_valgrind.err" && grep -q "All heap blocks were freed" "$L/fuzz_valgrind.err" && pass "valgrind: 0 errors, no leaks" || fail "valgrind errors"

# ---------- 7. tool liveness ----------
echo; echo "== 7. the sanitizers are live on this setup: bad C MUST be caught"
build tc_asan "${SAN[@]}" "$X/tlv/TLV.c" "$H/tool_controls.c" >/dev/null && build tc_vg -O0 -g "$X/tlv/TLV.c" "$H/tool_controls.c" > /dev/null || fail "tool_controls build"
"$B/tc_asan" > "$L/toolctl_asan.out" 2> "$L/toolctl_asan.err"; r=$?
echo "7a tool_controls (TLV_parse called with len 4 on a 3-byte allocation, breaking the proved precondition) under ASan: rc=$r"
grep -E "ERROR: AddressSanitizer|READ of size|#[0-2] " "$L/toolctl_asan.err" | head -5
[ $r -ne 0 ] && grep -q "heap-buffer-overflow" "$L/toolctl_asan.err" && pass "ASan catches the out-of-precondition read" || fail "ASan missed tool control"
"${VG[@]}" "$B/tc_vg" > "$L/toolctl_valgrind.out" 2> "$L/toolctl_valgrind.err"; r=$?
echo "7b same under valgrind: rc=$r"; grep -E "Invalid read|ERROR SUMMARY" "$L/toolctl_valgrind.err"
[ $r -eq 99 ] && grep -q "Invalid read of size 1" "$L/toolctl_valgrind.err" && pass "valgrind catches it (rc 99)" || fail "valgrind missed tool control"
M=$T/mut; mkdir -p "$M"; cp "$X/tlv/TLV.h" "$M/"
old='      if (len - pos - 3U < l)'; new='      if (len - pos - 2U < l)'
[ "$(grep -c -F -x "$old" "$X/tlv/TLV.c")" = 1 ] || fail "mutant anchor not found once in TLV.c"
python3 -c "import sys;s=open(sys.argv[1]).read();open(sys.argv[2],'w').write(s.replace(sys.argv[3],sys.argv[4],1))" "$X/tlv/TLV.c" "$M/TLV.c" "$old" "$new"
echo "7c mutant of the EXTRACTED C (the length check the proof forces, off by one: header 2 bytes instead of 3):"; diff "$X/tlv/TLV.c" "$M/TLV.c"
gcc "${CW[@]}" "${SAN[@]}" -I "$X/rb" -I "$M" "${INC[@]}" "$X/rb/RingBuf.c" "$M/TLV.c" "$H/fuzz.c" -o "$B/fuzz_mut" > "$L/gcc_mut.log" 2>&1 || fail "mutant build"
"$B/fuzz_mut" 2 "$N" > "$L/fuzz_mutant.out" 2> "$L/fuzz_mutant.err"; r=$?
echo "fuzz harness (seed 2, same inputs as 6) on the mutant under ASan: rc=$r"; grep -E "ERROR: AddressSanitizer|READ of size|#[0-2] " "$L/fuzz_mutant.err" | head -5
[ $r -ne 0 ] && grep -q "heap-buffer-overflow" "$L/fuzz_mutant.err" && pass "fuzz+ASan catches the mutant's out-of-bounds read" || fail "mutant not caught"

# ---------- 8. negative controls ----------
echo; echo "== 8. negative controls (controls/make_controls.py): edited copies of the sources, each MUST be rejected"
NC=$T/nc; python3 "$D/controls/make_controls.py" "$SRC" "$NC" || fail "make_controls.py"
mkdir -p "$L/controls"; cp "$NC/controls.tsv" "$L/controls/controls.tsv"
tail -n +2 "$NC/controls.tsv" | while IFS=$'\t' read -r name base kind eline xline blamed etext what; do echo "$name|$kind|$xline|$blamed|$etext|$what"; done > "$T/nc.list"
while IFS='|' read -r name kind xline blamed etext what; do
  ( cd "$NC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" $name.fst ) > "$L/controls/$name.log" 2>&1; rc=$?
  cp "$NC/$name.fst" "$L/controls/$name.fst"
  if [ "$blamed" = error ]; then at=$(grep -c -E "^\* Error 19 at $name\.fst\($xline," "$L/controls/$name.log")
  else at=$(grep -A6 -E "^\* Error 19 at $name\.fst" "$L/controls/$name.log" | grep -c -E "See also $name\.fst\($xline,"); fi
  tx=$(grep -c -F "$etext" "$L/controls/$name.log"); dis=$(grep -c "All verification conditions discharged" "$L/controls/$name.log")
  e335=$(grep -c "Error 335" "$L/controls/$name.log")
  echo "$name [$kind] $what"
  echo "   rc=$rc; Error 19 blamed on line $xline ($blamed): $at; '$etext': $tx; discharged banners: $dis; Error 335: $e335"
  grep -E "^\* Error" "$L/controls/$name.log" | head -3 | sed 's/^/   /'
  [ $rc -ne 0 ] && [ "$at" -ge 1 ] && [ "$tx" -ge 1 ] && [ "$dis" = 0 ] && [ "$e335" = 0 ] && pass "$name rejected as expected" || fail "$name"
done < "$T/nc.list"
echo "controls run: $(wc -l < "$T/nc.list")"

# ---------- 9. tamper self-test ----------
echo; echo "== 9. tamper self-test of the clean-log gate (copies only; full output in tamper_selftest.log)"
{
echo "== tamper self-test $(date -Is): a planted admit and a planted assume in COPIES must be caught by the step-2 scan and by F*"
TT=$T/tamper; mkdir -p "$TT"
sed 's/^module TLV$/module TamperA/' "$SRC/TLV.fst" > "$TT/TamperA.fst"; printf '\nlet planted_false () : Lemma (1 == 2) = admit ()\n' >> "$TT/TamperA.fst"
sed 's/^module RingBuf$/module TamperB/' "$SRC/RingBuf.fst" > "$TT/TamperB.fst"; printf '\nlet planted_assume () : Lemma (1 == 2) = assume (1 == 2)\n' >> "$TT/TamperB.fst"
for m in TamperA TamperB; do
  ns=$(grep -c -E "$pat" "$TT/$m.fst")
  ( cd "$TT" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" $m.fst ) > "$L/tamper_$m.log" 2>&1; trc=$?
  e335=$(grep -c "Error 335" "$L/tamper_$m.log")
  echo "$m: scan hits=$ns; F* rc=$trc; Error 335 lines=$e335"; grep -E "^\* Error" "$L/tamper_$m.log" | head -2
  [ "$ns" -ge 1 ] && echo "PASS: scan catches $m" || echo "FAIL: scan missed $m"
  [ $trc -ne 0 ] && [ "$e335" -ge 1 ] && echo "PASS: F* --report_assumes error rejects $m" || echo "FAIL: F* accepted $m"
done
( cd "$TT" && $FS --z3version $PIN_Z3_VER --cache_dir "$C" --include "$K" TamperA.fst ) > "$L/tamper_noreport.log" 2>&1; nrc=$?
echo "TamperA WITHOUT --report_assumes: rc=$nrc, discharged banners=$(grep -c 'All verification conditions discharged' "$L/tamper_noreport.log") (why the flag is set)"
( cd "$NC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" --admit_smt_queries true NC_TLV_HDR.fst ) > "$L/tamper_admitsmt.log" 2>&1; arc=$?
e335=$(grep -c "Every use of this option triggers an error: admit_smt_queries" "$L/tamper_admitsmt.log")
echo "NC_TLV_HDR with --admit_smt_queries true AND --report_assumes error: rc=$arc, option-refused lines=$e335"
[ $arc -ne 0 ] && [ "$e335" -ge 1 ] && echo "PASS: --report_assumes error refuses --admit_smt_queries" || echo "FAIL: --admit_smt_queries not refused"
} > "$L/tamper_selftest.log" 2>&1
tp=$(grep -c '^PASS' "$L/tamper_selftest.log"); tf=$(grep -c '^FAIL' "$L/tamper_selftest.log")
echo "tamper self-test checks: $tp passed, $tf failed (tamper_selftest.log)"
[ "$tp" = 5 ] && [ "$tf" = 0 ] && pass "tamper self-test: the gate catches each planted construct" || fail "tamper self-test"

# ---------- 10. hashes ----------
echo; echo "== 10. sha256 of the delivered sources and outputs"
( cd "$D" && sha256sum src/*.fst out/rb/RingBuf.c out/rb/RingBuf.h out/tlv/TLV.c out/tlv/TLV.h harness/*.c controls/make_controls.py run_all.sh compare_runs.sh 2>/dev/null )
rm -rf "$T"
echo; echo "== end $(date -Is)"
if [ $fails -eq 0 ]; then echo "ALL: PASS"; exit 0; else echo "ALL: FAIL ($fails)"; exit 1; fi
