#!/bin/bash
# VP-F3 full run (order 20261206-producer-vp-f3): Low* CRC-32, proved memory-safe and equal to a pure spec,
# extracted to C, byte-identical with zlib crc32; Lean cross-check (VP-L3's Png.crc32) on the same test set.
# Usage: run_all.sh [log_dir] [n_random]
#  1 pins (F*, Z3, krml, krmllib, valgrind vs tools/fstar/PINS.md; Lean 4.36.0 vs PINS.md; zlib pinned here)
#  2 forbidden-word scan: F* sources (admit / assume / admit_smt_queries ...), Lean sources (sorry / axiom /
#    native_decide / implemented_by / extern / unsafe / partial); the Lean CRC is a verbatim copy of VP-L3's
#  3 verify Spec.Loops, C.Loops, CRC32.Spec, CRC32.Lemmas (fsti + fst), CRC32.Low, CRC32.Check from an empty cache
#  4 extract (F* -> .krml -> KaRaMeL C), --report_assumes error, no --cmi; compare with delivered out/ byte for byte
#  5 gcc -Wall -Wextra -Werror (-O2 no diagnostics; ASan/UBSan -O1; valgrind -O1)
#  6 zlib identity: the named test set (check string, empty, 256 one-byte, n_random random) under plain, ASan+UBSan,
#    valgrind; 0 mismatches, 0 sanitizer / valgrind errors; the test set file is regenerated identically
#  7 tool liveness: a precondition-breaking call and a mutant of the extracted C MUST be caught by ASan and valgrind
#  8 Lean: clean build, the same test set through Png.crc32, 0 mismatches; #print axioms std-3; kernel check value
#  9 negative controls: 9 edited copies of the F* sources MUST be rejected (Error 19 at the named line)
# 10 tamper self-test (planted admit / assume in F* copies, planted sorry in a Lean copy; own log)
# 11 speed: extracted C vs zlib (256 MiB, best of 5), Lean Png.crc32 (64 MiB, best of 5)
# 12 sha256 of every delivered file
# Exit 0 only if every check passes; the last line is "ALL: PASS" or "ALL: FAIL (n)".
set -u
ulimit -c 0   # sanitizer aborts in step 7 are expected; no core files
D=$(cd "$(dirname "$0")" && pwd)
L=${1:-$D/logs}; mkdir -p "$L"; L=$(cd "$L" && pwd)
N=${2:-12000}
SEED=20261206
SRC=$D/src; H=$D/harness
FS=fstar-lowstar.exe
KH=/home/openclaw/.local/opt/fstar-v2026.11.29/fstar
K=$KH/lib/krml
LEANTC=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0
export PATH=$LEANTC/bin:$PATH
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
PIN_GCC_SHA=1b99826121ae6682a634e5efe09bd3e3df58ce58e0b28f849114ab5b89139c26
PIN_LEAN_SHA=db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00
PIN_LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
# zlib is not in PINS.md; pinned here (Ubuntu zlib1g 1:1.3.dfsg-3.1ubuntu2.3)
PIN_LIBZ_SHA=f61677c7bdb7c2aa2a243ea781bfd16afcb361cede7b4ef76127a9d8eb9a5242
PIN_ZLIB_H_SHA=6f1c7ebe0ac0f0794852b770c20efae041a451f833c91f60f837b599ea81679e
# the Lean CRC-32 copied from VP-L3
VPL3=$(cd "$D/.." && pwd)/20261206-producer-vp-l3/png/Png/Decode.lean
PIN_VPL3_SHA=4c624baca0a34486751e744ec35fbe6b61e26cfb28110700902ac0dda22e613d
FLAGS=(--z3version $PIN_Z3_VER --report_assumes error)   # report_assumes error: any admit/assume/--admit_smt_queries is an ERROR
INC=(-I "$KH/include/krml" -I "$KH/lib/krml/dist/minimal")
CW=(-Wall -Wextra -Werror)
SAN=(-O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all)
VG=(valgrind --error-exitcode=99 --leak-check=full --show-leak-kinds=all --errors-for-leak-kinds=all --track-origins=yes)
fails=0
fail() { echo "FAIL: $*"; fails=$((fails+1)); }
pass() { echo "PASS: $*"; }
T=$(mktemp -d /tmp/vpf3-run.XXXXXX)

exec > >(tee "$L/run_all.log") 2>&1
echo "== VP-F3 run_all.sh start $(date -Is) host=$(hostname) cwd=$D n_random=$N seed=$SEED"
echo "== flags on every graded $FS call (steps 3, 4, 9): ${FLAGS[*]} (+ --cache_dir/--cache_checked_modules/--include/--codegen as shown); step 10 drops them on purpose, on copies, in its own log"
echo "== cgroup of this run: $(cat /proc/$$/cgroup)"

# ---------- 1. pins ----------
echo; echo "== 1. pins (tools/fstar/PINS.md; zlib pinned in this script)"
fbin=$(readlink -f "$(command -v $FS)"); $FS --version
fsha=$(sha256sum "$fbin" | cut -d' ' -f1); echo "$FS -> $fbin sha256 $fsha"
[ "$fsha" = "$PIN_FSTAR_SHA" ] && pass "$FS sha256 = PINS.md" || fail "$FS sha256 $fsha"
$FS --version | grep -q "commit=$PIN_FSTAR_COMMIT" && pass "F* commit $PIN_FSTAR_COMMIT" || fail "F* commit differs"
z3=$($FS --locate_z3 $PIN_Z3_VER); echo "z3 $PIN_Z3_VER -> $z3"; "$z3" --version
zsha=$(sha256sum "$z3" | cut -d' ' -f1); echo "z3 sha256 $zsha"
[ "$zsha" = "$PIN_Z3_SHA" ] && pass "z3 sha256 = PINS.md" || fail "z3 sha256 $zsha"
kbin=$(readlink -f "$(command -v krml)"); ksha=$(sha256sum "$kbin" | cut -d' ' -f1); echo "krml -> $kbin sha256 $ksha"
[ "$ksha" = "$PIN_KRML_SHA" ] && pass "krml sha256 = PINS.md" || fail "krml sha256 $ksha"
for p in "C.Loops.fst $PIN_CLOOPS_SHA $K/C.Loops.fst" "Spec.Loops.fst $PIN_SLOOPS_SHA $K/Spec.Loops.fst" "krmllib.h $PIN_KRMLLIB_H_SHA $KH/include/krml/krmllib.h" "valgrind $PIN_VALGRIND_SHA /usr/bin/valgrind" "gcc $PIN_GCC_SHA $(readlink -f "$(command -v gcc)")" "lean $PIN_LEAN_SHA $LEANTC/bin/lean" "libz.so.1 $PIN_LIBZ_SHA $(readlink -f /lib/x86_64-linux-gnu/libz.so.1)" "zlib.h $PIN_ZLIB_H_SHA /usr/include/zlib.h" "VP-L3_Decode.lean $PIN_VPL3_SHA $VPL3"; do
  set -- $p; s=$(sha256sum "$3" | cut -d' ' -f1); echo "$1 $3 sha256 $s"
  [ "$s" = "$2" ] && pass "$1 sha256 = pin" || fail "$1 sha256 $s"
done
lean --version; lean --version | grep -q "commit $PIN_LEAN_COMMIT" && pass "Lean commit $PIN_LEAN_COMMIT" || fail "Lean commit differs"
gcc --version | head -1; valgrind --version; dpkg-query -W zlib1g zlib1g-dev
PINS=$(cd "$D/../.." && pwd)/tools/fstar/PINS.md
mkdir -p "$D/evidence"; cp "$PINS" "$D/evidence/PINS.md"
echo "PINS.md of record: $PINS sha256 $(sha256sum "$PINS" | cut -d' ' -f1) (verbatim copy: evidence/PINS.md)"
for v in $PIN_FSTAR_SHA $PIN_FSTAR_COMMIT $PIN_Z3_SHA $PIN_KRML_SHA $PIN_CLOOPS_SHA $PIN_SLOOPS_SHA $PIN_KRMLLIB_H_SHA $PIN_VALGRIND_SHA $PIN_GCC_SHA $PIN_LEAN_SHA $PIN_LEAN_COMMIT; do
  n=$(grep -c -F "$v" "$PINS"); [ "$n" -ge 1 ] && pass "pin $v is written in PINS.md" || fail "pin $v not in PINS.md"
done

# ---------- 2. forbidden-word scan ----------
echo; echo "== 2. forbidden-word scan"
pat='admit|assume|admit_smt_queries|admit_except|--lax|\blax\b|unsafe_tactic_exec'
for f in "$SRC"/CRC32.Spec.fst "$SRC"/CRC32.Lemmas.fsti "$SRC"/CRC32.Lemmas.fst "$SRC"/CRC32.Low.fst "$SRC"/CRC32.Check.fst "$K/C.Loops.fst" "$K/Spec.Loops.fst"; do
  n=$(grep -c -E "$pat" "$f"); grc=$?
  echo "$f sha256 $(sha256sum "$f" | cut -d' ' -f1) forbidden-pattern lines: $n (grep rc $grc)"
  [ "$n" = 0 ] && [ $grc -eq 1 ] && pass "$(basename "$f") has no forbidden pattern" || { grep -n -E "$pat" "$f"; fail "$(basename "$f") forbidden pattern"; }
done
echo "${FLAGS[*]}" | grep -q -E 'admit|--lax' && fail "forbidden flag in FLAGS" || pass "no forbidden flag in FLAGS"
lpat='sorry|admit|^\s*axiom|native_decide|implemented_by|@\[extern|\bunsafe\b|\bpartial\b|ofReduceBool'
for f in "$D"/lean/CrcX/Crc.lean "$D"/lean/CrcX.lean "$D"/lean/Main.lean "$D"/lean/Axioms.lean "$D"/lean/lakefile.lean; do
  n=$(grep -c -E "$lpat" "$f"); grc=$?
  echo "$f sha256 $(sha256sum "$f" | cut -d' ' -f1) Lean forbidden-pattern lines: $n (grep rc $grc)"
  [ "$n" = 0 ] && [ $grc -eq 1 ] && pass "$(basename "$f") has no Lean forbidden pattern" || { grep -n -E "$lpat" "$f"; fail "$(basename "$f") Lean forbidden pattern"; }
done
sed -n '51p;58,76p' "$VPL3" > "$T/vpl3_cut.lean"; sed -n '10p;12,30p' "$D/lean/CrcX/Crc.lean" > "$T/ours_cut.lean"
echo "VP-L3 Decode.lean lines 51 + 58-76 ($(wc -l < "$T/vpl3_cut.lean") lines, sha256 $(sha256sum < "$T/vpl3_cut.lean" | cut -d' ' -f1)) vs lean/CrcX/Crc.lean lines 10 + 12-30 (sha256 $(sha256sum < "$T/ours_cut.lean" | cut -d' ' -f1))"
cmp -s "$T/vpl3_cut.lean" "$T/ours_cut.lean" && [ "$(wc -l < "$T/ours_cut.lean")" = 20 ] && pass "the Lean CRC-32 is a verbatim copy of VP-L3's (20 lines)" || { diff "$T/vpl3_cut.lean" "$T/ours_cut.lean"; fail "Lean CRC copy differs from VP-L3"; }
grep -c -E "^(def|@\[inline\] def|where)" "$D/lean/CrcX/Crc.lean" | sed 's/^/definition lines in Crc.lean: /'

# ---------- 3. verify ----------
echo; echo "== 3. verify from an empty cache ($T/cache): krmllib Spec.Loops and C.Loops first (checked here, not loaded), then the CRC32 modules; F* ulib (LowStar.*, FStar.*, FStar.Tactics.*) is loaded from the release's own .checked files"
C=$T/cache; mkdir -p "$C"
for mf in "Spec.Loops:$K/Spec.Loops.fst" "C.Loops:$K/C.Loops.fst" "CRC32.Spec:$SRC/CRC32.Spec.fst" "CRC32.Lemmas.fsti:$SRC/CRC32.Lemmas.fsti" "CRC32.Lemmas:$SRC/CRC32.Lemmas.fst" "CRC32.Low:$SRC/CRC32.Low.fst" "CRC32.Check:$SRC/CRC32.Check.fst"; do
  m=${mf%%:*}; f=${mf#*:}
  s=$(date +%s.%N)
  ( cd "$SRC" && $FS "${FLAGS[@]}" --cache_dir "$C" --cache_checked_modules --include "$K" "$f" ) > "$L/verify_$m.log" 2>&1; rc=$?
  e=$(date +%s.%N)
  ok=$(grep -c "All verification conditions discharged successfully" "$L/verify_$m.log")
  bad=$(grep -v "^TOTAL TIME" "$L/verify_$m.log" | grep -c -i -E "admit|assum|^\* Error|^\* Warning")
  echo "$m: rc=$rc; wall $(printf '%.1f' "$(echo "$e - $s" | bc)") s; discharged banners=$ok; Error/Warning/forbidden-word lines=$bad"; grep -E "^Verified|discharged" "$L/verify_$m.log"
  [ $rc -eq 0 ] && [ "$ok" -ge 1 ] && [ "$bad" = 0 ] && pass "$m verified (log verify_$m.log)" || { cat "$L/verify_$m.log"; fail "$m"; }
done
ls "$C" | grep -E "Loops|CRC32" | sed 's/^/  checked in this run: /'

# ---------- 4. extract ----------
echo; echo "== 4. extract to C (F* --codegen krml, then krml), compare with delivered out/"
X=$T/x; mkdir -p "$X/out"
# graded flags here too, and NO --cmi (lesson einstein#1075). CRC32.Low sees CRC32.Lemmas only through its interface
# (CRC32.Lemmas.fsti): when Low imported the tactic-based .fst, extraction re-read two ulib interfaces
# (FStar.Char line 63, FStar.Tactics.Effect line 137) that carry an admit_smt_queries push -> Error 335.
( cd "$SRC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" --codegen krml --extract "CRC32.Low C.Loops" --odir "$X/out" CRC32.Low.fst ) > "$L/extract.log" 2>&1; erc=$?
ebad=$(grep -c -i -E "admit|assum|^\* Error|^\* Warning" "$L/extract.log")
( cd "$X" && krml -tmpdir out -skip-compilation -bundle "CRC32.Low=C.Loops" out/out.krml ) > "$L/krml.log" 2>&1; krc=$?
echo "F* extract (${FLAGS[*]}, no --cmi) rc=$erc, Error/Warning/forbidden-word lines=$ebad; krml rc=$krc; krml warnings: $(grep -c -i warning "$L/krml.log")"
[ "$ebad" = 0 ] && pass "extraction clean under --report_assumes error" || { cat "$L/extract.log"; fail "extraction not clean"; }
[ $erc -eq 0 ] && [ $krc -eq 0 ] && pass "extracted" || { cat "$L/extract.log" "$L/krml.log"; fail "extraction"; }
for f in CRC32_Low.c CRC32_Low.h; do
  cmp -s "$X/out/$f" "$D/out/$f" && pass "$f regenerated byte-identical to out/$f (sha256 $(sha256sum "$X/out/$f" | cut -d' ' -f1))" || { diff "$X/out/$f" "$D/out/$f" | head; fail "$f differs from out/"; }
done
echo "-- extracted C: $(wc -l < "$X/out/CRC32_Low.c") lines .c, $(wc -l < "$X/out/CRC32_Low.h") lines .h; functions:"; grep -E "^[a-z].*\(" "$X/out/CRC32_Low.c"
echo "-- heap allocation / free calls in the extracted C: $(grep -c -E "CALLOC|MALLOC|FREE|malloc|free\(" "$X/out/CRC32_Low.c")"
echo "-- stack arrays in the extracted C:"; grep -n -E "^\s+uint(8|32)_t [a-z]+\[" "$X/out/CRC32_Low.c"
echo "-- leftover spec / ghost names in the extracted C (fold|steps\b|upd|table_ok|prefix_ok|Spec|Lemmas): $(grep -c -E "fold|steps[^8]|upd\b|table_ok|prefix_ok|Spec|Lemmas" "$X/out/CRC32_Low.c" "$X/out/CRC32_Low.h" | paste -sd' ')"

# ---------- 5. build ----------
echo; echo "== 5. gcc $(gcc -dumpfullversion) ${CW[*]} on the extracted C + harness"
B=$T/b; mkdir -p "$B"
XI=(-I "$X/out" "${INC[@]}")
build() { local out=$1; shift; echo "\$ gcc ${CW[*]} $* -o $out"; gcc "${CW[@]}" "$@" -o "$B/$out" 2>&1; local r=$?; echo "rc=$r"; return $r; }
gcc "${CW[@]}" -O2 "${XI[@]}" -c "$X/out/CRC32_Low.c" -o "$B/CRC32_Low.o" > "$L/gcc_CRC32_Low.log" 2>&1; r=$?
echo "gcc ${CW[*]} -O2 -c CRC32_Low.c: rc=$r, diagnostics lines=$(wc -l < "$L/gcc_CRC32_Low.log")"
[ $r -eq 0 ] && [ ! -s "$L/gcc_CRC32_Low.log" ] && pass "CRC32_Low.c compiles with -Wall -Wextra -Werror, no diagnostics" || { cat "$L/gcc_CRC32_Low.log"; fail "CRC32_Low.c build"; }
gcc "${CW[@]}" -O2 -std=gnu11 -pedantic "${XI[@]}" -c "$X/out/CRC32_Low.c" -o "$B/CRC32_Low_ped.o" > "$L/gcc_CRC32_Low_pedantic.log" 2>&1; r=$?
echo "(extra, not a bar) gcc ${CW[*]} -std=gnu11 -pedantic -c CRC32_Low.c: rc=$r, diagnostics lines=$(wc -l < "$L/gcc_CRC32_Low_pedantic.log")"
build test_zlib -O2 "${XI[@]}" "$X/out/CRC32_Low.c" "$H/test_zlib.c" -lz && pass "test_zlib built" || fail "test_zlib build"
build test_zlib_asan "${SAN[@]}" "${XI[@]}" "$X/out/CRC32_Low.c" "$H/test_zlib.c" -lz && pass "test_zlib_asan built" || fail "test_zlib_asan build"
build test_zlib_vg -O1 -g "${XI[@]}" "$X/out/CRC32_Low.c" "$H/test_zlib.c" -lz && pass "test_zlib_vg built" || fail "test_zlib_vg build"

# ---------- 6. zlib identity ----------
echo; echo "== 6. zlib identity on the named test set (seed $SEED: check string, empty, 256 one-byte, $N random)"
export ASAN_OPTIONS=detect_leaks=1:abort_on_error=1:detect_stack_use_after_return=1:strict_string_checks=1:check_initialization_order=1
export UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1
echo "ASAN_OPTIONS=$ASAN_OPTIONS"; echo "UBSAN_OPTIONS=$UBSAN_OPTIONS"
V=$T/vectors.bin
chk() { # name rc stdout stderr min_vectors
  local nv; nv=$(grep -o -E "(gen seed [0-9]+|check [^ ]+): [0-9]+ vectors" "$3" | grep -o -E "[0-9]+ vectors" | cut -d' ' -f1)
  echo "$1: rc=$2 vectors=$nv $(grep '^mismatches' "$3") stderr bytes=$(wc -c < "$4")"
  [ $2 -eq 0 ] && grep -q "^mismatches: 0$" "$3" && [ "${nv:-0}" -ge "$5" ] && pass "$1: $nv vectors, 0 mismatches, rc 0" || fail "$1"
}
NV=$((2 + 256 + N))
s=$(date +%s.%N); "$B/test_zlib" gen $SEED "$N" "$V" > "$L/zlib_gen_plain.out" 2> "$L/zlib_gen_plain.err"; r=$?; e=$(date +%s.%N)
cat "$L/zlib_gen_plain.out"; echo "wall $(echo "$e - $s" | bc) s"; chk zlib_gen_plain $r "$L/zlib_gen_plain.out" "$L/zlib_gen_plain.err" $NV
grep -q "check value: zlib crc32(\"123456789\") = CBF43926, Low\* one-shot = CBF43926, standard CBF43926: yes" "$L/zlib_gen_plain.out" && pass "check value CBF43926 (zlib and Low*)" || fail "check value"
grep -q "empty input: zlib 00000000, Low\* one-shot 00000000" "$L/zlib_gen_plain.out" && pass "empty input 00000000 (zlib and Low*)" || fail "empty input"
grep -q -E "random: len classes" "$L/zlib_gen_plain.out" && [ "$N" -ge 10000 ] && pass "random inputs: $N >= 10,000" || fail "random count"
echo "test set file: $(stat -c %s "$V") bytes, sha256 $(sha256sum "$V" | cut -d' ' -f1)"
sha256sum "$V" | cut -d' ' -f1 > "$L/vectors.sha256"
"$B/test_zlib" check "$V" > "$L/zlib_check_plain.out" 2> "$L/zlib_check_plain.err"; r=$?
cat "$L/zlib_check_plain.out"; chk zlib_check_plain $r "$L/zlib_check_plain.out" "$L/zlib_check_plain.err" $NV
s=$(date +%s.%N); "$B/test_zlib_asan" gen $SEED "$N" "$T/vectors_asan.bin" > "$L/zlib_gen_asan.out" 2> "$L/zlib_gen_asan.err"; r=$?
"$B/test_zlib_asan" check "$V" > "$L/zlib_check_asan.out" 2>> "$L/zlib_gen_asan.err"; r2=$?; e=$(date +%s.%N)
cat "$L/zlib_gen_asan.out" "$L/zlib_check_asan.out"; echo "wall $(echo "$e - $s" | bc) s"
chk zlib_gen_asan $r "$L/zlib_gen_asan.out" "$L/zlib_gen_asan.err" $NV; chk zlib_check_asan $r2 "$L/zlib_check_asan.out" "$L/zlib_gen_asan.err" $NV
cmp -s "$V" "$T/vectors_asan.bin" && pass "the ASan build writes the same test set byte for byte" || fail "ASan test set differs"
na=$(grep -c -E "ERROR: AddressSanitizer|runtime error:|LeakSanitizer" "$L/zlib_gen_asan.err")
echo "ASan/UBSan/LSan reports: $na (stderr bytes $(wc -c < "$L/zlib_gen_asan.err"))"
[ "$na" = 0 ] && [ ! -s "$L/zlib_gen_asan.err" ] && pass "ASan+UBSan+LSan: 0 errors, stderr empty" || { head -40 "$L/zlib_gen_asan.err"; fail "sanitizer errors"; }
s=$(date +%s.%N); "${VG[@]}" "$B/test_zlib_vg" check "$V" > "$L/zlib_check_valgrind.out" 2> "$L/zlib_check_valgrind.err"; r=$?; e=$(date +%s.%N)
cat "$L/zlib_check_valgrind.out"; echo "wall $(echo "$e - $s" | bc) s"; chk zlib_check_valgrind $r "$L/zlib_check_valgrind.out" "$L/zlib_check_valgrind.err" $NV
grep -E "ERROR SUMMARY|in use at exit|total heap usage|All heap blocks" "$L/zlib_check_valgrind.err"
grep -q "ERROR SUMMARY: 0 errors from 0 contexts" "$L/zlib_check_valgrind.err" && grep -q "All heap blocks were freed" "$L/zlib_check_valgrind.err" && pass "valgrind: 0 errors, no leaks" || fail "valgrind errors"

# ---------- 7. tool liveness ----------
echo; echo "== 7. the sanitizers are live on this setup: bad C MUST be caught"
build tc_asan "${SAN[@]}" "${XI[@]}" "$X/out/CRC32_Low.c" "$H/tool_controls.c" >/dev/null && build tc_vg -O1 -g "${XI[@]}" "$X/out/CRC32_Low.c" "$H/tool_controls.c" > /dev/null || fail "tool_controls build"
"$B/tc_asan" overread > "$L/toolctl_overread_asan.out" 2> "$L/toolctl_overread_asan.err"; r=$?
echo "7a crc32_update called with len 65 on a 64-byte allocation (breaks the proved precondition length buf == len), ASan: rc=$r"
grep -E "ERROR: AddressSanitizer|READ of size|#[0-1] " "$L/toolctl_overread_asan.err" | head -3
[ $r -ne 0 ] && grep -q "heap-buffer-overflow" "$L/toolctl_overread_asan.err" && pass "ASan catches the out-of-precondition read" || fail "ASan missed 7a"
"${VG[@]}" "$B/tc_vg" overread > "$L/toolctl_overread_valgrind.out" 2> "$L/toolctl_overread_valgrind.err"; r=$?
echo "7b same under valgrind: rc=$r"; grep -E "Invalid read|ERROR SUMMARY" "$L/toolctl_overread_valgrind.err"
[ $r -eq 99 ] && grep -q "Invalid read of size 1" "$L/toolctl_overread_valgrind.err" && pass "valgrind catches it (rc 99)" || fail "valgrind missed 7b"
"$B/tc_asan" heaptable > "$L/toolctl_heaptable_asan.out" 2> "$L/toolctl_heaptable_asan.err"; r=$?
"${VG[@]}" "$B/tc_vg" heaptable > "$L/toolctl_heaptable_valgrind.out" 2> "$L/toolctl_heaptable_valgrind.err"; r2=$?
echo "7c proved C, table in an exact 256-word heap block, 4 KiB input: ASan rc=$r ($(cat "$L/toolctl_heaptable_asan.out")), valgrind rc=$r2 ($(grep -o 'ERROR SUMMARY: [0-9]* errors' "$L/toolctl_heaptable_valgrind.err"))"
[ $r -eq 0 ] && [ ! -s "$L/toolctl_heaptable_asan.err" ] && [ $r2 -eq 0 ] && pass "the proved C is clean in the heap-table setup (control for 7d)" || fail "7c"
M=$T/mut; mkdir -p "$M"; cp "$X/out/CRC32_Low.h" "$M/"
old='    uint32_t idx = (c ^ (uint32_t)b) & 0xFFU;'; new='    uint32_t idx = (c ^ (uint32_t)b) & 0x1FFU;'
[ "$(grep -c -F -x "$old" "$X/out/CRC32_Low.c")" = 1 ] || fail "mutant anchor not found once in CRC32_Low.c"
python3 -c "import sys;s=open(sys.argv[1]).read();open(sys.argv[2],'w').write(s.replace(sys.argv[3],sys.argv[4],1))" "$X/out/CRC32_Low.c" "$M/CRC32_Low.c" "$old" "$new"
echo "7d mutant of the EXTRACTED C (the index mask the proof forces, widened: 0x1FF instead of 0xFF):"; diff "$X/out/CRC32_Low.c" "$M/CRC32_Low.c"
gcc "${CW[@]}" "${SAN[@]}" -I "$M" "${INC[@]}" "$M/CRC32_Low.c" "$H/tool_controls.c" -o "$B/tcm_asan" > "$L/gcc_mut.log" 2>&1 && gcc "${CW[@]}" -O1 -g -I "$M" "${INC[@]}" "$M/CRC32_Low.c" "$H/tool_controls.c" -o "$B/tcm_vg" >> "$L/gcc_mut.log" 2>&1 && gcc "${CW[@]}" "${SAN[@]}" -I "$M" "${INC[@]}" "$M/CRC32_Low.c" "$H/test_zlib.c" -lz -o "$B/test_zlib_mut" >> "$L/gcc_mut.log" 2>&1 || fail "mutant build"
"$B/tcm_asan" heaptable > "$L/toolctl_mutant_asan.out" 2> "$L/toolctl_mutant_asan.err"; r=$?
echo "mutant, heap table, ASan: rc=$r"; grep -E "ERROR: AddressSanitizer|READ of size|#[0-1] " "$L/toolctl_mutant_asan.err" | head -3
[ $r -ne 0 ] && grep -q "heap-buffer-overflow" "$L/toolctl_mutant_asan.err" && pass "ASan catches the mutant's out-of-bounds table read" || fail "ASan missed the mutant"
"${VG[@]}" "$B/tcm_vg" heaptable > "$L/toolctl_mutant_valgrind.out" 2> "$L/toolctl_mutant_valgrind.err"; r=$?
echo "mutant, heap table, valgrind: rc=$r"; grep -E "Invalid read|ERROR SUMMARY" "$L/toolctl_mutant_valgrind.err" | head -3
[ $r -eq 99 ] && grep -q "Invalid read of size 4" "$L/toolctl_mutant_valgrind.err" && pass "valgrind catches the mutant (rc 99)" || fail "valgrind missed the mutant"
"$B/test_zlib_mut" check "$V" > "$L/zlib_check_mutant.out" 2> "$L/zlib_check_mutant.err"; r=$?
echo "mutant through the bar-3 harness (ASan; the first call is the one-shot, table on its stack): rc=$r"; grep -E "ERROR: AddressSanitizer|READ of size|MISMATCH" "$L/zlib_check_mutant.err" | head -3
[ $r -ne 0 ] && grep -q -E "(global|stack|heap)-buffer-overflow|MISMATCH" "$L/zlib_check_mutant.err" && pass "the bar-3 harness under ASan fails on the mutant" || fail "bar-3 harness passed the mutant"

# ---------- 8. Lean cross-check ----------
echo; echo "== 8. Lean cross-check: VP-L3's Png.crc32 (verbatim copy, lean/CrcX/Crc.lean) on the same test set"
LP=$T/lean; mkdir -p "$LP"; ( cd "$D/lean" && cp -r CrcX CrcX.lean Main.lean Axioms.lean lakefile.lean lean-toolchain "$LP/" )
cat "$LP/lean-toolchain"
s=$(date +%s.%N); ( cd "$LP" && timeout 900 lake build ) > "$L/lean_build.log" 2>&1; r=$?; e=$(date +%s.%N)
echo "clean lake build (copy in $LP): rc=$r, wall $(echo "$e - $s" | bc) s"; grep -E "Built|error|warning|sorry" "$L/lean_build.log"
[ $r -eq 0 ] && ! grep -q -i -E "error|warning|sorry" "$L/lean_build.log" && pass "Lean project builds clean, no warnings" || { cat "$L/lean_build.log"; fail "lean build"; }
"$LP/.lake/build/bin/crccheck" "$V" > "$L/lean_check.out" 2> "$L/lean_check.err"; r=$?
cat "$L/lean_check.out" "$L/lean_check.err"
[ $r -eq 0 ] && grep -q "^mismatches vs zlib: 0$" "$L/lean_check.out" && grep -q -E ": $NV of $NV vectors, .* file fully read: true" "$L/lean_check.out" && pass "Lean Png.crc32 = zlib on all $NV vectors" || fail "Lean cross-check"
grep -q "vector 0 (len 9): Lean CBF43926, zlib CBF43926" "$L/lean_check.out" && grep -q "vector 1 (len 0): Lean 00000000, zlib 00000000" "$L/lean_check.out" && pass "Lean check value CBF43926 and empty 00000000" || fail "Lean check value"
s=$(date +%s.%N); ( cd "$LP" && timeout 600 lake env lean -M 2800 Axioms.lean ) > "$L/lean_axioms.log" 2>&1; r=$?; e=$(date +%s.%N)
echo "lake env lean Axioms.lean (the two decide +kernel proofs + #print axioms): rc=$r, wall $(echo "$e - $s" | bc) s"
cat "$L/lean_axioms.log"
na=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$L/lean_axioms.log")
[ $r -eq 0 ] && [ "$na" = 6 ] && ! grep -q -E "sorryAx|error|warning" "$L/lean_axioms.log" && pass "6 Lean declarations (4 CRC defs, kernel-checked check value and empty value) on std-3 axioms, no sorryAx" || fail "Lean axioms"

# ---------- 9. negative controls ----------
echo; echo "== 9. negative controls (controls/make_controls.py): edited copies of the F* sources, each MUST be rejected"
NC=$T/nc; python3 "$D/controls/make_controls.py" "$SRC" "$NC" || fail "make_controls.py"
mkdir -p "$L/controls"; cp "$NC/controls.tsv" "$L/controls/controls.tsv"
tail -n +2 "$NC/controls.tsv" | while IFS=$'\t' read -r name base kind eline xline blamed etext what; do echo "$name|$kind|$xline|$blamed|$etext|$what"; done > "$T/nc.list"
while IFS='|' read -r name kind xline blamed etext what; do
  ( cd "$NC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" --include "$SRC" $name.fst ) > "$L/controls/$name.log" 2>&1; rc=$?
  cp "$NC/$name.fst" "$L/controls/$name.fst"
  if [ "$blamed" = error ]; then at=$(grep -c -E "^\* Error 19 at $name\.fst\($xline," "$L/controls/$name.log")
  else at=$(grep -A6 -E "^\* Error 19 at $name\.fst" "$L/controls/$name.log" | grep -c -E "See also $name\.fst\($xline,"); fi
  tx=$(grep -c -F "$etext" "$L/controls/$name.log"); dis=$(grep -c "All verification conditions discharged" "$L/controls/$name.log")
  e335=$(grep -c "Error 335" "$L/controls/$name.log")
  echo "$name [$kind] $what"
  echo "   rc=$rc; Error 19 blamed on line $xline ($blamed): $at; '$etext': $tx; discharged banners: $dis; Error 335: $e335"
  grep -E "^\* Error|See also $name" "$L/controls/$name.log" | head -4 | sed 's/^/   /'
  [ $rc -ne 0 ] && [ "$at" -ge 1 ] && [ "$tx" -ge 1 ] && [ "$dis" = 0 ] && [ "$e335" = 0 ] && pass "$name rejected as expected" || fail "$name"
done < "$T/nc.list"
echo "controls run: $(wc -l < "$T/nc.list")"

# ---------- 10. tamper self-test ----------
echo; echo "== 10. tamper self-test of the clean-log gates (copies only; full output in tamper_selftest.log)"
{
echo "== tamper self-test $(date -Is): a planted admit and a planted assume in F* COPIES, and a planted sorry in a Lean COPY, must be caught"
TT=$T/tamper; mkdir -p "$TT"
sed 's/^module CRC32.Low$/module TamperA/' "$SRC/CRC32.Low.fst" > "$TT/TamperA.fst"; printf '\nlet planted_false () : Lemma (1 == 2) = admit ()\n' >> "$TT/TamperA.fst"
sed 's/^module CRC32.Spec$/module TamperB/' "$SRC/CRC32.Spec.fst" > "$TT/TamperB.fst"; printf '\nlet planted_assume () : Lemma (1 == 2) = assume (1 == 2)\n' >> "$TT/TamperB.fst"
for m in TamperA TamperB; do
  ns=$(grep -c -E "$pat" "$TT/$m.fst")
  ( cd "$TT" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" --include "$SRC" $m.fst ) > "$L/tamper_$m.log" 2>&1; trc=$?
  e335=$(grep -c "Error 335" "$L/tamper_$m.log")
  echo "$m: scan hits=$ns; F* rc=$trc; Error 335 lines=$e335"; grep -E "^\* Error" "$L/tamper_$m.log" | head -2
  [ "$ns" -ge 1 ] && echo "PASS: scan catches $m" || echo "FAIL: scan missed $m"
  [ $trc -ne 0 ] && [ "$e335" -ge 1 ] && echo "PASS: F* --report_assumes error rejects $m" || echo "FAIL: F* accepted $m"
done
( cd "$TT" && $FS --z3version $PIN_Z3_VER --cache_dir "$C" --include "$K" --include "$SRC" TamperA.fst ) > "$L/tamper_noreport.log" 2>&1; nrc=$?
echo "TamperA WITHOUT --report_assumes: rc=$nrc, discharged banners=$(grep -c 'All verification conditions discharged' "$L/tamper_noreport.log") (why the flag is set)"
( cd "$NC" && $FS "${FLAGS[@]}" --cache_dir "$C" --include "$K" --include "$SRC" --admit_smt_queries true NC_IDX_MASK.fst ) > "$L/tamper_admitsmt.log" 2>&1; arc=$?
e335=$(grep -c "Every use of this option triggers an error: admit_smt_queries" "$L/tamper_admitsmt.log")
echo "NC_IDX_MASK with --admit_smt_queries true AND --report_assumes error: rc=$arc, option-refused lines=$e335"
[ $arc -ne 0 ] && [ "$e335" -ge 1 ] && echo "PASS: --report_assumes error refuses --admit_smt_queries" || echo "FAIL: --admit_smt_queries not refused"
printf 'import CrcX\ntheorem planted_lean : Png.crc32 ByteArray.empty 0 0 = 1 := by sorry\n#print axioms planted_lean\n' > "$LP/TamperL.lean"
ns=$(grep -c -E "$lpat" "$LP/TamperL.lean")
( cd "$LP" && timeout 600 lake env lean -M 2800 TamperL.lean ) > "$L/tamper_lean.log" 2>&1; lrc=$?
cat "$L/tamper_lean.log"
echo "TamperL.lean: scan hits=$ns; lean rc=$lrc; sorryAx in axioms: $(grep -c sorryAx "$L/tamper_lean.log"); 'declaration uses' warning: $(grep -c "declaration uses" "$L/tamper_lean.log")"
[ "$ns" -ge 1 ] && echo "PASS: Lean scan catches the planted sorry" || echo "FAIL: Lean scan missed it"
grep -q "sorryAx" "$L/tamper_lean.log" && echo "PASS: #print axioms shows sorryAx for the planted theorem" || echo "FAIL: sorryAx not shown"
} > "$L/tamper_selftest.log" 2>&1
tp=$(grep -c '^PASS' "$L/tamper_selftest.log"); tf=$(grep -c '^FAIL' "$L/tamper_selftest.log")
echo "tamper self-test checks: $tp passed, $tf failed (tamper_selftest.log)"
[ "$tp" = 7 ] && [ "$tf" = 0 ] && pass "tamper self-test: the gates catch each planted construct" || fail "tamper self-test"

# ---------- 11. speed ----------
echo; echo "== 11. speed (CPU $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //'), load $(cut -d' ' -f1-3 /proc/loadavg))"
"$B/test_zlib" bench 256 5 | tee "$L/bench_c.out"
grep -q "equal" "$L/bench_c.out" && pass "C bench ran, extracted C = zlib on 256 MiB" || fail "C bench"
"$LP/.lake/build/bin/crccheck" --bench 64 5 | tee "$L/bench_lean.out"
grep -q "MB/s" "$L/bench_lean.out" && pass "Lean bench ran" || fail "Lean bench"

# ---------- 12. hashes ----------
echo; echo "== 12. sha256 of the delivered sources and outputs"
( cd "$D" && sha256sum src/*.fst src/*.fsti out/CRC32_Low.c out/CRC32_Low.h harness/*.c controls/make_controls.py lean/CrcX/Crc.lean lean/CrcX.lean lean/Main.lean lean/Axioms.lean lean/lakefile.lean lean/lean-toolchain run_all.sh compare_runs.sh 2>/dev/null )
rm -rf "$T"
echo; echo "== end $(date -Is)"
if [ $fails -eq 0 ]; then echo "ALL: PASS"; exit 0; else echo "ALL: FAIL ($fails)"; exit 1; fi
