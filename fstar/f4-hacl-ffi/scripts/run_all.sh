#!/bin/bash
# VP-F4 full rerun: clean Lake build, NIST + RFC vectors through Lean FFI, 3-way cross-check, valgrind, ASan.
# Usage: scripts/run_all.sh OUTDIR. Exit 0 only if every step passes; the verdict line names failing steps.
set -u; T=$(cd "$(dirname "$0")/.." && pwd); O=${1:?outdir}; mkdir -p "$O"
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin; export PATH=$TC:$PATH
V=/home/openclaw/.local/opt/nist-shavs/x/shabytetestvectors; H=/home/openclaw/.local/opt/hacl-star/dist
R=$T/evidence/rfc8439_vectors.txt; B=$T/haclffi/.lake/build/bin/haclffi; bad=""
echo "== $(date -Is) run_all hacl-star $(git -C /home/openclaw/.local/opt/hacl-star rev-parse HEAD)"
(cd $T/haclffi && rm -rf .lake && lake build) > $O/build.log 2>&1 || bad="$bad build"; echo "build rc: $([ -z "$bad" ] && echo 0 || echo FAIL)"
$B nist $V > $O/nist.log 2>&1 || bad="$bad nist"; tail -1 $O/nist.log
$B rfc $R > $O/rfc.log 2>&1 || bad="$bad rfc"; tail -1 $O/rfc.log
rm -rf $O/in; python3 -I $T/scripts/gen_cross.py $O/in 1200 20261206 > $O/gen.txt
$B cross $O/in/list.txt $O/ffi.txt $O/vpl1.txt > $O/cross.log 2>&1 || bad="$bad cross"
xargs -a $O/in/list.txt -d '\n' sha256sum > $O/coreutils.txt || bad="$bad coreutils"
sed -i "s|$O/in/|IN/|" $O/ffi.txt $O/vpl1.txt $O/coreutils.txt
cmp -s $O/ffi.txt $O/vpl1.txt && cmp -s $O/ffi.txt $O/coreutils.txt && [ $(wc -l < $O/ffi.txt) -eq 1200 ] || bad="$bad cross-cmp"
echo "cross: $(head -1 $O/cross.log); ffi=vpl1=coreutils over $(wc -l < $O/ffi.txt) lines: $(sha256sum < $O/ffi.txt | cut -c1-16)"; rm -rf $O/in
for m in nist rfc; do a=$V; [ $m = rfc ] && a=$R
  valgrind --error-exitcode=99 --leak-check=full --errors-for-leak-kinds=definite $B $m $a > $O/valgrind_$m.log 2>&1 || bad="$bad valgrind-$m"
  echo "valgrind $m: $(grep 'ERROR SUMMARY' $O/valgrind_$m.log | sed 's/==[0-9]*== //')"; done
INC="-I $H/gcc-compatible -I $H/karamel/include -I $H/karamel/krmllib/dist/minimal"; G=$H/gcc-compatible
gcc -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -Wall -Wextra -Werror $INC $T/asan/vec_asan.c $G/Hacl_Hash_SHA2.c $G/Hacl_AEAD_Chacha20Poly1305.c $G/Hacl_Chacha20.c $G/Hacl_MAC_Poly1305.c -o $O/vec_asan || bad="$bad asan-build"
$O/vec_asan $V $R > $O/asan.out 2> $O/asan.err || bad="$bad asan"; [ -s $O/asan.err ] && bad="$bad asan-stderr"
echo "asan: $(tail -1 $O/asan.out); stderr bytes $(wc -c < $O/asan.err)"
echo "binary sha256 $(sha256sum < $B | cut -c1-64)"
echo "VERDICT: $([ -z "$bad" ] && echo PASS || echo "FAIL:$bad")"; [ -z "$bad" ]
