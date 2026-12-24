#!/bin/bash
# VP-L1 bar 1: pure-Lean sha256sum-lean vs GNU coreutils sha256sum, byte for byte.
# (a) every NIST CAVP SHA-256 byte vector: ShortMsg (65) + LongMsg (64) + all 100,000 Monte inner
#     messages, each as a file; also checks the rsp MDs. (b) 24 named files incl. boundaries and
#     a >100 MB file. (c) stdin, escaped names, missing file, directory, permission-denied file. (d) tamper controls.
# On another host set VPL1_NIST_DIR (unpacked shabytetestvectors) and VPL1_EXTRA_FILES (any 3 existing files).
set -u; T=$(cd "$(dirname "$0")" && pwd); P=$T/../sha256lean; B=$P/.lake/build/bin/sha256sum-lean; fail=0
V=${VPL1_NIST_DIR:-/home/openclaw/.local/opt/nist-shavs/x/shabytetestvectors}; W=$HOME/.cache/vpl1-work; D=$HOME/.cache/vpl1-files
echo "== $(date -Is) host $(hostname); $(sha256sum --version | head -1); $(cd $P && $HOME/.elan/bin/lean --version 2>&1)"
echo "binary: $B sha256 $(sha256sum < $B | cut -c1-64)"
sha256sum $V/SHA256ShortMsg.rsp $V/SHA256LongMsg.rsp $V/SHA256Monte.rsp
echo "== (a) NIST vectors as files"
rm -rf $W; python3 -I $T/nist_gen.py gen $V $W/nist || fail=1
find $W/nist -name '*.bin' | LC_ALL=C sort > $W/list.txt; echo "message files: $(wc -l < $W/list.txt)"
xargs -a $W/list.txt -d '\n' -n 4000 $B > $W/lean_nist.txt; r1=$?
xargs -a $W/list.txt -d '\n' -n 4000 sha256sum > $W/core_nist.txt; r2=$?
echo "lean rc=$r1 coreutils rc=$r2 lines $(wc -l < $W/lean_nist.txt) / $(wc -l < $W/core_nist.txt)"
if cmp $W/lean_nist.txt $W/core_nist.txt; then echo "NIST BYTE-IDENTICAL: yes ($(sha256sum < $W/lean_nist.txt | cut -c1-16) both)"; else echo "NIST BYTE-IDENTICAL: NO"; diff $W/lean_nist.txt $W/core_nist.txt | head; fail=1; fi
python3 -I $T/nist_gen.py check $W/nist/expected.txt $W/lean_nist.txt || fail=1
[ $r1 -eq 0 ] && [ $r2 -eq 0 ] && [ $(wc -l < $W/lean_nist.txt) -eq $(wc -l < $W/list.txt) ] || fail=1
echo "== (b) named files"
mkdir -p $D
for n in 0 1 3 55 56 57 63 64 65 119 120 127 128 1000; do head -c $n /dev/urandom > $D/b_${n}bytes; done
: > $D/b_0bytes
head -c 1048575 /dev/urandom > $D/c_1MiB_minus1; head -c 1048576 /dev/urandom > $D/c_1MiB; head -c 1048577 /dev/urandom > $D/c_1MiB_plus1
head -c $((2*1048576+63)) /dev/urandom > $D/c_2MiB_plus63
head -c 1000000 /dev/zero > $D/d_1e6_zero_bytes
yes "The quick brown fox jumps over the lazy dog" 2>/dev/null | head -c 5000000 > $D/d_text_5MB 2>/dev/null
[ -f $D/f_big_100MiB_plus3 ] && [ $(stat -c %s $D/f_big_100MiB_plus3) -eq 104857603 ] || head -c 104857603 /dev/urandom > $D/f_big_100MiB_plus3
EXTRA=${VPL1_EXTRA_FILES:-/etc/os-release /usr/lib/x86_64-linux-gnu/libc.so.6 /home/openclaw/.local/opt/fstar-dl/fstar-v2026.11.29-Linux-x86_64.tar.gz}
FILES="$(ls $D/b_* $D/c_* $D/d_* | LC_ALL=C sort) $D/f_big_100MiB_plus3 $EXTRA"
nf=0; for f in $FILES; do nf=$((nf+1)); printf "%3d %12d  %s\n" $nf $(stat -L -c %s $f) $f; done
$B $FILES > $W/lean_files.txt; r1=$?; sha256sum $FILES > $W/core_files.txt; r2=$?
cat $W/lean_files.txt
echo "lean rc=$r1 coreutils rc=$r2 lines $(wc -l < $W/lean_files.txt) / $(wc -l < $W/core_files.txt) (files: $nf)"
if cmp $W/lean_files.txt $W/core_files.txt; then echo "FILES BYTE-IDENTICAL: yes ($(sha256sum < $W/lean_files.txt | cut -c1-16) both)"; else echo "FILES BYTE-IDENTICAL: NO"; diff $W/lean_files.txt $W/core_files.txt; fail=1; fi
[ $r1 -eq 0 ] && [ $r2 -eq 0 ] && [ $nf -ge 20 ] || fail=1
echo "== (c) stdin, '-', escaped names, missing file, directory, permission-denied file (stdout byte-compare + exit status)"
cp $D/b_55bytes $W/noperm.bin; chmod 000 $W/noperm.bin
cp $D/b_55bytes "$W/name with\\backslash"; cp $D/b_56bytes "$W/name with
newline"; cp $D/b_64bytes "$W/plain name with spaces"
for mode in stdin dash names missing directory noperm; do
  if [ $mode = noperm ] && [ $(id -u) -eq 0 ]; then echo "noperm: SKIPPED (running as root, which can read a mode-000 file)"; continue; fi
  case $mode in
    stdin) $B < $D/c_1MiB_plus1 > $W/l.txt; r1=$?; sha256sum < $D/c_1MiB_plus1 > $W/c.txt; r2=$?;;
    dash) cat $D/b_119bytes | $B - > $W/l.txt; r1=$?; cat $D/b_119bytes | sha256sum - > $W/c.txt; r2=$?;;
    names) $B "$W/name with\\backslash" "$W/name with
newline" "$W/plain name with spaces" > $W/l.txt; r1=$?; sha256sum "$W/name with\\backslash" "$W/name with
newline" "$W/plain name with spaces" > $W/c.txt; r2=$?;;
    missing) $B $D/b_1bytes $W/does_not_exist $D/b_3bytes > $W/l.txt 2>$W/l.err; r1=$?; sha256sum $D/b_1bytes $W/does_not_exist $D/b_3bytes > $W/c.txt 2>$W/c.err; r2=$?;;
    noperm) $B $D/b_1bytes $W/noperm.bin $D/b_3bytes > $W/l.txt 2>$W/l.err; r1=$?; sha256sum $D/b_1bytes $W/noperm.bin $D/b_3bytes > $W/c.txt 2>$W/c.err; r2=$?;;
    directory) $B /etc $D/b_1bytes > $W/l.txt 2>$W/l.err; r1=$?; sha256sum /etc $D/b_1bytes > $W/c.txt 2>$W/c.err; r2=$?;;
  esac
  if cmp -s $W/l.txt $W/c.txt && [ $r1 -eq $r2 ]; then echo "$mode: stdout identical, rc $r1 = $r2"; else echo "$mode: MISMATCH rc $r1/$r2"; diff $W/l.txt $W/c.txt; fail=1; fi
  [ $mode = names ] && cat -A $W/l.txt | sed 's/^/   /'
  [ $mode = missing -o $mode = directory -o $mode = noperm ] && echo "   stderr lean: $(cat $W/l.err | tr '\n' ' ')| coreutils: $(cat $W/c.err) (stderr wording differs; NOT CLAIMED)"
done
echo "== (d) tamper controls: the comparisons can fail"
python3 -I - $W/nist/expected.txt $W/exp_tamper.txt $W/core_files.txt $W/core_files_t.txt <<'PY'
import sys
def flip(src, dst, line):  # flip the first hex digit of one line: 0<->1, others -> 0
    L = open(src).read().split('\n'); c = L[line][0]; L[line] = ('1' if c == '0' else '0') + L[line][1:]
    open(dst, 'w').write('\n'.join(L))
    a = open(src).read().split('\n'); b = open(dst).read().split('\n')
    print(f'{dst}: lines differing from {src}: {sum(x != y for x, y in zip(a, b))}')
flip(sys.argv[1], sys.argv[2], 0); flip(sys.argv[3], sys.argv[4], 4)
PY
python3 -I $T/nist_gen.py check $W/exp_tamper.txt $W/lean_nist.txt; trc=$?
[ $trc -ne 0 ] && echo "rsp tamper caught: yes" || { echo "rsp tamper caught: NO"; fail=1; }
cmp -s $W/lean_files.txt $W/core_files_t.txt && { echo "file-list tamper caught: NO"; fail=1; } || echo "file-list tamper caught: yes (one flipped hex digit in line 5 makes cmp fail)"
echo "== VERDICT bar1: $([ $fail -eq 0 ] && echo PASS || echo FAIL)"
rm -rf $W/nist   # 100,129 small files; regenerated on every run
exit $fail
