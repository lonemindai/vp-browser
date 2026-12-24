#!/bin/bash
# VP-L1 bar 3: throughput of pure-Lean sha256sum-lean vs coreutils sha256sum on the >100 MB file.
# Method: file in page cache (read once first); each tool pinned to the same CPU (taskset -c 5);
# 1 warm-up + 9 timed runs per configuration, interleaved round-robin; wall time from bash `time`
# (real) plus user+sys; median reported; throughput = bytes / median wall (MB = 10^6 bytes).
# Each run's hash is checked equal to coreutils'.
set -u; T=$(cd "$(dirname "$0")" && pwd); B=$T/../sha256lean/.lake/build/bin/sha256sum-lean
F=$HOME/.cache/vpl1-files/f_big_100MiB_plus3; SZ=$(stat -c %s $F); OUT=${BAR3_TSV:-$T/../logs/bar3_runs.tsv}; N=9
echo "== $(date -Is) $(hostname) $(nproc) cpus; $(grep -m1 'model name' /proc/cpuinfo); sha_ni flag: $(grep -c -m1 sha_ni /proc/cpuinfo)"
echo "file $F size $SZ bytes; binary sha256 $(sha256sum < $B | cut -c1-64); $(sha256sum --version | head -1); $(openssl version 2>/dev/null)"
echo "load before: $(cut -d' ' -f1-3 /proc/loadavg)"; cat $F > /dev/null
REF=$(env -u OPENSSL_ia32cap sha256sum < $F | cut -c1-64)
declare -A CMD=( [lean]="$B" [coreutils]="env -u OPENSSL_ia32cap sha256sum" [coreutils_noSHAext]="env OPENSSL_ia32cap=:~0x20000000 sha256sum" [coreutils_allcaps0]="env OPENSSL_ia32cap=0:0 sha256sum" )
ORDER="coreutils lean coreutils_noSHAext coreutils_allcaps0"
printf "config\trun\treal_s\tuser_s\tsys_s\thash_ok\n" > $OUT; TIMEFORMAT='%R %U %S'; bad=0
for r in $(seq 0 $N); do for c in $ORDER; do
  t=$( { time taskset -c 5 ${CMD[$c]} $F > /tmp/vpl1_h.$$ ; } 2>&1 ); h=$(cut -c1-64 /tmp/vpl1_h.$$)
  ok=$([ "$h" = "$REF" ] && echo 1 || echo 0); [ $ok = 1 ] || bad=1
  [ $r -gt 0 ] && printf "%s\t%d\t%s\t%s\t%s\t%s\n" $c $r $(echo $t) $ok >> $OUT
done; done; rm -f /tmp/vpl1_h.$$
echo "load after: $(cut -d' ' -f1-3 /proc/loadavg)"
python3 -I - $OUT $SZ <<'PY'
import sys, statistics as st
rows=[l.split('\t') for l in open(sys.argv[1]).read().splitlines()[1:]]; sz=int(sys.argv[2]); R={}
for c,r,re,us,sy,ok in rows: R.setdefault(c,[]).append((float(re),float(us)+float(sy),ok))
print(f"{'config':22s} {'n':>2s} {'median wall s':>13s} {'min':>7s} {'max':>7s} {'median cpu s':>12s} {'MB/s (wall)':>11s}")
med={}
for c,v in R.items():
    w=[x[0] for x in v]; cpu=[x[1] for x in v]; med[c]=st.median(w)
    print(f"{c:22s} {len(v):2d} {st.median(w):13.3f} {min(w):7.3f} {max(w):7.3f} {st.median(cpu):12.3f} {sz/1e6/st.median(w):11.1f}")
    assert all(x[2]=='1' for x in v), c
for c in med:
    if c!='lean': print(f"ratio lean / {c}: {med['lean']/med[c]:.2f}x slower (median wall)")
PY
echo "hash check every run: $([ $bad = 0 ] && echo all equal to coreutils || echo MISMATCH)"
echo "== VERDICT bar3: $([ $bad = 0 ] && echo MEASURED || echo FAIL)"; exit $bad
