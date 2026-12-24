#!/bin/bash
# Bar 6: builds the two C baselines exactly as benchmarked (gcc 13.3.0, -O3, no -march), into a temp dir,
# and checks the result is bit-identical to the binaries run by run_bench.sh (sha prefixes in logs/bench.log:2).
set -u; cd "$(dirname "$0")"; T=$(mktemp -d); HP=../sources/http-parser; LL=../sources/llhttp-release
gcc -O3 -I$HP -o $T/bench_http_parser bench_http_parser.c $HP/http_parser.c
gcc -O3 -I$LL/include -o $T/bench_llhttp bench_llhttp.c $LL/src/llhttp.c $LL/src/api.c $LL/src/http.c
echo "gcc: $(gcc --version | head -1)"
echo "llhttp version: $(grep -h 'define LLHTTP_VERSION_\(MAJOR\|MINOR\|PATCH\)' $LL/include/llhttp.h | awk '{print $3}' | paste -sd.)"
for b in bench_http_parser bench_llhttp; do
  r=$(sha256sum $T/$b | cut -c1-16); d=$(sha256sum $b | cut -c1-16)
  echo "$b rebuilt_sha=$r benchmarked_sha=$d $([ "$r" = "$d" ] && echo IDENTICAL || echo DIFFERENT)"
done
