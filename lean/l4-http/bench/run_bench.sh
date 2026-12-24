#!/bin/bash
# Speed (bar 6): one core (taskset -c 5), rounds interleaved with rotated order, medians in summarize.py.
cd "$(dirname "$0")"
L=../http/.lake/build/bin/httpparse; C=../logs/conf/inputs.hex; B=big.hex; R=${ROUNDS:-7}
echo "# $(date -Is) host=$(hostname) load=$(cut -d' ' -f1-3 /proc/loadavg) cpu=$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
echo "# lean_sha=$(sha256sum $L | cut -c1-16) http_parser_sha=$(sha256sum bench_http_parser | cut -c1-16) llhttp_sha=$(sha256sum bench_llhttp | cut -c1-16)"
for r in $(seq 1 $R); do
  order=("lean" "hp" "ll"); rot=$(( r % 3 )); order=("${order[@]:$rot}" "${order[@]:0:$rot}")
  for who in "${order[@]}"; do
    case $who in
      lean) echo "corpus lean round=$r $(taskset -c 5 $L bench $C 2000)"; echo "big lean round=$r $(taskset -c 5 $L bench $B 20)";;
      hp)   echo "corpus http_parser round=$r $(taskset -c 5 ./bench_http_parser $C 20000)"; echo "big http_parser round=$r $(taskset -c 5 ./bench_http_parser $B 20000)";;
      ll)   echo "corpus llhttp round=$r $(taskset -c 5 ./bench_llhttp $C 40000)"; echo "big llhttp round=$r $(taskset -c 5 ./bench_llhttp $B 20000)";;
    esac
  done
done
