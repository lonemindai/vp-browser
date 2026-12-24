#!/bin/bash
# Bar 4 benchmark: insert + lookup of N keys, Lean VRB vs C++ std::map (-O2) vs Lean Std.TreeMap (context row), same machine.
# Method: pinned to one core (taskset -c $CORE), 1 warm-up round + R timed rounds, implementations interleaved
# inside each round (vrb, cpp, std order rotated per round), medians per phase. Timers: IO.monoNanosNow / steady_clock,
# around each phase only (key generation outside the timed region).
set -u; T=$(cd "$(dirname "$0")" && pwd); D=$T/..; V=$D/rbtree/.lake/build/bin/rb-bench; C=$D/bench/map_bench; L=$D/logs
CORE=${CORE:-3}; out=$L/bench_raw.txt; : > $out
{
echo "== $(date -Is) host $(hostname) kernel $(uname -r)"
grep -m1 'model name' /proc/cpuinfo; echo "cores: $(nproc)"; free -m | sed -n 2p
echo "g++: $(g++ --version | head -1)   flags: -O2 -std=c++17"; echo "lean: $(PATH=$HOME/.elan/bin:$PATH lean --version)   leanc flags: -O3 (lakefile moreLeancArgs) + Lean defaults"
echo "rb-bench sha256 $(sha256sum $V | cut -c1-64)"; echo "map_bench sha256 $(sha256sum $C | cut -c1-64)"
echo "core pinned: $CORE   load: $(cat /proc/loadavg)"
} > $L/bench_env.txt
run() { # tag N rounds
  local tag=$1 n=$2 R=$3
  for r in $(seq 0 $R); do
    case $((r % 3)) in 0) order="vrb cpp std";; 1) order="cpp std vrb";; 2) order="std vrb cpp";; esac
    for i in $order; do
      case $i in vrb) line=$(taskset -c $CORE $V vrb $n);; cpp) line=$(taskset -c $CORE $C $n);; std) line=$(taskset -c $CORE $V std $n);; esac
      echo "tag=$tag round=$r $( [ $r -eq 0 ] && echo warmup=1 || echo warmup=0 ) $line" >> $out
    done
  done
}
run N1M 1000000 ${R1:-9}
run N10M 10000000 ${R2:-3}
echo "load after: $(cat /proc/loadavg)" >> $L/bench_env.txt
python3 $T/bench_summary.py $out > $L/bench_summary.txt; cat $L/bench_summary.txt
