#!/bin/bash
# VP-L4 gate of record: clean build, axioms, negative-control files, conformance, negative inputs,
# runtime round trip. Every Lean step runs capped (tests/lc.sh: systemd unit, MemoryMax=3G).
set -u
cd "$(dirname "$0")/.."
T=$PWD; L=logs
rm -rf http/.lake/build
tests/lc.sh lake build > $L/build.log 2>&1; echo "build rc=$?" >> $L/build.log; tail -2 $L/build.log
tests/lc.sh lake env lean Http/Axioms.lean > $L/axioms.log 2>&1; echo "rc=$?" >> $L/axioms.log
echo "axioms lines=$(grep -c "depends on axioms\|does not depend" $L/axioms.log) nonstd=$(grep 'depends on axioms' $L/axioms.log | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | grep -v -x -e propext -e Classical.choice -e Quot.sound | wc -l)"
for n in NegNoWF NegSpaceTarget Tamper; do tests/lc.sh lake env lean neg/$n.lean > $L/neg-$n.log 2>&1; echo "rc=$?" >> $L/neg-$n.log; echo "neg $n $(tail -1 $L/neg-$n.log)"; done
B=http/.lake/build/bin/httpparse
echo "binary sha256=$(sha256sum $B | cut -d' ' -f1)" | tee $L/binary.sha256
python3 tests/conformance.py $B $L/conf > /dev/null; echo "conformance rc=$?"; grep -E "^TOTAL|^expected-" $L/conf/summary.txt
python3 tests/categorize.py $L/conf > /dev/null; echo "categorize rc=$?"
python3 tests/negative_inputs.py $B $L/neg-inputs > /dev/null; echo "negative_inputs rc=$?"; tail -1 $L/neg-inputs/negative_inputs.txt
$B roundtrip $L/conf/inputs.hex | tee $L/runtime_roundtrip.txt
