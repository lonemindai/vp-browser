#!/bin/bash
# VP-L1: run bars 2 (clean build + proofs), 1 (correctness), 3 (speed) in that order; logs in ../logs/.
set -u; T=$(cd "$(dirname "$0")" && pwd); L=$T/../logs; mkdir -p $L; rc=0
$T/run_bar2.sh > $L/bar2.log 2>&1; r=$?; echo "bar2 rc=$r $(tail -1 $L/bar2.log)"; [ $r -eq 0 ] || rc=1
$T/run_bar1.sh > $L/bar1.log 2>&1; r=$?; echo "bar1 rc=$r $(tail -1 $L/bar1.log)"; [ $r -eq 0 ] || rc=1
$T/run_bar3.sh > $L/bar3.log 2>&1; r=$?; echo "bar3 rc=$r $(tail -1 $L/bar3.log)"; [ $r -eq 0 ] || rc=1
echo "ALL: $([ $rc -eq 0 ] && echo PASS || echo FAIL) $(date -Is)"; exit $rc
