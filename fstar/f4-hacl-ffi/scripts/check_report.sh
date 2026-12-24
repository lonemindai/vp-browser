#!/usr/bin/env bash
# Bar-7 checker: REPORT has the NOT CLAIMED items, next rung, and the lessons carry the four tags.
# usage: check_report.sh REPORT.md LESSONS.md   -> rc 0 if all present, 1 otherwise
R=$1; L=$2; bad=0
for k in '## NOT CLAIMED' 'HACL\*' 'The shim' 'The C compiler' 'Lean runtime' '## Next rung' 'VP-X1'; do
  grep -q "$k" "$R" || { echo "missing in report: $k"; bad=1; }
done
for t in hacl lean ffi verification; do
  grep -E '^Tags:' "$L" | grep -qw "$t" || { echo "missing tag: $t"; bad=1; }
done
[ $bad = 0 ] && echo "report check OK" ; exit $bad
