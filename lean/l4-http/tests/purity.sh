#!/bin/bash
# Bar 1/3 purity receipt: no external package, imports, banned keywords (comments stripped), sizes, theorem counts.
cd "$(dirname "$0")/.."
strip='import re,sys; s=open(sys.argv[1]).read(); s=re.sub(r"/-.*?-/","",s,flags=re.S); s=re.sub(r"--.*","",s)'
echo "# purity check $(date -Is)"
echo "== lake-manifest packages (empty = no external Lean package):"; python3 -c "import json;print(json.load(open('http/lake-manifest.json'))['packages'])"
echo "== every import line in the Lean sources:"; grep -n "^import" http/Http/*.lean http/Http.lean http/Main.lean
echo "== occurrences of partial / unsafe / @[extern] / implemented_by / sorry / admit / native_decide / axiom (code, comments stripped):"
for f in http/Http/Parser.lean http/Http/Message.lean http/Http/RoundTrip.lean http/Http/Negative.lean http/Main.lean; do
  echo "$f $(python3 -c "$strip; print(len(re.findall(r'\b(partial|unsafe|implemented_by|sorry|admit|native_decide|axiom)\b|@\[extern',s)))" $f)"; done
echo "== lines of code (non-blank) per file:"; for f in http/Http/*.lean http/Main.lean; do echo "$f $(grep -cv '^\s*$' $f)"; done
echo "== theorem count per file (comments stripped):"
for f in http/Http/*.lean; do echo "$f $(python3 -c "$strip; print(len(re.findall(r'^\s*theorem\s',s,flags=re.M)))" $f)"; done
echo "== neg/ control files (not part of the library; each is expected to FAIL or to show sorryAx), same keyword count:"
for f in http/neg/*.lean; do echo "$f $(python3 -c "$strip; print(len(re.findall(r'\b(partial|unsafe|implemented_by|sorry|admit|native_decide|axiom)\b|@\[extern',s)))" $f)"; done
echo "== whole delivery: files with a sorry (comments stripped); only http/neg/Tamper.lean is expected:"
for f in http/Http/*.lean http/Http.lean http/Main.lean http/neg/*.lean; do n=$(python3 -c "$strip; print(len(re.findall(r'\bsorry\b',s)))" $f); [ "$n" != 0 ] && echo "$f sorry=$n"; done; true
