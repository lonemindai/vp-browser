#!/bin/bash
# Tamper self-test (bar 1): in a throwaway copy, replace the proof of dynZlib_spec (the zlib-level
# dynamic-Huffman round trip) with `sorry`, rebuild, re-run Axioms.lean. Expected: decode_encode,
# decodeWith_encode and dynZlib_spec now report sorryAx, and the source grep flags the sorry.
# Run inside a capped systemd unit (tests/lc.sh-style). Usage: tamper.sh SRC_PNG_DIR WORK_DIR
set -u; S=$1; T=$2
rm -rf "$T"; mkdir -p "$T"; cp -a "$S" "$T/png"; cd "$T/png" || exit 9
python3 -I - <<'PY'
import re
p = "Png/DynZlib.lean"; s = open(p).read()
i = s.index("theorem dynZlib_spec"); j = s.index(":= by\n", i) + len(":= by\n")
k = j
while True:
    nl = s.index("\n", k)
    line = s[k:nl]
    if line and not line.startswith(" "): break
    k = nl + 1
s2 = s[:j] + "  sorry\n\n" + s[k:]
open(p, "w").write(s2); print("TAMPERED: dynZlib_spec proof replaced by sorry,", s[j:k].count("\n"), "lines removed")
PY
echo "== source grep"; grep -nE '\bsorry\b|\badmit\b|^axiom|native_decide' Png/*.lean Main.lean | grep -v '^Png/Axioms' ; echo "grep rc=$?"
echo "== build"; timeout 900 lake build Png 2>&1 | grep -v '^trace' | grep -E "sorry|error|Build" | head; echo "build rc=${PIPESTATUS[0]}"
echo "== axioms (sorryAx lines)"; timeout 600 lake env lean -M 2800 Png/Axioms.lean 2>&1 | grep -E "sorryAx" | grep -E "decode_encode|decodeWith_encode|dynZlib_spec|decode_encodeStored"
echo "sorryAx total: $(timeout 600 lake env lean -M 2800 Png/Axioms.lean 2>&1 | grep -c sorryAx)"
