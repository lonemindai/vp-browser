#!/bin/bash
# Bar 2: count array/byte-array access sites in the decoder source (Png/Decode.lean).
# Reads: byteAt (= bs[i]?.getD 0, total, 0 out of range), arr[i]? / getD, bs[i]'h (proved).
# Writes: push / ++ / extract / copySlice (size-safe by construction), .set with proof,
# setIfInBounds / modify (total: no-op when out of range).
# Panicking forms (get! set! [i]! uget uset) must be 0.
F=${1:-$(dirname "$0")/../png/Png/Decode.lean}
# comments blanked (line numbers kept) so doc text is not counted
code=$(sed -e 's/--.*$//' "$F" | awk 'BEGIN{c=0} /\/-/{c=1} {if(!c)print; else print ""} /-\//{c=0}')
cnt() { printf '%-44s %s\n' "$1" "$(grep -oE "$2" <<<"$code" | wc -l)"; }
echo "file: $F"
cnt "byteAt calls (total read, default 0)" '\bbyteAt\b'
cnt "[i]? optional reads" "\]\?"
cnt "getD reads" '\.getD\b'
cnt "[i]'h proved-in-bounds reads" "\]'"
cnt ".get with proof term" '\.get [^!]'
cnt ".set (proof-carrying)" '\.set [^!]'
cnt ".setIfInBounds (total write, no-op out of range)" '\.setIfInBounds\b'
cnt ".modify (total write, no-op out of range)" '\.modify\b'
cnt "push" '\.push\b'
cnt "extract" '\.extract\b'
cnt "copySlice" 'copySlice'
cnt "PANICKING get! / set! / [i]! / uget / uset" 'get!|set!|\]!|uget|uset'
echo
echo "== every read site (line: code), the reads that are total with default 0 (byteAt / getD / [i]?)"
grep -nE '\bbyteAt\b|\]\?|\.getD\b' <<<"$code" | sed -E 's/  +/ /g'
echo "== every write with a proof (.set)"
grep -nE '\.set [^!]' <<<"$code" | sed -E 's/  +/ /g'
echo "== every total write (setIfInBounds / modify: no-op when out of range)"
grep -nE '\.setIfInBounds\b|\.modify\b' <<<"$code" | sed -E 's/  +/ /g'
echo "== every panicking form (must be empty)"
grep -nE 'get!|set!|\]!|uget|uset' <<<"$code" || echo "(none)"
