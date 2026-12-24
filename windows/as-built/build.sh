#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
exec >build.log 2>&1
cat /proc/$$/cgroup
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=3
e=$HOME/.openclaw/workspace-einstein/tickets
b8=$e/20261208-producer-vp-b8
b9=$e/20261210-producer-vp-b9
mkdir browser
cp -r "$e/20261208-producer-vp-b7/browser/." browser/
cp -r "$b8/browser/." browser/
cp -r "$b9/browser/." browser/
cd browser
sed -n '87,90p' "$b8"/logs/tree_vs_b7* | patch --fuzz=0 Nav/Paint.lean
sed -n '91,94p' "$b8"/logs/tree_vs_b7* | patch --fuzz=0 Nav/Inline.lean
sed -n '14,45p' "$b9/logs/tree_vs_b8_short.txt" | patch --fuzz=0 Layout/Dom.lean
printf 'import Nav.Edit\nimport Nav.Field\nimport Nav.Url\n' >>Nav.lean
lake --version
lake build vpb9
cd ..
head -2 "$b9/logs/binary_sha.txt" | sha256sum -c -
