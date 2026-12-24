#!/bin/bash
# Clean rebuild of this order's sources in a fresh copy (no .lake): build all targets, re-run Axioms and Closure,
# compare the binary with the delivered evidence sha. Run inside a capped systemd unit. Usage: clean_rebuild.sh SRC_PNG_DIR WORK_DIR SHA_FILE
set -u; S=$1; C=$2; E=$3
rm -rf "$C"; mkdir -p "$C/png"; cd "$S" && cp -a lakefile.lean lean-toolchain lake-manifest.json Main.lean Demo.lean Png.lean Png "$C/png/"; cd "$C/png" || exit 9
echo "== sources"; sha256sum lakefile.lean lean-toolchain Main.lean Demo.lean Png.lean Png/*.lean
echo "== lean"; lean --version
echo "== build"; timeout 1500 lake build Png pngdec pngdemo 2>&1 | grep -v '^trace' > "$C/build_out.log"; RC=${PIPESTATUS[0]}; tail -5 "$C/build_out.log"; echo "build rc=$RC"
echo "== build warnings and errors (all of them; full output in WORK_DIR/build_out.log)"; grep -E '^(warning|error)' "$C/build_out.log"; echo "warning lines: $(grep -c '^warning' "$C/build_out.log")  error lines: $(grep -c '^error' "$C/build_out.log")"
echo "== binaries"; sha256sum .lake/build/bin/pngdec .lake/build/bin/pngdemo; cat "$E"
echo "== axioms"; timeout 600 lake env lean -M 2800 Png/Axioms.lean 2>&1 | sed -E 's/^.*(depends on axioms: |does not depend)/\1/' | sort | uniq -c; echo "axioms rc=${PIPESTATUS[0]}"
echo "== closure"; timeout 600 lake env lean -M 2800 Png/Closure.lean 2>&1 | grep -E "CLOSURE|flag|MODULE|PATH" | head -40; echo "closure rc=${PIPESTATUS[0]}"
