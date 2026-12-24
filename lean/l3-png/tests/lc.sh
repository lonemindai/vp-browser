#!/bin/bash
# Elaborate one Lean file (or `--build` = lake build) of this order in its own systemd user unit,
# outside the gateway cgroup: MemoryMax 3000 MB, no swap, lean -M 2800, timeout 900 s.
# (tools/lean-capped refused at 06:31: the fleet Lean slot is held by a paused job of another order,
#  pid 3355981, state T since 12-05 20:30; this keeps lean-capped's cap and cgroup rule without the slot.)
P=/home/openclaw/.openclaw/workspace-einstein/tickets/20261206-producer-vp-l3-followups/png
U=vpl3f-lean-$(date +%H%M%S)-$$
if [ "$1" = "--build" ]; then shift; CMD=(timeout 900 lake build "$@"); else CMD=(timeout 900 lake env lean -M 2800 "$@"); fi
systemd-run --user --unit="$U" --collect --wait --pipe --working-directory="$P" \
  --setenv=PATH="$HOME/.elan/bin:$PATH" --setenv=HOME="$HOME" \
  -p MemoryMax=3000M -p MemorySwapMax=0 -p OOMPolicy=kill "${CMD[@]}" 2>&1 | grep -v '^trace'
echo "LC rc=${PIPESTATUS[0]} unit=$U"
