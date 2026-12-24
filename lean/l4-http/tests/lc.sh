#!/bin/bash
# Capped Lean build: every Lean job of this order runs in its own systemd unit, MemoryMax=3G, no swap.
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH
cd "$(dirname "$0")/../http"
exec timeout 900 systemd-run --user --quiet --wait --pipe --collect -p MemoryMax=3G -p MemorySwapMax=0 \
  --setenv=PATH="$PATH" --working-directory="$PWD" "$@"
