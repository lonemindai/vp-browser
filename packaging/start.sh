#!/bin/sh
# VP-Browser v0.2 launcher helper: check what must be installed, then start the bridge.
# Runs from the folder it sits in; installs nothing and writes only to a temporary folder.
need=
command -v python3 >/dev/null 2>&1 || need="$need python3"
command -v xvfb-run >/dev/null 2>&1 || need="$need xvfb"
command -v xauth >/dev/null 2>&1 || need="$need xauth"
if command -v python3 >/dev/null 2>&1; then
  python3 -c 'from PIL import Image, ImageGrab' 2>/dev/null || need="$need python3-pil"
  for l in libSDL2-2.0.so.0:libsdl2-2.0-0 libX11.so.6:libx11-6 libXtst.so.6:libxtst6; do
    python3 -c 'import ctypes,sys; ctypes.CDLL(sys.argv[1])' "${l%%:*}" 2>/dev/null || need="$need ${l##*:}"
  done
fi
if [ "$(uname -m)" != x86_64 ]; then echo "VP MISSING an x86-64 Linux (this one is $(uname -m))"; exit 4; fi
if [ -n "$need" ]; then echo "VP MISSING packages. In WSL: sudo apt install$need"; exit 4; fi
# some xvfb-run versions merge the program's error output into its normal output; keep the two apart (fd 9)
exec 9>&2
exec xvfb-run -a -s "-screen 0 800x600x24 -nolisten tcp" sh -c 'exec python3 ./bridge.py "$@" 2>&9 9>&-' sh "$@"
