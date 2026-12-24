#!/bin/sh
# VP-Browser v0.2 on an x86-64 Linux desktop. Needs SDL2 (Debian/Ubuntu: sudo apt install libsdl2-2.0-0).
# Usage: ./run.sh [local .html file]
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
export VPB3_FONT_DIR="$here/fonts"
exec "$here/vpb9" run "${1:-$here/site/start.html}" --timeout 3600000
