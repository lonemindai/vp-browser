#!/bin/bash
set -eu
cd "$(dirname "$0")"
dst=/mnt/f/toolsmith/vp-20261220
mkdir -p "$dst"
head -2 "$HOME/.openclaw/workspace-einstein/tickets/20261210-producer-vp-b9/logs/binary_sha.txt" | sha256sum -c -
cp -r browser/fonts browser/.lake/build/bin/vpb9 bridge.py "$dst/"
sed "s/BRIDGE_HASH/$(sha256sum bridge.py|cut -d' ' -f1)/" VP.cs > "$dst/VP.cs"
cd "$dst"
/mnt/c/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe /nologo /target:winexe /platform:x64 /optimize+ /out:VPBrowser.exe VP.cs
sha256sum VPBrowser.exe vpb9 bridge.py fonts/*.hex VP.cs >SHA256SUMS
