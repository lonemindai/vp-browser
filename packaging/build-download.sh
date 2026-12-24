#!/bin/bash
# Assemble the v0.2 downloads. Usage: build-download.sh <release tree> <vpb9 binary> <empty output dir>
# Needs WSL with the Windows .NET Framework C# compiler. Nothing here changes the engine.
set -euo pipefail
rel=$(realpath "$1"); eng=$(realpath "$2"); out=$(realpath "$3"); here=$(cd "$(dirname "$0")" && pwd)
echo "2cb316f88164c3c7228773fd53827ffe993f4a6b06eafcb8fc8ab1b983fe7cab  $eng" | sha256sum -c -
[ -z "$(ls -A "$out")" ] || { echo "output dir not empty"; exit 1; }
common() {   # $1 = package dir
  mkdir -p "$1/site"
  cp "$eng" "$1/vpb9"; cp -r "$rel/browser/fonts" "$1/fonts"
  cp "$here"/pages/*.html "$1/site/"
  cp -r "$rel/demo/site" "$1/site/demo"; cp -r "$rel/demo/forms" "$1/site/forms"
  cp -r "$rel/LICENSES" "$1/LICENSES"
}
w="$out/VP-Browser-v0.2-windows"; common "$w"
cp "$here/start.sh" "$here/bridge.py" "$w/"; cp "$here/README-windows.txt" "$w/README.txt"
c=$(mktemp -d /mnt/c/Users/Public/vpbuild.XXXXXX)      # the Windows compiler needs a Windows folder
sed "s/BRIDGE_HASH/$(sha256sum "$here/bridge.py" | cut -d' ' -f1)/" "$here/VP.cs" > "$c/VP.cs"
(cd "$c" && /mnt/c/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe /nologo /target:winexe /platform:x64 /optimize+ /out:VPBrowser.exe VP.cs)
cp "$c/VPBrowser.exe" "$w/"; rm -r "$c"
l="$out/VP-Browser-v0.2-linux-x86_64"; common "$l"
cp "$here/run.sh" "$l/"; chmod 755 "$l/run.sh" "$l/vpb9"; cp "$here/README-linux.txt" "$l/README.txt"
for d in "$w" "$l"; do (cd "$d" && find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS); done
cd "$out"
python3 -I - "$(basename "$w")" <<'PY'
import sys,zipfile,pathlib
d=pathlib.Path(sys.argv[1])
with zipfile.ZipFile(d.name+'.zip','w',zipfile.ZIP_DEFLATED) as z:
    for p in sorted(d.rglob('*')):
        if p.is_file():
            i=zipfile.ZipInfo(p.as_posix(),(2026,12,24,0,0,0)); i.compress_type=zipfile.ZIP_DEFLATED
            i.external_attr=0o644<<16; z.writestr(i,p.read_bytes())
PY
tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=2026-12-24 -czf "$(basename "$l").tar.gz" "$(basename "$l")"
sha256sum ./*.zip ./*.tar.gz | tee SHA256SUMS.txt
