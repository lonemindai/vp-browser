#!/bin/bash
# VP-L1 bar 3 pitfall check: coreutils sha256sum with OPENSSL_ia32cap unset vs set to the empty string.
set -u; F=${1:-$HOME/.cache/vpl1-files/f_big_100MiB_plus3}
echo "== $(date -Is) file $(stat -c %s $F) bytes; taskset -c 5; wall seconds from date +%s.%N"
for k in 1 2 3 4 5; do for m in unset empty; do
  s=$(date +%s.%N)
  if [ $m = unset ]; then env -u OPENSSL_ia32cap taskset -c 5 sha256sum $F > /dev/null; else OPENSSL_ia32cap= taskset -c 5 sha256sum $F > /dev/null; fi
  e=$(date +%s.%N); echo "run $k $m $(echo "$e - $s" | bc)"
done; done
