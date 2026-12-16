#!/bin/sh
# one.sh ROW: ROW measured in a copy of its own of the project at SD (a clone whose prover has a
# baseline build/ from judge.sh), under a 2 GB cap; its lines to $OUT/ROW.out (OUT: $HOME/mres).
: "${SD:?set SD to the project's clone}" "${OUT:=$HOME/mres}"
r=$1; d=$HOME/mcopies/$r
rm -rf "$d"; mkdir -p "$HOME/mcopies" "$OUT"; cp -a "$SD" "$d"
systemd-run --user --scope --quiet -p MemoryMax=2G -p MemorySwapMax=0 sh "$d/prover/measure/run_row.sh" "$r" > "$OUT/$r.out" 2>&1
echo "exit $?" >> "$OUT/$r.out"
rm -rf "$d"
