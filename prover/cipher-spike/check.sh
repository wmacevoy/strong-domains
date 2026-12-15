#!/bin/sh
# The cipher-bytes spike (docs/spikes/2026-12-15-cipher-bytes.md), seen green and red: the draft
# wrapper's meaning (Frames.lean) and its theorem, a wrapper that keeps the laws (Instance.lean),
# network-spike's two ends written over it with their claims proved of their bytes (Sample.lean),
# and a sender that misframes, refused (Red.lean); every theorem on Lean's three axioms only. Then
# the C++ draft (../trusted/frames.h) run over a stand-in cipher (run.cpp).
#     LEAN=/path/to/lean sh prover/cipher-spike/check.sh        (a few seconds)
set -e
here=$(cd "$(dirname "$0")" && pwd)
: "${LEAN:=lean}" "${CXX:=c++}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cp "$here/../Network.lean" "$here/../network-spike/Toy.lean" "$here"/*.lean "$D/"
cd "$D"
for m in Network Toy Frames Instance Sample Red; do
    LEAN_PATH=. "$LEAN" -M 2048 -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "cipher spike: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry\|warning" "$m.out" || { cat "$m.out"; echo "cipher spike: FAIL: $m.lean is not whole"; exit 1; }
done
LEAN_PATH=. "$LEAN" Ax.lean > axioms.out 2>&1 || { cat axioms.out; echo "cipher spike: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Ax.lean)" ] || { cat axioms.out; echo "cipher spike: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "cipher spike: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
"$CXX" -std=c++20 -Wall -Wextra -O1 "$here/run.cpp" -o run && ./run
echo "cipher spike: the wrapper's theorem, the sample's claims of its bytes and the red case proved ($(grep -c "depends on axioms" axioms.out) theorems, Lean's axioms only)"
