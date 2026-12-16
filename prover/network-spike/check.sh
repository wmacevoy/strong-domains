#!/bin/sh
# The network spike (queue item 52, REQ8/PRO-1 to REQ8/PRO-3), seen green and seen red: a toy
# exchange of two ends, written by hand in Lean (Toy.lean), proved against the network
# (../Network.lean), and four faults in it (Red.lean), each with the attack on it proved: a run
# where its claim fails. Every theorem must rest on Lean's three standard axioms and no other.
#     LEAN=/path/to/lean sh prover/network-spike/check.sh        (a few seconds)
set -e
here=$(cd "$(dirname "$0")" && pwd)
: "${LEAN:=lean}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cp "$here/../Network.lean" "$here/Toy.lean" "$here/Red.lean" "$here/Ax.lean" "$D/"
cd "$D"
for m in Network Toy Red; do
    LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "network spike: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry\|warning" "$m.out" || { cat "$m.out"; echo "network spike: FAIL: $m.lean is not whole"; exit 1; }
done
LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" Ax.lean > axioms.out 2>&1 || { cat axioms.out; echo "network spike: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Ax.lean)" ] || { cat axioms.out; echo "network spike: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "network spike: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
echo "network spike: the toy's five claims proved, and four attacks on its faults proved ($(grep -c "depends on axioms" axioms.out) theorems, Lean's axioms only)"
