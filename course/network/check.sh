#!/bin/sh
# Lesson 12's red cases (course/12-the-network-is-a-player.md): each a version of Alice and Bob the
# prover must refuse, seen failing.
#   (a) red/nonce:  Alice uses each message as its own nonce
#   (b) red/replay: Bob answers a message handed again
#   (c) red/echo:   Bob takes his own answer, echoed back, as Alice's
#   (d) red/guess:  Alice's key is a number the network can guess
# Each is run small with the lesson's claims (Alice_Bob.claims.cpp, unchanged), and must be false at
# the claim that the network never learns the secrets: course/prove.sh would stop there, before any
# proof. And (b) is also proved twice in Lean (red/PostOffice.lean): kept against a network that
# cannot replay, lost against the network as it is. Run from the root of the repository:
#     sh course/network/check.sh        (about ten seconds)
set -e
cd "$(dirname "$0")/../.."
: "${LEAN:=$PWD/.tools/lean-4.36.0-linux/bin/lean}" "${PYTHON:=$PWD/.pixi/envs/default/bin/python}" "${CXX:=c++}"
here=course/network
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
for r in nonce replay echo guess; do
    mkdir -p "$D/$r"
    cp -R "$here/Alice.hpp" "$here/Bob.hpp" "$here/Alice_Bob.claims.cpp" "$here/strong" "$D/$r/"
    cp "$here/red/$r/"*.hpp "$D/$r/"
    "$CXX" -std=c++20 -O1 -DPROOC_RUN -Iprover/model "$D/$r/Alice_Bob.claims.cpp" -o "$D/$r/run" \
        || { echo "network: FAIL: red/$r does not compile to run"; exit 1; }
    if "$D/$r/run" > "$D/$r/ran" 2>&1; then cat "$D/$r/ran"; echo "network: FAIL: red/$r, run small, all hold"; exit 1; fi
    grep -q 'false when run at small bounds: HOLDS( !w.knows( ' "$D/$r/ran" \
        || { cat "$D/$r/ran"; echo "network: FAIL: red/$r, run small, is not false at the secrets kept"; exit 1; }
    echo "network: red/$r: $(cat "$D/$r/ran")"
done
# (b) in Lean: the models of Alice and of red/replay's Bob, as the prover reads them, and the two theorems.
L=$D/lean; mkdir -p "$L"
for c in Alice Bob; do
    "$PYTHON" prover/prooc.py "$D/replay/$c.hpp" --class "$c" --as "$c" --invariant-may-be-absent -o "$L" > "$L/$c.read" 2>&1 \
        || { cat "$L/$c.read"; echo "network: FAIL: the prover does not read red/replay's $c"; exit 1; }
done
"$PYTHON" prover/exchange.py Alice Bob -o "$L" > /dev/null || { echo "network: FAIL: red/replay's Alice and Bob are not ends"; exit 1; }
cp prover/ProocCore.lean prover/Prooc.lean prover/Network.lean prover/NetworkFacts.lean "$here/red/PostOffice.lean" "$L/"
cd "$L"
for m in ProocCore Prooc Network NetworkFacts AliceModel BobModel Alice_BobExchange PostOffice; do
    LEAN_PATH=. "$LEAN" -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "network: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry" "$m.out" || { cat "$m.out"; echo "network: FAIL: $m.lean is not whole"; exit 1; }
done
printf 'import PostOffice\n#print axioms PostOffice.key_kept_at_the_post_office\n#print axioms PostOffice.key_lost_to_the_network\n' > Axioms.lean
LEAN_PATH=. "$LEAN" Axioms.lean > axioms.out 2>&1 || { cat axioms.out; echo "network: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq 2 ] || { cat axioms.out; echo "network: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "network: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
echo "network: red/replay in Lean: the key kept against the post office, and lost against the network as it is (Lean's axioms only)"
echo "network: PASS: each red case refused"
