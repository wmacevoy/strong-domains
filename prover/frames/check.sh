#!/bin/sh
# Strong::Frames (trusted/frames.h) and its meaning (Frames.lean; docs/QUEUE.md item 56, G4 as
# superseded 2026-12-15), seen green and red: Frames.lean whole, and its theorems (`reach`, `is`,
# `framed_reach`) on Lean's three axioms only; the laws met by a stand-in (Instance.lean), so they are
# no contradiction; a hand-written byte end that misframes is not its end of terms (Red.lean); Frames.lean
# with its `bytes` sealing under the next nonce, refused (its theorem `is` does not go through); and the
# C++ run through `take` and `act` over a stand-in cipher (run.cpp). The sample exchange over it is
# proved by prove.sh (claims/FramedSender_FramedReceiver.claims.cpp), and its red cases are here too.
#     LEAN=/path/to/lean PYTHON=python-with-libclang sh prover/frames/check.sh        (under a minute)
set -e
here=$(cd "$(dirname "$0")" && pwd); home=$(dirname "$here")
: "${LEAN:=lean}" "${CXX:=c++}" "${PYTHON:=python3}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cp "$home/Network.lean" "$home/Frames.lean" "$home/network-spike/Toy.lean" "$here"/*.lean "$D/"
cd "$D"
for m in Network Frames Toy Instance Red; do
    LEAN_PATH=. "$LEAN" -M 2048 -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "frames: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry\|warning" "$m.out" || { cat "$m.out"; echo "frames: FAIL: $m.lean is not whole"; exit 1; }
done
LEAN_PATH=. "$LEAN" Axioms.lean > axioms.out 2>&1 || { cat axioms.out; echo "frames: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Axioms.lean)" ] || { cat axioms.out; echo "frames: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "frames: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
# Red: the wrapper's bytes sealed under the next nonce than the head's; `is` must not go through.
mkdir red && sed 's/fs.map fun q => F.frame q.1 q.2)/fs.map fun q => F.frame (q.1 + 1) q.2)/' Frames.lean > red/Frames.lean
cmp -s Frames.lean red/Frames.lean && { echo "frames: FAIL: the red case's change was not made"; exit 1; }
cp Network.olean red/ && if (cd red && LEAN_PATH=. "$LEAN" -M 2048 Frames.lean > out 2>&1); then
    echo "frames: FAIL: a wrapper that misframes is proved its end of terms"; exit 1
fi
grep -q "error" red/out || { cat red/out; echo "frames: FAIL: the red case failed other than by an error"; exit 1; }
"$CXX" -std=c++20 -Wall -Wextra -O1 "$here/run.cpp" -o run && ./run
# Red cases of the generator and the lint's rule (an end's bytes only through Strong::Frames).
cd "$home"
# A sender over the wrapper whose count is never moved on (sample/frames/red/forgetful.h): read by the
# generator, made an end over the wrapper, and the sample's claims said of it are false run small.
"$PYTHON" prooc.py sample/frames/red/forgetful.h --class FramedForgetful --as FramedForgetful --invariant-may-be-absent -o "$D/gen" > "$D/f.read" 2>&1 \
    && "$PYTHON" prooc.py sample/frames/receiver.h --class FramedReceiver --as FramedReceiver --invariant-may-be-absent -o "$D/gen" >> "$D/f.read" 2>&1 \
    && "$PYTHON" exchange.py FramedForgetful FramedReceiver --frames -o "$D/gen" >> "$D/f.read" 2>&1 \
    || { cat "$D/f.read"; echo "frames: FAIL: the faulty sender is not read as an end over the wrapper"; exit 1; }
sed 's|#include "frames/sender.h"|#include "frames/red/forgetful.h"|; s/\bFramedSender\b/FramedForgetful/g' claims/FramedSender_FramedReceiver.claims.cpp > "$D/forgetful.claims.cpp"
"$CXX" -std=c++20 -O1 -DPROOC_RUN -DPROOC_FRAMED -Imodel -Isample "$D/forgetful.claims.cpp" -o "$D/forgetful_run"
if "$D/forgetful_run" > "$D/forgetful.ran" 2>&1; then cat "$D/forgetful.ran"; echo "frames: FAIL: the claims, of a sender that never moves its count on, all hold run small"; exit 1; fi
grep -q "false when run" "$D/forgetful.ran" || { cat "$D/forgetful.ran"; echo "frames: FAIL: the faulty sender's claims end other than by a false HOLDS"; exit 1; }
"$PYTHON" "$home/test_prooc.py" --frames > "$D/tests.out" 2>&1 || { cat "$D/tests.out"; echo "frames: FAIL: the red cases of the rule"; exit 1; }
echo "frames: Frames.lean whole ($(grep -c "depends on axioms" "$D/axioms.out") theorems, Lean's axioms only), a misframing wrapper refused, a misframing end refused, a forgetful sender over the wrapper false run small, frames.h run, and the rule's red cases ($(grep -c " ok$" "$D/tests.out") cases)"
