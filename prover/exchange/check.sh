#!/bin/sh
# The exchange's red cases (queue item 52; REQ8/PRO-1 to REQ8/PRO-3): the sample's claims
# (claims/Sender_Receiver.claims.cpp, proved by prove.sh and judge.sh) said of each faulty end of
# sample/exchange/red in place of its own (one of them takes nothing, REQ8/PRO-2), and seen false twice: run small, a HOLDS fails; and the
# statement generated from it is proved false (Attacks.lean), resting on Lean's three axioms only.
#     LEAN=/path/to/lean PYTHON=python-with-libclang sh prover/exchange/check.sh      (under a minute)
set -e
here=$(cd "$(dirname "$0")" && pwd); home=$(dirname "$here")
: "${LEAN:=lean}" "${PYTHON:=python3}" "${CXX:=c++}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cd "$home"
for e in "sample/exchange/sender.h Sender" "sample/exchange/receiver.h Receiver" \
         "sample/exchange/red/forgetful.h Forgetful" "sample/exchange/red/forgetting.h Forgetting" "sample/exchange/red/deaf.h Deaf"; do
    set -- $e
    "$PYTHON" prooc.py "$1" --class "$2" --as "$2" --invariant-may-be-absent -o "$D" > "$D/$2.read" 2>&1 \
        || { cat "$D/$2.read"; echo "exchange: FAIL: the generator refuses $2"; exit 1; }
done
# The claims, of a faulty end: its header in place of the sample's, its name in place of the class's.
mkdir -p "$D/claims"
sed 's|#include "exchange/sender.h"|#include "exchange/red/forgetful.h"|; s/\bSender\b/Forgetful/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Forgetful_Receiver.claims.cpp"
sed 's|#include "exchange/receiver.h"|#include "exchange/red/forgetting.h"|; s/\bReceiver\b/Forgetting/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Forgetting.claims.cpp"
sed 's|#include "exchange/receiver.h"|#include "exchange/red/deaf.h"|; s/\bReceiver\b/Deaf/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Deaf.claims.cpp"
for p in "Forgetful Receiver" "Sender Forgetting" "Sender Deaf"; do
    set -- $p; x="$1_$2"
    "$PYTHON" exchange.py "$1" "$2" -o "$D" > /dev/null || { echo "exchange: FAIL: $1 and $2 are not ends"; exit 1; }
    "$PYTHON" exchange_claims.py "$D/claims/$x.claims.cpp" --ends "$1" "$2" -Imodel -Isample -o "$D" > /dev/null \
        || { echo "exchange: FAIL: the claims, of $x, are not read"; exit 1; }
    "$CXX" -std=c++17 -O1 -DPROOC_RUN -Imodel -Isample "$D/claims/$x.claims.cpp" -o "$D/${x}_run" || { echo "exchange: FAIL: the claims, of $x, do not compile to run"; exit 1; }
    if "$D/${x}_run" > "$D/$x.ran" 2>&1; then cat "$D/$x.ran"; echo "exchange: FAIL: the claims, of $x, run small, all hold"; exit 1; fi
    grep -q "false when run" "$D/$x.ran" || { cat "$D/$x.ran"; echo "exchange: FAIL: the claims, of $x, run small, end other than by a false HOLDS"; exit 1; }
done
cp ProocCore.lean Prooc.lean Network.lean exchange/Attacks.lean exchange/Axioms.lean "$D/"
cd "$D"
for m in ProocCore Prooc Network SenderModel ReceiverModel ForgetfulModel ForgettingModel DeafModel \
         Forgetful_ReceiverExchange Sender_ForgettingExchange Sender_DeafExchange \
         Forgetful_ReceiverClaimsOwed Sender_ForgettingClaimsOwed Sender_DeafClaimsOwed Attacks; do
    LEAN_PATH=. "$LEAN" -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "exchange: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry" "$m.out" || { cat "$m.out"; echo "exchange: FAIL: $m.lean is not whole"; exit 1; }
done
LEAN_PATH=. "$LEAN" Axioms.lean > axioms.out 2>&1 || { cat axioms.out; echo "exchange: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Axioms.lean)" ] || { cat axioms.out; echo "exchange: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "exchange: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
echo "exchange: the sample's claims, of each of three faulty ends: false run small, and proved false (Lean's axioms only)"
