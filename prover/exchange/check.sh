#!/bin/sh
# An exchange read from C++, proved against the network (queue item 52; REQ8/PRO-1 to REQ8/PRO-3).
# The two ends of sample/exchange and the two faulty ones of sample/exchange/red are read by the
# generator as they stand (prooc.py), made ends (exchange.py), and then: the claims of
# Sender_ReceiverClaims.lean are proved of Sender and Receiver, and each fault's attack
# (Attacks.lean) is proved of the faulty pair. Every theorem must rest on Lean's three axioms only.
#     LEAN=/path/to/lean PYTHON=python-with-libclang sh prover/exchange/check.sh      (under a minute)
set -e
here=$(cd "$(dirname "$0")" && pwd); home=$(dirname "$here")
: "${LEAN:=lean}" "${PYTHON:=python3}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cd "$home"
for e in "sample/exchange/sender.h Sender" "sample/exchange/receiver.h Receiver" \
         "sample/exchange/red/forgetful.h Forgetful" "sample/exchange/red/forgetting.h Forgetting"; do
    set -- $e
    "$PYTHON" prooc.py "$1" --class "$2" --as "$2" --invariant-may-be-absent -o "$D" > "$D/$2.read" 2>&1 \
        || { cat "$D/$2.read"; echo "exchange: FAIL: the generator refuses $2"; exit 1; }
done
for p in "Sender Receiver" "Forgetful Receiver" "Sender Forgetting"; do
    "$PYTHON" exchange.py $p -o "$D" > /dev/null || { echo "exchange: FAIL: $p are not ends"; exit 1; }
done
cp Prooc.lean Network.lean exchange/Sender_ReceiverClaims.lean exchange/Attacks.lean exchange/Axioms.lean "$D/"
cd "$D"
for m in Prooc Network SenderModel ReceiverModel ForgetfulModel ForgettingModel \
         Sender_ReceiverExchange Forgetful_ReceiverExchange Sender_ForgettingExchange Sender_ReceiverClaims Attacks; do
    LEAN_PATH=. "$LEAN" -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "exchange: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry" "$m.out" || { cat "$m.out"; echo "exchange: FAIL: $m.lean is not whole"; exit 1; }
done
LEAN_PATH=. "$LEAN" Axioms.lean > axioms.out 2>&1 || { cat axioms.out; echo "exchange: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Axioms.lean)" ] || { cat axioms.out; echo "exchange: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "exchange: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
echo "exchange: Sender and Receiver, read from C++: six claims proved against the network; two faulty ends, each with its attack proved (Lean's axioms only)"
