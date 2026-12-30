#!/bin/sh
# The exchange's red cases (queue item 52; REQ8/PRO-1 to REQ8/PRO-3): the sample's claims
# (claims/Sender_Receiver.claims.cpp, proved by prove.sh and judge.sh) said of each faulty end of
# sample/exchange/red in place of its own (one of them takes nothing, REQ8/PRO-2), and seen false twice: run small, a HOLDS fails; and the
# statement generated from it is proved false (Attacks.lean), resting on Lean's three axioms only.
#     LEAN=/path/to/lean PYTHON=python-with-libclang sh prover/exchange/check.sh      (under a minute)
set -e
here=$(cd "$(dirname "$0")" && pwd); home=$(dirname "$here")
: "${LEAN:=lean}" "${PYTHON:=python3}" "${CXX:=c++}"
files="--named Sender=Post::Sender --named Receiver=Post::Receiver"     # (handed to each reading of the claims: the sample's ends by their C++ names)
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cd "$home"
for e in "sample/exchange/sender.h Sender" "sample/exchange/receiver.h Receiver" \
         "sample/exchange/red/forgetful.h Forgetful" "sample/exchange/red/forgetting.h Forgetting" "sample/exchange/red/deaf.h Deaf" \
         "sample/exchange/red/misread.h Misread" "sample/exchange/red/miswrite.h Miswrite" "sample/exchange/red/credulous.h Credulous" "sample/exchange/red/roaming.h Roaming" "sample/exchange/red/noting.h Noting" \
         "sample/exchange/red/nonced.h Nonced" "sample/exchange/red/echoing.h Echoing" \
         "sample/exchange/head.h Head --needs sample/exchange/head.h:Eight"; do
    set -- $e; f=$1; c=$2; shift 2
    q=$c; case $c in Sender|Receiver|Head) q=Post::$c ;; esac      # (the sample's own are of its domain, Post; a faulty end stands at file scope)
    files="$files --file $c=$f"     # (exchange_claims.py binds each end to its one class there)
    "$PYTHON" prooc.py "$f" --class "$q" --as "$c" "$@" --invariant-may-be-absent -o "$D" > "$D/$c.read" 2>&1 \
        || { cat "$D/$c.read"; echo "exchange: FAIL: the generator refuses $c"; exit 1; }
done
# The claims, of a faulty end: its header in place of the sample's, its name in place of the class's.
mkdir -p "$D/claims"
sed 's|#include "exchange/sender.h"|#include "exchange/red/forgetful.h"|; s/\bPost::Sender\b/Forgetful/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Forgetful_Receiver.claims.cpp"
sed 's|#include "exchange/receiver.h"|#include "exchange/red/forgetting.h"|; s/\bPost::Receiver\b/Forgetting/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Forgetting.claims.cpp"
sed 's|#include "exchange/receiver.h"|#include "exchange/red/deaf.h"|; s/\bPost::Receiver\b/Deaf/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Deaf.claims.cpp"
sed 's|#include "exchange/receiver.h"|#include "exchange/red/roaming.h"|; s/\bPost::Receiver\b/Roaming/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Roaming.claims.cpp"
sed 's|#include "exchange/receiver.h"|#include "exchange/red/noting.h"|; s/\bPost::Receiver\b/Noting/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Noting.claims.cpp"
for p in "Forgetful Receiver" "Sender Forgetting" "Sender Deaf" "Sender Roaming" "Sender Noting"; do
    set -- $p; x="$1_$2"
    "$PYTHON" exchange.py "$1" "$2" -o "$D" > /dev/null || { echo "exchange: FAIL: $1 and $2 are not ends"; exit 1; }
    "$PYTHON" exchange_claims.py "$D/claims/$x.claims.cpp" --ends "$1" "$2" $files -Imodel -Isample -o "$D" > /dev/null \
        || { echo "exchange: FAIL: the claims, of $x, are not read"; exit 1; }
    "$CXX" -std=c++20 -O1 -DPROOC_RUN -Imodel -Isample "$D/claims/$x.claims.cpp" -o "$D/${x}_run" || { echo "exchange: FAIL: the claims, of $x, do not compile to run"; exit 1; }
    if "$D/${x}_run" > "$D/$x.ran" 2>&1; then cat "$D/$x.ran"; echo "exchange: FAIL: the claims, of $x, run small, all hold"; exit 1; fi
    grep -q "false when run" "$D/$x.ran" || { cat "$D/$x.ran"; echo "exchange: FAIL: the claims, of $x, run small, end other than by a false HOLDS"; exit 1; }
done
# A sender that seals with what its user gave as the nonce (red/nonced.h): before round 7 the secrecy
# claim failed, as the network reads a seal's nonce (Network.Knows.nonce); from round 7 (only a pub a
# nonce, Network.Ops.sealable) its seal was pub( 0 ); since 2026-12-18 (the Fable review of 2cf947c,
# finding 4) it is not an end: its act uses what its user hands it other than to carry it.
if "$PYTHON" exchange.py Nonced Receiver -o "$D" > "$D/nonced.out" 2>&1; then echo "exchange: FAIL: Nonced, sealing with its user's value as the nonce, read as an end"; exit 1; fi
grep -q "seals with (as key or nonce) what its user hands it" "$D/nonced.out" || { cat "$D/nonced.out"; echo "exchange: FAIL: Nonced refused, but not for its nonce"; exit 1; }
# An end changed only by what it sent itself, beside a peer that takes nothing (red/echoing.h): no end
# accepts what the other sent (Attacks.lean, echoing_deaf_accepts_nothing).
"$PYTHON" exchange.py Echoing Deaf -o "$D" > /dev/null || { echo "exchange: FAIL: Echoing and Deaf are not ends"; exit 1; }
# A receiver of datagrams that reads the head wrong (sample/exchange/red/misread.h): handed terms, it
# does as the receiver does; what is owed of its datagrams is proved false.
sed 's|#include "exchange/receiver.h"|#include "exchange/red/misread.h"|; s/\bPost::Receiver\b/Misread/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Misread.claims.cpp"
"$PYTHON" exchange.py Sender Misread --codec Head -o "$D" > /dev/null || { echo "exchange: FAIL: Sender and Misread are not wire ends"; exit 1; }
"$PYTHON" exchange_claims.py "$D/claims/Sender_Misread.claims.cpp" --ends Sender Misread --codec Head $files -Imodel -Isample -o "$D" > /dev/null \
    || { echo "exchange: FAIL: the claims, of Sender_Misread, are not read"; exit 1; }
# A sender of datagrams that writes the head it sends wrong (sample/exchange/red/miswrite.h, G1): handed
# terms, it does as the sender does; what is owed of its datagrams is proved false.
sed 's|#include "exchange/sender.h"|#include "exchange/red/miswrite.h"|; s/\bPost::Sender\b/Miswrite/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Miswrite_Receiver.claims.cpp"
"$PYTHON" exchange.py Miswrite Receiver --codec Head -o "$D" > /dev/null || { echo "exchange: FAIL: Miswrite and Receiver are not wire ends"; exit 1; }
"$PYTHON" exchange_claims.py "$D/claims/Miswrite_Receiver.claims.cpp" --ends Miswrite Receiver --codec Head $files -Imodel -Isample -o "$D" > /dev/null \
    || { echo "exchange: FAIL: the claims, of Miswrite_Receiver, are not read"; exit 1; }
# A receiver that keeps what its cipher was lent whether or not it opened (sample/exchange/red/
# credulous.h, G4): run small, the network makes no term it would keep, so what is owed is proved false only.
sed 's|#include "exchange/receiver.h"|#include "exchange/red/credulous.h"|; s/\bPost::Receiver\b/Credulous/g' claims/Sender_Receiver.claims.cpp > "$D/claims/Sender_Credulous.claims.cpp"
"$PYTHON" exchange.py Sender Credulous -o "$D" > /dev/null || { echo "exchange: FAIL: Sender and Credulous are not ends"; exit 1; }
"$PYTHON" exchange_claims.py "$D/claims/Sender_Credulous.claims.cpp" --ends Sender Credulous $files -Imodel -Isample -o "$D" > /dev/null \
    || { echo "exchange: FAIL: the claims, of Sender_Credulous, are not read"; exit 1; }
cp ProocCore.lean Prooc.lean Network.lean exchange/Attacks.lean exchange/Axioms.lean "$D/"
cd "$D"
for m in ProocCore Prooc Network SenderModel ReceiverModel ForgetfulModel ForgettingModel DeafModel MisreadModel MiswriteModel CredulousModel RoamingModel NotingModel EchoingModel HeadModel \
         Forgetful_ReceiverExchange Sender_ForgettingExchange Sender_DeafExchange Sender_CredulousExchange Sender_MisreadExchange Miswrite_ReceiverExchange Sender_RoamingExchange Sender_NotingExchange Echoing_DeafExchange \
         Forgetful_ReceiverClaimsOwed Sender_ForgettingClaimsOwed Sender_DeafClaimsOwed Sender_CredulousClaimsOwed Sender_MisreadClaimsOwed Miswrite_ReceiverClaimsOwed Sender_RoamingClaimsOwed Sender_NotingClaimsOwed Attacks; do
    LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "exchange: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry" "$m.out" || { cat "$m.out"; echo "exchange: FAIL: $m.lean is not whole"; exit 1; }
done
LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" Axioms.lean > axioms.out 2>&1 || { cat axioms.out; echo "exchange: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Axioms.lean)" ] || { cat axioms.out; echo "exchange: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "exchange: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
echo "exchange: the sample's claims, of each of five faulty ends (a receiver that moves where it replies on a term sent again, one changed by it in a field no method shows, among them): false run small, and proved false; a sender whose nonce is its user's value, refused as an end; of an end changed only by what it sent itself, beside a deaf one: no accepting proved; of a receiver that keeps what its cipher did not open, of a receiver that misreads a datagram's head, and of a sender that miswrites one: proved false (Lean's axioms only)"
