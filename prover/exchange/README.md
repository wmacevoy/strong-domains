# exchange: the red cases of an exchange's claims

*(2026-12-12, queue item 52; `docs/REQUIREMENTS_v8.md`, REQ8/PRO-1 to REQ8/PRO-3;
`docs/PROPOSAL_protocol-claims.md`.)* Run by the check: `sh exchange/check.sh`.

What is claimed of the exchange of `sample/exchange/sender.h` and `receiver.h` is a claims file,
`claims/Sender_Receiver.claims.cpp`, proved by `prove.sh` (and `judge.sh`) as the prover's README
says ("What is claimed of an exchange"): the key and what the sender's user gave it are never the
network's; no two terms are sealed under the key with one nonce; what the receiver keeps is nothing
yet or what the sender's user gave; a term the receiver has been handed, handed again, changes
nothing it holds; and what the sender seals the receiver keeps.

Here, the same file is said of each faulty end of `sample/exchange/red/` in place of its own, and
seen false twice: run small, a HOLDS fails; and the statement generated from it is proved false
(`Attacks.lean`): a sender that does not move its count on gives the network the key; a receiver
that does not compare the count changes what it keeps when handed an old term; and a receiver that
takes nothing has no honest run in which an end accepts anything, so its claims are refused
(REQ8/PRO-2), whatever else holds of it. Seen red besides
(2026-12-12), by `prove.sh`: `sender.h` with its count not moved on (run small, the network has the
key), and `receiver.h` taking a count two behind (run small, a term handed again changes what it
keeps). And `receiver.h` taking a count one behind is not proved, though no run small finds it false:
it takes again only the term it took last, which changes nothing it holds, so the claim may hold;
the proof's invariant (each term handed it, it would not take again) does not.

**Not yet what the proposal asks:** the codec (bytes to terms) is not built: these ends send terms.
