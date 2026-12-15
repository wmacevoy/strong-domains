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

Of datagrams (since 2026-12-14, `from/Sender_Receiver`: `codec Head`): the sample's ends are wire
ends too, and what is owed of them is proved with the claims (the prover's README, "A wire end read
from C++"). Here, `sample/exchange/red/misread.h`, a receiver that reads a head least significant
byte first: handed terms it does as the receiver does, but handed the head of the count 1 it reads
2^56, and what is owed of its datagrams is proved false (`Attacks.lean`, `misread_fails`).

Of the head a wire end sends (since 2026-12-14, docs/QUEUE.md item 56, G1: the head is written by the
end's own code, no longer by the codec in Lean): `sample/exchange/red/miswrite.h`, a sender that
writes the head least significant byte first. Of terms it is the sender; at its count 1 the head it
writes is read as 2^56, and what is owed of its datagrams is proved false (`Attacks.lean`,
`miswrite_fails`). Before G1 this fault could not be written: the codec wrote every head sent.

Of the model itself (since 2026-12-15, docs/reviews/2026-12-15-codex-trusted-part.md, findings 4 and
6a): `sample/exchange/red/nonced.h`, a sender that seals with what its user gave it as the nonce.
A seal's nonce is not hidden (`Network.Knows.nonce`), so the secrecy claim was false, run small and
proved (`nonced_fails`); before the rule it was proved true. Since round 7 (2026-12-15: only a `pub` may
be a nonce, `Network.Ops.sealable`) its seal is `pub 0` (`nonced_seals_nothing`): the secret is kept,
and its claims fail elsewhere, run small. And `red/echoing.h`, a sender that also
counts each sealed term handed it, beside `deaf.h`: its state changes only on what it sent itself,
which `Network.Accepts` no longer counts (`echoing_deaf_accepts_nothing`); before, it did.
