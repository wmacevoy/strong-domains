# network-spike: proving an exchange against the network

*(2026-12-12, queue item 52's first step; `docs/REQUIREMENTS_v8.md`, REQ8/PRO-1 to REQ8/PRO-3.)* A spike, run
by the check (`sh network-spike/check.sh`), not yet what REQ8/PRO-1 asks: **its two ends are written by
hand in Lean**, not generated from C++. It is here to see what a protocol claim costs to prove, and
whether the network is strong enough, before the generator is grown to read the ends from code.

- `../Network.lean` is the trusted part (REQ8/PRO-3): terms, what the network `Knows` from what it has
  been sent, an `End`, and `Reach`, every world a run can reach; and `Honest`, a run where the network
  only passes things on (REQ8/PRO-2). It names no program. One choice in it, toward the network's side:
  two different terms sealed under one key and nonce give the network the key (`Knows.twice`), so
  a claim that rests on the cipher cannot be proved without showing no nonce is used twice.
- `Toy.lean`: a sender that seals what its user gives it under a shared key, with its count as the
  nonce, and a receiver that keeps what is sealed under the key, its count not behind the last.
  Proved of every run: the key is never the network's; no plaintext is; the receiver keeps only what
  the sender sealed; it keeps no count twice, so a term sent again changes nothing; no key and nonce
  seal two terms; and an honest run keeps something. About 150 lines, one invariant of the whole
  exchange (`good`) and one lemma about what the network can know (`known`).
- `Red.lean`: four faults, and for each the attack on it proved as a theorem, a run where its claim
  fails: a sender that does not count (the network learns the key); a receiver that also keeps a
  plain term (it keeps a forgery); one that does not look at the count (it keeps a term twice); a
  sender that sends the key (the network reads a plaintext). So the network is strong enough to
  find each.

What it found: the proofs are short when the claims are stated over one invariant of the exchange,
and the lemma about knowledge follows the shape of what the ends send. Not shown yet: ends read
from C++, which needs the C++ to say what a term is (the next step); a claim of more than one
exchange at a time; anything about bytes, which stay the ends' own domains' business.
