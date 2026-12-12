# exchange: an exchange read from C++, proved against the network

*(2026-12-12, queue item 52; `docs/REQUIREMENTS_v8.md`, REQ8/PRO-1 to REQ8/PRO-3;
`docs/PROPOSAL_protocol-claims.md`.)* Run by the check: `sh exchange/check.sh`.

- **The ends are read from C++.** `sample/exchange/sender.h` and `receiver.h` are ordinary classes
  that send, receive and seal `Strong::Term`s (`trusted/term.h`). The generator reads each as any
  class (`prooc.py`; each is also proved a domain and compared with its C++, `judge.sh`), and
  `exchange.py` makes the two an exchange: each a `Network.End`, its `receive` and `act` the
  generator's, what it sends the term its method gives back.
- **Claimed of Sender and Receiver, for every run** (`Sender_ReceiverClaims.lean`):
  `key_secret`, the network never has the key; `given_secret`, nor anything the sender's user gave
  it; `kept_sealed`, the receiver keeps only what the sender sealed, under a count it has passed;
  `no_nonce_twice`; `sent_again`, a term handed to the receiver again under a count it has passed
  changes nothing it holds; and `runs`, an honest run in which the receiver keeps something
  (REQ8/PRO-2).
- **Attacks** (`Attacks.lean`), each a theorem about the generated model of a faulty end in
  `sample/exchange/red/`: a sender that does not move its count on gives the network the key; a
  receiver that does not compare the count changes what it keeps when handed an old term.
- **Seen red** (2026-12-12): `sender.h` with its count not moved on, and `receiver.h` taking a
  count one behind, each fail `Sender_ReceiverClaims.lean`.

**Not yet what REQ8/PRO-1 asks, in two ways.** The claims are stated in Lean, beside their proofs,
not generated from a claims file in C++, and the audit (`Audit.lean`) is not asked of them: the
check asks only that each theorem is there, whole, and rests on Lean's three axioms. Next: protocol
claims written as C++ claims files, and what is owed of them generated and audited as a domain's is.
And the codec (bytes to terms) of the proposal is not built: these ends send terms.
