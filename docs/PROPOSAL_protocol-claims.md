# Proposal: an end read from C++, for a protocol claim

*(2026-12-12, queue item 52's second step, for REQ8/PRO-1: "each end's steps in the exchange are its
domains' ABI as their models are generated from the code". A proposal: nothing here is built. The
first step, the network and a toy by hand, is `prover/network-spike/`. Built since, 2026-12-12: step
1 as `trusted/term.h` (a term, sealed and opened by its functions, in place of `Sealed`), and the
sample's ends read from C++ with their claims written as a C++ claims file and proved
(`prover/README.md`, "What is claimed of an exchange"); steps 3 and 4, the codec and its theorem
(2026-12-12); and the sample's ends as wire ends read from C++, proved through the codec (2026-12-14,
"A wire end read from C++"). Not built: gosh's transport.)*

## The question

`Network.lean` speaks of terms: a sealed term the network cannot open. A program's ends speak of
bytes: a datagram is a nonce and a ciphertext laid end to end. Somewhere bytes must become terms,
and that place decides what the generator reads, what is trusted, and what a program's code must
look like to be proved.

## Proposed: split at the cipher and at the codec

1. **The cipher is the one place a term is sealed or opened.** A trusted header,
   `prover/trusted/sealed.h`, gives `Strong::Sealed`, an opaque value whose bytes no end reads (it is
   passed on whole), and `seal( key, nonce, plain )` and `open( key, nonce, sealed )`, the second
   giving the plaintext or nothing. The generator reads a call to `seal` as `Term.seal`, and `open` as
   "is it `seal k n p` with this key and nonce". A key is a value an end starts with, never made from
   anything it is sent. The real cipher stands behind the same header; that it is as good as the
   perfect one is the program's assumption (v8's glossary), as for gosh, REQ30's.
2. **A message is a structure of public fields and sealed parts**, and an end's steps take and give
   messages: `receive( state, message )` and `act( state, n )`, read from the end's own domain as any
   method is.
3. **Bytes to a message is a codec, an ordinary domain, with two claims:** decoding what was encoded
   gives it back, and anything that decodes is the encoding of what it decodes to. Proved as any
   domain's claims are.
4. **One theorem in `Network.lean`, proved once:** for two ends whose steps on bytes are their steps
   on messages through such a codec, every run on bytes is a run on messages. So a claim proved of
   messages holds of the bytes the program sends.
5. **What a sealed part carries is a term the exchange does not look into.** For gosh, the state
   synchronisation's instructions: the transport's claims are about the transport, and what a layer
   above does with a plaintext sent again is that layer's claim.

## What it asks of a program, and of gosh

The ends hold a ciphertext only as `Sealed`, and decode a datagram by a codec that is a domain.
gosh's core is near this already: the cipher's `decrypt` takes windows and is proved (seam 41, 44),
and the packet's head is proved. What it would add, by seam patches (as gosh's requirements allow since their v22: a refactor, no
byte of the protocol changed): `Session` giving and taking `Sealed`; the datagram's codec as a
domain with the two claims; the transport's send and receive as an end's steps. gosh's second security claim (its v30), "a
replay changes nothing but the address" reaches the state synchronisation (that an instruction sent
again is ignored): proved there, as a claim of that domain, and cited by the transport's.

## Alternatives

- **Bytes all the way**, the network taking apart and putting together byte strings (as DY\*
  does): no codec claims, but every parse lives in the network's proofs, which become the hardest
  part of every claim. Refused: the codec is proved once, and the network stays small.
- **Ends written by hand in Lean** (the spike): what REQ8/PRO-1 forbids, since it is a second text
  to audit (REQ1/SHAPE-1).

## Costs and unknowns

- The generator learns one opaque type and two calls, and a structure with a `Sealed` field. Not
  known until tried: whether the subset's structures carry it without a new rule (inferred: one
  rule, in `reader.py`).
- An end sends at most one message a step (the subset has no list); gosh's transport sends one
  datagram a call. An end that sends several is deferred.
- The theorem of step 4 is the one new proof in the trusted part; it is general, and read by a
  person with `Network.lean` (REQ8/PRO-3).
- The sample comes first: the toy's two ends written in C++, read by the generator, and the toy's
  claims and red cases proved again of what was read. Then gosh's transport, its four security claims (its
  requirements, v30).
