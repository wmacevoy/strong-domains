# Spike: the cipher's bytes, proved once (2026-12-15)

*Adopted by the owner, 2026-12-15: "yes, adopt it with the Codex review" (docs/QUEUE.md item 56, G4, superseded in part; where it went: `prover/Frames.lean`, `prover/trusted/frames.h`, `prover/frames/`). Kept as the spike's record; paths below are the spike's (`cipher-spike/`, since moved). Originally: a spike on branch `spike-cipher-bytes`, not merged; the owner decides. Asked by the owner,
2026-12-15: can the lines that turn an end's sealed terms into the bytes it hands the network, and
back, around a real AEAD cipher, move into the prover's trusted part once, so that no adopter has its
own to read? Run: `LEAN=... sh prover/cipher-spike/check.sh` (a few seconds, under 2 GB).*

## The answer

**Yes, for the framing; the cipher itself stays a K4.** A generic piece, `Strong::Frames`
(`prover/trusted/frames.h`, a draft), writes and opens every byte of a frame: the nonce as an
eight-byte head, the sealed payload after it, its length, which nonce seals it, and what an end sees
when a frame does not open (nothing: the payload window zeroed). Its meaning is
`prover/cipher-spike/Frames.lean` (`Network.Frames`), and one theorem proved there,
`Frames.reach`, says: every world two byte ends reach, their ends of terms reach, when each byte end
is its end of terms over the wrapper (`Frames.Is`). So every claim proved over terms holds of the
bytes, for every program, read once. `Network.lean` and `term.h` are unchanged: the network stays
symbolic, and bytes become terms at one function (`read`), as heads do through a codec today. This is
not "bytes all the way" (PROPOSAL_protocol-claims.md, refused).

It does revisit part of the owner's G4 decision (2026-12-14, docs/QUEUE.md item 56): "a program whose
cipher seals bytes in place gives `Strong::Term` and `Strong::Cipher` bodies of its own, read by a
person". The new information: those bodies are not specific to a protocol, so they can be written
and read once. The decision's other half, keeping the body a term at the model's line, stands.

## 1. The wrapper and its contract

`Strong::Frames<A, MAX>` (`trusted/frames.h`, 68 lines of code):

- **`seal( n, plain, out )`** accepts a nonce below `UINT64_MAX`, a payload of at most MAX bytes and
  an out window. Writes the frame (head, then `A::seal( n, plain )`) and returns its length, `8 +
  size + TAG`. **Fails** (returns 0, `out` all zeros) if n is `UINT64_MAX`, the payload is too long,
  `out` too short, or the library fails. Meaning: `Frames.Spec.frame`.
- **`open( in, n, plain, len )`** returns true, with the nonce, the payload written and its length,
  if `in` is a frame whose bytes after the head open under the head's nonce. **Fails** (false;
  `plain` all zeros; n and len 0) otherwise: too short, too long, or not opened. Meaning:
  `Frames.Spec.opn`.
- **Beneath it, `A`**: the program's binding of a library's AEAD (`TAG`, `seal`, `open` over windows),
  holding the key.

**What is asked of the cipher.** The laws (`Frames.Laws`): what is sealed opens to itself, and what
opens under n to p is byte for byte `seal( n, p )`. Every deterministic AEAD keeps both by its
definition (opening recomputes the tag), and test vectors check them. They are satisfiable:
`Frames.Toy.laws` proves them of a stand-in, so they are not a contradiction under the claims.

**The one K4** (`Frames.Reach`, the rule that hands an end bytes): *the network can hand an end bytes
that open under the shared key only if it knows the sealed term they are read as; it cannot forge a
frame, nor learn a payload from one, without the key.* Shown wrong by: a frame that opens and that no
end sealed (a forgery: OCB2's 2018 break, GCM under a repeated nonce), a payload read from its frame
without the key, or the key found. Seen in this spike: a first stand-in cipher whose tag ignored the
nonce's six high bytes kept both laws, and `run.cpp` found six forged frames (a head byte changed,
the frame still opened). The laws do not catch that; only the K4 covers it, which is why it is a K4
and not a law.

**What it makes provable that is read today.** Every byte an end puts on the network or takes off it:
that the head is the nonce sealed with, laid out as the codec reads it; that a payload reaches the end
only from a frame that opened; that a refused frame leaves nothing behind; the frame's length and
offsets. Today these are an adopter's own lines beneath `Strong::Cipher`, read by a person per adopter.

## 2. The sample, its claims of bytes, and a red case

`cipher-spike/Sample.lean`: network-spike's two ends (Toy.lean) written over the wrapper. The sender
seals what its user gives it with its count and stops at 2^64; the receiver opens what it is handed
and keeps it if its nonce is not behind the next. `bsender_is` and `breceiver_is` prove each is its
end of terms over the wrapper, for every wrapper that keeps the laws. Then Toy's five claims hold of
every byte run, each one line through `Frames.reach`: the key is never the network's
(`bytes_key_secret`), no plaintext is (`bytes_plaintext_secret`), the receiver keeps only what the
sender sealed (`bytes_only_sealed`), it keeps no count twice (`bytes_once`), and no nonce seals two
terms (`bytes_no_nonce_twice`). It runs: a byte run keeps something (`bytes_runs`).

**Red case** (`cipher-spike/Red.lean`): `misframing`, a sender that writes its count in the head and
seals under the next count. Over terms it is the toy's sender, so no claim of terms sees it; a person
reading the adopter's cipher lines had to. Here `misframing_is_not` proves it is not the toy's sender
over the wrapper. Seen red: with the fault taken out (sealing under the count), the proof fails, and
the check fails. `run.cpp` shows the same in C++: a misframed frame is refused by `open`.

**Proofs.** The draft (one automatic tactic each) proved five statements (`read_frame`,
`read_frames`, `read_of_opn`, the stand-in's `only` and `inj`). Seven were left and each went to its
own Haiku agent: `opn_frame`, `reach`, `pb_prefix` (with one helper it added), `bsender_is`,
`breceiver_is`, `bytes_runs`, `misframing_is_not`. All seven proved, each in under a minute; none by
hand, none refused. Thirteen theorems audited on Lean's three axioms.

## 3. Size, adoption, limits

**The trusted part.**

| | before | after |
|---|---|---|
| `Network.lean` | 303 lines | 303 (unchanged) |
| `trusted/term.h` | 110 | 110 (unchanged) |
| `trusted/frames.h` | none | 115 (68 of code) |
| `Frames.lean`, what is trusted (definitions, before "Proved once") | none | 97 |
| per adopter, read by a person | its seal, open and framing lines | none |
| per cipher library, read by a person | (inside each adopter's lines) | its binding `A`, about 30 lines, once per library |

**What an adopter would change.** Replace its own sealing, opening and framing of windows with
`Strong::Frames` over a binding of its library; its ends lend payload windows to `seal` and hand
received bytes to `open`, and never touch a frame's bytes themselves; move its prover pin and
re-prove. Its claims are unchanged: they are of terms, and `Frames.reach` carries them.

**What is still read, and why.**
- `frames.h` against `Frames.lean`, once, here (the generator does not read the wrapper's own body,
  as it does not read `term.h`'s).
- Each library's binding `A`: that it calls the library with the key, the nonce and the windows it
  is handed. Once per library, not per protocol; strong-domains could ship the bindings it has read.
- The laws, by the library's definition and test vectors.
- **The generator rule, not written:** an end's bytes reach the network only through `seal`. `read`
  takes bytes that do not open as public, which is sound only because `Frames.Is` asks every byte
  string an end sends to be a frame. An end that wrote its own bytes beside a frame would be read
  wrongly. In C++ that needs a rule (a payload window lent only to `seal`; a frame window filled only
  by it), in the lint or the generator, as `Strong::Cipher` has today.

**What it cannot do.** The line falls at the K4. Whether a real AEAD behaves as the perfect cipher
against a network that computes (IND-CPA and INT-CTXT, a forgery's probability, how many messages one
key may seal) is the computational model, out of scope. Lengths are not hidden. Timing and other side
channels are not modelled. That the key is the two ends' alone, and how it got there, is the
binding's business, outside this. Terms of other sessions (G6) stay a named assumption. In this
spike the ends are written in Lean by hand, as network-spike's were, not read from C++. `opn` picks
the payload term classically, so `model/runs.h` cannot run it small: the payload's codec needs a
decoder (`bytes → Option Term`) for that.

## Recommendation

**Adopt**, as a queue item after item 56, once the owner reopens G4's "read per adopter" half. The
reason: what is read moves from once per adopter (and again at each change of its framing) to once
here and once per library, and a class of fault that no claim of terms can see (misframing, shown
here) becomes a proof that fails; a payload taken from a frame that did not open is ruled out by
`open`'s contract, tested in `run.cpp`, not yet proved of the C++. The cost is small and in the right
place: about 210 more trusted lines (frames.h plus Frames.lean's definitions), `Network.lean`
unchanged, one K4 that the prover already rests on, now stated at the bytes.

**Cost, agent time (a range; the generator's work is K1, not measured):**
- **In the prover:** 1 to 2 days. The generator reads `Strong::Frames` calls in an end as
  `frame`/`opn`; the rule keeping payload and frame windows to the wrapper; `exchange.py` writes
  byte ends and `exchange_claims.py` owes `Frames.Is`; a computable payload codec for run small;
  `Frames.lean` into the trusted part; the exchange sample moved from Lean to C++, with its red cases.
- **In one adopter:** half a day to a day: a binding of its library, its ends moved onto the wrapper,
  its pin moved, its claims re-proved (the drafts plus Haiku, as here).
