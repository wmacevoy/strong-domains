# Fresh review of Strong::Frames round 7 (the bytes opaque), branch `frames-opaque` at 8bbea07 (2026-12-15)

A review by Claude Opus 5.5 (a fresh agent, given the branch, every earlier Frames review and the
owner's brief for the round, not the author's reasoning), recorded here by the author as written. Its
verdict: **RELEASE**. Its N1 (an empty frame taken as sent) and N2 (the wrapper copyable) were fixed
after it, red first (its own red cases, `frames/empty.cpp`, `frames/copied.cpp`, seen passing before,
refused after, in frames/check.sh); N3 (frames.h's words on false) and N7 (the README's Held paragraph)
corrected; N4 said in FINDINGS (equality is proved not to leak per operation). N2's other half (the
codec, holding the key, kept by value: a copy of secret data) is left for the owner.

---

# Fresh review of Strong::Frames round 7, branch `frames-opaque` at 8bbea07 (base 50ac108), 2026-12-15

Reviewer: Claude Opus 5.5, a fresh agent who did not write the change. Read: the diff, Frames.lean,
Sound.lean, Network.lean `Ops`, trusted/frames.h, trusted/term.h, exchange.py, prove.sh, frames/
(check.sh, EqRed, EqNow, Renamed, Instance, run.cpp head), sample/frames/framing.h, the README's Frames
parts, FINDINGS' top entry, the four earlier reviews.

Ran: `frames/check.sh`: green, 1m52s ("12 operations an end may call, each a field of Network.Sound; 2
a codec's alone ...; 32 theorems, Lean's axioms only; ... the equality leak refused ...; 21 cases").
`exchange/check.sh`: green (nonced.h's seal proved pub 0). Two C++ red cases (appendix), each run.
Not run: prove.sh. Not read line by line: the Haiku proofs (the kernel checks them; check.sh checks
their axioms).

Marks: **confirmed** (a run, or a reading that cannot be argued), **plausible**, **by design**.

**Verdict: RELEASE.** The hold was over the equality leak, and that is closed: `Ops.sealable`
(Network.lean:301-312, term.h:75-86) lets only a `pub` be a nonce and the key or a `pub` be a key, in
Lean and C++ alike (read side by side). `Ops.sound` is now proved for every `Merge`, two values made
one included (Sound.lean:43-45, 243). The reviewer's EqRed.lean is refused at `same_value` (check.sh:43-45,
seen in the run), and EqNow proves the clear nonce the same either way. Nothing new lets an end leak a
value or an equality. The new findings are low. Two are one-line fixes in frames.h, and I would make them
before an adopter uses the wrapper (N1, N2), but they do not need a hold.

## 1. The earlier findings

| Finding | Now | Where |
|---|---|---|
| Codex 1/1 any term as given | closed | frames.h:121; check.sh `run public` |
| Codex 1/2 one state, one binding | closed for ends (lint); one wrapper and key is the K4 (but see N2) | frames.h:51-55 |
| Codex 1/3 K4 wording | closed, rewritten of the codec | Frames.lean:21-35 |
| Codex 1/4 Laws vs concrete decoder | left the trusted part (the decoder is the adopter's) | Frames.lean:9-15 |
| Codex 1/5 TAG wrap | left the trusted part: the sample's own | framing.h:34; check.sh huge.cpp |
| Codex 1/6, 1/7 lint reach, other methods | unchanged, closed | rules/through_frames.py |
| Codex 1/8 run small invents sends | closed | check.sh silent claim |
| Codex 1/9 acceptance of terms | by design | - |
| Codex 2/1 plaintext past the codec's bytes | left the trusted part; the sample hands its payload codec exactly its room | framing.h:45-49; frames.h:163 wipes on failure |
| Codex 2/2 open errors | closed | frames.h:99-102 (`FAILED` refuses) |
| Codex 2/3 nonce after rollback | closed: spent before the codec sees it | frames.h:159-161 (per wrapper: N2) |
| Codex 2/4 codec proof stops before C++ | left the trusted part: now the adopter's, owed by nothing | prove.sh:82-86; exchange.py:51-52 |
| Codex 2/5 aliasing of in/out/len | still open, a stated precondition | frames.h:36-37 |
| Codex 2/6 copy, reentry | closed for the end | frames.h:94-96, 134-139 |
| Codex 2/7 in place | left the trusted part (the sample's binding) | framing.h:12-14 |
| Codex 2/8 dead-store wipe | closed (volatile) | frames.h:141-147 |
| Codex 2/9 pair through Fields | closed (run.cpp) | - |
| Fresh 1 secret/secret_number | closed (CODEC_ONLY, proved unsound) | exchange.py:90; Sound.lean:270-291 |
| Fresh 2 Codes/Laws owed | left the trusted part: the adopter's, nothing owes it | prove.sh:82-86 |
| Fresh 3 failed seal | closed: seal, then commit | frames.h:105-107, 124-126 (cousin: N1) |
| Fresh 4 nonce once | closed (per wrapper: N2) | frames.h:159-161 |
| Fresh 5 cipher length | left the trusted part, inside `Hides` | Sound.lean:364-366 |
| Sound: equality leak | **closed** (above) | Network.lean:301-312; EqRed refused |
| Sound: Hides owed by nothing | now a named K4 of the adopter's codec; the sample's failure kept as red | Sound.lean:359-366; Renamed.lean `fields_not_hides` |
| Sound: Hides only one to one | closed (`Merge`) | Sound.lean:364 |
| Sound: listed.py reads names only | still open (FINDINGS says so) | - |
| Sound: FINDINGS fresh 4 mislabelled | corrected | FINDINGS round 7 |

Fresh 2 and Codex 2/4 had been closed by prove.sh owing `Codes`. That check is gone, by the owner's
choice: "the codec is its Spec" is now the adopter's (Frames.lean:12-15). By design and stated, but a
real widening of what an adopter carries.

## 2. New

**N1. A codec that writes an empty frame makes a proved claim false (confirmed by a run; low).**
`sealed` accepts `k == 0` (frames.h:162). `act`/`take` then return true with `len` 0, which frames.h:22
and README:790 define as "nothing to send", and they commit the end's step. `Frames.bytes` has that
frame sent, so `seen` holds `sealed n p`. `Laws` allows it: `frame 0 (pub 0) = []` with `opn [] = (0, pub 0)`,
and no other frame written. A claim that the network has a frame ("every count reached is seen") is
proved and false of the run. Every real AEAD writes at least TAG bytes, so this needs an odd codec, but
the codec is now the adopter's with a single law. Red: `empty.cpp`. Fix (one line): refuse `k == 0`
at frames.h:162, or add `frame n p ≠ some []` to `Laws`.

**N2. The wrapper is copyable, so "never one nonce twice" holds per copy (confirmed by a run; low).**
`Frames<C>` has no deleted copy (frames.h:84-193), and the lint refuses copies of ends, not of the
wrapper. Copy a wrapper, let the first copy's seal fail after the library used nonce 0, and the second
copy hands nonce 0 to the codec (the same key) again. That is the case Codex 2/3 closed. Red:
`copied.cpp`. The K4 says "one wrapper", so this is covered on paper. Fix:
`Frames( const Frames& ) = delete; Frames& operator=( const Frames& ) = delete;`.
Related (by design, raise once): `explicit Frames( const C& c ) : c_( c )` holds the codec by value
(frames.h:87, 190), so a codec that holds its key is copied with it. The owner's recorded preference is
that the cipher gets a pointer, not a copy of secret data. An adopter can avoid the copy by making C hold
a reference to the key, but frames.h's "held by value" (line 42) invites the copy.

**N3. frames.h contradicts itself on what false means (confirmed by reading; low).** Lines 58-59 and 90
say `take` and `act` "give back false when there is nothing to send". The code returns true with `len`
0 when the end gives back `pub( m )` (frames.h:154-155, 107-109), as line 22 and README:790 say. A
program that reads false as "refused, end the link" would end it on every quiet step. Fix: line 59 and
line 90 say "false: refused; true with len 0: nothing to send".

**N4. Equality is closed per operation, not stated per run (by design; low).** `Ops.sound` is of every
merge. `End.Respects` and `Reach.rename` are stated for one-to-one renamings only (Sound.lean:79, 308),
because `Knows.twice` is not merge-invariant. So no theorem says the clear is the same whether two
given values are equal or not. By parametricity it follows for an end built from the list, together
with `sealed_once` (I found no end that leaks equality, and the leak would need ops that do not keep a
merge). Sound.lean:22-25 and README:214-216 say "none [operation] tells ... whether two are equal", and
that is accurate. FINDINGS' "the equality leak closed" should say "per operation". A merge form of
`sender_respects` would cost little: its proof already goes through `hρ.merge`.

**N5. A published interface changed meaning (by design; raise).** term.h's `seal` and `opens` now give
`pub( 0 )` and false for a user's value as key or nonce, where before they sealed. Generated models and
C++ agree, so no proof is wrong. But a program that gives term.h's declarations bodies of its own
(term.h:9-11) must now add `sealable`, or its model says less is sent than is. The owner asked for the
change. It should be a line in the adopters' notes. I found no use in gosh.

**N6. The network can make a replying end refuse for good** (a reply its codec cannot seal spends the nonce; the retry is refused). It costs availability only. By design, and stated in FINDINGS.

**N7. Stale prose (confirmed; low).** In README:729-741, the Held paragraph still says the adopter's
codec "is a domain proved to BE its pe and pd" and "prove.sh owes, of the payload codec a pair names
(`frames P`)". Round 7 removed both. The round-7 sentence after it supersedes them without saying so.

Checked and found sound: `got`/`read`/`unframe` against `take`; seal-then-commit on both paths; `sealable` in Lean and C++ (`Cipher::open` too); `Hides` over `Merge` also makes codec success merge-invariant; the prover names no program.

## 3. Verdict

**RELEASE.** The equality leak that held the merge is closed in the trusted statements and in term.h,
and its red case is refused for the stated reason. `Hides` is a named K4 with the sample's failure kept
as red. The theorems are unchanged in shape and green on Lean's axioms. N1 to N3 are one-line fixes to
frames.h, which I recommend making before the "not for adopters" line is lifted. None makes an end leak
a user's value or an equality.

## Appendix: red cases (now prover/frames/empty.cpp and copied.cpp)

`empty.cpp` (g++ -std=c++20, run: `act 1 len 0 count 1`):

```cpp
struct Empty {
  bool seal( uint64_t n, const Term& p, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  { if ( n == 0 && p == pub( 0 ) ) { len = 0; return true; } return false; }   /* frame 0 (pub 0) = [], else none */
  Opened open( subarray<const unsigned char*> in, subarray<unsigned char*>, uint64_t& n, Term& p ) const noexcept
  { if ( in.size() == 0 ) { n = 0; p = pub( 0 ); return Opened::YES; } return Opened::NO; }
};
struct End { uint64_t count = 0;
  Term act_gives( const Term& ) const noexcept { return pair( pub( count ), pub( 0 ) ); }
  void act( const Term& ) noexcept { count++; } /* receive_gives/receive: pub( 0 ), nothing */ };
// Frames<Empty> f( Empty{} ); f.act( e, Term::make( Term::SECRET, 1 ), out16, len ) -> true, len 0, e.count 1
```

`copied.cpp` (run: `first 0, second 1, nonce 0 handed 2 times`):

```cpp
Frames<Rec> w1( Rec{} );
Frames<Rec> w2 = w1;            // compiles
w1.act( e, secret 1, ... );     // Rec::seal sees nonce 0, fails: refused, e not stepped
fail = false;
w2.act( e, secret 2, ... );     // Rec::seal sees nonce 0 again: true
```
