# Codex review of the trusted part, 2026-12-15

An external review by OpenAI Codex (codex-cli 0.174.0, its default model), the owner's choice
(2026-12-14: "give 1 to an external reviewer: codex will likely catch more than I will"). Below:
how it ran, Codex's review as it wrote it, and each finding checked against the files and marked
by Claude Opus 5.5. Nothing has been fixed.

## How it ran

- **Packet:** files copied from `origin/main` of strong-domains (`cb034d1`) and goshlib (`0329664`)
  into a fresh directory, no gosh or mosh code: `prover/Network.lean`, `NetworkFacts.lean`,
  `trusted/term.h`, `trusted/README.md`, `README.md`, `exchange/`, `model/runs.h`, `model/forall.h`,
  the sample exchange with its claims and generated model, `sample/closed/tags.h`, and FINDINGS'
  gap (k) entry; goshlib's `proofs/ClientEnd_ServerEnd.claims.cpp` with `ends.h`, its proof, `red/`,
  `Opening.claims.cpp`, `cipher`, `link`, `link_state`, `nonce`, `opening`, `address` (headers and
  sources), `include/strong/term.h` and `CONTRACT-CHANGES.md`.
- **Brief:** the three questions (the trusted model; goshlib's claims and assumptions; the names
  "closed set", "text with a bound", `Strong::Cipher`), "file:line, a concrete failing case where
  you can, how you know, the smallest fix; say what you did not check", at most 1,500 words.
- **Sandbox:** `codex exec --sandbox workspace-write` with network access off and `/tmp` and
  `$TMPDIR` excluded from writes, inside a private mount namespace in which `~/projects`, Claude's
  records, `~/.ssh`, `~/.gnupg`, and the gh, burst, git-crypt and Anthropic config were empty. A
  probe through the real binary first showed: projects, transcripts, burst, ssh and the scratch
  directory's other files hidden; writes outside the directory and to home blocked; network off;
  writes inside allowed. No secret, key or token was in the packet or the prompt.
- **Run:** 45-minute limit; it finished well inside it, exit 0, about 67,000 tokens. It left one
  new file, `REVIEW.md`, and changed nothing else (checked with git in the packet). A reading
  review: it built nothing and ran no Lean, as it says.

## Marks

**confirmed**: checked against the files and true as stated; **plausible**: true by the reading
but not shown to matter, or depends on something not checked; **wrong**: not so. "By design"
marks something true that is a declared decision, not a fault.

| # | Finding (Codex) | Mark | Why |
|---|---|---|---|
| 1 | goshlib's ends and proof predate its claims (two-argument `receive`, `operator==`, address readers absent; goshlib's `term.h` copy lacks `Strong::Cipher`) | confirmed, already queued | `ends.h` has one-argument `receive` and no `==`; `include/strong/term.h` is the copy at `8a53569`. This is CONTRACT-CHANGES 67-70, written by the spec side with the claims and not yet done by the writer; Codex itself says to treat them as pending. Not a fault of the model. |
| 2a | SEC-2's `each_end_takes_only_what_the_other_sealed` holds of an end that keeps its first payload on every later packet, or clears `last` to the "nothing yet" `pub( 0 )` | confirmed | The `HOLDS` is `last == pub( 0 ) \|\| has( given_b, last )`: membership, not "the latest take", and `pub( 0 )` is both the sentinel and `opened`'s failure value. The comment ("what each end has taken is ... a value the other end's user handed") reads as more. |
| 2b | Both roles' `given i` is the same atom `secret (i+1)`, recorded even when nothing is sealed, so "never one of its own sent back" is not what the claim checks | confirmed, narrow | `Network.lean:57,92-95`. Quantifying over every run catches most reflection (a run where only A acts with i), but an end that takes its own reflected payload only after the peer has sent the same atom passes. The claim is weaker than its comment; the case is contrived. |
| 2c | A repeat that delivers the payload to the application again, with the state unchanged, passes `a_datagram_again_changes_nothing` | plausible | The ends of terms have no delivery output, only state; `Link::receive`'s `true` (`link.cc:48-59`) is outside the model. Holds only if the shipped `Link` could return true on a repeat with equal state, which its window (`link_state.h`) refuses: a gap in what the claim covers, not a found bug. |
| 2d | A transient OpenSSL failure on a genuine packet discards it unmarked, and a later copy is taken | plausible, low | `cipher.cc` cleanses and returns false without a mark; the later copy is then the first take, so nothing is taken twice. Only the word "handed" in the comment needs care. |
| 3a | A faulty server may clear its address on the first sight of some junk term, and every address claim still holds | confirmed | No claim bounds what an unauthenticated datagram does to the address: `the_server_has_an_address_only_once...` allows length 0, and repeats are inert. So the comment's inference "only a datagram the client sealed ... moves where the server sends" does not follow from the three claims. |
| 3b | An authentic newer packet with a default `Address()` keeps the old destination | confirmed, narrow | `link_state.h` `set_address` ignores length 0. Matters only if a caller hands `Address()`; the assumption "where a server sends is where the newest datagram it took came from" should say the source is always given. |
| 3c | The source is unauthenticated: a held fresh packet first delivered from B moves the server to B | by design | SEC-2 as declared: the server follows the newest authentic datagram, from wherever it came. |
| 4 | The model hides a seal's nonce: `Knows` has no rule giving `n` from `seal k n p`, so an end using a secret as nonce (`seal( key(), given, pub( 0 ) )`) is proved to keep it secret | confirmed | `Network.lean:31-39`: no `nonce` projection. A real AEAD's nonce is not hidden by the cipher. goshlib is unaffected (public counters), and `Strong::Cipher` takes only a `uint64_t` nonce, but the free `seal` in `term.h` accepts any term. Fix in the model (a rule `Knows (seal k n p) -> Knows n`) or in what the generator accepts. Sealing the key under itself (key-dependent messages): plausible, not covered by the perfect-cipher assumption as written. |
| 5a | `SealedOnce` asks only that sent seals with one key and nonce have equal plaintexts, weaker than SEC-3's comment "a sequence number it never gives twice" | confirmed, harmless | `Network.lean:50-53`. Identical re-encryptions and seals never sent give the network nothing in the model or under OCB; the comment overstates what is checked, the conclusion SEC-1 draws stands. |
| 5b | The assumptions say no second `Link` per role and key, but a standalone `Cipher` with the key, or `seal_window`/`open_window` (which do not count toward K-6), bypasses it | plausible | `cipher.h:44-63` is public. The assumption should read "the key is used only by these two ends' cipher", and say OCB's volume and forgery bound as the residual risk of reading it as perfect. |
| 6a | `Accepts` can be witnessed by an end receiving its own output and changing state (e.g. a "rejected" counter) beside a deaf peer | confirmed | `Network.lean:124-127`: any state change on receiving any sent term, including the end's own. It rules out an end that never changes, no more. |
| 6b | The honest test `what_one_end_seals_the_other_takes` uses `pub( 7 )`, `pub( 8 )`, `pub( 10 )`, never a `given` value, outside `Reach`; an end that refuses non-public payloads passes it | confirmed | Claims lines 143-158; the users in runs hand `secret (i+1)`. |
| 6c | A step that gives `none` vanishes from `Reach`, so run claims say nothing of a step that would commit a memory error | confirmed, covered elsewhere | `Network.lean:63-64`. Covered by each part's own proof that every method ends with no memory error (SEC-4's text); worth saying beside `Reach`. |
| 7a | "The same calls in the same order": `ends.h` spends the nonce and calls `sealed( true )`; `Link::send` calls `sealed( n != 0 )` after sealing, so on failure the two differ | plausible | `ends.h:37-42`, `link.cc:22-31`. The model's seal never fails; the person's reading should name the failure path (the state ends). |
| 7b | Payload lengths are visible (24 bytes of overhead) | by design | Lengths are declared out of scope in the claims' head. |
| 7c | `cipher.h` promises open "zeroes the would-be packet" on a refused length, but `cipher.cc:130-133` returns without zeroing | confirmed | The early return on `parts.refused()` writes nothing. A comment that is untrue of the code, in goshlib. |
| N1 | Names: "closed set" clear to prover readers, "closed class hierarchy" clearer to C++ readers; "text with a bound" fine for tags, "bounded sequence" for the general feature | plausible | A matter of taste for the owner; Codex says neither is misleading. |
| N2 | `Strong::Cipher` suggests a production cipher; "cannot read it" is untrue while `Strong::key()` is a free function any end may call, and `Term::part` is public | confirmed (the facts), plausible (the rename) | `term.h:27,54` are public; goshlib's ends call `key()` directly. The handle's opacity holds only as far as the generator refuses `key()` and `part` beside a handle, which this review did not check. `SymbolicCipher` is Codex's suggestion. |

Codex found no gap in the attacker's pairing, sealing with a known key, or opening (Dolev-Yao
composition), and said so.

**Not checked by either:** whether the generator refuses `part`, `key()` beside a handle, or a
non-public nonce; any Lean run; OpenSSL's behavior.

## Codex's review, as written

### Review of the pinned exchanges

**Do not sign off on the current goshlib claims from this proof.** Paths below use P for `strong-domains/prover`, G for `goshlib`, and Claims for `G/proofs/ClientEnd_ServerEnd.claims.cpp`. I compared the texts and worked the examples below by hand.

### 1. The supplied proof and ends predate the claims

Claims:96–158 says “compared whole” and calls `s.receive(5, up)`. G/proofs/ends.h:47–54,110–117 defines only one-argument receives and passes zeros for the source. Neither class supplies equality, address readers or the new wire `send`. The claims cannot compile against these ends. G/proofs/ClientEnd_ServerEnd.proof.lean:2628–2638 compares seven readers, 2664–2673 checks only two deliveries without addresses, and 2680–2690 omits both address invariants. Even the receive type at line 25 lacks P/Network.lean:67’s address. A file comparison shows G/include/strong/term.h ends at line 79 without P/trusted/term.h:78–104’s handle. The old free functions match.

Treat G/CONTRACT-CHANGES.md:536–593 items 67–70 as pending in this snapshot. Synchronize headers and ends, regenerate obligations, and require a fresh audit and red tests against these exact claims.

### 2. SEC-2 does not establish origin or once-only delivery

Claims:85–93 says “only what the other sealed”. Membership in the other user's inputs proves neither a seal nor correspondence to this packet. P/Network.lean:57,92–95 gives both roles the same atom for index 0 and records inputs even when nothing is sealed. A faulty receiver could keep returning its first valid payload on each subsequent fresh packet. Membership still holds. Even clearing `last` to the “nothing yet” sentinel passes. Lines 96–117 compare state alone. Delivering the same payload to the application twice with identical final state passes too. G/src/link.cc:48–59 makes the return flag consequential.

Record successful seals and deliveries by role, nonce and payload. Require a matching earlier peer seal and at most one delivery per nonce. Check the return flag on duplicates. The shipped window check at G/include/goshlib/link_state.h:181–196 does reject marked and too-old numbers.

“Handed” also needs qualification. If EVP initialization transiently fails on a genuine packet, G/src/cipher.cc:93–104 and G/src/link.cc:38–41 discard it before marking. A fresh copy can then succeed. Limit the real guarantee to previously accepted packets or explicitly assume reliable verification of valid inputs.

### 3. The address inference fails even before the acknowledged history gap

Claims:130–140 says “only a datagram the client sealed, taken for the first time, moves” the destination. After one good packet, `expected != 0` stays true. A faulty server could then clear its address on the first occurrence of a particular junk term and remember that it did so. Repeats are inert, `last` stays valid and the example still passes. Lines 120–127 never exercise a configured client. Prove a one-step rule for every receive from a reachable state, including configured clients. Require unchanged destination unless a server accepts a new high, then check the source directly.

There is also a real API exception to “where the newest datagram it took came from” (Claims:40). After source A, a higher authentic packet with default `Address()` refreshes the timer but retains A (G/include/goshlib/address.h:24–25, link_state.h:45–51,75–88,221–224). Require a populated source at the boundary. Even then, first delivery of a held fresh packet from B selects B. The source is unauthenticated. P/Network.lean:65–95 permits this, replay, reflection and arbitrary redirection, and records no outgoing destination.

### 4. The free seal function can hide a transmitted nonce

P/Network.lean:31–39,272 and P/NetworkFacts.lean:18–22,65–68 imply “no secret is known” for a singleton send `seal(key(), given, pub(0))`. It is covered by key equality alone, satisfies SealedOnce and has no nonce projection. A wire format transmitting that nonce exposes the input. Even `key()` itself is an allowed nonce. Restrict the free API to public fixed-width nonces as the handle does, or expose transmitted nonces in Knows and require their coverage. Also exclude key-dependent plaintexts such as sealing the key under itself absent a separate assumption. Ordinary AEAD security alone does not justify that case. Goshlib uses public counters.

### 5. SEC-3 counts distinct plaintexts in outputs

Claims:76–81 says “a sequence number it never gives twice”. P/Network.lean:50–53 asks only for equal plaintexts at equal key and nonce among sent subterms. Two identical encryptions pass, as do distinct internal seals whose results never appear together on the wire. Forwarding an old seal is indistinguishable from recomputing it. Track encryption calls or prove counter consumption separately. G/include/goshlib/link_state.h:147–173 does advance or stop on inspection.

Claims:20–30 should require exclusive, serialized use of the key by these two state machines, including no rollback or extra cipher calls. One Link per role still permits a standalone G/include/goshlib/cipher.h:44–63 cipher using the same key and nonce. Its public “neither counts toward K-6” window functions bypass accounting. State the production volume and verification-attempt assumptions and residual forgery risk when applying the ideal result to OCB.

### 6. “An honest run accepts” can witness rejection

P/Network.lean:97–127,221–239 permits either end to receive its own output repeatedly. A sender emitting a dummy and setting a rejected flag on its return suffices even with a deaf peer. Require an explicit successful peer delivery per claimed direction. Claims:143–158’s “it works, both ways” uses public 7, 8 and 10 outside Reach. An end can distinguish these with `is_pub` and refuse all actual user atoms on one path. Use `given` witnesses in reachable runs. Accepts does rule out empty starts. Since failed steps disappear (P/Network.lean:63–64), retain separate method safety proofs.

### 7. Narrow the byte-level assurances

Claims:29–39,50–52,61–62 assumes “in the same order”. G/proofs/ends.h:37–42 spends the nonce before sealing. G/src/link.cc:22–31 checks permission, seals, then records success or failure. Document the atomic successful-step correspondence and failure stops. SEC-1 is symbolic non-derivability of initially unknown atoms. Two possible payloads of different lengths are distinguishable by adding 28 bytes (G/include/goshlib/link.h:16–20), consistent with the stated exclusion.

Claims:162–172’s “within the datagram” needs real, live, correctly sized writable buffers and nonaliasing outputs. Opening proves arithmetic. G/include/goshlib/cipher.h:51–54 also promises “zeroes the would-be packet”, but G/src/cipher.cc:130–133 returns immediately on length rejection, leaving a 2049-byte buffer unchanged. Qualify that promise.

### Names and trust boundary

P/README.md:803–825 and strong-domains/FINDINGS-gap-k.md:3–5 describe a **closed set** clearly for prover readers. **Closed class hierarchy** better tells C++ readers what is closed within the proved construction paths. **Text with a bound** works for Tags. Use **bounded sequence** for the general numeric-vector feature. The invariant bounds element count, not allocation or Unicode validity.

**Strong::Cipher** risks suggesting production encryption to library users. **SymbolicCipher** fits this tree implementation. P/trusted/term.h:23–29,54,78–96 says “cannot read it”, yet an end can obtain the identical key via `Strong::key()` and use free operations. Enforce a handle-only subset if opacity matters. Public `part(2)` also reads sealed plaintext in ordinary C++, explicitly forbidden by P/README.md:676–682. For well-formed representable trees the listed operations match Ops, including unchanged failed handle opens.

### Not checked

I found no additional gap in symbolic pair composition, known-key sealing or opening. I did no builds, Lean checks, scratch scripts, generator enforcement tests, full proof audit, OpenSSL inspection or live transport tests.

## Follow-up

*(2026-12-15, Claude Opus 5.5.)* The confirmed findings about the model and the prover, fixed, each
with a red case seen failing before the fix:

| # | Fix | Commit | Red case |
|---|---|---|---|
| 4 | `Knows.nonce`: the network learns a seal's nonce (and `model/runs.h`'s `knows` with it; `NetworkFacts`' `Covered` asks a seal's nonce covered) | 9ed2257 | `sample/exchange/red/nonced.h`, a sender sealing with its user's value as the nonce: before, run small passed the secrecy claim and `nonced_fails` could not be proved; now both fail it (`prover/exchange/`) |
| 6a | `Accepts` (and `Codec.Accepts`): one end sends a term in a step of an honest run, and the other, handed it next, changes (`Network.Sends`) | 9ed2257 | `red/echoing.h`, a sender that counts each sealed term handed it, beside `deaf.h`: before, `Accepts` was proved of them, by the sender handed its own term back; now `echoing_deaf_accepts_nothing` |
| 6c | Said beside `End`: a step that gives `none` drops out of `Reach`, and that no method commits a memory error is proved of each class, in what is owed of it | 9ed2257 | (a comment) |
| N2 | `key()` and `Term`'s own stay public (the claims name the key by `key()`; `model/runs.h` reads terms by `part`); `Strong::Cipher`'s comment says what is promised, and the generator refuses `Strong::key()` in a class that holds a handle. Its other half, `part` in an end, was already refused | cc8d306 | `test_prooc.py` `ciphers()`, "the key beside a handle": read before the refusal |

Sizes: `Network.lean` 289 to 303 lines (16,533 to 17,747 bytes); `trusted/term.h` 106 to 110 lines
(5,578 to 6,007 bytes); `model/runs.h` 230 to 233. The exchange sample's proof stood unchanged
(580 MB peak); the network spike's `Toy.lean` followed the new `ok`. Not fixed here: 2a, 2b, 3a, 3b
and 7c are goshlib's claims and code; 5a is a comment there. goshlib's proof uses `Covered` and
`Accepts` and will need the same small changes when it moves its prover pin.

**The names (plausible, for the owner).** Keep **closed set**: it is the prover's word and its
README defines it; one gloss there, "a closed class hierarchy, in C++ words", would serve C++ readers
without a second name. Keep **text with a bound**: it names what is read (text, bounded by the
invariant), and "bounded sequence" would name a general vector feature that does not exist yet;
name it when it does. Keep **`Strong::Cipher`**: it is in the strong ABI adopters copy, so a rename
is a change to a published interface, and what Codex feared from the name ("suggests production
encryption") is answered by what term.h already says (a program with a real cipher gives these
declarations bodies of its own) and by the comment now saying what is promised. `SymbolicCipher`
would be more exact of the tree bodies and less of the declarations, which are what adopters use.

**The owner, 2026-12-15, on the three names:** "keep the names". "closed set", "text with a bound" and `Strong::Cipher` stay as they are; Codex's suggestions ("closed class hierarchy", "bounded sequence", "SymbolicCipher") are declined.
