# Codex review of Strong::Frames, 2026-12-15

An external review by OpenAI Codex (codex-cli 0.174.0, its default model), before Strong::Frames was
merged, as the owner's decision asked ("yes, adopt it with the Codex review", 2026-12-15; docs/QUEUE.md
item 56, G4 superseded in part). Below: how it ran, each finding checked against the files and marked
by Claude Opus 5.5, what was fixed and in which commit, and Codex's review as it wrote it.

## How it ran

As docs/reviews/2026-12-15-codex-trusted-part.md ran:

- **Packet:** strong-domains alone, `git archive` of branch `adopt-frames` at `e3ee99a` (no gosh,
  goshlib or mosh files), in a fresh directory made a git repository so that what Codex changed could
  be seen.
- **Brief:** three questions: holes in what `Frames.reach` / `Frames.is` / `Frames.framed_reach`
  claim (and whether frames.h computes what Frames.lean says); the K4's wording; the lint's and the
  generator's reach (ways bytes get past the wrapper). "file:line, a concrete failing case where you
  can, how you know, the smallest fix; say what you did not check", at most 1,500 words.
- **Sandbox:** `codex exec --sandbox workspace-write`, network access off, `/tmp` and `$TMPDIR`
  excluded from writes, inside a private mount namespace in which `~/projects`, Claude's records,
  `~/.ssh`, `~/.gnupg`, the gh, burst, git-crypt and Anthropic config, `/tmp/claude-1000` and the
  agent's own work directory were empty. A probe through the real binary, in the packet, first
  showed each of those hidden, writes in home and /tmp blocked, writes inside allowed, network off.
  No secret, key or token was in the packet or the prompt.
- **Run:** 45-minute limit; exit 0, inside it. It left one new file, `REVIEW.md` (1,206 words), and
  changed nothing else (git status in the packet). It ran no Lean, build or lint; it syntax-checked
  C++ snippets on stdin, as it says.

## Marks

**confirmed**: checked against the files and true as stated; **plausible**: true by the reading but
not shown to reach a run, or depends on something not checked; **wrong**: not so. Fixes are in
`3089bc8`, each with a red case seen failing before it.

| # | Finding (Codex) | Mark | Why, and what was done |
|---|---|---|---|
| 1 | `Frames::act` takes any term as the user's value; the model has only `secret (i+1)`. Handed `pub( 1 )`, the sender seals a public value and every secrecy claim's premise is false of the run; a malformed `Term::make( PAIR, 0 )` dereferences null in `bytes_of` | confirmed | `trusted/frames.h` act passed `given` on unchecked; `exchange.py` reads act's argument as `Network.given i`. **Fixed (3089bc8):** act ends the process unless `given` is a secret atom with n at least 1 (also refuses the malformed pair). Red: `frames/run.cpp`, `run public`, sealed it before, aborts now (frames/check.sh). That a real payload is user bytes, not a secret atom, is a limit of the term model, stated in the README. |
| 2 | One pair of states, one binding are assumed: a copied or reset sender reuses nonce 0; the wrapper drives any E (one that keeps the plaintext, or picks its own frames); a second binding with the key; keys across restarts | confirmed | Nothing in C++ or the lint stopped a copy, `operator=`, or `take`/`act` of another class. **Fixed (3089bc8)** as far as the lint can see: outside frames.h it refuses a copy or move of an end, `operator=` (any method of an end that is not const), and the wrapper driving an end not in `FRAMED_ENDS`; red cases in `test_prooc.py` (frames_cases), each accepted by the rule as it was. Key exclusivity (one binding, wrapper, pair of ends, session; never reused) is not visible to a lint: **said** as part of the K4 (Frames.lean's head, frames.h, README). |
| 3 | The K4 as formalized is delivery only; confidentiality (that an observer learns no more than `Knows` from the bytes) is a separate assumption not stated in `Reach`; README says "no nonce comes twice" where `SealedOnce` is "no nonce seals two different terms" | confirmed (wording) | `Frames.Reach` constrains only what is handed; the old wording said "nor learn a payload ... without the key" in prose but presented `Reach` as the whole K4. **Fixed (3089bc8):** the K4 is stated in two halves, delivery (formal, `Reach`) and confidentiality (read through by every secrecy claim), of one key and session, with what shows each wrong; the nonce sentence corrected. No proof changed. |
| 4 | `Laws` do not pin the concrete decoder: Lean numbers are unbounded while frames.h writes eight bytes; an injective extension for large numbers would make Lean open payloads C++ rejects; `Laws` allow an `unhead` that accepts short input | plausible, not fixed | Codex says these do not refute the theorem. The person-read obligation is that frames.h is `frame`/`opn` for some `F` keeping the laws; a disagreement exists only on payloads holding a number of 2^64 or more, which no end can seal (C++ numbers are uint64_t), so under the K4's delivery half none is ever handed. Making it exact (a `Spec` restricted to representable terms) is a change to the trusted definitions and the theorems; recorded as a refinement, not needed for soundness of what is claimed. |
| 5 | Failure only as a prefix: `TAG` near 2^64 wraps a frame's length; deep payloads recurse; `bad_alloc` in noexcept calls `terminate`, whose handler need not abort | confirmed (TAG), plausible (rest) | **Fixed (3089bc8):** `static_assert( TAG <= 4096 )`; red: a binding with `TAG = UINT64_MAX - 16` compiled before, is refused now (frames/check.sh). A terminate handler may not return (the C++ standard), so the process ends; recursion depth is bounded by what ends seal (user atoms and the pairs an end builds), not by the network's bytes before they open. |
| 6 | The lint saw direct resolved calls only: a member pointer, a dependent `e.act( v )` in a template, any file named frames.h under strong/, `FRAMED_ENDS` unset silently disables it | confirmed | **Fixed (3089bc8):** the rule now sees every reference (`DECL_REF_EXPR`, `MEMBER_REF_EXPR`) to a method of an end that is not const, and refuses an unresolved `receive` or `act` in a template; red cases for a member pointer and a template, each linted ok before. A frames.h under strong/ is the program's copy of the trusted file, which adopters check byte for byte (trusted/README.md). `FRAMED_ENDS` unset: **said** in the README (the rule then checks nothing); coupling it to `from/A_B` is left for an adopter's tools. |
| 7 | Other methods are open: a public `reset()` breaks the nonce proof between acts; a part may hold the key in its own model; `last()` gives the plaintext out | confirmed (reset, part), by design (`last`) | **Fixed (3089bc8):** a non-const method of an end named outside frames.h is refused (reset among them); `exchange.py` follows the models an end's model imports for the key; red: a part holding the key was accepted before. `last()` is the user reading what was received, the purpose; what the program sends of it is outside the claims (README). |
| 8 | Run small invents sends: silence appended `pub( 0 )` to what was seen, and an invalid return threw out of the whole run; a claim that calls `receive` itself hands a sealed term raw | confirmed | **Fixed (3089bc8):** under `PROOC_FRAMED`, nothing sent adds nothing to `seen`, and a step whose end gives back neither form is not made; red: a claim that `pub( 0 )` is never seen was false run small before. The raw `receive` in a claim is **said** in the README and runs.h. |
| 9 | Acceptance is proved of terms; a program that always lends an empty out window still passes it | plausible, by design | frames.h ends the process on an out window shorter than the frame, so such a program accepts nothing and ends; `Accepts` is of the model (REQ8/PRO-2), not of the program's buffers. |

Codex found no discrepancy in the tree encoding of well-formed bounded terms, trailing-byte rejection,
the largest nonce, `unframe` against `read`, or the ordered mapping of frames, and said so; it
judged the Lean implication sound.

**Not checked by either:** a real binding (OpenSSL); the lint run on a real program; Lean run by Codex.

## Follow-up

**Finding 4, whether it blocks (Claude Opus 5.5, 2026-12-15): no.** The theorem is proved for every
`F` that keeps `Laws`, so the only question is whether frames.h is such an `F` on every byte string the
network can hand it. Where Lean and C++ could differ, on a payload holding a number of 2^64 or more
(an alias C++ cannot write, or a reserved encoding C++ refuses), a disagreement needs a frame that opens
under the key, and under the K4's delivery half only an end can seal one, and no end can seal such a
number (C++ numbers are `uint64_t`); a frame that fails to open is the same failure in both. So no run
inside the K4 reaches it, and no red case could be made: tried in reading only, not by a run. A
short `unhead` is likewise not frames.h's: it refuses a head of fewer than eight bytes
(`trusted/frames.h:122`). It stays recorded as a refinement: a `Spec` over representable
terms with exact eight-byte heads would make the person-read obligation exact rather than existential,
at the cost of changing the trusted definitions and the theorems; worth doing when a second binding
or a second codec makes the obligation harder to read, not before merge.

## Codex's review, as written

### Review of Strong::Frames

Reading of e3ee99aa, paths relative to `strong-domains/prover/`. **The Lean implication looks sound. The advertised transfer to the running program needs additional premises.** The sample admits a counterexample through the intended API.

#### Runs outside the proof

1. **The wrapper admits different user inputs.** `exchange.py:71–74` supplies only `Network.given i = secret (i+1)` (`Network.lean:57–59`). `trusted/frames.h:81–83` accepts any Term. In fact the positive lint case uses `f.act(s, Strong::pub(1), out)` (`test_prooc.py:1784–87,1825`). Use that call with a correct binding, fresh sample ends and enough space, then deliver exactly the returned frame to the receiver. The sender seals public 1 at nonce zero, and the receiver keeps public 1 (`sample/frames/sender.h:23–30`, `receiver.h:22–32`). Delivery satisfies the formal K4 by `Knows.sent`, and a passive observer need never decrypt anything. No generated run has this payload in either the sender's history of gifts or the receiver's noninitial state. In the actual history the gift is publicly known, contradicting the intended secrecy claim (`claims/FramedSender_FramedReceiver.claims.cpp:16–25`). Require a nonzero secret atom at entry, preferably construct it from a checked ID inside the wrapper, and state the user's secrecy obligation. Otherwise model arbitrary gifts and weaken the claims. Checking also prevents malformed gifts such as `Term::make(Term::PAIR, 0)`, whose missing parts cause a null dereference during serialization (`trusted/term.h:28,45`).

2. **One pair of states and one binding are assumed.** `Frames.lean:128–137,286–288`, `trusted/frames.h:63–84,200`. Copy a fresh sample sender, then act once on each copy with different valid secrets through the same wrapper. Both frames use nonce zero. No receive or forgery is needed. Assignment from a fresh sender has the same effect. Copying a stateless wrapper alone with the same key and continuous end state is harmless. But any wrapper can drive any end. A second binding can accept its own traffic into the original receiver. Even the original wrapper accepts an unrelated E whose receive saves the decrypted argument or whose act chooses arbitrary frames. This grants access without extracting the key. Put the two fixed end types and binding under exclusive session ownership, prevent copying/reset under a live key, restrict binding access and retire keys across restarts. Old valid frames from outside this history can violate K4 without breaking AEAD. README.md:744–747 acknowledges session and key exclusions but gives no enforcement.

#### What K4 says

3. **Delivery is weaker than confidentiality.** `Frames.lean:13–18,74–77,125–133`, `trusted/frames.h:38–42`, `README.md:198–205`. Send once using the transparent cipher in `frames/Instance.lean:22–28` and stop. The observer reads the entire secret. No delivery premise was tested. Even replay satisfies it. The same argument works for passive key recovery. Conversely, even after recovering the real key an observer might deliver a new frame that the symbolic network cannot construct because its history still does not derive K. The world records symbolic messages, with no relation from actual observer knowledge to `Knows`. State a separate confidentiality assumption or explicitly include that relation in K4, accounting for permitted leakage and the representation of secrets. Limit the theorem's conclusion to predicates on projected worlds.

   The precise delivery counterexample is a *delivered* string whose read term is underivable at that prefix. Failed parsing gives public zero. Replays are allowed. An unseen valid frame need not violate the premise either. After two distinct payloads under one nonce, `Knows.twice` gives K and `make` permits fresh frames of public payloads (`Network.lean:32–41`). Key recovery and forgery are warnings about the cipher assumption, not equivalent tests of Reach. Also change “no nonce comes twice” (`README.md:730–731`) to “no nonce seals distinct terms” or count occurrences (`Network.lean:52–55`).

#### The trusted implementation

4. **Laws do not specify the concrete decoder.** `Frames.lean:39–69`, `trusted/frames.h:89–168`. Lean numbers are unbounded. Truncating public 2^64 to eight bytes collides with public zero. Extending the codec injectively using a reserved tag instead makes some plaintexts decode in Lean that C++ rejects. The toy proof uses unary numbers (`frames/Instance.lean:28–45`), so it establishes consistency only. Also, Laws allow unhead to accept short inputs and impose no TAG expansion. For example, take identity encryption/decryption, let unhead accept empty as zero, and injectively encode public zero as empty and all other terms with a nonempty prefix. Empty input then opens in Lean. For genuine eight-byte heads there is no spare eight-byte string for an alias, since round-trip forces a bijection on the finite domain. These differences do not refute the theorem. Specify bounded representable terms, exact whole-input decoding on that domain, eight-byte big-endian heads and fixed expansion over supported lengths. Require the binding to implement one stable function pair, distinguish operational failure from authentication rejection, and document bounds. Test vectors cannot establish universal laws.

5. **Failure is only a prefix argument.** `trusted/frames.h:44–48,99,124,136–141,153–160`. With TAG = UINT64_MAX − 16 and a nine-byte atom, len wraps to zero. An empty output passes and the header write is out of bounds before the binding runs. TAG = UINT64_MAX also wraps the input minimum to seven. These are pathological configurations, easily excluded by static and checked subtraction bounds. Recursive parsing/serialization needs a depth or stack bound. Allocation exceptions escaping noexcept invoke terminate, whose handler need not abort. Require fail-stop behavior and private buffers published only after successful return. The model omits the interrupted step, including any state mutation before abort.

#### Enforcement and tests

6. **Lint checks resolved direct calls only.** `rules/through_frames.py:21–36`, `rules/names.py:99–104`, `lint.py:256–270,301–312`. Taking `auto p = &FramedSender::act` and calling `(s.*p)(v)` leaves no direct method callee to match. A dependent `e.act(v)` in a generic helper also escapes when only the unresolved template body is visited. Any strong-directory frames.h gets the exemption. Missing or misspelled FRAMED_ENDS silently disables coverage, as does domain-only RULES. `prove.sh:78–92` does not couple these settings to the exchange. Derive actual C++ declarations from the exchange, require full lint, identify the trusted definition exactly, and restrict method access in C++ or reject indirect references and unchecked instantiations.

7. **Other methods are open.** `exchange.py:78–89` searches two strings in one model. A public reset that sets count to zero needs neither string and breaks the nonce proof between acts. A helper part can hide key construction in its imported model (`README.md:272–279`). Even the sample exposes `last().n()` by value (`sample/frames/receiver.h:41–44`, `trusted/term.h:26`). Sending that number separately is explicitly out of scope. Restrict external mutators, inspect dependencies transitively and name plaintext consumers as trusted.

8. **Run-small invents sends.** `model/runs.h:97–110,256–276,288` appends public zero for silence. A claim excluding public zero from seen fails on the receiver's first act despite holding in Lean. Use optional output and skip insertion. Invalid returns throw out of enumeration instead of pruning just that branch. Also document that direct replay calls in claims (`exchange_claims.py:338–353`) invoke raw receive on sealed history entries. For instance, passing the first sent term directly to a fresh sample receiver stores a seal, while take stores the secret inside. Both the C++ claim and its generated formula can agree on the wrong experiment. Provide a helper applying unframe for actual replay checks.

I found no discrepancy in well-formed bounded tree encoding, trailing-byte rejection, maximum nonce handling, unframe/read agreement or ordered list mapping (`Frames.lean:88–105,175–179,211–213`). Generated outputs are singletons. The reverse direction, including actual successful acceptance with available buffers, is unproved. A program that always supplies an empty output still passes the term-level acceptance obligation (`exchange_claims.py:456–473`).

I syntax-checked the sample calls, copies, member pointer and template with C++20 on stdin. No scratch files, execution, Lean, build, lint run, real binding or independent proof audit.
