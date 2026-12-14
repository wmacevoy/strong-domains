# kotlin-coffee: the ABI's borrow, in Kotlin, against the restrictive style

An experiment (branch `strong-domains-kotlin`, 2026-12-13), not part of the prover. The question
(the owner, 2026-12-13): a proved domain may allow more in its ABI than copies and events, a borrow
among them, and keep the restrictive form for when it is distributed. In Kotlin, what does that
save in time and heap, and what does it say about a prover and the domain rules?

The toy is strong-coffee's machine (Credit, PodRack, WaterTank, Machine, `vend`, Line), as
https://github.com/wmacevoy/strong-coffee `main` (7-claims) has it, plus three borrows on Line: a
window lent to read (`addAll`), a window lent to write (`serveInto`), and an emplacer lent to give
values out (`serveTo`, `src/trusted/Emplacer.kt`). The prover is **mimed**:
a text-level checker of the borrow rules, and the claims tested on seeded inputs, not proved.

```sh
pixi install        # Kotlin 2.5 and an OpenJDK into .pixi/ here; nothing system-wide
sh run.sh [seed] [commands]
```

| Path | What |
| ---- | ---- |
| `src/strong/Coffee.kt` | the domains: private state; values, or a borrow lent for one call, across the ABI |
| `src/trusted/Emplacer.kt` | the emplacer: lent to put values out, in turn, with no index and no read; trusted, not proved |
| `src/events/Coffee.kt` | the restrictive style: immutable data classes, a command in, events out (decide / evolve) |
| `src/edge/Endpoint.kt` | both forms, one domain: the events protocol served by the strong domains, at an edge |
| `claims/*.claims.kt` | what is claimed of each class, by hand, as a test that is not run as written (`claim`, `all<Int>()`, `holds`) |
| `generator/` | the claim generator: reads `src/strong`, writes what is owed, runs it and the claims small, keeps each domain's result by key ([below](#the-claim-generator)) |
| `gen/` | what the generator wrote this run: each domain's ABI, language-neutral (`.abi`), what is owed of it in words (`.owed`) and as Kotlin (`Owed.kt`) |
| `src/Experiment.kt` | one seeded stream answered three ways; conformance, then bytes and time per command |
| `mime/borrow_check.py` | the mimed reader: rules M1 to M6 (its docstring); `mime/red/` one case each must refuse |

The events style is a common Kotlin domain-driven-design shape written for this experiment. It is
not the code of the JetBrains post (https://blog.jetbrains.com/kotlin/2025/04/domain-driven-design-guide/),
which refused the fetch (403) and was not read.

## Results

Run on an Apple M3, OpenJDK 27.0.1.1, kotlinc 2.5 (conda-forge), 200,000 commands. Bytes are the
JVM's own count for the thread (`ThreadMXBean`), after warming; times are a median of 7 runs, rough,
not a benchmark harness.

| | seed 20261213 | | seed 7 | |
| --- | ---: | ---: | ---: | ---: |
| style | bytes/command | ns/command | bytes/command | ns/command |
| events | 296.7 | 68.9 | 298.9 | 88.6 |
| strong | 0.0 | 17.5 | 0.0 | 19.7 |
| edge | 61.9 | 22.8 | 62.0 | 24.7 |

The bytes repeat to a byte from run to run; the times move by a fifth (events, 69 to 89 ns), so
read them as "several times", not as a ratio. (With the emplacer's command added the stream changed:
an earlier run without it gave 347 / 0 / 64 bytes.)

By kind of command (seed 20261213, bytes/command):

| style | coin | buy | refund | restock | fill | status | add | serve | addAll | serveInto | serveTo |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| events | 89.7 | 56.8 | 80.0 | 80.0 | 96.0 | 0.0 | 204.1 | 221.1 | 4718.1 | 290.1 | 284.4 |
| strong | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| edge | 48.0 | 32.5 | 32.0 | 48.0 | 48.0 | 0.0 | 48.0 | 32.0 | 363.0 | 262.9 | 199.8 |

- **What allocates in the events style** is the copy of the aggregate per change (`tickets + t`,
  `drop(1)` copy the line; `copy()` the machine), and the copy at the ABI (`slice` boxes the lent
  window). `addAll` is the worst: a copy in, and a copy of the line for each ticket added.
  The JIT's escape analysis removed none of it that the counter can see.
- **Strong allocates nothing**, in every kind: values in and out, the caller's window lent and
  read where it lies, the caller's buffer lent again for every `serveInto`, and one emplacer onto
  it, made once, lent again for every `serveTo`.
- **The edge** pays only for the protocol: a command, an event and its list, 32 to 48 bytes; the
  windows' boxed lists where the protocol carries a list. The domain under it adds nothing. So the
  restrictive form, kept for distribution, costs about a fifth of the events style here, and none of
  it co-located.

Checked, and each check seen to fail once (SE1/T3): conformance PASS (all three answer alike,
command by command), and FAIL when the strong Credit alone took a 50-cent coin (command 601);
the claim generator PASS (below), and FAIL when `serveInto` wrote one place past what it said it
wrote, and when `serveTo` put once more after its loop; the mime passes
`src/strong` (given `--trusted src/trusted/*.kt`, and refuses the emplacer without it) and refuses
all 12 red cases, each by the rule it names, while Kotlin compiles every one of them.

## The emplacer

`serveTo( out: IntEmplacer, most )` puts up to `most` tickets to `out`, in turn, and stops at the
first the emplacer refuses. Beside `serveInto( dst, at, most )`, what it no longer has to do or say:

- no bounds to check (`at < 0`, `most > dst.size - at`): it has no index;
- no frame to claim ("nothing of `dst` outside what it wrote changes"): it cannot name a place;
- it cannot read the caller's buffer, so what was there before is not an input.

What it must say instead, of every domain lent one: **a refusal is final** (no put after one), and
**the answer is how many were taken**. The generator owes the first of every operation lent an
emplacer (`gen/Line.owed`); `claims/Line.claims.kt` claims the second, against an emplacer that
refuses on request (`Recorder`), at every room `all<Int>()` draws. The caller makes one
`ArrayEmplacer` onto its buffer and `reset`s it per call: 0 bytes per call, as the window.


## What it says about a prover and the domain rules

These are findings of one toy, in one language; each is a proposal, not a decision.

1. **"Lent to read" is a type in C++ and a claim in Kotlin.** Kotlin has no `const T&`. Here it
   took three rules: a reading interface of `val`s only, no cast of a lent reading (`is Credit`
   then `pay` compiles: Kotlin's `const_cast`, red case `cast.kt`), and no override of a reading
   that writes (`reading_writes.kt`). A language-neutral prover could state it as a post instead,
   beside v10's `post( permutation( w ) )`: lent to read is `post( unchanged( w ) )`, proved, not
   trusted from a type. The generator owes exactly that of an array a body only reads
   (`gen/Line.owed`: `src only read: as it was lent`).
2. **Without a window type the frame is a claim again.** Lesson 11's point is that a call lent
   `w.sub( j, n )` cannot write outside it, so "nothing else changed" is free. Kotlin has no
   subarray; a window here is (array, at, length), the callee holds the whole array, and writing
   one past (`dst[at + n]`) is legal Kotlin, caught only by a claim. Either the prover proves a
   frame per call (the second invariant quicksort avoided), or a window is an object (frame by
   construction, an allocation per lend unless the JIT removes it). That trade is the next
   measurement.
3. **A new rule: no borrow across a suspension (M4).** The C++ design makes the lender promise no
   other thread touches what it lent during the call. In Kotlin a `suspend` call lets other
   coroutines run on the lender's state in the middle of the call, on one thread. The rule is
   checkable from the signature alone.
4. **The vocabulary shifts with the type system.** No unsigned primitive in common use, so every
   entry refuses a negative, a branch where the C++ type says it. A prover would rather have
   `@JvmInline value class Cents` with its invariant proved at each construction: a value whose
   type says what holds, as `bounded` does in gosh, and free in heap.
5. **The restrictive form belongs at an edge, not as a second model.** The events style restates
   every rule (`events/Coffee.kt`), and only conformance shows the two agree. The edge form keeps
   the rules in one home and is cheaper. So: one domain, two ABIs, the event one weak and outside.
6. **The mime is not enough, and shows why.** Text cannot see that a lambda is inlined (the mime
   refuses `forEach { src[it] }`, which is safe), nor what a name resolves to, and Kotlin's block
   comments nest (this broke a compile here, and the mime does not model it). A Kotlin prover would
   read Kotlin as its compiler does (the K2 front end), as this one reads C++ as Clang does. That is
   a dependency, so a proposal.
7. **Not exercised:** two windows lent for writing that are one array (the one-name rule): no
   operation here takes two. On the JVM `a !== b` at the edge is cheap; in a proved domain it is
   the caller's obligation, as in C++.

## Windows, measured (`bench/Window.kt`)

A trusted window, as `Strong::subarray` is to the C++: `IntReading` (read), `IntWindow` (read,
write, `sub`), each implemented by a **private** class, so a domain can name only the interface it
was lent and has nothing wider to cast to; `reading()` is a separate object, not the window, so no
cast gives writing back. Every `get`/`set` checks its bounds. Quicksort of 1,000,000 seeded ints,
median of 9, after warming:

| | time | bytes |
| --- | ---: | ---: |
| quicksort, (array, lo, n) | 53.6 ms | 16 |
| quicksort, each call lent `w.sub( j, n )` | 59.7 ms | 15,992,008 |
| sum, the array | 0.25 ms | 16 |
| sum, through a lent `IntReading` | 0.25 ms | 64 |

The interface and the bounds checks cost nothing measurable in a loop (the JIT removes them); the
cost is one small object per lend, about 24 bytes, which recursion does not let escape analysis
remove: 11% here. Run: `pixi run kotlinc bench/Window.kt -include-runtime -d build/w.jar && pixi run java -cp build/w.jar WindowKt`.


## The claim generator

Built 2026-12-13 (the owner: "have a sub-agent design and build one. have the same cache
principles as C++ for the same reasons"). It replaces `src/Claims.kt`, whose laws moved to
`claims/`. Like the rest here it is mimed: what it owes is **run small, tested, not proved**.

```sh
sh run.sh                                  # its step "== claims"; or alone:
python3 generator/generate.py [seed]       # 0 passed, 1 a failure or refusal, 2 the run broke
CLAIMS_CACHE=off python3 generator/generate.py    # every domain checked again
CLAIMS_CACHE_DIR=/shared/dir python3 generator/generate.py   # one cache for every working copy
python3 generator/generate.py --release X.Y.Z     # release the generator's files as that version
```

The C++ prover's one boundary, **what was read, as data**, kept:

| Part | Answers for |
| ---- | ----------- |
| `generator/Reader.kt` | Kotlin read by the compiler's own parser (the PSI of the `kotlin-compiler.jar` kotlinc runs, in `.pixi/`), into JSON: declarations, members, parameter types, and of each body what it assigns, what it calls on what, how each parameter is used. It parses and does not resolve; it decides nothing |
| `generator/owed.py` | the data into text: which operations are queries, how each parameter is lent, each domain's ABI language-neutral (`gen/D.abi`), what is owed (`gen/D.owed`) and the Kotlin that runs it (`gen/DOwed.kt`); refuses what it cannot check |
| `generator/Small.kt` | what claims files and generated checks are compiled with: `claim`, `holds`, `all<Int>()`, the walks' arguments, the snapshot a query is compared by, the runner |
| `generator/generate.py` | the command: the order of the steps, the keys, the cache, the version |

**What is owed with nobody writing it** (`gen/*.owed`; 37 statements for coffee). Of each class:
a new one satisfies `invariant()` (it must have one, public, `(): Boolean`, as the C++ requires);
each public operation, from states reached by public calls, throws nothing (Kotlin's memory error:
out of bounds, a division by zero, a cast) and leaves `invariant()` true; a **query** leaves the
state as it was, compared field by field through reflection. Kotlin has no `const` method, so a
query is read from its body: it assigns only its own locals and calls only queries (of its class,
of a field's domain, a function domain, or a short list of the standard library's reads); anything
not known to be a query is not one. An `IntArray` a body only reads (`a[i]`, `a.size`) is owed **as
it was lent**; one it passes on (`copyInto(dst, …)`) may be written, and its frame is its claims
file's to say. An emplacer lent (`trusted.IntEmplacer`): **a refusal is final**, and **nothing is
put after the call returns** (checked after every later call of the walk). Of a function (`vend`):
for every argument, and every reading lent saying anything at all, it throws nothing.

**What is claimed by hand** is a Kotlin file per class, `claims/D.claims.kt`, one function
`claimsOfD()` of `claim("…") { for (x in all<Int>()) { …; holds(…) } }`, compiled against the
domains, so every name and type is checked (a name that is not there fails the compile, and
nothing is kept). Read as written, `all<Int>()` is every Int; **run small** it is the first and
last 8, the 17 around zero, each number in the domain's text, in its claims file and in the ABI and
claims of what it uses (and one either side), and 24 seeded others. A walk of the owed checks
draws half its arguments from those numbers as they are, and calls a seeded few of the class's
operations (200 objects, 200 calls each). A false `holds` says which claim, the file and line, and
where each open loop was:

```
  FAIL Credit: claim "a coin is taken only when it is 5, 10, 25 or 100 and the balance stays at most 1000": holds(…) is false at Credit.claims.kt:12, with the loops at 50
    claims/Credit.claims.kt:12: holds(taken == ((cents == 5 || cents == 10 || cents == 25 || cents == 100) && cents <= 1000 - before))
```

### The cache

As the C++ prover's (`prover/prove.sh`), for its reason: "development that checks n domains for
the n+1 domain is O(n^2) and it shows" (the owner, 2026-11-29). A domain whose key is in the cache
is said `PASSED`, as when last checked, and is not compiled or run; its text is still read every
run, since that is what the key is of. A domain's key is a hash of:

- the generator's **major.minor** while its files are as released (`generator/VERSION` holds the
  version and the hash of its four files); while they are not, that hash itself, so an edit
  nobody released re-checks everything rather than being served under the old number;
- the Kotlin and Java **versions** (read by the reader from the compiler it runs), not their bytes;
- the seed; the domain's own **text** (its declaration, not its file: the six domains share one
  file); what was **generated** of it this run; its **claims file**;
- of each domain its text or its claims file names, **only what a user may see of it: its ABI in a
  language-neutral form, and its claims file. Never its code.** A trusted file it names is in whole.

A key is written only for a domain that passed in a run that ended (the runner says `done` last):
a false claim, a refusal, a compile that fails, a crash, a signal or a tool that cannot start
keeps nothing. No path is in a key, and the cache is a directory any working copy may share
(`CLAIMS_CACHE_DIR`, default `build/cache`), never a link. Every key is kept: undo a change and
its old key is found again.

**Better than the C++ here** (`docs/STRONG_DOMAINS.md`, SHAPE-H, the third fear; queue items 46
and 49): the C++ key holds the key of each class used, which hashes its code, so a change inside
`MinMax` re-proves every user. Here a user's key holds the used domain's interface instead, so a
change inside Credit that keeps its ABI and claims checks Credit alone. Because an interface is
computed from its own domain's text and claims, never from another key, a cycle is no problem:
`vend` uses `Machine.CUP` and `Machine` calls `vend`.

**The ABI, language-neutral** (the owner, 2026-12-13, mid-build: "oopc shaped domains should be
interchangeable"): one line per public operation, sorted: its name, each parameter as a kind
(`i32`, `i64`, `bool`, `reading Credit`, `reading i32[]`, `window i32[]`, `emplacer i32`), its
result, and `query` where it is one; a public constant with its value. No parameter names and no
Kotlin. `gen/Credit.abi`:

```
Credit.balance() -> i32 query
Credit.insert(i32) -> bool
Credit.invariant() -> bool query
Credit.pay(i32) -> i32
Credit.refund() -> i32
domain Credit
```

A reading interface is named by the class that implements it (`CreditReading` is `reading Credit`),
as a C++ twin would take `const Credit&`. No `u32` appears: Kotlin has no unsigned type in use here,
and a range the code enforces is a branch in the body, not a stated range. A C++ twin of a domain
with the same contract would give the same ABI lines; it would **not** give the same claims yet,
since the claims are hashed as Kotlin DSL text. Matching them needs both readers to emit one
claims form (a generated contract statement, as `claims.py` makes of a C++ claims file); not built.

### Seen, with the output (2026-12-13, Apple M3)

| Change | Checked again | Time |
| ------ | ------------- | ---: |
| none (a second run) | nothing: 6 from the cache | 0.4 s |
| inside `Credit.refund` (`balance -= all` for `balance = 0`): ABI and claims kept | Credit only | 3.5 s |
| Credit's ABI (a method `isEmpty` added) | Credit and Machine (vend uses only `reading Credit`) | 3.6 s |
| Credit's claims (a `holds` added) | Credit and Machine | 3.7 s |
| the generator edited, not released | all 6 | 3.9 s |
| ... released as a patch, 1.0.1 | nothing | 0.4 s |
| ... released as a minor, 1.1.0 | all 6 | 4.0 s |
| back to 1.0.0 | nothing (its keys were kept) | 0.4 s |
| Credit takes a 50-cent coin (a false claim) | Credit, FAIL; cache 23 keys before, 23 after; the next run checks it again | 3.4 s |
| `CLAIMS_CACHE=off` | all 6 | 4.0 s |
| `Credit.insert` halts the JVM past 950 (as a signal) | `BROKE ... nothing is kept`; 23 keys before and after | 3.4 s |
| a second working copy, elsewhere, the same `CLAIMS_CACHE_DIR` | nothing (3.3 s: its own reader compiled once) | 3.3 s |

All six checked costs 4 s, of which the compile is 2.9 s and the run 0.7 s; a run from the cache
is the reader alone, 0.4 s. Each owed check was seen to fail once (SE1/T3), the domain broken on
purpose and restored: a read past `count`'s end (`ArrayIndexOutOfBoundsException`, "throws
nothing"), `fill` that does not run over (invariant), a put after the loop of `serveTo` ("a
refusal is final"), a Line that keeps the emplacer and puts to it from `add` ("nothing is put
after"), a `serve` that loops for ever ("did not end in 60 s"); the query check and the read-only
window check, by marking `add` a query and `serveInto`'s window read-only in the generated file.

### Where it departs from the proposal, and why

- **A raw `IntArray` at an ABI is not refused** (step 2 proposed it). The domains may not be changed
  here, and two of them take one. Instead the body says how it is lent: only read, owed as it was;
  passed on, may be written, its frame claimed by hand. The trusted window types of `bench/` would
  make this a type, as proposed; that needs the domains changed.
- **The generator's own files are in the key only until they are released** (the C++ key holds
  them always; queue item 45(g) says the key holds the major.minor, not the patch). Both: released,
  the version stands for its files; unreleased, their hash does.
- **A user's key holds the used domain's ABI and claims, not its key**, and the ABI language-neutral
  (above): queue items 46 and 49, and the owner's change mid-build.
- **No `pre { }` / `post { }`** (step 4): no domain here has a contract to read; not built.
- **One function per claims file**, `claimsOfD()`: Kotlin has no statement at a file's top level
  outside a script, and C++'s `CLAIM( name )` is one; the function is the smallest container.
- **Walks of public calls stand for "every reachable state"**; the C++ proof is induction. Each walk
  calls a seeded few of the operations, so that some go deep. Measured (a halt planted, then
  removed): Credit's walks alone reach a balance past 950, but no `refund` was called on one over
  250. A state no walk reaches is not checked.

### What it trusts, and what it cannot see

- **A used domain's claims are enough for its users.** Machine's check runs Credit's real code, but
  Machine's key holds only Credit's ABI and claims: a change inside Credit that keeps its claims
  is not run under Machine again. If Machine relied on something of Credit no claim says, that is
  not found. This is the claim-boundary K4 (SE1/D15), written: a proof would rest on the claims
  alone; a run small does not. When Credit itself fails, the run fails, so no user is green on it.
- **The reader parses and does not resolve**: a name is its text. A domain is "used" if its name
  appears; a call is a query's if the name on its left is a field whose initializer or type names a
  domain. A shadowing local, or a name reached through an alias, is not seen; M3 forbids most.
- **Queries read from the body are as good as the list of standard-library reads** (`owed.py`,
  `PURE`); a call not on it makes its caller not a query (the safe side: less is owed, nothing wrong
  is owed). A query's state is compared by reflection over the fields of package `strong`.
- **Run small is a sample.** `all<Int>()` is a few hundred values; a walk is 40,000 calls. A claim
  that passes is not shown true. The seed is in the key, so a result is a function of its key.
- **A version is not reused.** Release 1.1.0, withdraw it, release other files as 1.1.0, and the
  first one's passes are served. Nothing refuses that yet; the demonstrations did it once, and their
  1.1 keys were removed by hand.
- **Trusted, not checked:** `src/trusted/Emplacer.kt`, `Small.kt` (the harness), Kotlin, the JVM.
- **What it cannot see:** termination beyond 60 s a domain; concurrency; an operation's effect on a
  reading it was lent beyond the stubs it is given; whether `invariant()` says enough.

### Not done

Per-function keys (a stretch, queue item 49); one claims form shared by the C++ and Kotlin readers,
so a twin matches on claims too; `pre`/`post` read from a body; a domain made with arguments; a
domain lent to write (M6); proofs (no Lean here: model, owed and audit stay the C++ prover's); the
mime's rules (M1 to M6) moved into the PSI reader, which could now do them with no regular
expression; a refusal that keeps a key, as the C++ red cases do.
