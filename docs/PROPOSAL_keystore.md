# Proposal: keystore<T>, a secret held in locked memory and zeroed when it ends

Written by Claude Opus 5.5 on 2026-12-16, for the principal, as a time-boxed design (1.5 agent hours):
nothing built. Status: **decided in shape** (below; decision 2 revised the same day), nothing built. Run where it says *run* (on make,
Debian 13, Linux 6.12, g++/gcc; the prover at origin/main `34b11b0`); everything else is read, or from
memory where it says so.

## Decided

The owner, 2026-12-16, on the three questions this proposal asked, verbatim: "yes to all three, add
the fork finding". Then, the same day, revising decision 2, verbatim: "keystore wipe, memory locked
if available."

| # | Question | Decided |
|---|---|---|
| 1 | Trusted now, proved later? | Trusted now: keystore (~60 lines a person reads, like `frames.h`) in this repository's `prover/trusted/`, its claim written so the prover takes it over once it reads it: keystore<Key> first, keystore<T> after G16 |
| 2 | Platforms | **The wipe always; memory locked if available** (revised, below). In order: `memfd_secret` where it exists, **shared across fork** (no `MADV_DONTFORK`, no `MADV_WIPEONFORK`); else a private `mmap` with `mlock` and `MADV_DONTDUMP` (whose lock a forked child does not inherit: the user may re-lock after its daemonising fork); else neither. Which one was got is named at start and where the user reports its version: a weaker mode is visible, never silent (SE1/P4) |
| 3 | A forked child's keys | The design keeps the user's daemonising fork working (*The fork finding*, below) |

**Superseded, 2026-12-16** (SE1/U9): decision 2 first read "On a platform without it [memfd_secret],
refuse to start, never run weaker in silence". The principal found that it contradicts the user's
requirement that gosh work with Linux or macOS at either end (given to this proposal as a fact, not
read here): macOS has no `memfd_secret` (from memory), so gosh would not start there. What the first
decision guarded is kept by naming the mode: running weaker is allowed, running weaker *in silence*
is not.

## The requirement

The owner, 2026-12-16, verbatim:

> keystore<T> locks (no swap) sizeof(T) aligned bytes and emplace constructs T there.
> kestore<T>::value is the value. keystore zeros the data after the T-destructor.

And on threads: "i don't think anything is multi-threaded, so that area is unknown territory really."
No versioned ID yet; it is the owner's ask (a chore until one is written).

## What it adds to what is held today

G15 (queue item 60, `prover/trusted/wipe.h`) proves that a class's destructor wipes its own fields
(`leaves_nothing( x )`). It says nothing of *where* the object was: a key on the stack or heap can be
swapped out, written into a core dump, or read through the kernel's direct map before its destructor
runs. keystore is that "where": the bytes are in the strongest memory the platform gives (secret memory,
else locked and undumped, else plain, named at start), away from an exec'd program, and zeroed again after T's destructor (which also zeroes padding, and a T whose destructor does not wipe).

## The interface (contract, SE1/D10)

```cpp
namespace Strong {
  enum class keystore_memory { secret, locked, plain };
  keystore_memory keystore_open() noexcept;    // once, at start: maps the arena, locks it if it can
  keystore_memory keystore_held() noexcept;    // what the arena is now (after a fork, see below)
  keystore_memory keystore_relock() noexcept;  // a daemonising child, after its fork
  const char* keystore_name( keystore_memory ) noexcept;  // "memfd_secret", "mlock", "plain"
  template <class T> class keystore;           // copy and move deleted
}
```

The three words are the modes of decision 2: `secret` (memfd_secret: locked, off the kernel's
direct map, undumped, shared across fork), `locked` (private mmap, `mlock`, `MADV_DONTDUMP` where
the platform has it), `plain` (neither: the wipe only). These words, and `keystore_held()`,
`keystore_relock()` and `keystore_name()`, are accepted by the owner, 2026-12-16, verbatim: "fine"
(new nouns, SE1/D9).

| Member | Accepts | Returns | Fails how |
|---|---|---|---|
| `keystore_open()` | nothing; called once by `main` before any keystore | the mode got, trying in order: `secret` if `memfd_secret( O_CLOEXEC )` succeeds and the arena is mapped from it, its fd closed, and advised; else `locked` if a private anonymous mapping is made and `mlock` succeeds (`MADV_DONTDUMP` too, where it exists); else `plain`, the mapping unlocked. The caller names the mode at start (a log line) and in what it reports as its version (`gosh --version`, the user's to wire), so a weaker mode is seen, never silent (SE1/P4) | a missing or refused `memfd_secret` (ENOSYS, off by default before ~6.5) or a refused `mlock` (RLIMIT_MEMLOCK) is not a failure: it is the next mode down. If no mapping can be made at all, the program exits nonzero (SE1/T2). A second call ends the process (a program's bug) |
| `keystore_held()` | nothing | the mode now: as `keystore_open` gave it, except `locked` reads `plain` in a process other than the one that locked (its pid recorded at the lock): a forked child's lock is not inherited (*The fork finding*), and this is where that shows | never |
| `keystore_relock()` | nothing; called by a child that goes on after a fork | in `locked` mode, `mlock` again on the arena in this process: `locked` if it succeeds, else `plain`; in `secret` or `plain`, unchanged. The caller names the mode again, as at start | never fails; a refused lock is `plain`, named |
| `keystore<T>()` | nothing | a keystore holding one free slot, empty | ends the process (declared `ends`) if the arena is not open or has no free slot: a fixed arena too small is a program's bug, like stack depth (the "enough resources" K4, STRONG_DOMAINS.md) |
| `template <class... A> T& emplace( A&&... a )` | T's constructor's arguments | the T just made, lent for one call (see the borrow below) | if full, first `~T()` and wipe; then placement-new. `static_assert( std::is_nothrow_constructible_v<T, A...> )`, so it cannot fail half-made. The arguments are the leak: a secret passed in was in unlocked memory. The main path is `emplace()` (a zero T), then a producer fills `value()` in place (the kernel's random bytes, a KDF) |
| `T& value()` / `const T& value() const` | nothing; `pre( full() )` | the T in the slot | empty is refused by its precondition (proved at each caller), not checked at run time |
| `bool full() const` | nothing | whether a T is in the slot | never |
| `~keystore()` | — | — | if full, `~T()`; then the whole slot wiped by `Strong::wipe` (volatile stores); then the slot freed. noexcept |

Requirements on T, checked where the compiler can: `static_assert( std::is_nothrow_destructible_v<T>
&& std::is_standard_layout_v<T> && sizeof( T ) <= SLOT && alignof( T ) <= SLOT )`. "T holds its
secret inline" has no trait; the sketch's `std::is_trivially_copyable_v<T>` refuses goshlib's own
`Key` (its destructor wipes, so it is not trivially copyable: *run*, g++). Recommended instead: **T is
a proved class**, and the prover already refuses a pointer or reference field (`reader.py`
`int_of`: *run*, below), so "inline" holds by proof, not by a trait.

Threads: written single-threaded. A keystore crossing threads is unknown territory (the owner), left
to queue item 53's `volatile` mark (STRONG_DOMAINS.md, *Threads: as if single-threaded*); not
designed here.

## The arena, and why one

| Choice | Why |
|---|---|
| One arena per process, not a secret page per keystore | a 4 KB page per 16-byte key, and locked pages (memfd_secret's or mlock's) count against RLIMIT_MEMLOCK (from memory, not checked) |
| `secret`: `memfd_secret( O_CLOEXEC )`, `MAP_SHARED`, fd closed once mapped | pages out of the kernel's direct map and implicitly locked (no `mlock`: it fails ENOMEM on them, *run*); the mapping lives on with the fd closed (*run*); `O_CLOEXEC` and the close keep an exec'd program from reaching it (*The fork finding*) |
| `locked`, where memfd_secret is missing or refused: `MAP_PRIVATE` and `MAP_ANONYMOUS`, `mlock`, `MADV_DONTDUMP` | out of swap and dumps; in the kernel's direct map (root and the kernel read it more easily than `secret`). No fd, so nothing for an exec'd program to inherit; exec drops the mapping. A forked child gets a copy-on-write copy, **unlocked** (*run*: `VmLck: 0 kB` in the child), until it calls `keystore_relock()`. macOS: `mlock` exists, `MADV_DONTDUMP` does not (from memory, not checked) |
| `plain`, where neither lock is had | the wipe only, and the guard pages; swap and dumps may hold a key. Named, never silent |
| One page, 64 slots of 64 bytes, a bitmap of which are used | fixed and small: a key is 16 to 32 bytes; RLIMIT_MEMLOCK here is 8 MB, older systems 64 KB (*run*: `ulimit -l` is 8192). Slot = 64 bytes covers `alignof` of anything a key needs |
| `PROT_NONE` guard page before and after | a linear overrun from a neighbour mapping faults rather than reads a key (*run*: the secret page mapped `MAP_FIXED` between two `PROT_NONE` pages) |
| `MADV_DONTDUMP` | keys left out of a core dump (*run*: accepted on the secret page; on a private mapping not run here) |
| No fork advice | in `secret`, shared across fork, decided: the child that goes on keeps the keys; in `locked`, the child keeps a copy and re-locks it |
| Wipe the whole slot, not `sizeof( T )` | the slot is `unsigned char[64]`, so `Strong::wipe( slot )` is wipe.h unchanged; it covers padding and any earlier, larger T |

## The fork finding

Found by the principal in the user's code (given here, not read): gosh's remote relay, once its
stream ends, stays on as one end of the way through: it calls `fork()`, the parent `_exit`s at once,
and the child carries on as the relay, using the session keys.

| Arena | That child | *run* (memfd_secret on 6.12; mlock) |
|---|---|---|
| `MADV_WIPEONFORK` | reads zeros for its keys: the relay breaks | earlier run: accepted on a private mapping, refused (EINVAL) on memfd_secret; the zeros in a child not run |
| `MADV_DONTFORK` | faults on first use | earlier run: the child faults |
| private + `mlock` (now the `locked` mode) | works, but its keys are **no longer locked**: memory locks are not inherited by a child of fork (mlock(2), as quoted by the principal). Quiet, it is a guard not there (SE1/P4); hence `keystore_held()` reads `plain` in the child and `keystore_relock()` gives the lock back | child after a write: `VmLck: 0 kB`, parent `4 kB`. The re-lock in the child not run |
| memfd_secret, shared, no advice | the same protected pages: reads the key, writes it | parent `_exit` at once; the child, reparented, read `SECRET`, wrote and read back |

The rule this gives:

| Fork | Keys |
|---|---|
| the child is the one that goes on (daemonising) | `secret`: kept, protected: the shared mapping. `locked`: kept, a copy, unlocked until the child calls `keystore_relock()` (and names the mode). `plain`: kept, a copy |
| the child execs something else | nothing of use: exec drops the mapping (a `locked` or `plain` arena has no fd to inherit) (*run*: the old address is unmapped in the exec'd program). **But** an fd left open survives exec: *run*, without `O_CLOEXEC` the exec'd program mapped the inherited fd and read `SECRET`; with `O_CLOEXEC`, or the fd closed after mmap, `EBADF`. So both are in `keystore_open` |
| both go on (two live processes, one secret mapping) | in `locked` and `plain`, two private copies: no sharing, each wipes its own. In `secret`: **not covered.** Each sees the other's writes, and a slot freed in one is not freed in the other. The user has none today that the principal knows of: a claim for gosh to keep, not a property keystore gives |

The exec rows were run, not read: no man pages are installed on make, so mmap(2)/execve(2) were not
opened. The probes are scratch, not kept.


## What the prover would prove, and what stays trusted

| Part | Held by | The claim |
|---|---|---|
| memfd_secret, mmap, mlock, madvise, guard pages, the mode | **trusted edge** (SE1/D7): ~40 lines a person reads, like `trusted/frames.h`; a K4 at the boundary | "the arena is the memory `keystore_held()` names, closed to exec; or the program did not start" |
| the volatile stores | **trusted**: `wipe.h`, as for G15 | "the stores are made" |
| keystore's own logic | **prover**, once it reads it | after `~keystore`, every byte of the slot is 0 (whatever T was, on every path: empty, full, emplaced twice); after `emplace( a... )`, `value()` is `T( a... )`; `value()` is never reached empty |
| T | **prover**, as today | its own invariant; with G15, `leaves_nothing` |

**What the prover lacks to read keystore today** (each *run* on a small probe at `34b11b0` unless
marked *read*):

| Gap | What the prover says | Size |
|---|---|---|
| a pointer field (the slot) | "the type 'Secret \*' is not one the model knows exactly" | the nearest precedent is `buffer FILE TYPE DATA LEN` (README, *A buffer of the program's own type*): a type holding a pointer, read by a person, its bytes modelled as an array. A slot of 64 bytes fits that shape; a T *in* it does not yet |
| a pointer parameter (the arena handing out a slot) | "a pointer parameter that is not to const bytes, with their number" | same as above |
| placement new | "cxx new expr (not in the spike's subset: … new or delete)" | new to the model: storage becomes a T |
| a member function template (`emplace`) | "function template in a model class" | G16 (item 58) needs function templates too |
| a class template using T beyond `<=` | "of a class template's type T, only a name for a value" | G16: keystore<T> needs T only as an opaque value, its constructor and destructor, less than the sorts' |
| giving back `T&` (`value()`) | *read*: refused, "nothing keeps or gives back a reference" (the borrow, `int_of`) | a deliberate rule, not a gap: see below |
| a claim about storage a class points to | *read*: item 60's "not yet: what a buffer holds after a method returns"; `leaves_nothing` is of a class's own fields | new words for the claims |

So keystore is not readable soon. The cheaper path, as the brief suggests: **keystore<Key> for one
concrete T first**, the slot read as a buffer of 64 bytes; that still needs placement new and the
storage claim, but not templates. The full keystore<T> waits on G16.

**The borrow and `value()`.** Returning `T&` is what the borrow refuses: a reference given back can
be kept. Two ways to keep the rule: (a) keystore is trusted, and proved code never sees a keystore,
only a `const Key&` (held today) or a `Key&` (*not yet*: "a `T&` of a value of a proved class",
item 45's (l)) lent by the weak caller `f( ks.value() )`; (b) `template <class F> void with( F f )`,
which lends `T&` to `f` for one call. Recommended (a): it needs no new reading, and the T& the
borrow lacks is already queued.

## goshlib's key.h

goshlib decides. In a sentence: its `Key` (two `uint64_t` halves, a wiping destructor) can be the T
unchanged; what changes is where a session's key lives (`keystore<Key>` instead of a `Key` member),
and `Key( high, low )`, whose arguments are the leak above, gives way to `emplace()` then a producer
filling it (its `load( In )` and `parse` already fill in place).

## Alternatives considered

| Alternative | Adds | Costs | Verdict |
|---|---|---|---|
| mlock per keystore | nothing over the arena | the shared-page unlock, a page per key | refused |
| libsodium's `sodium_malloc` | guard pages, canary, mlock, `sodium_memzero`; used widely | a dependency (a proposal in itself, SE1/D12), a page or more per allocation (from memory; the same per-key waste), C allocation outside what the prover reads, and its mlock is dropped in a forked child (*The fork finding*) | not recommended; worth naming as the known-good reference to compare against |
| private mmap + `mlock` + `MADV_WIPEONFORK` (this proposal's first arena) | runs where memfd_secret does not | the daemonising child gets zeros (*The fork finding*); in the direct map | the wipe-on-fork refused: decided. The mapping and `mlock` without it are back as the `locked` mode (decision 2, revised), with the lost lock in a child named and re-lockable |

## K4s, by name

| K4 | Blast radius | Retired by |
|---|---|---|
| hibernation writes locked pages to disk | every key, at rest on disk | in `secret`, memfd_secret: hibernation refused while any is in use (from memory, not checked); in `locked` and `plain`, nothing |
| copies in registers and stack spills while a key is in use are not wiped | the key, on the stack of the call that used it | nothing here |
| the kernel and root read memory | every key | memfd_secret narrows it (*run*: `process_vm_readv` of the page fails, "Bad address"); a kernel compromise still reads it |
| memfd_secret is Linux ≥ 5.14, and off by default before ~6.5 unless booted with `secretmem.enable` (from memory, not checked; *run*: on by default on 6.12); macOS and the BSDs have none (from memory) | there, keys in `locked` memory: in the kernel's direct map | the mode named at start and in the version (decision 2, revised) |
| `mlock` refused (RLIMIT_MEMLOCK below a page, or none granted) | there, keys in `plain` memory: swap and core dumps may hold them | the mode named; the wipe still made |
| a forked child of a `locked` arena runs unlocked until it re-locks | the child's keys, swappable, until `keystore_relock()` | `keystore_held()` reads `plain` there; the user re-locking after its fork |
| macOS has no `MADV_DONTDUMP` (from memory, not checked) | a core dump of a `locked` process holds its keys | macOS core dumps off by default (from memory, not checked); not retired here |
| two live processes after a fork share one secret mapping | keys written or freed in one seen in the other | the user keeping it from happening (gosh today: none known) |
| what a producer does with the lent `T&` (copies it) | that key | the producer being proved, or assumed safe (STRONG_DOMAINS.md) |
| the arena has enough slots | the process ends | sizing; an `ends` declared |

## Open

- Whether `keystore_name` of a `locked` arena without `MADV_DONTDUMP` (macOS) should say so (`"mlock, dumpable"`): recommended yes, so the version says what was got; not decided.
- Two live processes sharing the mapping (*The fork finding*): gosh's claim to keep, not keystore's.
- A versioned requirement ID for keystore (the owner's ask is a chore until one is written).
