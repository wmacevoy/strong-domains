# Hello, strong domains: max, MinMax and spread

What to build in your own project to use strong-domains, from nothing to a class whose claims are
proved and a program that calls it. It is for a developer who writes C++ and wants to try this;
the lessons after it teach the ideas slowly, and this one runs them once, end to end.

The project it builds is in `course/hello/`, laid out as your own project would be. strong-domains'
check proves it, so every output below is what the commands print.

## 0. What you need

strong-domains checked out beside your project, with its tools:

```sh
git clone https://github.com/wmacevoy/strong-domains
cd strong-domains && tools/lean.sh && pixi install     # Lean 4.36.0 into .tools/, and a Python with libclang into .pixi/
```

Your project needs four things for this tutorial:

```
your-project/
  src/strong/           the proved code: a header per domain, and each domain's files beside it
  src/strong/throws.h   an exact copy of the prover's trusted/throws.h (THROWS, below)
  src/main.cpp          the rest of the program, which is not proved
  tools/proofs.sh       puts the files where the prover looks, and runs it
```

`tools/proofs.sh` is [`course/hello/tools/proofs.sh`](hello/tools/proofs.sh): about 70 lines, and
you can copy it as it is. It checks that `throws.h` is the prover's own, and then does three steps,
each of which can refuse the program:
- **compile:** each header compiles alone, with every warning an error;
- **lint:** the prover reads each domain and refuses what has no exact meaning; each entry of a
  domain's ABI says what it may throw; and the code that is not proved reaches nothing that expects;
- **prove:** for each domain, Lean checks a proof of what the domain owes and of what it claims.

It finds the prover through `STRONG_DOMAINS`, the checkout. Here that is the repository this
tutorial is in. In your own project, pin the commit you were proved by, so that a change to the
prover is something you choose to take: keep it in `tools/prover.commit`, take that commit's prover
out of the checkout, and name it by `PROVER`:

```sh
c=$(cat tools/prover.commit); mkdir -p build/prover-$c
git -C "$STRONG_DOMAINS" archive "$c" prover | tar -x -C build/prover-$c
PROVER=$PWD/build/prover-$c/prover sh tools/proofs.sh
```

## 1. The smallest domain: a function

A domain is a set of classes, functions and state that alone guards that state; its **ABI** is
what others may call, and its **imp** is the rest. What crosses the ABI is a value, copied in or
given back, or a reference lent for one call (`const T&` to read, `T&` to write): a **borrow**. The
domain uses a borrow only by its name and keeps none of it after the call, and nothing goes out of
the ABI that points in (no pointer, reference or view given back). So no one else can reach a
domain's state, and the caller has back all it lent when the call returns. The smallest is one function with no state at
all, [`src/strong/max.h`](hello/src/strong/max.h):

```cpp
namespace Strong {

inline uint32_t max( uint32_t a, uint32_t b ) noexcept
{
  if ( a < b ) return b;
  return a;
}

}
```

It is in the namespace `Strong`, under `src/strong/`, and both are asked: the prover refuses a
proved domain elsewhere. It says `noexcept`: every entry of an ABI says what it may throw, nothing
here or `THROWS( ... )` (section 4). One more file says where it is:
[`max.from`](hello/src/strong/max.from) holds one line, `src/strong/max.h function Strong::max`: the
file, and the function by its name with its namespace, which is its domain. Add it
to the list in `tools/proofs.sh` (`ALL="max"`) and run it:

```sh
sh tools/proofs.sh
```
```
compile: ok
READ max
...
PROVED max: 3 statements; model and C++ agree on 2001 lines, the invariant among them
REVIEW max: no invariant: each method is proved safe from any state
proofs: PASS
```

Here is what happened. The prover read the function, which it calls the subject, and wrote what
it **owes** to `build/proofs/gen/maxOwed.lean`: three statements, which you never write. It makes
a new one with no memory error, a new one keeps the invariant, and a call commits no memory error
from any state that keeps the invariant. A function has no state, so its invariant says nothing.
Had there been no proof file, the prover would have **drafted** one into
`build/proofs/proofs/maxProof.lean`, tried each statement by its automatic proofs, and marked any it
could not close. Lean checked the proof, and an audit refused anything that cheats: an axiom of its
own, or a `sorry`. Last, it ran its Lean model against the compiled C++ on 2001 calls. That run is
a test, not a proof: it shows the model reads the C++ as the compiler does.

Keep the draft beside the code (`MinMax.proof.lean` below is one), or write your own. This one is
short enough to write by hand, [`max.proof.lean`](hello/src/strong/max.proof.lean):

```lean
theorem call_safe : ∀ (me : max) (a b : BitVec 32), Inv me →
    (max.call me a b).isSome := by
  intro me a b _
  simp only [max.call]
  split <;> simp
```

**A proof is trusted for nothing.** If it is wrong, Lean refuses it. What you trust is the
statement, which the prover generated from the C++.

## 2. A claim

What the domain owes is only safety: no memory error, every loop ends, and the invariant is kept.
What `max` is *for* is a **claim**, written in C++ as a test that cannot be run,
[`max.claims.cpp`](hello/src/strong/max.claims.cpp):

```cpp
CLAIM( max_is_the_larger )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      HOLDS( Strong::max( a, b ) >= a && Strong::max( a, b ) >= b );
      HOLDS( Strong::max( a, b ) == a || Strong::max( a, b ) == b );
    }
  }
}
```

The loops cover every pair of 32-bit numbers, 2^64 rounds, which nobody can run. The prover reads
the claim as a statement about every round instead. It first runs the claim at small bounds, then
asks Lean for a proof:

```
RAN max, claims/max.claims.cpp at small bounds: 1 claims run, 512 HOLDS held (a test: it proves nothing)
PROVED max, as claims/max.claims.cpp says it: 2 HOLDS in 1 claims, every round of every loop
```

The statement to prove is in `build/proofs/gen/maxClaimsOwed.lean`. The prover drafts no proof of
a claim, so you write one, [`max.claims-proof.lean`](hello/src/strong/max.claims-proof.lean). It
takes the function's one test both ways:

```lean
theorem owed : maxClaims.Owed where
  max_is_the_larger_loop2 := by
    intro a b
    simp only [max.call]
    by_cases h : a < b <;> simp [h] <;> bv_omega
```

A note on what the claims reader takes: a claim names what it makes (`Strong::MinMax m;`), calls the
domain, and says `HOLDS` of comparisons joined by `&&`, `||` and `!`. It refuses a local variable
(`uint32_t m = ...`), so a call is written out at each use.

## 3. Break it

Turn `a < b` into `a > b` in `max.h`. Now it returns the smaller number:

```
PROVED max: 3 statements; model and C++ agree on 2001 lines, the invariant among them
false when run at small bounds: HOLDS( Strong::max( a, b ) >= a && Strong::max( a, b ) >= b ), line 17
FAIL: max: a HOLDS of claims/max.claims.cpp is not proved: run at small bounds, it is false, or the run committed a memory error
proofs: FAIL: max
```

It is still safe, since it commits no memory error, so what it owes is still proved. But it is no
longer what it claims, and the small run found that before Lean was asked. Put it back.

## 4. A class, its invariant, and what it may throw: MinMax

A domain usually has state. [`src/strong/minmax.h`](hello/src/strong/minmax.h) keeps the least and
the greatest of the numbers it has been given:

```cpp
class NoDataException : public std::exception
{
public:
  NoDataException() noexcept {}
  const char *what() const noexcept override { return "no number has been given"; }
};

class MinMax
{
public:
  MinMax() noexcept : given( false ), lo( 0 ), hi( 0 ) {}
  explicit MinMax( uint32_t first ) noexcept : given( true ), lo( first ), hi( first ) {}

  void add( uint32_t x ) noexcept
  {
    if ( !given || x < lo ) lo = x;
    if ( !given || x > hi ) hi = x;
    given = true;
  }

  bool any() const noexcept { return given; }

  uint32_t least() const THROWS( NoDataException )
  {
    if ( !given ) throw NoDataException();
    return lo;
  }

  uint32_t greatest() const THROWS( NoDataException ) { ... the same, of hi ... }

  /* Before any number, both are 0; after, the least is at most the greatest. */
  bool invariant() const { return ( given && lo <= hi ) || ( !given && lo == 0 && hi == 0 ); }

private:
  bool given;
  uint32_t lo;
  uint32_t hi;
};
```

`invariant()` is the class's rule: true of every `MinMax` there can be, after any calls. Now the
prover owes more: each method keeps the invariant, and the methods that only read change nothing.

**What it may throw is in its declaration.** There is no least of nothing, so `least` tests, once,
here, and throws. `THROWS( NoDataException )` ([`throws.h`](hello/src/strong/throws.h)) stands
where `noexcept` would: the compiler checks that each name is a `std::exception`, the lint reads it,
and the prover owes that nothing else is thrown. Every caller, proved or not, calls this one ABI.
A method that says neither is refused; take `noexcept` off `add` and:

```
prooc: refused
  MinMax.subject.hpp:42:8: 'add' is the ABI (public, no `pre`), and its declaration does not say what it throws: noexcept, or THROWS( E, ... )
```

An exception is a class on `std::exception` that allocates nothing and says only what it is, so
making one cannot fail. The prover compiles the class it reads alone, so
[`MinMax.from`](hello/src/strong/MinMax.from) names what it needs besides:

```
src/strong/minmax.h class Strong::MinMax
needs src/strong/minmax.h NoDataException
```

Add `MinMax` to `ALL`, and run:

```
draft: MinMax: 12 of 12 statements proved by the automatic proof
PROVED MinMax: 12 statements; model and C++ agree on 2001 lines, the invariant among them
```

[`MinMax.proof.lean`](hello/src/strong/MinMax.proof.lean) keeps the draft as it was written, with
one line added: the draft gives every statement the same `simp` list, so Lean warns about the parts
each does not use, and that warning is turned off.

The prover reads a subset of C++. Written first as `given ? lo <= hi : ...`, the invariant was
refused: `a condition the generator does not know (comparisons, !, && and ||)`. So it is written with
`&&` and `||`. The subset is in [`prover/README.md`](../prover/README.md), *The subset*, and lesson
4 says why it is shaped that way.

**Claims of a class,** [`MinMax.claims.cpp`](hello/src/strong/MinMax.claims.cpp):

```cpp
CLAIM( two_numbers_are_ordered )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      Strong::MinMax m;
      m.add( a );
      m.add( b );
      HOLDS( m.least() <= a && m.least() <= b );
      HOLDS( m.greatest() >= a && m.greatest() >= b );
      HOLDS( ( m.least() == a || m.least() == b ) && ( m.greatest() == a || m.greatest() == b ) );
    }
  }
}
```

`least` may throw, so calling it in a claim owes that it does not, here: run, the claim would fail
where it threw. Two numbers were given first, so it does not. With a second claim,
`one_number_is_both`, and their proof,
[`MinMax.claims-proof.lean`](hello/src/strong/MinMax.claims-proof.lean): a new `MinMax` is a known
state, so each claim is computed, and the tests in `add` are taken both ways.

```
RAN MinMax, claims/MinMax.claims.cpp at small bounds: 2 claims run, 784 HOLDS held (a test: it proves nothing)
PROVED MinMax, as claims/MinMax.claims.cpp says it: 4 HOLDS in 2 claims, every round of every loop
```

**Break it.** Delete `given = true;`. The class then says it holds nothing while it does, which
its invariant forbids. Lean refuses the proof that `add` keeps the invariant:

```
proofs/MinMaxProof.lean:29:531: error: `grind` failed
...
FAIL: MinMax: a proof does not hold (proofs/MinMaxProof.lean)
```

Line 29 is `add_inv`'s. A proof that fails says **where** to look, not yet that the code is wrong.
Here one input shows it is the code: from a new `MinMax`, `add( 5 )` leaves `given` false and `lo`
5.

## 5. A domain that uses another: spread

[`src/strong/spread.h`](hello/src/strong/spread.h) is a function that uses `MinMax`, lent to it
for the call:

```cpp
inline uint32_t spread( const MinMax& seen ) noexcept
{
  if ( !seen.any() ) return 0;
  uint32_t most = seen.greatest();
  uint32_t least = seen.least();
  return most - least;
}
```

The `MinMax` is a borrow: `spread` reads it by its own const methods, as it would a copy, and keeps
nothing of it. It calls `greatest` and `least`, which may throw, and it says `noexcept`. So the
prover owes that they never throw here (`call_never_throws`), and proves it: when `any` says a
number was given, neither throws. (The proof reads MinMax's model: `spread`, `MinMax` and `max` are one
domain, the namespace `Strong`, as each `.from` says, and inside a domain a proof sees all of it. From
another domain it would see MinMax's laws alone, what MinMax claims with `laws` in its `.from`, and the
prover runs each proof where nothing else is.) Nothing is tested twice. The test is in `MinMax`, once,
and `spread` asks first.
[`spread.from`](hello/src/strong/spread.from) says `src/strong/spread.h function Strong::spread` and `uses
MinMax`, and `ALL` lists it after `MinMax`, since each is proved after what it uses:

```
draft: spread: 4 of 4 statements proved by the automatic proof
PROVED spread: 4 statements; model and C++ agree on 2001 lines, the invariant among them
```

Its claims, [`spread.claims.cpp`](hello/src/strong/spread.claims.cpp), make `MinMax`es, give them
numbers, lend them to `spread`, and call `max`, of the same domain: nothing given has no spread, a
number is no distance from itself, and two are never further apart than the larger of them, which
a subtraction that wrapped below 0 would be.

**Break it.** Take out the first line, `if ( !seen.any() ) return 0;`. Now `spread` of a `MinMax`
given nothing asks the least of nothing:

```
h_2 : r = Prooc.Outcome.thrown
⊢ False
...
FAIL: spread: a proof does not hold (proofs/spreadProof.lean)
```

The statement that fails is `call_never_throws`: what it says can happen, `noexcept` said could
not. Either the code asks first, or `spread` says `THROWS( NoDataException )`, and then its callers
owe the same.

## 6. The edge

The rest of the program is not proved: [`src/main.cpp`](hello/src/main.cpp) reads numbers and
prints. It calls the same ABI the proved code calls, and catches what that ABI says it throws:

```cpp
Strong::MinMax m;
uint32_t x;
while ( std::cin >> x ) m.add( x );
try {
  uint32_t least = m.least();
  uint32_t greatest = m.greatest();
  std::cout << "least " << least << ", greatest " << greatest << ", spread " << Strong::spread( m ) << "\n";
} catch ( const Strong::NoDataException &e ) {
  std::cout << "no numbers: " << e.what() << "\n";
  return 1;
}
```

The lint lists each place where code that is not proved comes in, so what is left to make strong
can be seen:

```
ingress: code that is not proved comes in at 2 places (each by the ABI; what it may throw, it declares):
    src/main.cpp:14: Strong::MinMax m;
    src/main.cpp:20: std::cout << "least " << least << ", greatest " << greatest << ", spread " << Strong::spread( m ) << "\n";
```

What a caller must not do, the type or the throw makes impossible or says: there is no way into a
domain but its ABI, and nothing in the ABI expects what it does not test. (Inside a domain, where
every caller is proved, a method may say what it expects instead of testing it, with `pre(
condition )`; such a method is the domain's imp, and code that is not proved that reaches it is
refused.) The edge itself is tested the ordinary way:

```sh
c++ -std=c++17 -Isrc src/main.cpp -o build/minmax
printf '7\n3\n12\n' | ./build/minmax      # least 3, greatest 12, spread 9
printf '' | ./build/minmax               # no numbers: no number has been given
```

## 7. What "proved" rests on

Proved is relative to what is assumed:
- the compiler, the libraries and the machine do what they say;
- the prover reads the C++ as the compiler does (the 2001 calls test that; they do not prove it);
- Lean is right;
- `throws.h` is what it says: it is read by a person, and checked by the compiler;
- the invariant and the claims say what you meant. They are C++: read them.

What is **not** proved: `main.cpp`. And each domain is proved alone here: `max`, `MinMax` and
`spread` are three, and a domain of several classes and functions proved as one is not yet held
by the prover (REQ18/DOM-4; queue item 51). [Lesson 10](10-what-proved-means.md) says
more.

## Where next

- To learn why each rule is there: the course, from [lesson 1](01-facts.md).
- A larger project of the same shape: a coffee machine of four domains, one of them made of the
  other three, at https://github.com/wmacevoy/strong-coffee.
- What the prover reads, and what it refuses: [`prover/README.md`](../prover/README.md).
