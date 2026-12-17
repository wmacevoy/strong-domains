# Lesson 11. Quicksort on a lent window: recursion, and a borrow that does the reasoning

Merge sort (lessons 6 to 9) had to keep `original`, a copy of its input, so that it could say
"nothing lost": `notAsGiven()` counts against it. And it was bottom-up, two loops, because the
prover could not yet read a method that calls itself. This lesson is the other way round: a
quicksort that calls itself, sorts in place, keeps nothing and copies nothing, and is proved
sorted and a permutation of its input, for every sequence of bytes.

The owner of this course, on why it is here (2026-12-13):

> "my choice for quicksort: a real landing of borrow, kept as a real lesson in design. leaving the
> lessons unlearned has cost 20x in time and effort. side-stepping recursion is avoiding a reasoning
> super-power; so when is it best to emplace? now seems good, lest every tree walk be re-written
> iteratively for 'proof efficiency's sake'."

## The code

`quicksort/quick.hpp`:

```cpp
inline void quick( Strong::subarray<unsigned char*> w ) noexcept post( permutation( w ) )
{
  uint64_t n = w.size();
  if ( n < 2 ) return;
  unsigned char pivot = w.at( n - 1 );
  uint64_t store = 0;
  for ( uint64_t i = 0; i < n - 1; i++ ) {
    if ( w.at( i ) < pivot ) {
      w.swap( i, store );
      store = store + 1;
    }
  }
  w.swap( store, n - 1 );
  quick( w.sub( 0, store ) );
  quick( w.sub( store + 1, n - store - 1 ) );
}
```

Three things in it are new.

- **`w` is lent for writing.** A `Strong::subarray` is a window on bytes someone else owns: quick may
  read and write them during the call and keeps none of it (lesson 4's borrow, now written to).
- **Each call of itself is lent only its side.** `w.sub( j, n )` is the part of `w` from `j`, `n`
  long. The call is lent that part alone, for writing; when it returns, what it left there is put
  back into `w` at `j`. While a part of `w` is lent, nothing else of `w` is handed to the same call.
- **`post( permutation( w ) )`** is what quick promises when it returns: the bytes of `w` are the
  bytes it was lent, in another order. Its moves are all `swap( i, j )`, each a permutation, so the
  promise is proved without a copy of anything.

## The design lesson: the borrow makes "nothing outside my range changes" free

The hard part of proving a quicksort is usually not the partition. It is the frame: after the
first recursive call sorts the left side, why are the pivot and the right side as they were? In a
quicksort written `quick( a, lo, hi )` over one shared array, each call could write anywhere in
`a`, so each call must also *prove* that it wrote only `[lo, hi)`, and every caller must carry that
fact through. That is a second invariant, about everything the call did not do.

Lend the call `w.sub( lo, hi - lo )` instead, and that fact is not proved; it is how the call is
made. The call is handed nothing outside its side, so it can change nothing outside its side. What
is left to say of each call is about its own window only:

| What must hold after `quick( w.sub( j, n ) )` | Where it comes from |
|---|---|
| nothing outside `[j, j + n)` changed | the borrow: the call was lent that part alone (nothing to prove) |
| `[j, j + n)` holds the same bytes, in another order | quick's `post`, proved once, used at every call |
| `[j, j + n)` is in order | the claim, proved by induction on the calls (below) |

The prover refuses the ways that would break this, before any proof: lending two parts of one
window to one call (they might overlap), lending `w` and a part of it, keeping a part in a local,
and a claim lending one sequence twice.

**Recursion is a reasoning tool, not something to avoid.** "The left side is sorted, and the right
side is sorted, and everything left of the pivot is below it and everything right is not: so the
whole is sorted" is the entire argument, and it is exactly the shape of the code. The induction is
on the calls: assume each call of itself does what is claimed (its window, smaller, comes back
sorted and a permutation), and show the call that made them does too. Writing quicksort with an
explicit stack, to avoid recursion "for the proof's sake", would replace that one line of argument
with an invariant about the stack. The same holds of every walk of a tree.

## Merge sort's `original`, beside quick's `post`

| | Merge sort (lessons 6 to 9) | Quicksort (this lesson) |
|---|---|---|
| Input | copied in by `load`, at most 8 bytes | lent, any length; nothing copied |
| "Nothing lost" | `notAsGiven() == 0`: counts against `original`, a copy kept for the claim | `post( permutation( w ) )`: each move is a swap, proved of every call |
| "Sorted" | `outOfOrder() == 0`, a method of the class | the claim reads the bytes after the call |
| Shape | bottom-up, two loops, a scratch field | calls itself on each side, in place |
| What a call cannot touch | its own fields only | its lent window only |

Merge sort keeps `original` because nothing else could say what the input was. Quicksort need not:
"the same bytes" is said of every step as it happens, so there is no "before" to keep.

## The claim

`quicksort/quick.claims.cpp`:

```cpp
CLAIM( what_quick_is_lent_is_in_order_after )
{
  for ( std::vector<unsigned char> b : every_bytes() ) {
    quick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( uint64_t i : all<uint64_t>() ) {
      for ( uint64_t j : all<uint64_t>() ) {
        HOLDS( !( i < j && j < b.size() ) || b[i] <= b[j] );
      }
    }
  }
}
```

The claim owns `b` and lends quick a window on it for writing. After the call it says only
"in order": no byte above one after it. That the bytes are `b`'s, in another order, is quick's
`post`, proved with quick itself; the claim keeps no copy to compare against.

## Proving it

```sh
course/prove.sh quick
```

prints, after the proofs are checked and audited:

```
PROVED quick, as claims/quick.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop
```

What was proved, and by whom:

- **of quick** (`quicksort/quick.proof.lean`): it ends and commits no memory error, one statement
  (`call_ends`), for every window, by a measure each call of itself makes smaller (the window's size,
  `Prooc.rec_within`); and its `post`, by induction on how deep the calls go;
- **of the claim** (`quicksort/quick.claims-proof.lean`): for every sequence, quick ends on it, and
  after it every two places are in order. The proof is the argument above: the partition loop
  leaves bytes below the pivot left of `store` and the rest right of it; each side comes back a
  permutation (quick's `post`), so those facts still hold of it, and sorted (the induction).

The prover drafted every statement and the proofs it could close itself; the rest were written by
a small model (Haiku), working only from the statements and the prover's brief, and checked by
Lean. None was written by hand.

## Each claim, seen to fail

Break the code, and run the check again. Each is one edit to `quick.hpp`:

| Broken | What is now false | What says so |
|---|---|---|
| `quick( w.sub( store, n - store ) )` for the right side | it ends: if no byte is below the pivot, `store` is 0 and the call is on the whole window again | the proof that it ends with no memory error (`call_ends`) fails: `FAIL: quick: a proof does not hold` |
| `w.swap( store, n )` | no memory error: `n` is one past the window | the same proof, `call_ends`, fails |
| `w.set( i, w.at( store ) )` for the swap | the `post`: a byte is copied over another, so one is lost | the proof of the `post` (`call_post_w`) fails |
| `w.at( i ) > pivot` for `<` | sorted: it sorts the other way | run at small bounds, the claim is false (`False when run at small bounds: HOLDS( ... ), line 21`) |

The last row needs a word. With `>` quick still ends, stays in its window, and swaps, so those
three statements are still true; but `course/prove.sh quick` fails first at quick's own proof all
the same, because that proof was written of the code with `<`, and Lean will not take it for
other code. **A proof that fails is not a counterexample.** It says only that this proof does not
fit this code. What shows the claim false is a run that finds a case, and the prover runs every
claims file at small bounds before any proof for exactly that reason. To see it:

```sh
c++ -std=c++17 -O1 -DPROOC_RUN -DPROOC_CHECKED -fsanitize=address,undefined -Iprover/model -Icourse/quicksort \
    course/quicksort/quick.claims.cpp -o build/quick_run && build/quick_run
```

With the code as it is, it prints `1 claims run, 31499520 HOLDS held (each loop over numbers at its ends' 8 values and up to 1024 between, seed 0x69c0ffee69c0ffee)` (in about 4 s); with `>`, the line above
(a test, both times: it proves nothing).

## Exercises

1. Make each break in the table and run `course/prove.sh quick`. For the first three, read the
   goal Lean could not close as a state of the program (lesson 9's advice), and find the input
   that reaches it.
2. Write quick with one shared window and two numbers, `quick( w, lo, hi )`, every call lent all
   of `w`. Write down, without proving it, what each call would now have to promise about the
   bytes outside `[lo, hi)`. Compare its length with the first row of the frame table above.
3. Merge sort could be written top-down, calling itself on two lent halves. What would it still
   need that quick does not, and why? (Hint: where does `merge` put what it writes?)
