/-! The primitives: the only ways a generated model touches memory, and how a loop says what
happened. Written by hand, once. A read or a write outside an array or a view is `none`: a memory
error, which a class's safety theorems say never happens. -/
namespace Prooc

def get (v : Vector α n) (i : Nat) : Option α := v[i]?

def set (v : Vector α n) (i : Nat) (x : α) : Option (Vector α n) :=
  if h : i < n then some (v.set i x h) else none

/-- Inside the array, a read is the element. -/
theorem get_of_lt (v : Vector α n) (h : i < n) : get v i = some v[i] := by
  simp [get, h]

/-- Inside the array, a write is the array with that element changed. -/
theorem set_of_lt (v : Vector α n) (x : α) (h : i < n) : set v i x = some (v.set i x h) := by
  simp [set, h]

/-- A shift by an amount known only when it runs. In C++ a shift by the width or more is undefined,
so here it is `none`, as a read outside an array is. -/
def shl (x : BitVec w) (n : Nat) : Option (BitVec w) := if n < w then some (x <<< n) else none

def shr (x : BitVec w) (n : Nat) : Option (BitVec w) := if n < w then some (x >>> n) else none

/-- Below the width, a shift is the shift. -/
theorem shl_of_lt (x : BitVec w) (h : n < w) : shl x n = some (x <<< n) := by simp [shl, h]

theorem shr_of_lt (x : BitVec w) (h : n < w) : shr x n = some (x >>> n) := by simp [shr, h]

/-- A division by a number known only when it runs. In C++ a division by zero is undefined, so
here it is `none`. -/
def div (x y : BitVec w) : Option (BitVec w) := if y = 0 then none else some (x / y)

def mod (x y : BitVec w) : Option (BitVec w) := if y = 0 then none else some (x % y)

/-- `+` and `-` of two signed numbers. In C++ an overflow is undefined, so here it is `none`, as a
read outside an array is. -/
def sadd (x y : BitVec w) : Option (BitVec w) := if x.saddOverflow y then none else some (x + y)

def ssub (x y : BitVec w) : Option (BitVec w) := if x.ssubOverflow y then none else some (x - y)

/-- Where it does not overflow, it is the sum, or the difference. -/
theorem sadd_of_not (h : x.saddOverflow y = false) : sadd x y = some (x + y) := by simp [sadd, h]

theorem ssub_of_not (h : x.ssubOverflow y = false) : ssub x y = some (x - y) := by simp [ssub, h]

/-- The byte view (model/Bytes.hpp): bytes that are someone else's, read only. No object in C++ is
2^63 bytes or more, so its size fits the 64 bits `size()` gives. -/
structure Bytes where
  bytes : Array (BitVec 8)
  small : bytes.size < 2 ^ 63

namespace Bytes

def size (b : Bytes) : BitVec 64 := BitVec.ofNat 64 b.bytes.size

def read (b : Bytes) (i : Nat) : Option (BitVec 8) := b.bytes[i]?

/-- `size()` is the number of bytes: nothing is lost in 64 bits. -/
theorem size_toNat (b : Bytes) : b.size.toNat = b.bytes.size := by
  have := b.small
  simp [size]
  omega

/-- `size()` is a number of 64 bits when, and only when, the bytes are that many. -/
theorem size_eq (b : Bytes) (c : BitVec 64) : b.size = c ↔ b.bytes.size = c.toNat := by
  have := b.small
  constructor
  · intro h; subst h; simp [size]; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp [size, h]

/-- n bytes of a view from j, handed on as a view of their own (`p + j, n`): `none` if they are
not all in it. -/
def sub (b : Bytes) (j n : Nat) : Option Bytes :=
  if h : j + n ≤ b.bytes.size then
    some ⟨b.bytes.extract j (j + n), by have := b.small; simp [Array.size_extract]; omega⟩
  else none

/-- n bytes of an array from j, handed on as a view: `none` if they are not all in it. -/
def ofArray (v : Vector (BitVec 8) m) (j n : Nat) : Option Bytes :=
  if h : j + n ≤ m ∧ m < 2 ^ 63 then
    some ⟨v.toArray.extract j (j + n), by simp [Array.size_extract]; omega⟩
  else none

/-- For proofs: byte `i` of the view, and 0 outside it. (`read` is what the model uses: it fails outside.) -/
def byte (b : Bytes) (i : Nat) : BitVec 8 := b.bytes.getD i 0

/-- Inside the view, a read is the byte. -/
theorem read_of_lt (b : Bytes) (h : i < b.bytes.size) : b.read i = some (b.byte i) := by
  simp [Bytes.read, Bytes.byte, h]

/-- One byte of a window lent for writing (`w.set( i, x )`, trusted/subarray.h), at i: `none` if i is
not in it. The window is a value in and a new value out (a borrow): its size does not change. -/
def write (b : Bytes) (i : Nat) (x : BitVec 8) : Option Bytes :=
  if h : i < b.bytes.size then
    some ⟨b.bytes.set i x h, by have := b.small; simp; omega⟩
  else none

/-- The bytes of another window, written into a window lent for writing from i (`w.put( i, s )`):
`none` if they do not all fall in it. -/
def put (b : Bytes) (i : Nat) (s : Bytes) : Option Bytes :=
  if h : i + s.bytes.size ≤ b.bytes.size then
    some ⟨b.bytes.extract 0 i ++ s.bytes ++ b.bytes.extract (i + s.bytes.size) b.bytes.size,
          by have := b.small; simp [Array.size_extract]; omega⟩
  else none

/-- Two bytes of a window lent for writing exchanged (`w.swap( i, j )`, trusted/subarray.h): `none` if
either is not in it. -/
def swap (b : Bytes) (i j : Nat) : Option Bytes :=
  if h : i < b.bytes.size ∧ j < b.bytes.size then
    some ⟨b.bytes.swap i j h.1 h.2, by have := b.small; simp; omega⟩
  else none

/-- *permutation* (REQUIREMENTS_v10): the bytes of `b` are those of `a`, each as many times, in some
order. What `post( permutation( w ) )` says of what a call gives back of `w`, and what it was lent. -/
def Perm (a b : Bytes) : Prop := a.bytes.Perm b.bytes

theorem Perm.refl (a : Bytes) : Perm a a := Array.Perm.refl a.bytes

theorem Perm.trans {a b c : Bytes} (h1 : Perm a b) (h2 : Perm b c) : Perm a c := Array.Perm.trans h1 h2

/-- THE LAW OF SWAP: a swap is a permutation of what the window held. -/
theorem swap_perm (h : swap b i j = some c) : Perm b c := by
  unfold swap at h; split at h
  · simp at h; rw [← h]; exact (Array.swap_perm _ _).symm
  · simp at h

/-- A swap keeps the window's size. -/
theorem swap_size (h : swap b i j = some c) : c.bytes.size = b.bytes.size := by
  unfold swap at h; split at h <;> simp_all; rw [← h]; simp

/-- A write keeps the window's size. -/
theorem write_size (h : write b i x = some c) : c.bytes.size = b.bytes.size := by
  unfold write at h; split at h <;> simp_all; rw [← h]; simp

/-- A put keeps the window's size. -/
theorem put_size (h : put b i s = some c) : c.bytes.size = b.bytes.size := by
  unfold put at h; split at h <;> simp_all; rw [← h]; simp [Array.size_extract]; omega

/-- For the comparison with the C++ only: the bytes of a view, as hex. -/
def toHex (b : Bytes) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (n + '0'.toNat) else Char.ofNat (n - 10 + 'a'.toNat)
  String.join (b.bytes.toList.map fun x => String.ofList [digit (x.toNat / 16), digit (x.toNat % 16)])

/-- For the comparison with the C++ only: a view of the bytes a line of hex names. -/
def ofHex (s : String) : Bytes :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec pairs : List Char → List (BitVec 8)
    | a :: b :: rest => BitVec.ofNat 8 (digit a * 16 + digit b) :: pairs rest
    | _ => []
  let a := (pairs s.toList).toArray
  if h : a.size < 2 ^ 63 then ⟨a, h⟩ else ⟨#[], by decide⟩

end Bytes

-- Each copy is its bounds and its bytes, defined apart: what is owed of memory is only the bounds,
-- so a proof of safety need not write out the bytes (of 2048 of them, too many for the kernel to
-- check); a proof of what they are unfolds `copied`, `filled` or `copiedOwn` as well.

/-- The array with n bytes of a view, from j, at k. -/
def copied (v : Vector (BitVec 8) m) (k : Nat) (b : Bytes) (j n : Nat) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then b.byte (j + (i.val - k)) else v[i]

/-- `memcpy` of n bytes from a view, at j, into an array, at k: `none` if either is passed, as a
read or a write outside an array is. -/
def copyIn (v : Vector (BitVec 8) m) (k : Nat) (b : Bytes) (j n : Nat) : Option (Vector (BitVec 8) m) :=
  if k + n ≤ m ∧ j + n ≤ b.bytes.size then some (copied v k b j n) else none

/-- n bytes of an array from k are read where they stand (by what is given them, unread): `none`
if they are not all in it. -/
def span (v : Vector α m) (k n : Nat) : Option Unit := if k + n ≤ m then some () else none

/-- The array with n bytes, from k, set to one byte. -/
def filled (v : Vector (BitVec 8) m) (k : Nat) (b : BitVec 8) (n : Nat) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then b else v[i]

/-- `memset` of n bytes of an array, from k, to one byte: `none` if they are not all in it. -/
def fill (v : Vector (BitVec 8) m) (k : Nat) (b : BitVec 8) (n : Nat) : Option (Vector (BitVec 8) m) :=
  if k + n ≤ m then some (filled v k b n) else none

-- `std::count`, and what proofs of a count rest on (each proved here, by the kernel; only the
-- definitions are trusted to be what the C++ does, which the comparison with the C++ checks)

/-- How many of the elements of an array from k up to n equal x. -/
def counted (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : Nat :=
  ((v.toList.drop k).take (n - k)).count x

/-- `std::count( v + k, v + n, x )`: how many of the elements from k up to n equal x; `none`
unless the range is within the array, and does not begin past its end (k ≤ n ≤ m), as C++ reads
nothing outside it. -/
def count (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : Option (BitVec 64) :=
  if k ≤ n ∧ n ≤ m then some (BitVec.ofNat 64 (counted v k n x)) else none

/-- A count is at most the length of its range. -/
theorem counted_le (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : counted v k n x ≤ n - k := by
  unfold counted
  refine Nat.le_trans (List.count_le_length) ?_
  simp; omega

/-- A count is at most the length of the array. -/
theorem counted_le_size (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) : counted v k n x ≤ m := by
  unfold counted
  refine Nat.le_trans (List.count_le_length) ?_
  simp; omega

/-- A count is a number of any width the array's length fits: its value there is the count
(as `(BitVec.ofNat u c).toNat` is written once simp has had it, `c % 2 ^ u`). -/
theorem counted_mod (v : Vector (BitVec w) m) (k n : Nat) (x : BitVec w) (h : m < b) :
    counted v k n x % b = counted v k n x :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (counted_le_size v k n x) h)

/-- A count over a range is the counts over its two parts. -/
theorem counted_split (v : Vector (BitVec w) m) (x : BitVec w) (h1 : k ≤ j) (h2 : j ≤ n) :
    counted v k n x = counted v k j x + counted v j n x := by
  unfold counted
  have e : n - k = (j - k) + (n - j) := by omega
  rw [e, List.take_add, List.count_append, List.drop_drop]
  rw [show k + (j - k) = j by omega]

/-- Where nothing is counted from j to n, the count from 0 to n is at most j. (From 0, so that
every name in it is in its hypothesis, as grind needs to use it.) -/
theorem counted_le_of_zero (v : Vector (BitVec w) m) (x : BitVec w) (h0 : counted v j n x = 0) (h2 : j ≤ n) :
    counted v 0 n x ≤ j := by
  rw [counted_split v x (Nat.zero_le j) h2, h0]
  have := counted_le v 0 j x
  omega

/-- A count over one element: 1 if it is x. -/
theorem counted_one (v : Vector (BitVec w) m) (x : BitVec w) (h : i < m) :
    counted v i (i + 1) x = if v[i] = x then 1 else 0 := by
  unfold counted
  simp [List.take_one, List.head?_drop, h, List.count_singleton]

/-- An element set outside a range leaves its count as it was. -/
theorem counted_set_out (v : Vector (BitVec w) m) (x y : BitVec w) (h : i < m) (hi : i < k ∨ n ≤ i) :
    counted (v.set i y h) k n x = counted v k n x := by
  unfold counted
  rcases hi with hi | hi
  · simp [Vector.toList_set, List.drop_set_of_lt hi]
  · simp only [Vector.toList_set, List.drop_set]
    split
    · rfl
    · rw [List.take_set_of_le (by omega)]

/-- An element set inside a range: the count loses what it was, and gains what it is. -/
theorem counted_set_in (v : Vector (BitVec w) m) (x y : BitVec w) (h : i < m) (hk : k ≤ i) (hn : i < n) :
    counted (v.set i y h) k n x = counted v k n x - (if v[i] = x then 1 else 0) + (if y = x then 1 else 0) := by
  rw [counted_split (v.set i y h) x hk (Nat.le_of_lt hn), counted_split (v.set i y h) x (Nat.le_succ i) hn,
      counted_split v x hk (Nat.le_of_lt hn), counted_split v x (Nat.le_succ i) hn,
      counted_set_out v x y h (Or.inr (Nat.le_refl i)), counted_set_out v x y h (Or.inl (Nat.lt_succ_self i)),
      counted_one _ x h, counted_one v x h]
  simp only [Vector.getElem_set_self]
  split <;> split <;> omega

/-- An array of b only counts no x but b. -/
theorem counted_replicate (b x : BitVec w) (hb : b ≠ x) : counted (Vector.replicate m b) k n x = 0 := by
  unfold counted
  rw [List.count_eq_zero]
  intro hx
  have := List.mem_of_mem_drop (List.mem_of_mem_take hx)
  simp at this
  exact hb this.2.symm

/-- An array filled whole with b (a `memset` of all of it) counts no x but b. -/
theorem counted_filled (v : Vector (BitVec 8) m) (b x : BitVec 8) (hb : b ≠ x) : counted (filled v 0 b m) k n x = 0 := by
  have : filled v 0 b m = Vector.replicate m b := by
    ext i hi; simp [filled]
  rw [this]; exact counted_replicate b x hb

/-- Within the array, a count has a value: the number counted. -/
theorem count_some (v : Vector (BitVec w) m) (x : BitVec w) (h1 : k ≤ n) (h2 : n ≤ m) :
    count v k n x = some (BitVec.ofNat 64 (counted v k n x)) := by
  simp [count, h1, h2]

/-- A count that has a value is the number counted, of a range within the array. -/
theorem count_toNat (v : Vector (BitVec w) m) (x : BitVec w) (hm : m < 2 ^ 64) (h : count v k n x = some r) :
    r.toNat = counted v k n x ∧ k ≤ n ∧ n ≤ m := by
  unfold count at h
  split at h
  · rename_i hr
    simp only [Option.some.injEq] at h
    subst h
    have := counted_le v k n x
    refine ⟨?_, hr⟩
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt; omega
  · simp at h

/-- The array with n bytes of another, from j, at k. -/
def copiedOwn (v : Vector (BitVec 8) m) (k : Nat) (s : Vector (BitVec 8) p) (j n : Nat) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then s.toArray.getD (j + (i.val - k)) 0 else v[i]

/-- `memcpy` of n bytes from another array of the object, at j, into one, at k. -/
def copyOwn (v : Vector (BitVec 8) m) (k : Nat) (s : Vector (BitVec 8) p) (j n : Nat) : Option (Vector (BitVec 8) m) :=
  if k + n ≤ m ∧ j + n ≤ p then some (copiedOwn v k s j n) else none

/-- The bytes of a number as the machine keeps them, its lowest first. That every machine it runs
on keeps them so (little-endian) is assumed, a falsehood chosen knowingly (K4): the comparison with
the C++ runs on one, and would see it otherwise. -/
def bytesOf (x : BitVec w) : Vector (BitVec 8) (w / 8) := Vector.ofFn fun i => (x >>> (8 * i.val)).setWidth 8

/-- A number of w bits made of bytes, the lowest first (as `bytesOf` keeps them). -/
def ofBytes (w : Nat) (v : Vector (BitVec 8) m) : BitVec w :=
  (List.range m).foldl (fun acc i => acc ||| ((v.toArray.getD i 0).setWidth w <<< (8 * i))) 0

/-- A number with its bytes in the other order (`__bswap_64`, what `htobe64` and `be64toh` are
on a little-endian machine). -/
def bswap (x : BitVec w) : BitVec w := ofBytes w (bytesOf x).reverse

/-- Within both, a copy has a result. -/
theorem copyIn_isSome (v : Vector (BitVec 8) m) (b : Bytes) (h1 : k + n ≤ m) (h2 : j + n ≤ b.bytes.size) :
    (copyIn v k b j n).isSome := by simp [copyIn, h1, h2]

theorem copyOwn_isSome (v : Vector (BitVec 8) m) (s : Vector (BitVec 8) p) (h1 : k + n ≤ m) (h2 : j + n ≤ p) :
    (copyOwn v k s j n).isSome := by simp [copyOwn, h1, h2]

/-- What a round of a loop says: go round again, the loop is done, or the method returns. -/
inductive Step (σ ρ : Type) where
  | next : σ → Step σ ρ
  | done : σ → Step σ ρ
  | ret : ρ → Step σ ρ

/-- For proofs about a loop: it is done (it did not run out of rounds, commit a memory error, or
return), and what it hands back satisfies `P`. -/
def DoneWith (r : Option (Step σ ρ)) (P : σ → Prop) : Prop := ∃ s, r = some (.done s) ∧ P s

@[simp] theorem doneWith_done (s : σ) (P : σ → Prop) : DoneWith (ρ := ρ) (some (.done s)) P ↔ P s := by
  simp [DoneWith]

theorem DoneWith.some (h : DoneWith r P) : ∃ s, r = some (Step.done s) ∧ P s := h

/-- A call of a function outside the program, by its contract: `none` where what the call is
handed does not keep the contract (a memory error, as a read outside an array is); else its answer. -/
def outside (ok : Prop) [Decidable ok] (r : α) : Option α := if ok then some r else none

/-- What the function gives back: a value the world chooses, within what its contract says (lo to
hi); `world` ranges over everything, so every such value is reached. -/
def pick (width : Nat) (lo hi : Int) (w : BitVec 64) : BitVec width :=
  BitVec.ofInt width (if lo ≤ w.toInt ∧ w.toInt ≤ hi then w.toInt else lo)

/-- The bytes it writes, at k, n of them: what the world says (its words 1, 2, ...). -/
def scribble (v : Vector (BitVec 8) m) (k n : Nat) (world : Nat → BitVec 64) : Vector (BitVec 8) m :=
  Vector.ofFn fun i => if k ≤ i.val ∧ i.val < k + n then (world (1 + (i.val - k))).setWidth 8 else v[i]

/-- The world of a method's call outside it numbered j (from 0): its own. Call 0's is the world
itself; call j reads from j·2^62 on, and no call reads 2^62 words (its answer at 0, the bytes it
writes from 1, fewer than any array's size), so no two calls read the same word, and every answer of
each is reached whatever the others answer. -/
def nth (world : Nat → BitVec 64) (j : Nat) : Nat → BitVec 64 := fun n => world (j * 2 ^ 62 + n)

/-- For the comparison with the C++ only: a world, the same one the C++'s stand-in for the function
answers by (splitmix64). -/
def seeded (i : Nat) : BitVec 64 :=
  let z := BitVec.ofNat 64 (i + 1) * 0x9E3779B97F4A7C15#64
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9#64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB#64
  z ^^^ (z >>> 31)

/-- What a counting loop rests on, said once for every loop: if each round, from a state where `P`
holds, either goes round again to a state where `P` holds and `measure` is less, or says the loop
is done in a state where `Q` holds, then within `measure + 1` rounds the loop is done, where `Q`
holds. For a loop `for ( i = a; i < b; i++ )` the measure is b less i. -/
theorem done_within {σ ρ : Type} (round : σ → Option (Step σ ρ)) (loop : Nat → σ → Option (Step σ ρ))
    (hs : ∀ left s, loop (left + 1) s = (round s).bind fun r => match r with
      | .next s' => loop left s' | .done s' => some (.done s') | .ret r => some (.ret r))
    (measure : σ → Nat) (P Q : σ → Prop)
    (hround : ∀ s, P s → (∃ s', round s = some (.next s') ∧ P s' ∧ measure s' < measure s) ∨
                          (∃ s', round s = some (.done s') ∧ Q s')) :
    ∀ left s, P s → measure s < left → DoneWith (loop left s) Q := by
  intro left
  induction left with
  | zero => intro s _ h; omega
  | succ left ih =>
    intro s hp hm
    rw [hs]
    rcases hround s hp with ⟨s', hr, hp', hm'⟩ | ⟨s', hr, hq⟩
    · simp [hr]; exact ih s' hp' (by omega)
    · simp [hr, hq]

/-- For proofs: there is a result (no memory error, and the rounds were enough), and it satisfies `P`. -/
def Ok (r : Option α) (P : α → Prop) : Prop := ∃ s, r = some s ∧ P s

@[simp] theorem ok_some (s : α) (P : α → Prop) : Ok (some s) P ↔ P s := by
  simp [Ok]

theorem Ok.isSome (h : Ok r P) : r.isSome := by
  obtain ⟨s, rfl, _⟩ := h; rfl

/-- What follows a step that is known to have a result. -/
theorem ok_bind {r : Option β} {f : β → Option α} {Q : β → Prop} {P : α → Prop}
    (h : Ok r Q) (hf : ∀ s, Q s → Ok (f s) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-- What a method that calls itself rests on, said once for every such method (since 2026-12-13): its
model is a step, handed what to call where it calls itself, and a knot, `f (fuel + 1)` the step at
`fuel` handed `f fuel` (model.py writes it so: `hs` is `rfl`). If one call, from where `P` holds and
with `measure` at most its fuel, has a result where `Q` holds whenever each call of itself it makes
does, from where `P` holds and with a smaller `measure`, then the method has such a result within
`measure + 1` of fuel. So that it ends is proved of one call: what it calls itself on is assumed.
For quicksort the measure is hi less lo. -/
theorem rec_within {α β : Type} (f : Nat → α → Option β) (step : Nat → (α → Option β) → α → Option β)
    (hs : ∀ n a, f (n + 1) a = step n (f n) a)
    (measure : α → Nat) (P : α → Prop) (Q : α → β → Prop)
    (hstep : ∀ n (g : α → Option β) a, P a → measure a ≤ n →
      (∀ a', P a' → measure a' < measure a → Ok (g a') (Q a')) → Ok (step n g a) (Q a)) :
    ∀ n a, P a → measure a ≤ n → Ok (f (n + 1) a) (Q a) := by
  intro n
  induction n with
  | zero =>
    intro a hp hm
    rw [hs]
    exact hstep 0 (f 0) a hp hm (fun a' _ h => absurd h (by omega))
  | succ n ih =>
    intro a hp hm
    rw [hs]
    exact hstep (n + 1) (f (n + 1)) a hp hm (fun a' hp' h => ih a' hp' (by omega))

/-- What follows a loop that is known to be done. -/
theorem ok_bind_done {r : Option (Step σ ρ)} {f : Step σ ρ → Option α} {Q : σ → Prop} {P : α → Prop}
    (h : DoneWith r Q) (hf : ∀ s, Q s → Ok (f (.done s)) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-- What a method that may throw, or end the process, gives back: what it returns; that it threw;
or that the process ended (`assert`, `exit`, `abort`). What is thrown is not read (it is made of
literals alone: the generator checked), so it says nothing of the state; the state a throw leaves
is the state the method had made by then. After an end nothing of the program runs, so nothing is
owed of the state it leaves. -/
inductive Outcome (α : Type) where
  | gave : α → Outcome α
  | thrown : Outcome α
  | ended : Outcome α

/-! A COLLECTION: an array whose first `c` elements are what it holds. Its view is that, as a list;
`Sorted r` is what the invariant's loop over neighbours says (`for ( i = 1; i < c; i++ ) if
( !( a[i - 1] < a[i] ) ) return false;`); and THE BRIDGE: for an order that is transitive, the
neighbours in order are the whole list in order, so what is proved of a collection is said of its
view by the lemmas of `List`. -/

/-- What an array holds, its first `c` elements, in order. -/
def view (v : Vector α n) (c : Nat) : List α := v.toList.take c

/-- Each element held is in order `r` with the next held. -/
def Sorted (r : α → α → Prop) (v : Vector α n) (c : Nat) : Prop :=
  ∀ i (h : i + 1 < n), i + 1 < c → r v[i] v[i + 1]

instance {α : Type} {n : Nat} {r : α → α → Prop} [DecidableRel r] (v : Vector α n) (c : Nat) : Decidable (Sorted r v c) :=
  decidable_of_iff (∀ i : Fin n, ∀ h : i.val + 1 < n, i.val + 1 < c → r v[i] v[i.val + 1])
    ⟨fun H i h hc => H ⟨i, by omega⟩ h hc, fun H i h hc => H i.val h hc⟩

theorem length_view (v : Vector α n) (h : c ≤ n) : (view v c).length = c := by
  simp [view]; omega

theorem getElem_view (v : Vector α n) (k : Nat) (hk : k < (view v c).length) :
    (view v c)[k] = v[k]'(by simp [view] at hk; omega) := by
  simp [view]

/-- THE BRIDGE: neighbours in order, so every pair in order. -/
theorem sorted_iff {α : Type} {n c : Nat} {r : α → α → Prop} (trans : ∀ a b d, r a b → r b d → r a d) (v : Vector α n) (h : c ≤ n) :
    Sorted r v c ↔ (view v c).Pairwise r := by
  have hl := length_view v h
  constructor
  · intro H
    have key : ∀ j (hj : j < c) i (hi : i < j), r (v[i]'(by omega)) (v[j]'(by omega)) := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ j ih =>
        intro hj i hi
        by_cases e : i = j
        · subst e; exact H i (by omega) hj
        · exact trans _ _ _ (ih (by omega) i (by omega)) (H j (by omega) hj)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [getElem_view, getElem_view]
    exact key j (by omega) i hij
  · intro H i hn hc
    rw [List.pairwise_iff_getElem] at H
    have := H i (i + 1) (by omega) (by omega) (by omega)
    rwa [getElem_view, getElem_view] at this

end Prooc
