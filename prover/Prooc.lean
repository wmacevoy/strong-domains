import ProocCore

/-! C++'S PRIMITIVES: the only ways a generated model of C++ touches memory, over C++'s numbers
(`BitVec`) and views of bytes (`Bytes`). Written by hand, once. A read or a write outside an array
or a view is `none`: a memory error, which a class's safety theorems say never happens. What is not
C++'s (failure, loops, recursion, collections) is the neutral core, `ProocCore.lean`, imported here:
so a model imports `Prooc` and has both. -/
namespace Prooc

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


/-- What the function gives back: a value the world chooses, within what its contract says (lo to
hi); `world` ranges over everything, so every such value is reached: the world's word read as the
answer's type reads it, signed (`toInt`, -2^63 to 2^63 - 1) or unsigned (`toNat`, 0 to 2^64 - 1).
Until 2026-12-18 it was read signed whatever the type, so no world gave an unsigned answer at or above
2^63 (the Fable review of 2026-12-18, finding 4; docs/QUEUE.md item 92, the owner: "approve."). -/
def pick (width : Nat) (signed : Bool) (lo hi : Int) (w : BitVec 64) : BitVec width :=
  let v : Int := if signed then w.toInt else (w.toNat : Int)
  BitVec.ofInt width (if lo ≤ v ∧ v ≤ hi then v else lo)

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

/-- Text (a std::vector, or a std::wstring; since 2026-12-14, docs/QUEUE.md item 45 gap k) copied from an
index to its end, `f.assign( g.begin() + i, g.end() )`: the elements of g from i on; `none` past its
end, where the C++'s iterator would be past it (undefined). -/
def dropFrom (l : List α) (i : Nat) : Option (List α) := if i ≤ l.length then some (l.drop i) else none

end Prooc
