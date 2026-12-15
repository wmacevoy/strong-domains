import Std.Tactic.BVDecide
import Frames

/-! A wrapper that keeps `Frames.Laws`, so the laws are not a contradiction from which anything
follows (each claim of Sample.lean would hold of nothing). NOT a cipher: its "sealing" puts the
nonce's low byte before the payload, and hides nothing. It is here only to show the laws can be
met, and to run the red case (Red.lean) on. -/
namespace Network
namespace Frames
namespace Toy

/-- Eight bytes, most significant first, as sample/exchange/head.h writes a count. -/
def head (n : Nat) : Bytes :=
  let v := BitVec.ofNat 64 n
  [v.extractLsb' 56 8, v.extractLsb' 48 8, v.extractLsb' 40 8, v.extractLsb' 32 8,
   v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8]

def unhead : Bytes → Option Nat
  | [a, b, c, d, e, f, g, h] => some (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).toNat
  | _ => none

def enc (n : Nat) (p : Bytes) : Bytes := BitVec.ofNat 8 n :: p

def dec (n : Nat) : Bytes → Option Bytes
  | b :: p => if b = BitVec.ofNat 8 n then some p else none
  | [] => none

/-- A number as bytes: that many 1s, then a 0. -/
def pnat : Nat → Bytes
  | 0 => [0]
  | n + 1 => 1 :: pnat n

def unat : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: r => if b = 0 then some (0, r) else (unat r).map fun q => (q.1 + 1, q.2)

/-- A term as bytes: a tag, then its parts. -/
def pb : Term → Bytes
  | .pub n => 0 :: pnat n
  | .secret n => 1 :: pnat n
  | .pair a b => 2 :: (pb a ++ pb b)
  | .seal k n p => 3 :: (pb k ++ pb n ++ pb p)

open Classical in
/-- The payload's codec: a term's bytes (`pb`); bytes are read as the term they are the bytes of,
if any. -/
noncomputable def pd (x : Bytes) : Option Term := if e : ∃ p, pb p = x then some (Classical.choose e) else none

noncomputable def spec : Spec where
  head := head
  unhead := unhead
  enc := enc
  dec := dec
  pe p := some (pb p)
  pd := pd

theorem join (v : BitVec 64) : v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++
    v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++
    v.extractLsb' 0 8 = v := by
  bv_decide

theorem back (n : Nat) (h : n < 2 ^ 64) : unhead (head n) = some n := by
  simp only [head, unhead, join, BitVec.toNat_ofNat]
  congr 1; omega

theorem pnat_prefix (m n : Nat) (r s : Bytes) (h : pnat m ++ r = pnat n ++ s) :
    m = n ∧ r = s := by
  induction m generalizing n r s with
  | zero =>
    cases n with
    | zero => exact ⟨rfl, by simpa [pnat] using h⟩
    | succ n => simp [pnat] at h
  | succ m ih =>
    cases n with
    | zero => simp [pnat] at h
    | succ n =>
      simp only [pnat, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hmn, hrs⟩ := ih n r s h
      exact ⟨by rw [hmn], hrs⟩

/-- Two terms with one byte string, written before anything else, are one term. -/
theorem pb_prefix (a b : Term) (r s : Bytes) (h : pb a ++ r = pb b ++ s) : a = b ∧ r = s := by
  induction a generalizing b r s with
  | pub n =>
    cases b with
    | pub m =>
      simp only [pb, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hnm, hrs⟩ := pnat_prefix n m r s h
      subst hnm
      exact ⟨rfl, hrs⟩
    | secret m => simp [pb] at h
    | pair b1 b2 => simp [pb] at h
    | «seal» b1 b2 b3 => simp [pb] at h
  | secret n =>
    cases b with
    | pub m => simp [pb] at h
    | secret m =>
      simp only [pb, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hnm, hrs⟩ := pnat_prefix n m r s h
      subst hnm
      exact ⟨rfl, hrs⟩
    | pair b1 b2 => simp [pb] at h
    | «seal» b1 b2 b3 => simp [pb] at h
  | pair a1 a2 ih1 ih2 =>
    cases b with
    | pub m => simp [pb] at h
    | secret m => simp [pb] at h
    | pair b1 b2 =>
      simp only [pb, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨he1, hr1⟩ := ih1 b1 (pb a2 ++ r) (pb b2 ++ s) h
      subst he1
      obtain ⟨he2, hrs⟩ := ih2 b2 r s hr1
      subst he2
      exact ⟨rfl, hrs⟩
    | «seal» b1 b2 b3 => simp [pb] at h
  | «seal» k n p ihk ihn ihp =>
    cases b with
    | pub m => simp [pb] at h
    | secret m => simp [pb] at h
    | pair b1 b2 => simp [pb] at h
    | «seal» k' n' p' =>
      simp only [pb, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hk, hr1⟩ := ihk k' (pb n ++ (pb p ++ r)) (pb n' ++ (pb p' ++ s)) h
      subst hk
      obtain ⟨hn, hr2⟩ := ihn n' (pb p ++ r) (pb p' ++ s) hr1
      subst hn
      obtain ⟨hp, hrs⟩ := ihp p' r s hr2
      subst hp
      exact ⟨rfl, hrs⟩

theorem laws : Laws spec where
  len := by intro n _; rfl
  back := back
  opens := by intro n p; simp [spec, enc, dec]
  only := by
    intro n x p h
    cases x with
    | nil => simp [spec, dec] at h
    | cons b r =>
      simp only [spec, dec] at h
      split at h
      · simp_all [spec, enc]
      · simp at h
  writes := by
    intro p x h
    have h' : some (pb p) = some x := h
    have hx : pb p = x := Option.some.inj h'
    subst hx
    show pd (pb p) = some p
    have e : ∃ q, pb q = pb p := ⟨p, rfl⟩
    have hq : Classical.choose e = p :=
      (pb_prefix _ _ [] [] (by simpa using Classical.choose_spec e)).1
    unfold pd
    rw [dite_eq_left e, hq]
  reads := by
    intro x p h
    simp only [spec, pd] at h ⊢
    split at h
    · rename_i e
      injection h with hc
      subst hc
      rw [Classical.choose_spec e]
    · simp at h

end Toy
end Frames
end Network
