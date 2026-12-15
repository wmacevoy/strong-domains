import Std.Tactic.BVDecide
import Instance

/-! A payload codec of a protocol's own layout, as an adopter supplies one (sample/frames/fields.h):
the plaintext is two numbers, eight bytes each, most significant first, followed by a fragment of
variable length, the user's value `secret k` (k from 1 to 2^64 - 1) as its bytes most significant
first, with no leading zero byte (one to eight bytes). Its term is
`pair (pub a) (pair (pub b) (secret k))`; any other term has no bytes, and any other bytes are no
term's. It keeps the codec's laws (`writes`, `reads`), so `Fields.laws`: over the stand-in cipher
(`Toy`, NOT a cipher), the wrapper with this codec keeps `Frames.Laws`, and every theorem of
Frames.lean holds of it. -/
namespace Network
namespace Frames
namespace Fields

open Toy

/-- The fragment of a value: its eight bytes, the leading zero bytes dropped. -/
def strip (k : Nat) : Bytes := (head k).dropWhile (· = 0)

/-- The payload's bytes: a, b, then the fragment of k. -/
def pe : Term → Option Bytes
  | .pair (.pub a) (.pair (.pub b) (.secret k)) =>
    if a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ 0 < k ∧ k < 2 ^ 64 then some (head a ++ head b ++ strip k) else none
  | _ => none

/-- The term bytes are read as: eight bytes a, eight bytes b, then a fragment of one to eight bytes
whose first is not zero, read as k after zeros put back before it. -/
def pd (x : Bytes) : Option Term :=
  let f := x.drop 16
  if f ≠ [] ∧ f.length ≤ 8 ∧ f.head? ≠ some 0 then
    match unhead (x.take 8), unhead ((x.drop 8).take 8), unhead (List.replicate (8 - f.length) 0 ++ f) with
    | some a, some b, some k => some (.pair (.pub a) (.pair (.pub b) (.secret k)))
    | _, _, _ => none
  else none

noncomputable def spec : Spec := { Toy.spec with pe := pe, pd := pd }

/-- Any eight bytes are the head of the number they are read as. -/
theorem head_unhead (y : Bytes) (hy : y.length = 8) :
    ∃ n, unhead y = some n ∧ n < 2 ^ 64 ∧ head n = y := by
  match y, hy with
  | [a, b, c, d, e, f, g, h], _ =>
    have key : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 56 8 = a ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 48 8 = b ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 40 8 = c ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 32 8 = d ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 24 8 = e ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 16 8 = f ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 8 8 = g ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).extractLsb' 0 8 = h := by
      bv_decide
    refine ⟨(a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).toNat, rfl, BitVec.isLt _, ?_⟩
    simp only [head, BitVec.ofNat_toNat, BitVec.setWidth_eq, key.1, key.2.1, key.2.2.1,
      key.2.2.2.1, key.2.2.2.2.1, key.2.2.2.2.2.1, key.2.2.2.2.2.2.1, key.2.2.2.2.2.2.2]
  | [], hy => simp at hy
  | [_], hy => simp at hy
  | [_, _], hy => simp at hy
  | [_, _, _], hy => simp at hy
  | [_, _, _, _], hy => simp at hy
  | [_, _, _, _, _], hy => simp at hy
  | [_, _, _, _, _, _], hy => simp at hy
  | [_, _, _, _, _, _, _], hy => simp at hy
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hy => simp at hy <;> omega

/-- Zeros put before a fragment whose first byte is not zero are what strip drops. -/
theorem strip_pad (f : Bytes) (hf : f.head? ≠ some 0) (m : Nat) :
    (List.replicate m 0 ++ f).dropWhile (· = 0) = f := by
  induction m with
  | zero =>
    cases f with
    | nil => rfl
    | cons c r =>
      have hc : c ≠ 0 := by
        intro h
        subst h
        exact hf rfl
      rw [List.replicate_zero, List.nil_append, List.dropWhile_cons, ite_eq_right (by simpa using hc)]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.dropWhile_cons, ite_eq_left (by simp), ih]

/-- Bytes are their leading zeros put back before what is left of them. -/
theorem pad_strip (l : Bytes) :
    List.replicate (l.length - (l.dropWhile (· = 0)).length) 0 ++ l.dropWhile (· = 0) = l := by
  induction l with
  | nil => simp
  | cons c r ih =>
    by_cases hc : c = 0
    · subst hc
      have hle : (r.dropWhile (· = 0)).length ≤ r.length := (List.dropWhile_suffix _).length_le
      have hd : (0 :: r).dropWhile (· = 0) = r.dropWhile (· = 0) :=
        List.dropWhile_cons_of_pos (by simp)
      have hlen : (0 :: r).length - (r.dropWhile (· = 0)).length
          = (r.length - (r.dropWhile (· = 0)).length) + 1 := by
        simp only [List.length_cons]; omega
      rw [hd, hlen, List.replicate_succ, List.cons_append, ih]
    · have hd : (c :: r).dropWhile (· = 0) = c :: r :=
        List.dropWhile_cons_of_neg (by simpa using hc)
      have hlen : (c :: r).length - ((c :: r).dropWhile (· = 0)).length = 0 := by
        simp only [hd, Nat.sub_self]
      rw [hlen, hd]
      simp

/-- What is left after the leading zeros does not begin with a zero. -/
theorem strip_head (l : Bytes) : (l.dropWhile (· = 0)).head? ≠ some 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 0
    · rw [List.dropWhile_cons_of_pos (by simp [hx])]
      exact ih
    · rw [List.dropWhile_cons_of_neg (by simpa using hx)]
      simpa using hx

/-- The fragment of a value from 1 to 2^64 - 1 is one to eight bytes. -/
theorem strip_len (k : Nat) (h0 : 0 < k) (hk : k < 2 ^ 64) : strip k ≠ [] ∧ (strip k).length ≤ 8 := by
  have hlen : (head k).length = 8 := rfl
  have hpad := pad_strip (head k)
  have hback := Toy.back k hk
  rw [hlen] at hpad
  constructor
  · intro hnil
    have hs : (head k).dropWhile (· = 0) = [] := hnil
    rw [hs] at hpad
    simp only [List.append_nil, List.length_nil, Nat.sub_zero] at hpad
    rw [← hpad] at hback
    have h8 : unhead (List.replicate 8 0) = some 0 := rfl
    rw [h8] at hback
    injection hback with h
    omega
  · have h2 := congrArg List.length hpad
    simp only [List.length_append, List.length_replicate] at h2
    unfold strip
    omega

/-- What is written is read back. -/
theorem writes (p : Term) (x : Bytes) (h : pe p = some x) : pd x = some p := by
  cases p with
  | pub n => simp [pe] at h
  | secret n => simp [pe] at h
  | «seal» _ _ _ => simp [pe] at h
  | pair l r =>
    cases l with
    | pub a =>
      cases r with
      | pub n => simp [pe] at h
      | secret n => simp [pe] at h
      | «seal» _ _ _ => simp [pe] at h
      | pair l2 r2 =>
        cases l2 with
        | pub b =>
          cases r2 with
          | secret k =>
            obtain ⟨ha, hb, hk0, hk⟩ : a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ 0 < k ∧ k < 2 ^ 64 := by
              simp only [pe] at h
              split at h
              · assumption
              · cases h
            have hv : pe (Term.pair (Term.pub a) (Term.pair (Term.pub b) (Term.secret k))) =
                some (head a ++ head b ++ strip k) := by
              simp [pe, ha, hb, hk0, hk]
            rw [hv] at h
            obtain rfl := Option.some.inj h
            have hla : (head a).length = 8 := by simp [Toy.head]
            have hlb : (head b).length = 8 := by simp [Toy.head]
            have hlk : (head k).length = 8 := by simp [Toy.head]
            have hf := strip_len k hk0 hk
            have hab : (head a ++ head b).length = 16 := by simp [hla, hlb]
            have hx16 : (head a ++ head b ++ strip k).drop 16 = strip k := List.drop_left' hab
            have ht8 : (head a ++ head b ++ strip k).take 8 = head a := by
              rw [List.append_assoc, List.take_left' hla]
            have hb8 : ((head a ++ head b ++ strip k).drop 8).take 8 = head b := by
              rw [List.append_assoc, List.drop_left' hla, List.take_left' hlb]
            have hpad : List.replicate (8 - (strip k).length) 0 ++ strip k = head k := by
              have h1 := pad_strip (head k)
              rw [hlk] at h1
              exact h1
            dsimp only [pd]
            rw [ht8, hb8, hx16]
            split
            · rw [hpad, Toy.back a ha, Toy.back b hb, Toy.back k hk]
            · rename_i hn
              exact absurd ⟨hf.1, hf.2, strip_head (head k)⟩ hn
          | pub n => simp [pe] at h
          | pair _ _ => simp [pe] at h
          | «seal» _ _ _ => simp [pe] at h
        | secret n => simp [pe] at h
        | pair _ _ => simp [pe] at h
        | «seal» _ _ _ => simp [pe] at h
    | secret n => simp [pe] at h
    | pair _ _ => simp [pe] at h
    | «seal» _ _ _ => simp [pe] at h

/-- What is read is what was written of it, byte for byte. -/
theorem reads (x : Bytes) (p : Term) (h : pd x = some p) : pe p = some x := by
  dsimp only [pd] at h
  split at h
  next hf =>
    obtain ⟨hne, hlen, hhead⟩ := hf
    have hpos : 0 < (x.drop 16).length :=
      Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    rw [List.length_drop] at hpos
    have hx8 : (x.take 8).length = 8 := by simp only [List.length_take]; omega
    have hx8' : ((x.drop 8).take 8).length = 8 := by
      simp only [List.length_take, List.length_drop]; omega
    have hy8 : (List.replicate (8 - (x.drop 16).length) 0 ++ x.drop 16).length = 8 := by
      simp only [List.length_append, List.length_replicate]; omega
    split at h
    next a b k ha hb hk =>
      have hpa : Term.pair (.pub a) (.pair (.pub b) (.secret k)) = p := Option.some.inj h
      subst hpa
      obtain ⟨n1, hn1, hn1lt, hn1h⟩ := head_unhead _ hx8
      obtain ⟨n2, hn2, hn2lt, hn2h⟩ := head_unhead _ hx8'
      obtain ⟨n3, hn3, hn3lt, hn3h⟩ := head_unhead _ hy8
      have ea : a = n1 := Option.some.inj (ha.symm.trans hn1)
      have eb : b = n2 := Option.some.inj (hb.symm.trans hn2)
      have ek : k = n3 := Option.some.inj (hk.symm.trans hn3)
      rw [← ea] at hn1lt hn1h
      rw [← eb] at hn2lt hn2h
      rw [← ek] at hn3lt hn3h
      have h0' : (head 0).dropWhile (· = 0) = [] := by
        have : head 0 = List.replicate 8 0 := by decide
        rw [this]; rfl
      have hk0 : 0 < k := by
        apply Nat.pos_of_ne_zero
        intro h0
        have hs := strip_pad (x.drop 16) hhead (8 - (x.drop 16).length)
        rw [← hn3h, h0, h0'] at hs
        exact hne hs.symm
      have hstrip : strip k = x.drop 16 := by
        unfold strip
        rw [hn3h]
        exact strip_pad _ hhead _
      have hfin : (x.drop 8).take 8 ++ x.drop 16 = x.drop 8 := by
        rw [show x.drop 16 = (x.drop 8).drop 8 by simp [List.drop_drop]]
        exact List.take_append_drop 8 _
      simp only [pe, hn1lt, hn2lt, hk0, hn3lt, and_self, ↓reduceIte]
      rw [hn1h, hn2h, hstrip, List.append_assoc, hfin, List.take_append_drop]
    next => simp at h
  next => simp at h

theorem laws : Laws spec where
  len := Toy.laws.len
  back := Toy.laws.back
  opens := Toy.laws.opens
  only := Toy.laws.only
  writes := writes
  reads := reads

end Fields
end Frames
end Network
