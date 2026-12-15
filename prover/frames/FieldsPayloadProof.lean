import Std.Tactic.BVDecide
import FieldsPayloadOwed

/-! What is owed of the sample's payload codec (gen/FieldsPayloadOwed.lean, written by exchange.py for
an exchange over Strong::Frames whose from/ file says `frames Fields`), proved: its pe and pd
(`Network.Frames.Fields.pe`, `.pd`: two numbers, eight bytes each, most significant first, then a
fragment of variable length, the user's value `secret k` (k from 1 to 2^64 - 1) as its bytes most
significant first, with no leading zero byte), their two laws (`writes`, `reads`), and that the C++
of sample/frames/fields.h, as the generator reads it, is them from any state (`Fields.code`). Not
trusted: the audit and Lean's kernel check it. (frames/Fields.lean puts this codec in a wrapper over
the stand-in cipher, for frames/check.sh.) -/
namespace Network
namespace Frames
namespace Fields

/-- Eight bytes, most significant first, as sample/exchange/head.h writes a count. -/
def head (n : Nat) : Bytes :=
  let v := BitVec.ofNat 64 n
  [v.extractLsb' 56 8, v.extractLsb' 48 8, v.extractLsb' 40 8, v.extractLsb' 32 8,
   v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8]

def unhead : Bytes → Option Nat
  | [a, b, c, d, e, f, g, h] => some (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h).toNat
  | _ => none

theorem join (v : BitVec 64) : v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++
    v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++
    v.extractLsb' 0 8 = v := by
  bv_decide

theorem back (n : Nat) (h : n < 2 ^ 64) : unhead (head n) = some n := by
  simp only [head, unhead, join, BitVec.toNat_ofNat]
  congr 1; omega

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
  have hback := back k hk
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
            have hla : (head a).length = 8 := by simp [head]
            have hlb : (head b).length = 8 := by simp [head]
            have hlk : (head k).length = 8 := by simp [head]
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
            · rw [hpad, back a ha, back b hb, back k hk]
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

end Fields
end Frames
end Network

open Network Network.Frames

namespace Fields.CodeProof

open Network Network.Frames

theorem has_eq (me : Fields) : ∀ p, Small p →
    (Fields.has me p).map (·.2) = some (if (Network.Frames.Fields.pe p).isSome then 1 else 0) := by
  intro p hp
  cases p with
  | pub n => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair]
  | secret n => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair]
  | «seal» k n q => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair]
  | pair l r =>
    cases l with
    | pub a =>
      cases r with
      | pub n => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second]
      | secret n => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second]
      | «seal» k n q => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second]
      | pair l2 r2 =>
        cases l2 with
        | pub b =>
          cases r2 with
          | secret k =>
            have hk : k < 2 ^ 64 := by simpa [Small] using hp.2.2
            have ha : a < 2 ^ 64 := by simpa [Small] using hp.1
            have hb : b < 2 ^ 64 := by simpa [Small] using hp.2.1
            by_cases h0 : k = 0
            · subst h0
              simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second, Network.Ops.is_secret, ha, hb]
            · simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second, Network.Ops.is_secret, ha, hb, hk, h0, Nat.pos_of_ne_zero h0]
          | pub n => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second, Network.Ops.is_secret]
          | pair x y => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second, Network.Ops.is_secret]
          | «seal» x y z => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second, Network.Ops.is_secret]
        | secret n => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second]
        | pair x y => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second]
        | «seal» x y z => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first, Network.Ops.second]
    | secret n => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first]
    | pair x y => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first]
    | «seal» x y z => simp [Fields.has, Network.Frames.Fields.pe, Network.Ops.is_pair, Network.Ops.is_pub, Network.Ops.first]

theorem byte_toNat (k s : Nat) (hk : k < 2 ^ 64) :
    ((BitVec.ofNat 64 k).extractLsb' s 8).toNat = k / 2 ^ s % 256 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

/-- The fragment of a value from 1 to 2^64 - 1, by its size: the eight bytes of it, the leading
zero ones dropped. -/
theorem strip_length (k : Nat) (h0 : 0 < k) (hk : k < 2 ^ 64) :
    (Network.Frames.Fields.strip k).length = if 2 ^ 56 ≤ k then 8 else if 2 ^ 48 ≤ k then 7
      else if 2 ^ 40 ≤ k then 6 else if 2 ^ 32 ≤ k then 5 else if 2 ^ 24 ≤ k then 4
      else if 2 ^ 16 ≤ k then 3 else if 2 ^ 8 ≤ k then 2 else 1 := by
  have e : ∀ s, BitVec.extractLsb' s 8 (BitVec.ofNat 64 k) = 0 ↔ k / 2 ^ s % 256 = 0 := by
    intro s
    rw [← byte_toNat k s hk]
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; simpa using h
  unfold Network.Frames.Fields.strip Network.Frames.Fields.head
  simp only [] 
  by_cases c0 : k / 2 ^ 56 % 256 = 0
  · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c0, ↓reduceIte]
    by_cases c1 : k / 2 ^ 48 % 256 = 0
    · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c1, ↓reduceIte]
      by_cases c2 : k / 2 ^ 40 % 256 = 0
      · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c2, ↓reduceIte]
        by_cases c3 : k / 2 ^ 32 % 256 = 0
        · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c3, ↓reduceIte]
          by_cases c4 : k / 2 ^ 24 % 256 = 0
          · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c4, ↓reduceIte]
            by_cases c5 : k / 2 ^ 16 % 256 = 0
            · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c5, ↓reduceIte]
              by_cases c6 : k / 2 ^ 8 % 256 = 0
              · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c6, ↓reduceIte]
                by_cases c7 : k / 2 ^ 0 % 256 = 0
                · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c7, ↓reduceIte]
                  omega
                · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c7, ↓reduceIte, List.length_cons, List.length_nil]
                  (repeat' split) <;> omega
              · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c6, ↓reduceIte, List.length_cons, List.length_nil]
                (repeat' split) <;> omega
            · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c5, ↓reduceIte, List.length_cons, List.length_nil]
              (repeat' split) <;> omega
          · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c4, ↓reduceIte, List.length_cons, List.length_nil]
            (repeat' split) <;> omega
        · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c3, ↓reduceIte, List.length_cons, List.length_nil]
          (repeat' split) <;> omega
      · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c2, ↓reduceIte, List.length_cons, List.length_nil]
        (repeat' split) <;> omega
    · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c1, ↓reduceIte, List.length_cons, List.length_nil]
      (repeat' split) <;> omega
  · simp only [List.dropWhile_cons, decide_eq_true_eq, e, c0, ↓reduceIte, List.length_cons, List.length_nil]
    (repeat' split) <;> omega

/-- A nonzero number of 64 bits is a nonzero number. -/
theorem t_ne (x : BitVec 64) : x ≠ 0#64 ↔ x.toNat ≠ 0 := by
  constructor
  · intro h h2; apply h; apply BitVec.eq_of_toNat_eq; simpa using h2
  · intro h h2; apply h; simp [h2]

/-- A payload's bytes are those of the pair the codec reads them as. -/
theorem pe_shape (p : Network.Term) (x : List (BitVec 8))
    (h : Network.Frames.Fields.pe p = some x) :
    ∃ a b k, p = .pair (.pub a) (.pair (.pub b) (.secret k)) ∧ a < 2 ^ 64 ∧ b < 2 ^ 64 ∧
      0 < k ∧ k < 2 ^ 64 ∧
      x = Network.Frames.Fields.head a ++ Network.Frames.Fields.head b ++ Network.Frames.Fields.strip k := by
  cases p with
  | pub n => simp [Network.Frames.Fields.pe] at h
  | secret n => simp [Network.Frames.Fields.pe] at h
  | «seal» _ _ _ => simp [Network.Frames.Fields.pe] at h
  | pair l r =>
    cases l with
    | pub a =>
      cases r with
      | pub n => simp [Network.Frames.Fields.pe] at h
      | secret n => simp [Network.Frames.Fields.pe] at h
      | «seal» _ _ _ => simp [Network.Frames.Fields.pe] at h
      | pair l2 r2 =>
        cases l2 with
        | pub b =>
          cases r2 with
          | secret k =>
            simp only [Network.Frames.Fields.pe] at h
            split at h
            · next hc =>
              exact ⟨a, b, k, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, (Option.some.inj h).symm⟩
            · cases h
          | pub n => simp [Network.Frames.Fields.pe] at h
          | pair _ _ => simp [Network.Frames.Fields.pe] at h
          | «seal» _ _ _ => simp [Network.Frames.Fields.pe] at h
        | secret n => simp [Network.Frames.Fields.pe] at h
        | pair _ _ => simp [Network.Frames.Fields.pe] at h
        | «seal» _ _ _ => simp [Network.Frames.Fields.pe] at h
    | secret n => simp [Network.Frames.Fields.pe] at h
    | pair _ _ => simp [Network.Frames.Fields.pe] at h
    | «seal» _ _ _ => simp [Network.Frames.Fields.pe] at h

/-- The size the model gives a pair's payload: the sixteen bytes of a and b, and the fragment of k. -/
theorem size_model (me : Fields) (a b k : Nat) (hk0 : 0 < k) (hk : k < 2 ^ 64) :
    (Fields.size me (.pair (.pub a) (.pair (.pub b) (.secret k)))).map (·.2) =
      some (BitVec.ofNat 64 (16 + (Network.Frames.Fields.strip k).length)) := by
  have hne : k ≠ 0 := by omega
  have sh : ∀ n, (BitVec.ofNat 64 k >>> n) ≠ 0#64 ↔ k / 2 ^ n ≠ 0 := by
    intro n
    rw [t_ne, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
      Nat.shiftRight_eq_div_pow]
  rw [strip_length k hk0 hk]
  unfold Fields.size
  simp only [Network.Ops.second, Network.Ops.secret_number, hne, ↓reduceIte, sh]
  repeat' split
  all_goals first | rfl | omega

theorem size_eq (me : Fields) : ∀ p x, Small p → Network.Frames.Fields.pe p = some x →
    x.length < 2 ^ 63 ∧ (Fields.size me p).map (·.2) = some (BitVec.ofNat 64 x.length) := by
  intro p x _ h
  obtain ⟨a, b, k, rfl, ha, hb, hk0, hk, rfl⟩ := pe_shape p x h
  have hl : (Network.Frames.Fields.head a ++ Network.Frames.Fields.head b ++
      Network.Frames.Fields.strip k).length = 16 + (Network.Frames.Fields.strip k).length := by
    simp only [List.length_append, Network.Frames.Fields.head, List.length_cons, List.length_nil]
  have hs : (Network.Frames.Fields.strip k).length ≤ 8 := by
    rw [strip_length k hk0 hk]
    (repeat' split) <;> omega
  rw [hl]
  exact ⟨by omega, size_model me a b k hk0 hk⟩

theorem write_toList (b c : Prooc.Bytes) (i : Nat) (x : BitVec 8)
    (h : Prooc.Bytes.write b i x = some c) : c.bytes.toList = b.bytes.toList.set i x := by
  unfold Prooc.Bytes.write at h
  split at h
  · cases h
    simp [Array.toList_set]
  · cases h

theorem idx_add (i : BitVec 64) (j : Nat) (h : i.toNat + j < 2 ^ 64) :
    (i + BitVec.ofNat 64 j).toNat = i.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

theorem write_some (b : Prooc.Bytes) (n : Nat) (x : BitVec 8) (h : n < b.bytes.size) :
    ∃ c, Prooc.Bytes.write b n x = some c ∧ c.bytes.size = b.bytes.size ∧
      c.bytes.toList = b.bytes.toList.set n x := by
  have e : Prooc.Bytes.write b n x = some ⟨b.bytes.set n x h, by have := b.small; simp; omega⟩ := by
    unfold Prooc.Bytes.write
    rw [dif_pos h]
  exact ⟨_, e, by simp, by simp [Array.toList_set]⟩

theorem set_eight (l : List (BitVec 8)) (a : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8)
    (h : a + 8 ≤ l.length) :
    (((((((l.set a x0).set (a + 1) x1).set (a + 2) x2).set (a + 3) x3).set (a + 4) x4).set (a + 5) x5).set
      (a + 6) x6).set (a + 7) x7 =
    l.take a ++ [x0, x1, x2, x3, x4, x5, x6, x7] ++ l.drop (a + 8) := by
  have hm : min a l.length = a := by omega
  apply List.ext_getElem
  · simp only [List.length_set, List.length_append, List.length_take, List.length_drop,
      List.length_cons, List.length_nil, hm]
    omega
  · intro n h1 h2
    simp only [List.length_set, List.length_append, List.length_take, List.length_drop,
      List.length_cons, List.length_nil, hm] at h1 h2
    rcases Nat.lt_or_ge n a with c | c
    · have hk : ∀ k < 8, a + k ≠ n := fun k _ => by omega
      have hlt : n < min a l.length := by omega
      simp [List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop, hk, hlt, c, show a ≠ n by omega]
    · rcases Nat.lt_or_ge n (a + 8) with d | d
      · obtain ⟨k, rfl⟩ : ∃ k, n = a + k := ⟨n - a, by omega⟩
        have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop, hm]
      · have hk : ∀ k < 8, a + k ≠ n := fun k _ => by omega
        have hnlt : ¬ n < min a l.length := by omega
        have hna : ¬ n < a := by omega
        obtain ⟨j, hj⟩ : ∃ j, n - a = j + 8 := ⟨n - a - 8, by omega⟩
        simp [List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop, hk, hnlt, hna, hm, hj, show a ≠ n by omega]
        congr 1
        omega

theorem put_chain (me : Fields) (w : Prooc.Bytes) (i v : BitVec 64) (hi : i.toNat + 8 ≤ w.bytes.size) :
    ∃ c, Fields.put me w i v = some (me, (), c) ∧
      c.bytes.toList = ((((((((w.bytes.toList.set (i + BitVec.ofNat 64 0).toNat (BitVec.setWidth 8 (v >>> 56))).set (i + BitVec.ofNat 64 1).toNat (BitVec.setWidth 8 (v >>> 48))).set (i + BitVec.ofNat 64 2).toNat (BitVec.setWidth 8 (v >>> 40))).set (i + BitVec.ofNat 64 3).toNat (BitVec.setWidth 8 (v >>> 32))).set (i + BitVec.ofNat 64 4).toNat (BitVec.setWidth 8 (v >>> 24))).set (i + BitVec.ofNat 64 5).toNat (BitVec.setWidth 8 (v >>> 16))).set (i + BitVec.ofNat 64 6).toNat (BitVec.setWidth 8 (v >>> 8))).set (i + BitVec.ofNat 64 7).toNat (BitVec.setWidth 8 v)) := by
  have hn := Prooc.Bytes.size_toNat w
  have hw := w.small
  have g : ¬ (w.size < 8#64 ∨ i > w.size - 8#64) := by
    have := w.small
    bv_omega
  unfold Fields.put
  rw [if_neg g]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (i + BitVec.ofNat 64 0).toNat _ (by rw [idx_add i 0 (by omega)]; omega)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (i + BitVec.ofNat 64 1).toNat _ (by rw [idx_add i 1 (by omega)]; omega)
  rw [e1]
  dsimp only [bind, Option.bind]
  obtain ⟨c2, e2, s2, t2⟩ := write_some c1 (i + BitVec.ofNat 64 2).toNat _ (by rw [idx_add i 2 (by omega)]; omega)
  rw [e2]
  dsimp only [bind, Option.bind]
  obtain ⟨c3, e3, s3, t3⟩ := write_some c2 (i + BitVec.ofNat 64 3).toNat _ (by rw [idx_add i 3 (by omega)]; omega)
  rw [e3]
  dsimp only [bind, Option.bind]
  obtain ⟨c4, e4, s4, t4⟩ := write_some c3 (i + BitVec.ofNat 64 4).toNat _ (by rw [idx_add i 4 (by omega)]; omega)
  rw [e4]
  dsimp only [bind, Option.bind]
  obtain ⟨c5, e5, s5, t5⟩ := write_some c4 (i + BitVec.ofNat 64 5).toNat _ (by rw [idx_add i 5 (by omega)]; omega)
  rw [e5]
  dsimp only [bind, Option.bind]
  obtain ⟨c6, e6, s6, t6⟩ := write_some c5 (i + BitVec.ofNat 64 6).toNat _ (by rw [idx_add i 6 (by omega)]; omega)
  rw [e6]
  dsimp only [bind, Option.bind]
  obtain ⟨c7, e7, s7, t7⟩ := write_some c6 (i + BitVec.ofNat 64 7).toNat _ (by rw [idx_add i 7 (by omega)]; omega)
  rw [e7]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [t7, t6, t5, t4, t3, t2, t1, t0]

theorem put_list (me : Fields) (w : Prooc.Bytes) (i v : BitVec 64) (hi : i.toNat + 8 ≤ w.bytes.size) :
    ∃ c, Fields.put me w i v = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take i.toNat ++
        [(BitVec.setWidth 8 (v >>> 56)), (BitVec.setWidth 8 (v >>> 48)), (BitVec.setWidth 8 (v >>> 40)),
         (BitVec.setWidth 8 (v >>> 32)), (BitVec.setWidth 8 (v >>> 24)), (BitVec.setWidth 8 (v >>> 16)),
         (BitVec.setWidth 8 (v >>> 8)), (BitVec.setWidth 8 v)] ++ w.bytes.toList.drop (i.toNat + 8) := by
  have hw := w.small
  obtain ⟨c, e, t⟩ := put_chain me w i v hi
  refine ⟨c, e, ?_⟩
  rw [t, idx_add i 0 (by omega), idx_add i 1 (by omega), idx_add i 2 (by omega), idx_add i 3 (by omega),
    idx_add i 4 (by omega), idx_add i 5 (by omega), idx_add i 6 (by omega), idx_add i 7 (by omega)]
  exact set_eight w.bytes.toList i.toNat _ _ _ _ _ _ _ _ (by have hl := @Array.length_toList _ w.bytes; omega)


theorem ext_shift (v : BitVec 64) (s : Nat) : v.extractLsb' s 8 = (v >>> s).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

theorem head_shift (a : Nat) : Network.Frames.Fields.head a =
    [(BitVec.setWidth 8 (BitVec.ofNat 64 a >>> 56)), (BitVec.setWidth 8 (BitVec.ofNat 64 a >>> 48)),
     (BitVec.setWidth 8 (BitVec.ofNat 64 a >>> 40)), (BitVec.setWidth 8 (BitVec.ofNat 64 a >>> 32)),
     (BitVec.setWidth 8 (BitVec.ofNat 64 a >>> 24)), (BitVec.setWidth 8 (BitVec.ofNat 64 a >>> 16)),
     (BitVec.setWidth 8 (BitVec.ofNat 64 a >>> 8)), (BitVec.setWidth 8 (BitVec.ofNat 64 a))] := by
  simp [Network.Frames.Fields.head, ext_shift]

theorem drop_pad (l : List (BitVec 8)) :
    l.drop (l.length - (l.dropWhile (· = 0)).length) = l.dropWhile (· = 0) := by
  have h2 : (List.replicate (l.length - (l.dropWhile (· = 0)).length) 0 ++ l.dropWhile (· = 0)).drop
      (l.length - (l.dropWhile (· = 0)).length) = l.dropWhile (· = 0) := List.drop_left' (by simp)
  rwa [Network.Frames.Fields.pad_strip l] at h2

theorem strip_drop (k : Nat) :
    (Network.Frames.Fields.head k).drop (8 - (Network.Frames.Fields.strip k).length) =
      Network.Frames.Fields.strip k := by
  have h := drop_pad (Network.Frames.Fields.head k)
  have hl : (Network.Frames.Fields.head k).length = 8 := rfl
  rw [hl] at h
  exact h

theorem set1 (l : List (BitVec 8)) (x0 : BitVec 8) (h : l.length = 17) :
    (l.set 16 x0) = l.take 16 ++ [x0] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 17 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0) with rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag1 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 1) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 17#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 17 := by simp [hw]
  have n18 : ¬ Prooc.Bytes.size w = 18#64 := by rw [e]; decide
  have n19 : ¬ Prooc.Bytes.size w = 19#64 := by rw [e]; decide
  have n20 : ¬ Prooc.Bytes.size w = 20#64 := by rw [e]; decide
  have n21 : ¬ Prooc.Bytes.size w = 21#64 := by rw [e]; decide
  have n22 : ¬ Prooc.Bytes.size w = 22#64 := by rw [e]; decide
  have n23 : ¬ Prooc.Bytes.size w = 23#64 := by rw [e]; decide
  have n24 : ¬ Prooc.Bytes.size w = 24#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n18]
  rw [if_neg n19]
  rw [if_neg n20]
  rw [if_neg n21]
  rw [if_neg n22]
  rw [if_neg n23]
  rw [if_neg n24]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t0]
  exact set1 _ _ (by rw [hl])

theorem set2 (l : List (BitVec 8)) (x0 : BitVec 8) (x1 : BitVec 8) (h : l.length = 18) :
    ((l.set 16 x0).set 17 x1) = l.take 16 ++ [x0, x1] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 18 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, show 17 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag2 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 2) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k >>> 8).setWidth 8, (BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 18#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 18 := by simp [hw]
  have n17 : ¬ Prooc.Bytes.size w = 17#64 := by rw [e]; decide
  have n19 : ¬ Prooc.Bytes.size w = 19#64 := by rw [e]; decide
  have n20 : ¬ Prooc.Bytes.size w = 20#64 := by rw [e]; decide
  have n21 : ¬ Prooc.Bytes.size w = 21#64 := by rw [e]; decide
  have n22 : ¬ Prooc.Bytes.size w = 22#64 := by rw [e]; decide
  have n23 : ¬ Prooc.Bytes.size w = 23#64 := by rw [e]; decide
  have n24 : ¬ Prooc.Bytes.size w = 24#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n17]
  rw [if_neg n19]
  rw [if_neg n20]
  rw [if_neg n21]
  rw [if_neg n22]
  rw [if_neg n23]
  rw [if_neg n24]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (17#64).toNat _ (by rw [s0, hw]; decide)
  rw [e1]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t1, t0]
  exact set2 _ _ _ (by rw [hl])

theorem set3 (l : List (BitVec 8)) (x0 : BitVec 8) (x1 : BitVec 8) (x2 : BitVec 8) (h : l.length = 19) :
    (((l.set 16 x0).set 17 x1).set 18 x2) = l.take 16 ++ [x0, x1, x2] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 19 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, show 17 ≠ n by omega, show 18 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag3 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 3) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k >>> 16).setWidth 8, (BitVec.ofNat 64 k >>> 8).setWidth 8, (BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 19#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 19 := by simp [hw]
  have n17 : ¬ Prooc.Bytes.size w = 17#64 := by rw [e]; decide
  have n18 : ¬ Prooc.Bytes.size w = 18#64 := by rw [e]; decide
  have n20 : ¬ Prooc.Bytes.size w = 20#64 := by rw [e]; decide
  have n21 : ¬ Prooc.Bytes.size w = 21#64 := by rw [e]; decide
  have n22 : ¬ Prooc.Bytes.size w = 22#64 := by rw [e]; decide
  have n23 : ¬ Prooc.Bytes.size w = 23#64 := by rw [e]; decide
  have n24 : ¬ Prooc.Bytes.size w = 24#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n17]
  rw [if_neg n18]
  rw [if_neg n20]
  rw [if_neg n21]
  rw [if_neg n22]
  rw [if_neg n23]
  rw [if_neg n24]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (17#64).toNat _ (by rw [s0, hw]; decide)
  rw [e1]
  dsimp only [bind, Option.bind]
  obtain ⟨c2, e2, s2, t2⟩ := write_some c1 (18#64).toNat _ (by rw [s1, s0, hw]; decide)
  rw [e2]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t2, t1, t0]
  exact set3 _ _ _ _ (by rw [hl])

theorem set4 (l : List (BitVec 8)) (x0 : BitVec 8) (x1 : BitVec 8) (x2 : BitVec 8) (x3 : BitVec 8) (h : l.length = 20) :
    ((((l.set 16 x0).set 17 x1).set 18 x2).set 19 x3) = l.take 16 ++ [x0, x1, x2, x3] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 20 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, show 17 ≠ n by omega, show 18 ≠ n by omega, show 19 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag4 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 4) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k >>> 24).setWidth 8, (BitVec.ofNat 64 k >>> 16).setWidth 8, (BitVec.ofNat 64 k >>> 8).setWidth 8, (BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 20#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 20 := by simp [hw]
  have n17 : ¬ Prooc.Bytes.size w = 17#64 := by rw [e]; decide
  have n18 : ¬ Prooc.Bytes.size w = 18#64 := by rw [e]; decide
  have n19 : ¬ Prooc.Bytes.size w = 19#64 := by rw [e]; decide
  have n21 : ¬ Prooc.Bytes.size w = 21#64 := by rw [e]; decide
  have n22 : ¬ Prooc.Bytes.size w = 22#64 := by rw [e]; decide
  have n23 : ¬ Prooc.Bytes.size w = 23#64 := by rw [e]; decide
  have n24 : ¬ Prooc.Bytes.size w = 24#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n17]
  rw [if_neg n18]
  rw [if_neg n19]
  rw [if_neg n21]
  rw [if_neg n22]
  rw [if_neg n23]
  rw [if_neg n24]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (17#64).toNat _ (by rw [s0, hw]; decide)
  rw [e1]
  dsimp only [bind, Option.bind]
  obtain ⟨c2, e2, s2, t2⟩ := write_some c1 (18#64).toNat _ (by rw [s1, s0, hw]; decide)
  rw [e2]
  dsimp only [bind, Option.bind]
  obtain ⟨c3, e3, s3, t3⟩ := write_some c2 (19#64).toNat _ (by rw [s2, s1, s0, hw]; decide)
  rw [e3]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t3, t2, t1, t0]
  exact set4 _ _ _ _ _ (by rw [hl])

theorem set5 (l : List (BitVec 8)) (x0 : BitVec 8) (x1 : BitVec 8) (x2 : BitVec 8) (x3 : BitVec 8) (x4 : BitVec 8) (h : l.length = 21) :
    (((((l.set 16 x0).set 17 x1).set 18 x2).set 19 x3).set 20 x4) = l.take 16 ++ [x0, x1, x2, x3, x4] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 21 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, show 17 ≠ n by omega, show 18 ≠ n by omega, show 19 ≠ n by omega, show 20 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag5 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 5) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k >>> 32).setWidth 8, (BitVec.ofNat 64 k >>> 24).setWidth 8, (BitVec.ofNat 64 k >>> 16).setWidth 8, (BitVec.ofNat 64 k >>> 8).setWidth 8, (BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 21#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 21 := by simp [hw]
  have n17 : ¬ Prooc.Bytes.size w = 17#64 := by rw [e]; decide
  have n18 : ¬ Prooc.Bytes.size w = 18#64 := by rw [e]; decide
  have n19 : ¬ Prooc.Bytes.size w = 19#64 := by rw [e]; decide
  have n20 : ¬ Prooc.Bytes.size w = 20#64 := by rw [e]; decide
  have n22 : ¬ Prooc.Bytes.size w = 22#64 := by rw [e]; decide
  have n23 : ¬ Prooc.Bytes.size w = 23#64 := by rw [e]; decide
  have n24 : ¬ Prooc.Bytes.size w = 24#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n17]
  rw [if_neg n18]
  rw [if_neg n19]
  rw [if_neg n20]
  rw [if_neg n22]
  rw [if_neg n23]
  rw [if_neg n24]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (17#64).toNat _ (by rw [s0, hw]; decide)
  rw [e1]
  dsimp only [bind, Option.bind]
  obtain ⟨c2, e2, s2, t2⟩ := write_some c1 (18#64).toNat _ (by rw [s1, s0, hw]; decide)
  rw [e2]
  dsimp only [bind, Option.bind]
  obtain ⟨c3, e3, s3, t3⟩ := write_some c2 (19#64).toNat _ (by rw [s2, s1, s0, hw]; decide)
  rw [e3]
  dsimp only [bind, Option.bind]
  obtain ⟨c4, e4, s4, t4⟩ := write_some c3 (20#64).toNat _ (by rw [s3, s2, s1, s0, hw]; decide)
  rw [e4]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t4, t3, t2, t1, t0]
  exact set5 _ _ _ _ _ _ (by rw [hl])

theorem set6 (l : List (BitVec 8)) (x0 : BitVec 8) (x1 : BitVec 8) (x2 : BitVec 8) (x3 : BitVec 8) (x4 : BitVec 8) (x5 : BitVec 8) (h : l.length = 22) :
    ((((((l.set 16 x0).set 17 x1).set 18 x2).set 19 x3).set 20 x4).set 21 x5) = l.take 16 ++ [x0, x1, x2, x3, x4, x5] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 22 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, show 17 ≠ n by omega, show 18 ≠ n by omega, show 19 ≠ n by omega, show 20 ≠ n by omega, show 21 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag6 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 6) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k >>> 40).setWidth 8, (BitVec.ofNat 64 k >>> 32).setWidth 8, (BitVec.ofNat 64 k >>> 24).setWidth 8, (BitVec.ofNat 64 k >>> 16).setWidth 8, (BitVec.ofNat 64 k >>> 8).setWidth 8, (BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 22#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 22 := by simp [hw]
  have n17 : ¬ Prooc.Bytes.size w = 17#64 := by rw [e]; decide
  have n18 : ¬ Prooc.Bytes.size w = 18#64 := by rw [e]; decide
  have n19 : ¬ Prooc.Bytes.size w = 19#64 := by rw [e]; decide
  have n20 : ¬ Prooc.Bytes.size w = 20#64 := by rw [e]; decide
  have n21 : ¬ Prooc.Bytes.size w = 21#64 := by rw [e]; decide
  have n23 : ¬ Prooc.Bytes.size w = 23#64 := by rw [e]; decide
  have n24 : ¬ Prooc.Bytes.size w = 24#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n17]
  rw [if_neg n18]
  rw [if_neg n19]
  rw [if_neg n20]
  rw [if_neg n21]
  rw [if_neg n23]
  rw [if_neg n24]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (17#64).toNat _ (by rw [s0, hw]; decide)
  rw [e1]
  dsimp only [bind, Option.bind]
  obtain ⟨c2, e2, s2, t2⟩ := write_some c1 (18#64).toNat _ (by rw [s1, s0, hw]; decide)
  rw [e2]
  dsimp only [bind, Option.bind]
  obtain ⟨c3, e3, s3, t3⟩ := write_some c2 (19#64).toNat _ (by rw [s2, s1, s0, hw]; decide)
  rw [e3]
  dsimp only [bind, Option.bind]
  obtain ⟨c4, e4, s4, t4⟩ := write_some c3 (20#64).toNat _ (by rw [s3, s2, s1, s0, hw]; decide)
  rw [e4]
  dsimp only [bind, Option.bind]
  obtain ⟨c5, e5, s5, t5⟩ := write_some c4 (21#64).toNat _ (by rw [s4, s3, s2, s1, s0, hw]; decide)
  rw [e5]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t5, t4, t3, t2, t1, t0]
  exact set6 _ _ _ _ _ _ _ (by rw [hl])

theorem set7 (l : List (BitVec 8)) (x0 : BitVec 8) (x1 : BitVec 8) (x2 : BitVec 8) (x3 : BitVec 8) (x4 : BitVec 8) (x5 : BitVec 8) (x6 : BitVec 8) (h : l.length = 23) :
    (((((((l.set 16 x0).set 17 x1).set 18 x2).set 19 x3).set 20 x4).set 21 x5).set 22 x6) = l.take 16 ++ [x0, x1, x2, x3, x4, x5, x6] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 23 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, show 17 ≠ n by omega, show 18 ≠ n by omega, show 19 ≠ n by omega, show 20 ≠ n by omega, show 21 ≠ n by omega, show 22 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag7 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 7) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k >>> 48).setWidth 8, (BitVec.ofNat 64 k >>> 40).setWidth 8, (BitVec.ofNat 64 k >>> 32).setWidth 8, (BitVec.ofNat 64 k >>> 24).setWidth 8, (BitVec.ofNat 64 k >>> 16).setWidth 8, (BitVec.ofNat 64 k >>> 8).setWidth 8, (BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 23#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 23 := by simp [hw]
  have n17 : ¬ Prooc.Bytes.size w = 17#64 := by rw [e]; decide
  have n18 : ¬ Prooc.Bytes.size w = 18#64 := by rw [e]; decide
  have n19 : ¬ Prooc.Bytes.size w = 19#64 := by rw [e]; decide
  have n20 : ¬ Prooc.Bytes.size w = 20#64 := by rw [e]; decide
  have n21 : ¬ Prooc.Bytes.size w = 21#64 := by rw [e]; decide
  have n22 : ¬ Prooc.Bytes.size w = 22#64 := by rw [e]; decide
  have n24 : ¬ Prooc.Bytes.size w = 24#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n17]
  rw [if_neg n18]
  rw [if_neg n19]
  rw [if_neg n20]
  rw [if_neg n21]
  rw [if_neg n22]
  rw [if_neg n24]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (17#64).toNat _ (by rw [s0, hw]; decide)
  rw [e1]
  dsimp only [bind, Option.bind]
  obtain ⟨c2, e2, s2, t2⟩ := write_some c1 (18#64).toNat _ (by rw [s1, s0, hw]; decide)
  rw [e2]
  dsimp only [bind, Option.bind]
  obtain ⟨c3, e3, s3, t3⟩ := write_some c2 (19#64).toNat _ (by rw [s2, s1, s0, hw]; decide)
  rw [e3]
  dsimp only [bind, Option.bind]
  obtain ⟨c4, e4, s4, t4⟩ := write_some c3 (20#64).toNat _ (by rw [s3, s2, s1, s0, hw]; decide)
  rw [e4]
  dsimp only [bind, Option.bind]
  obtain ⟨c5, e5, s5, t5⟩ := write_some c4 (21#64).toNat _ (by rw [s4, s3, s2, s1, s0, hw]; decide)
  rw [e5]
  dsimp only [bind, Option.bind]
  obtain ⟨c6, e6, s6, t6⟩ := write_some c5 (22#64).toNat _ (by rw [s5, s4, s3, s2, s1, s0, hw]; decide)
  rw [e6]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t6, t5, t4, t3, t2, t1, t0]
  exact set7 _ _ _ _ _ _ _ _ (by rw [hl])

theorem set8 (l : List (BitVec 8)) (x0 : BitVec 8) (x1 : BitVec 8) (x2 : BitVec 8) (x3 : BitVec 8) (x4 : BitVec 8) (x5 : BitVec 8) (x6 : BitVec 8) (x7 : BitVec 8) (h : l.length = 24) :
    ((((((((l.set 16 x0).set 17 x1).set 18 x2).set 19 x3).set 20 x4).set 21 x5).set 22 x6).set 23 x7) = l.take 16 ++ [x0, x1, x2, x3, x4, x5, x6, x7] := by
  apply List.ext_getElem
  · simp [h] <;> omega
  · intro n h1 h2
    have hn : n < 24 := by
      have := h1
      simp [h] at this
      omega
    rcases Nat.lt_or_ge n 16 with c | c
    · simp [List.getElem_set, List.getElem_append, List.getElem_take, c, show 16 ≠ n by omega, show 17 ≠ n by omega, show 18 ≠ n by omega, show 19 ≠ n by omega, show 20 ≠ n by omega, show 21 ≠ n by omega, show 22 ≠ n by omega, show 23 ≠ n by omega, h]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 16 + j := ⟨n - 16, by omega⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [List.getElem_set, List.getElem_append, List.getElem_take, h]

theorem frag8 (me : Fields) (w : Prooc.Bytes) (k : Nat)
    (hs : (Network.Frames.Fields.strip k).length = 8) (hw : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length) :
    ∃ c, Fields.put_fragment me w (BitVec.ofNat 64 k) = some (me, (), c) ∧
      c.bytes.toList = w.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
  have hstrip : Network.Frames.Fields.strip k = [(BitVec.ofNat 64 k >>> 56).setWidth 8, (BitVec.ofNat 64 k >>> 48).setWidth 8, (BitVec.ofNat 64 k >>> 40).setWidth 8, (BitVec.ofNat 64 k >>> 32).setWidth 8, (BitVec.ofNat 64 k >>> 24).setWidth 8, (BitVec.ofNat 64 k >>> 16).setWidth 8, (BitVec.ofNat 64 k >>> 8).setWidth 8, (BitVec.ofNat 64 k).setWidth 8] := by
    have h := strip_drop k
    rw [hs] at h
    rw [← h]
    simp [Network.Frames.Fields.head, ext_shift]
  rw [hs] at hw
  have e : Prooc.Bytes.size w = 24#64 := (Prooc.Bytes.size_eq w _).mpr (by simp [hw])
  have hl : w.bytes.toList.length = 24 := by simp [hw]
  have n17 : ¬ Prooc.Bytes.size w = 17#64 := by rw [e]; decide
  have n18 : ¬ Prooc.Bytes.size w = 18#64 := by rw [e]; decide
  have n19 : ¬ Prooc.Bytes.size w = 19#64 := by rw [e]; decide
  have n20 : ¬ Prooc.Bytes.size w = 20#64 := by rw [e]; decide
  have n21 : ¬ Prooc.Bytes.size w = 21#64 := by rw [e]; decide
  have n22 : ¬ Prooc.Bytes.size w = 22#64 := by rw [e]; decide
  have n23 : ¬ Prooc.Bytes.size w = 23#64 := by rw [e]; decide
  unfold Fields.put_fragment
  dsimp only
  rw [if_neg n17]
  rw [if_neg n18]
  rw [if_neg n19]
  rw [if_neg n20]
  rw [if_neg n21]
  rw [if_neg n22]
  rw [if_neg n23]
  rw [if_pos e]
  dsimp only [bind, Option.bind]
  obtain ⟨c0, e0, s0, t0⟩ := write_some w (16#64).toNat _ (by rw [hw]; decide)
  rw [e0]
  dsimp only [bind, Option.bind]
  obtain ⟨c1, e1, s1, t1⟩ := write_some c0 (17#64).toNat _ (by rw [s0, hw]; decide)
  rw [e1]
  dsimp only [bind, Option.bind]
  obtain ⟨c2, e2, s2, t2⟩ := write_some c1 (18#64).toNat _ (by rw [s1, s0, hw]; decide)
  rw [e2]
  dsimp only [bind, Option.bind]
  obtain ⟨c3, e3, s3, t3⟩ := write_some c2 (19#64).toNat _ (by rw [s2, s1, s0, hw]; decide)
  rw [e3]
  dsimp only [bind, Option.bind]
  obtain ⟨c4, e4, s4, t4⟩ := write_some c3 (20#64).toNat _ (by rw [s3, s2, s1, s0, hw]; decide)
  rw [e4]
  dsimp only [bind, Option.bind]
  obtain ⟨c5, e5, s5, t5⟩ := write_some c4 (21#64).toNat _ (by rw [s4, s3, s2, s1, s0, hw]; decide)
  rw [e5]
  dsimp only [bind, Option.bind]
  obtain ⟨c6, e6, s6, t6⟩ := write_some c5 (22#64).toNat _ (by rw [s5, s4, s3, s2, s1, s0, hw]; decide)
  rw [e6]
  dsimp only [bind, Option.bind]
  obtain ⟨c7, e7, s7, t7⟩ := write_some c6 (23#64).toNat _ (by rw [s6, s5, s4, s3, s2, s1, s0, hw]; decide)
  rw [e7]
  dsimp only [bind, Option.bind]
  refine ⟨_, rfl, ?_⟩
  rw [hstrip, t7, t6, t5, t4, t3, t2, t1, t0]
  exact set8 _ _ _ _ _ _ _ _ _ (by rw [hl])
theorem compose (W Ha Hb S : List (BitVec 8)) (ha : Ha.length = 8) (hb : Hb.length = 8) :
    List.take 16 (List.take 8 (List.take 0 W ++ Ha ++ List.drop (0 + 8) W) ++ Hb ++
      List.drop (8 + 8) (List.take 0 W ++ Ha ++ List.drop (0 + 8) W)) ++ S = Ha ++ Hb ++ S := by
  have hA : (List.take 0 W ++ Ha).length = 8 := by simp [ha]
  have hX : List.take 8 (List.take 0 W ++ Ha ++ List.drop (0 + 8) W) = Ha := by
    rw [List.take_left' hA]
    simp
  rw [hX, List.take_left' (l₁ := Ha ++ Hb) (by simp [ha, hb])]

theorem write_eq (me : Fields) : ∀ p x w, Small p → Network.Frames.Fields.pe p = some x →
    w.bytes.size = x.length → (Fields.write me p w).map (·.2.2.bytes.toList) = some x := by
  intro p x w hs hp hw
  obtain ⟨a, b, k, rfl, ha, hb, hk0, hk, rfl⟩ := pe_shape p x hp
  have hne : Network.Frames.Fields.strip k ≠ [] := (Network.Frames.Fields.strip_len k hk0 hk).1
  have hpos : 0 < (Network.Frames.Fields.strip k).length :=
    Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
  have hle := (Network.Frames.Fields.strip_len k hk0 hk).2
  have hlen : (Network.Frames.Fields.head a ++ Network.Frames.Fields.head b ++
      Network.Frames.Fields.strip k).length = 16 + (Network.Frames.Fields.strip k).length := by
    simp only [List.length_append, Network.Frames.Fields.head, List.length_cons, List.length_nil]
  have hw' : w.bytes.size = 16 + (Network.Frames.Fields.strip k).length := by rw [hw, hlen]
  have hfrag : ∀ w' : Prooc.Bytes, w'.bytes.size = 16 + (Network.Frames.Fields.strip k).length →
      ∃ c, Fields.put_fragment me w' (BitVec.ofNat 64 k) = some (me, (), c) ∧
        c.bytes.toList = w'.bytes.toList.take 16 ++ Network.Frames.Fields.strip k := by
    intro w' h'
    rcases (by omega : (Network.Frames.Fields.strip k).length = 1 ∨
        (Network.Frames.Fields.strip k).length = 2 ∨ (Network.Frames.Fields.strip k).length = 3 ∨
        (Network.Frames.Fields.strip k).length = 4 ∨ (Network.Frames.Fields.strip k).length = 5 ∨
        (Network.Frames.Fields.strip k).length = 6 ∨ (Network.Frames.Fields.strip k).length = 7 ∨
        (Network.Frames.Fields.strip k).length = 8) with h | h | h | h | h | h | h | h
    · exact frag1 me w' k h h'
    · exact frag2 me w' k h h'
    · exact frag3 me w' k h h'
    · exact frag4 me w' k h h'
    · exact frag5 me w' k h h'
    · exact frag6 me w' k h h'
    · exact frag7 me w' k h h'
    · exact frag8 me w' k h h'
  have hhas : (Fields.has me (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k)))).map (·.2) = some 1 := by
    rw [has_eq me _ hs, hp]
    simp
  have hsz := size_model me a b k hk0 hk
  obtain ⟨s, hs2⟩ : ∃ s, Fields.has me (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k))) = some s := by
    cases h : Fields.has me (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k))) with
    | none => simp [h] at hhas
    | some s => exact ⟨s, rfl⟩
  obtain ⟨t, ht2⟩ : ∃ t, Fields.size me (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k))) = some t := by
    cases h : Fields.size me (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k))) with
    | none => simp [h] at hsz
    | some t => exact ⟨t, rfl⟩
  rw [hs2] at hhas
  rw [ht2] at hsz
  have hs1 : s.2 = 1#8 := by simpa using hhas
  have ht1 : t.2 = BitVec.ofNat 64 (16 + (Network.Frames.Fields.strip k).length) := by simpa using hsz
  have hsize : Prooc.Bytes.size w = BitVec.ofNat 64 (16 + (Network.Frames.Fields.strip k).length) :=
    (Prooc.Bytes.size_eq w _).mpr (by rw [hw', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have na : Network.Ops.number (Network.Ops.first (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k)))) = BitVec.ofNat 64 a := rfl
  have nb : Network.Ops.number (Network.Ops.first (Network.Ops.second (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k))))) = BitVec.ofNat 64 b := rfl
  have nk : Network.Ops.secret_number (Network.Ops.second (Network.Ops.second (Network.Term.pair (.pub a) (.pair (.pub b) (.secret k))))) = BitVec.ofNat 64 k := by
    simp [Network.Ops.second, Network.Ops.secret_number, show k ≠ 0 by omega]
  unfold Fields.write
  simp only [hs2, ht2, hs1, ht1, hsize, na, nb, nk, bind, Option.bind]
  have g1 : (!decide (1#8 ≠ 0#8)) = false := by decide
  have g2 : ∀ x : BitVec 64, decide (x ≠ x) = false := fun x => by simp
  simp only [g1, g2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, if_false,
    Option.map, pure, Option.bind]
  have hi0 : (0#64).toNat + 8 ≤ w.bytes.size := by show 0 + 8 ≤ _; omega
  obtain ⟨c0, e0, t0⟩ := put_list me w 0#64 (BitVec.ofNat 64 a) hi0
  have s0 : c0.bytes.size = w.bytes.size := by
    have := congrArg List.length t0
    simp at this
    omega
  have hi1 : (8#64).toNat + 8 ≤ c0.bytes.size := by show 8 + 8 ≤ _; omega
  obtain ⟨c1, e1, t1⟩ := put_list me c0 8#64 (BitVec.ofNat 64 b) hi1
  have s1 : c1.bytes.size = w.bytes.size := by
    have := congrArg List.length t1
    simp at this
    omega
  obtain ⟨c2, e2, t2⟩ := hfrag c1 (by omega)
  simp only [e0, e1, e2, Option.some.injEq]
  rw [t2, t1, t0, head_shift a, head_shift b]
  exact compose _ _ _ _ (by simp) (by simp)

theorem pd_isSome (x : Bytes) : (Network.Frames.Fields.pd x).isSome ↔
    (17 ≤ x.length ∧ x.length ≤ 24 ∧ x[16]? ≠ some 0) := by
  constructor
  · intro h
    dsimp only [Network.Frames.Fields.pd] at h
    split at h
    · next hf =>
      obtain ⟨hne, hlen, hhead⟩ := hf
      have hpos : 0 < (x.drop 16).length :=
        Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
      rw [List.length_drop] at hpos hlen
      refine ⟨by omega, by omega, ?_⟩
      simpa using hhead
    · simp at h
  · rintro ⟨h1, h2, h3⟩
    dsimp only [Network.Frames.Fields.pd]
    have hf : (x.drop 16) ≠ [] ∧ (x.drop 16).length ≤ 8 ∧ (x.drop 16).head? ≠ some 0 := by
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this
        omega
      · simp only [List.length_drop]; omega
      · simpa using h3
    rw [if_pos hf]
    obtain ⟨a, ha, -, -⟩ := Network.Frames.Fields.head_unhead (x.take 8)
      (by simp only [List.length_take]; omega)
    obtain ⟨b, hb, -, -⟩ := Network.Frames.Fields.head_unhead ((x.drop 8).take 8)
      (by simp only [List.length_take, List.length_drop]; omega)
    obtain ⟨k, hk, -, -⟩ := Network.Frames.Fields.head_unhead
      (List.replicate (8 - (x.drop 16).length) (0#8) ++ x.drop 16)
      (by simp only [List.length_append, List.length_replicate, List.length_drop]; omega)
    simp only [List.length_drop] at hk
    simp [ha, hb, hk]

theorem size_ge (w : Prooc.Bytes) (k : Nat) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k ≤ Prooc.Bytes.size w ↔ k ≤ w.bytes.size := by
  rw [BitVec.le_def, Prooc.Bytes.size_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem size_le (w : Prooc.Bytes) (k : Nat) (hk : k < 2 ^ 64) :
    Prooc.Bytes.size w ≤ BitVec.ofNat 64 k ↔ w.bytes.size ≤ k := by
  rw [BitVec.le_def, Prooc.Bytes.size_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem byte16 (w : Prooc.Bytes) (h : 16 < w.bytes.size) :
    w.bytes.toList[16]? = some (w.byte 16) := by
  simp [Prooc.Bytes.byte, h]

theorem setWidth_ne (x : BitVec 8) : x.setWidth 32 ≠ 0#32 ↔ x ≠ 0#8 := by
  have hx : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  constructor
  · intro h hx0
    apply h
    rw [hx0]
    rfl
  · intro h h0
    apply h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h0
    rw [hx] at h1
    simpa using h1

theorem reads_eq (me : Fields) : ∀ w : Prooc.Bytes,
    (Fields.reads me w).map (·.2) = some (if (Network.Frames.Fields.pd w.bytes.toList).isSome then 1 else 0) := by
  intro w
  have hn : w.bytes.toList.length = w.bytes.size := by simp
  unfold Fields.reads
  by_cases h : 17 ≤ w.bytes.size ∧ w.bytes.size ≤ 24
  · have hb : w.bytes.toList[16]? = some (w.byte 16) := byte16 w (by omega)
    have hr : Prooc.Bytes.read w 16 = some (w.byte 16) := Prooc.Bytes.read_of_lt w (by omega)
    simp [pd_isSome, hn, size_ge w 17 (by decide), size_le w 24 (by decide), h, hr, hb, setWidth_ne]
  · have hf : (Network.Frames.Fields.pd w.bytes.toList).isSome = false := by
      cases hc : (Network.Frames.Fields.pd w.bytes.toList).isSome
      · rfl
      · exact absurd ((pd_isSome _).mp hc) (fun ⟨_, _, _⟩ => h ⟨by omega, by omega⟩)
    simp [hf, size_ge w 17 (by decide), size_le w 24 (by decide), h]

theorem cat8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    (x0.setWidth 64 <<< 56 ||| x1.setWidth 64 <<< 48 ||| x2.setWidth 64 <<< 40 ||| x3.setWidth 64 <<< 32 |||
      x4.setWidth 64 <<< 24 ||| x5.setWidth 64 <<< 16 ||| x6.setWidth 64 <<< 8 ||| x7.setWidth 64) =
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals first
    | omega
    | (simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp)

theorem byte_drop (w : Prooc.Bytes) (i : Nat) (h : 16 + i < w.bytes.size) :
    w.byte (16 + i) = (w.bytes.toList.drop 16).getD i 0 := by
  simp [Prooc.Bytes.byte, Array.getD, List.getD_eq_getElem?_getD, h]

theorem take8 (w : Prooc.Bytes) (h : 8 ≤ w.bytes.size) :
    w.bytes.toList.take 8 = [w.byte 0, w.byte 1, w.byte 2, w.byte 3, w.byte 4, w.byte 5, w.byte 6, w.byte 7] := by
  have h0 : 0 < w.bytes.size := by omega
  have h1 : 1 < w.bytes.size := by omega
  have h2 : 2 < w.bytes.size := by omega
  have h3 : 3 < w.bytes.size := by omega
  have h4 : 4 < w.bytes.size := by omega
  have h5 : 5 < w.bytes.size := by omega
  have h6 : 6 < w.bytes.size := by omega
  have h7 : 7 < w.bytes.size := by omega
  simp [List.take_succ, Prooc.Bytes.byte, Array.getD, h0, h1, h2, h3, h4, h5, h6, h7]

theorem drop8_take8 (w : Prooc.Bytes) (h : 16 ≤ w.bytes.size) :
    ((w.bytes.toList.drop 8).take 8) = [w.byte 8, w.byte 9, w.byte 10, w.byte 11, w.byte 12, w.byte 13, w.byte 14, w.byte 15] := by
  have h8 : 8 < w.bytes.size := by omega
  have h9 : 9 < w.bytes.size := by omega
  have h10 : 10 < w.bytes.size := by omega
  have h11 : 11 < w.bytes.size := by omega
  have h12 : 12 < w.bytes.size := by omega
  have h13 : 13 < w.bytes.size := by omega
  have h14 : 14 < w.bytes.size := by omega
  have h15 : 15 < w.bytes.size := by omega
  simp [List.take_succ, Prooc.Bytes.byte, Array.getD, h8, h9, h10, h11, h12, h13, h14, h15]

theorem setw_ne (x : BitVec 8) (h : x ≠ 0) : x.setWidth 32 ≠ 0#32 := by
  intro e
  apply h
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth] at h1
  have := x.isLt
  simp at h1 ⊢
  omega

theorem word_hyp (w : Prooc.Bytes) (i : Nat) (h : i < w.bytes.size) : Prooc.Bytes.read w i = some (w.byte i) :=
  Prooc.Bytes.read_of_lt w h

theorem word0 (me : Fields) (w : Prooc.Bytes) (h : 8 ≤ w.bytes.size) :
    Fields.word me w 0#64 = some (me, ((w.byte 0).setWidth 64 <<< 56 ||| (w.byte 1).setWidth 64 <<< 48 |||
      (w.byte 2).setWidth 64 <<< 40 ||| (w.byte 3).setWidth 64 <<< 32 ||| (w.byte 4).setWidth 64 <<< 24 |||
      (w.byte 5).setWidth 64 <<< 16 ||| (w.byte 6).setWidth 64 <<< 8 ||| (w.byte 7).setWidth 64)) := by
  have hn := Prooc.Bytes.size_toNat w
  have hs : ¬ (Prooc.Bytes.size w < 8#64 ∨ (0#64 : BitVec 64) > Prooc.Bytes.size w - 8#64) := by
    have := w.small; bv_omega
  have hs1 : ¬ (Prooc.Bytes.size w < 8#64) := by
    have := w.small; bv_omega
  have hs2 : ¬ ((0#64 : BitVec 64) > Prooc.Bytes.size w - 8#64) := by
    have := w.small; bv_omega
  have h0 : 0 < w.bytes.size := by omega
  have h1 : 1 < w.bytes.size := by omega
  have h2 : 2 < w.bytes.size := by omega
  have h3 : 3 < w.bytes.size := by omega
  have h4 : 4 < w.bytes.size := by omega
  have h5 : 5 < w.bytes.size := by omega
  have h6 : 6 < w.bytes.size := by omega
  have h7 : 7 < w.bytes.size := by omega
  simp [Fields.word, hs, hs1, hs2, Prooc.Bytes.read_of_lt, h0, h1, h2, h3, h4, h5, h6, h7]

theorem word8 (me : Fields) (w : Prooc.Bytes) (h : 16 ≤ w.bytes.size) :
    Fields.word me w 8#64 = some (me, ((w.byte 8).setWidth 64 <<< 56 ||| (w.byte 9).setWidth 64 <<< 48 |||
      (w.byte 10).setWidth 64 <<< 40 ||| (w.byte 11).setWidth 64 <<< 32 ||| (w.byte 12).setWidth 64 <<< 24 |||
      (w.byte 13).setWidth 64 <<< 16 ||| (w.byte 14).setWidth 64 <<< 8 ||| (w.byte 15).setWidth 64)) := by
  have hn := Prooc.Bytes.size_toNat w
  have hs1 : ¬ (Prooc.Bytes.size w < 8#64) := by
    have := w.small; bv_omega
  have hs2 : ¬ ((8#64 : BitVec 64) > Prooc.Bytes.size w - 8#64) := by
    have := w.small; bv_omega
  have h8 : 8 < w.bytes.size := by omega
  have h9 : 9 < w.bytes.size := by omega
  have h10 : 10 < w.bytes.size := by omega
  have h11 : 11 < w.bytes.size := by omega
  have h12 : 12 < w.bytes.size := by omega
  have h13 : 13 < w.bytes.size := by omega
  have h14 : 14 < w.bytes.size := by omega
  have h15 : 15 < w.bytes.size := by omega
  simp [Fields.word, hs1, hs2, Prooc.Bytes.read_of_lt, h8, h9, h10, h11, h12, h13, h14, h15]

theorem reads_one (me : Fields) (w : Prooc.Bytes) (h1 : 17 ≤ w.bytes.size) (h2 : w.bytes.size ≤ 24)
    (h16 : w.byte 16 ≠ 0) : Fields.reads me w = some (me, 1#8) := by
  have hn := Prooc.Bytes.size_toNat w
  have c1 : Prooc.Bytes.size w ≥ 17#64 := by bv_omega
  have c2 : Prooc.Bytes.size w ≤ 24#64 := by bv_omega
  have h16' : 16 < w.bytes.size := by omega
  simp [Fields.reads, c1, c2, Prooc.Bytes.read_of_lt, h16', setw_ne _ h16]

theorem cat8_toNat (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    (x0.setWidth 64 <<< 56 ||| x1.setWidth 64 <<< 48 ||| x2.setWidth 64 <<< 40 ||| x3.setWidth 64 <<< 32 |||
      x4.setWidth 64 <<< 24 ||| x5.setWidth 64 <<< 16 ||| x6.setWidth 64 <<< 8 ||| x7.setWidth 64).toNat =
    (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7).toNat := by
  rw [cat8, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by simpa using (x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7).isLt)

theorem secret_eq (X : BitVec 64) (k : Nat) (hk : 0 < k) (h : X.toNat = k) :
    Network.Ops.secret X = Network.Term.secret k := by
  unfold Network.Ops.secret
  split
  · rename_i e; subst e; simp at h; omega
  · rw [h]

theorem read_pos17 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 17)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 1 := by simpa [hs] using h1
      rcases (by omega : i = 0) with rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 17#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]
  congr 1
  simp

theorem read_pos18 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 18)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16, w.byte 17] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 2 := by simpa [hs] using h1
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have r17 := Prooc.Bytes.read_of_lt w (by omega : 17 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 18#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, r17, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]
  congr 1
  simp

theorem read_pos19 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 19)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16, w.byte 17, w.byte 18] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 3 := by simpa [hs] using h1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have r17 := Prooc.Bytes.read_of_lt w (by omega : 17 < w.bytes.size)
  have r18 := Prooc.Bytes.read_of_lt w (by omega : 18 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 19#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, r17, r18, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]
  refine congrArg BitVec.toNat ?_
  simp

theorem read_pos20 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 20)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16, w.byte 17, w.byte 18, w.byte 19] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 4 := by simpa [hs] using h1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have r17 := Prooc.Bytes.read_of_lt w (by omega : 17 < w.bytes.size)
  have r18 := Prooc.Bytes.read_of_lt w (by omega : 18 < w.bytes.size)
  have r19 := Prooc.Bytes.read_of_lt w (by omega : 19 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 20#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, r17, r18, r19, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]
  refine congrArg BitVec.toNat ?_
  simp

theorem read_pos21 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 21)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16, w.byte 17, w.byte 18, w.byte 19, w.byte 20] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 5 := by simpa [hs] using h1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have r17 := Prooc.Bytes.read_of_lt w (by omega : 17 < w.bytes.size)
  have r18 := Prooc.Bytes.read_of_lt w (by omega : 18 < w.bytes.size)
  have r19 := Prooc.Bytes.read_of_lt w (by omega : 19 < w.bytes.size)
  have r20 := Prooc.Bytes.read_of_lt w (by omega : 20 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 21#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, r17, r18, r19, r20, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]
  refine congrArg BitVec.toNat ?_
  simp

theorem read_pos22 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 22)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16, w.byte 17, w.byte 18, w.byte 19, w.byte 20, w.byte 21] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 6 := by simpa [hs] using h1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have r17 := Prooc.Bytes.read_of_lt w (by omega : 17 < w.bytes.size)
  have r18 := Prooc.Bytes.read_of_lt w (by omega : 18 < w.bytes.size)
  have r19 := Prooc.Bytes.read_of_lt w (by omega : 19 < w.bytes.size)
  have r20 := Prooc.Bytes.read_of_lt w (by omega : 20 < w.bytes.size)
  have r21 := Prooc.Bytes.read_of_lt w (by omega : 21 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 22#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, r17, r18, r19, r20, r21, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]
  refine congrArg BitVec.toNat ?_
  simp

theorem read_pos23 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 23)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16, w.byte 17, w.byte 18, w.byte 19, w.byte 20, w.byte 21, w.byte 22] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 7 := by simpa [hs] using h1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have r17 := Prooc.Bytes.read_of_lt w (by omega : 17 < w.bytes.size)
  have r18 := Prooc.Bytes.read_of_lt w (by omega : 18 < w.bytes.size)
  have r19 := Prooc.Bytes.read_of_lt w (by omega : 19 < w.bytes.size)
  have r20 := Prooc.Bytes.read_of_lt w (by omega : 20 < w.bytes.size)
  have r21 := Prooc.Bytes.read_of_lt w (by omega : 21 < w.bytes.size)
  have r22 := Prooc.Bytes.read_of_lt w (by omega : 22 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 23#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, r17, r18, r19, r20, r21, r22, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]
  refine congrArg BitVec.toNat ?_
  simp

theorem read_pos24 (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hs : w.bytes.size = 24)
    (hhead : (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  have hL : w.bytes.toList.drop 16 = [w.byte 16, w.byte 17, w.byte 18, w.byte 19, w.byte 20, w.byte 21, w.byte 22, w.byte 23] := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 8 := by simpa [hs] using h1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prooc.Bytes.byte, Array.getD, hs]
  rw [hL] at hk hhead
  rw [take8 w (by omega)] at ha
  rw [drop8_take8 w (by omega)] at hb
  simp only [Network.Frames.Fields.unhead] at ha hb
  have hW0 := word0 me w (by omega)
  have hW8 := word8 me w (by omega)
  have hR := reads_one me w (by omega) (by omega) (by simpa using hhead)
  have r16 := Prooc.Bytes.read_of_lt w (by omega : 16 < w.bytes.size)
  have r17 := Prooc.Bytes.read_of_lt w (by omega : 17 < w.bytes.size)
  have r18 := Prooc.Bytes.read_of_lt w (by omega : 18 < w.bytes.size)
  have r19 := Prooc.Bytes.read_of_lt w (by omega : 19 < w.bytes.size)
  have r20 := Prooc.Bytes.read_of_lt w (by omega : 20 < w.bytes.size)
  have r21 := Prooc.Bytes.read_of_lt w (by omega : 21 < w.bytes.size)
  have r22 := Prooc.Bytes.read_of_lt w (by omega : 22 < w.bytes.size)
  have r23 := Prooc.Bytes.read_of_lt w (by omega : 23 < w.bytes.size)
  have hz : Prooc.Bytes.size w = 24#64 := by unfold Prooc.Bytes.size; rw [hs]
  unfold Fields.read
  simp [hR, hW0, hW8, hz, r16, r17, r18, r19, r20, r21, r22, r23, Fields.fragment]
  simp only [Network.Ops.pub, Network.Ops.pair]
  rw [cat8_toNat, cat8_toNat, Option.some.inj ha, Option.some.inj hb]
  have hk2 := Option.some.inj hk
  congr 2
  apply secret_eq _ k hk0
  rw [← hk2, ← cat8_toNat]

theorem read_pos (me : Fields) (w : Prooc.Bytes) (a b k : Nat)
    (hf : (w.bytes.toList.drop 16) ≠ [] ∧ (w.bytes.toList.drop 16).length ≤ 8 ∧
      (w.bytes.toList.drop 16).head? ≠ some 0)
    (ha : Network.Frames.Fields.unhead (w.bytes.toList.take 8) = some a)
    (hb : Network.Frames.Fields.unhead ((w.bytes.toList.drop 8).take 8) = some b)
    (hk : Network.Frames.Fields.unhead (List.replicate (8 - (w.bytes.toList.drop 16).length) 0 ++ w.bytes.toList.drop 16) = some k)
    (hk0 : 0 < k) :
    (Fields.read me w).map (·.2) = some (.pair (.pub a) (.pair (.pub b) (.secret k))) := by
  obtain ⟨hne, hle, hhead⟩ := hf
  have hm : 0 < (w.bytes.toList.drop 16).length :=
    Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
  have hd : (w.bytes.toList.drop 16).length = w.bytes.size - 16 := by simp
  have hN : w.bytes.size = 17 ∨ w.bytes.size = 18 ∨ w.bytes.size = 19 ∨ w.bytes.size = 20 ∨
      w.bytes.size = 21 ∨ w.bytes.size = 22 ∨ w.bytes.size = 23 ∨ w.bytes.size = 24 := by omega
  rcases hN with h | h | h | h | h | h | h | h
  · exact read_pos17 me w a b k h hhead ha hb hk hk0
  · exact read_pos18 me w a b k h hhead ha hb hk hk0
  · exact read_pos19 me w a b k h hhead ha hb hk hk0
  · exact read_pos20 me w a b k h hhead ha hb hk hk0
  · exact read_pos21 me w a b k h hhead ha hb hk hk0
  · exact read_pos22 me w a b k h hhead ha hb hk hk0
  · exact read_pos23 me w a b k h hhead ha hb hk hk0
  · exact read_pos24 me w a b k h hhead ha hb hk hk0

theorem read_eq (me : Fields) : ∀ (w : Prooc.Bytes) p, Network.Frames.Fields.pd w.bytes.toList = some p →
    (Fields.read me w).map (·.2) = some p := by
  intro w p hpd
  have hpe := Network.Frames.Fields.reads _ _ hpd
  unfold Network.Frames.Fields.pd at hpd
  dsimp only at hpd
  split at hpd
  · rename_i hf
    split at hpd
    · rename_i a b k ha hb hk
      cases hpd
      have hk0 : 0 < k := by
        simp only [Network.Frames.Fields.pe] at hpe
        split at hpe
        · rename_i h; exact h.2.2.1
        · simp at hpe
      exact read_pos me w a b k hf ha hb hk hk0
    · simp at hpd
  · simp at hpd

end Fields.CodeProof

theorem Fields.code : ∀ me : Fields, Codes Network.Frames.Fields.pe Network.Frames.Fields.pd me
    Fields.has Fields.size Fields.write Fields.reads Fields.read := fun me =>
  ⟨Fields.CodeProof.has_eq me, Fields.CodeProof.size_eq me, Fields.CodeProof.write_eq me,
   Fields.CodeProof.reads_eq me, Fields.CodeProof.read_eq me⟩

namespace FieldsPayload.Proof

theorem owed : FieldsPayload.Owed :=
  ⟨⟨Network.Frames.Fields.pe, Network.Frames.Fields.pd, Network.Frames.Fields.writes, Network.Frames.Fields.reads, Fields.code⟩⟩

end FieldsPayload.Proof
