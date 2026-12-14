import BoardOwed

/-! The proofs about Board: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Board.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Board
namespace Proof

section
variable {Score_S : Type} [Score.ABI Score_S] [laws_Score : Score.Laws Score_S]
include laws_Score

theorem new_safe : (Board.new (Score_S := Score_S)).isSome := by
  intros; simp_all [Board.Inv, Board.raw, Board.new, Board.mark, Board.mark_number, Board.times, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Board), Board.new (Score_S := Score_S) = some me → Board.Inv (Score_S := Score_S) me := by
  intros; simp_all [Board.Inv, Board.raw, Board.new, Board.mark, Board.mark_number, Board.times, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem mark_safe : ∀ (me : Board) (s : Score_S), Board.Inv (Score_S := Score_S) me → (Score.ABI.Inv (S := Score_S)) s → (Board.mark (Score_S := Score_S) me s).isSome := by
  intro me s hme hs
  obtain ⟨seen, marks⟩ := me
  obtain ⟨⟨r, hr, hle⟩, -⟩ := (Score.Laws.a_score_is_at_most_100 (S := Score_S)).1 s hs
  have hlt : r.toNat < 101 := by bv_omega
  simp [Board.mark, hr, Prooc.get_of_lt _ hlt, Prooc.set_of_lt _ _ hlt]

theorem mark_inv : ∀ (me : Board) (s : Score_S) (me' : Board) (r : Unit), Board.Inv (Score_S := Score_S) me → (Score.ABI.Inv (S := Score_S)) s → Board.mark (Score_S := Score_S) me s = some (me', r) → Board.Inv (Score_S := Score_S) me' := by
  intros; simp_all [Board.Inv, Board.raw, Board.new, Board.mark, Board.mark_number, Board.times, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem mark_number_safe : ∀ (me : Board) (n : BitVec 32), Board.Inv (Score_S := Score_S) me → (Board.mark_number (Score_S := Score_S) me n).isSome := by
  intro me n _
  have hi : (n % 101#32).toNat < 101 := by
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    exact Nat.mod_lt _ (by decide)
  have hn0 : 0#32 ≤ n % 101#32 := by rw [BitVec.le_def]; exact Nat.zero_le _
  have hn1 : n % 101#32 ≤ 100#32 := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; exact Nat.le_of_lt_succ hi
  obtain ⟨s1, hnew, ⟨⟨r2, hr2, hr2eq⟩, -⟩⟩ := laws_Score.a_score_is_what_it_was_made_of_loop1 (n % 101#32) hn0 hn1
  subst hr2eq
  have hi2 : n.toNat % 101 < 101 := Nat.mod_lt _ (by decide)
  simp [Board.mark_number, Board.mark, hnew, hr2, Prooc.get_of_lt, Prooc.set_of_lt, hi, hi2]

theorem mark_number_inv : ∀ (me : Board) (n : BitVec 32) (me' : Board) (r : Unit), Board.Inv (Score_S := Score_S) me → Board.mark_number (Score_S := Score_S) me n = some (me', r) → Board.Inv (Score_S := Score_S) me' := by
  intros; simp_all [Board.Inv, Board.raw, Board.new, Board.mark, Board.mark_number, Board.times, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem times_safe : ∀ (me : Board) (s : Score_S), Board.Inv (Score_S := Score_S) me → (Score.ABI.Inv (S := Score_S)) s → (Board.times (Score_S := Score_S) me s).isSome := by
  intro me s hme hs
  obtain ⟨seen, marks⟩ := me
  have hsome := laws_Score.number_safe s hs
  obtain ⟨⟨s', r⟩, hn⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨⟨r2, hr2, hle⟩, _⟩ := laws_Score.a_score_is_at_most_100.1 s hs
  have hrr : r2 = r := (Prod.mk.inj (Option.some.inj (hr2.symm.trans hn))).2
  have hle' : r ≤ 100#32 := by rw [← hrr]; exact hle
  have hlt : r.toNat < 101 := by bv_omega
  simp [Board.times, hn, Prooc.get_of_lt seen hlt]

theorem times_same : ∀ (me : Board) (s : Score_S) (me' : Board) (r : BitVec 32), Board.times (Score_S := Score_S) me s = some (me', r) → me' = me := by
  intro me s me' r h
  obtain ⟨f1, f2⟩ := me
  simp only [Board.times] at h
  cases hn : Score.ABI.number (S := Score_S) s with
  | none => simp [hn] at h
  | some p =>
    cases hg : Prooc.get f1 p.snd.toNat with
    | none => simp [hn, hg] at h
    | some v =>
      simp [hn, hg] at h
      simp_all

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Board.Owed :=
  fun Score_S _ _ => { new_safe := new_safe (Score_S := Score_S), new_inv := new_inv (Score_S := Score_S), mark_safe := mark_safe (Score_S := Score_S), mark_inv := mark_inv (Score_S := Score_S), mark_number_safe := mark_number_safe (Score_S := Score_S), mark_number_inv := mark_number_inv (Score_S := Score_S), times_safe := times_safe (Score_S := Score_S), times_same := times_same (Score_S := Score_S) }

end Proof
end Board
