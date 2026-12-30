import pairOwed

/-! The proofs about pair: drafted by draft.py; steps, call_safe and call_lent_keg by hand, from Tap's laws alone. Nothing here is trusted, and nothing here says
what is owed: that is `pair.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace pair
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
variable {pull_S : Type} [pull.ABI pull_S Keg_S] [laws_pull : pull.Laws pull_S Keg_S]
include laws_Keg laws_pull

theorem new_safe : (pair.new (Keg_S := Keg_S) (pull_S := pull_S)).isSome := by
  intros; simp_all [pair.Inv, pair.raw, pair.new, pair.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : pair), pair.new (Keg_S := Keg_S) (pull_S := pull_S) = some me → pair.Inv (Keg_S := Keg_S) (pull_S := pull_S) me := by
  intros; simp_all [pair.Inv, pair.raw, pair.new, pair.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Two pulls from a keg, by Tap's laws alone: each answers, each gives back a keg that keeps Kegs's
invariant (call_lent_keg), and after the second it holds at most 1750 ml (after_a_pull_at_most_1750). -/
theorem steps (t : Keg_S) (ht : (Keg.ABI.Inv (S := Keg_S)) t) :
    ∃ r1 t1 r2 t2, (pull.ABI.call (S := pull_S)) (pull.ABI.raw (S := pull_S)) t = some ((pull.ABI.raw (S := pull_S)), (r1, t1))
      ∧ (pull.ABI.call (S := pull_S)) (pull.ABI.raw (S := pull_S)) t1 = some ((pull.ABI.raw (S := pull_S)), (r2, t2))
      ∧ (Keg.ABI.Inv (S := Keg_S)) t2
      ∧ ∃ l, (Keg.ABI.level (S := Keg_S)) t2 = some (t2, l) ∧ l ≤ 1750#32 := by
  have hraw := pull.Laws.new_inv (S := pull_S) (Keg_S := Keg_S) _ (pull.Laws.new_raw (S := pull_S) (Keg_S := Keg_S))
  obtain ⟨r1, t1, h1, -⟩ := (pull.Laws.after_a_pull_at_most_1750 (S := pull_S) (Keg_S := Keg_S)).1 t ht
  have i1 := pull.Laws.call_lent_keg (S := pull_S) (Keg_S := Keg_S) _ t _ (r1, t1) hraw ht h1
  obtain ⟨r2, t2, h2, ⟨l, hl, hle⟩, -⟩ := (pull.Laws.after_a_pull_at_most_1750 (S := pull_S) (Keg_S := Keg_S)).1 t1 i1
  have i2 := pull.Laws.call_lent_keg (S := pull_S) (Keg_S := Keg_S) _ t1 _ (r2, t2) hraw i1 h2
  exact ⟨r1, t1, r2, t2, h1, h2, i2, l, hl, hle⟩

theorem call_safe : ∀ (me : pair) (keg : Keg_S), pair.Inv (Keg_S := Keg_S) (pull_S := pull_S) me → (Keg.ABI.Inv (S := Keg_S)) keg → (pair.call (Keg_S := Keg_S) (pull_S := pull_S) me keg).isSome := by
  intro me keg _ ht
  obtain ⟨r1, t1, r2, t2, h1, h2, -, -⟩ := steps (pull_S := pull_S) keg ht
  simp [pair.call, h1, h2]

theorem call_lent_keg : ∀ (me : pair) (keg : Keg_S) (me' : pair) (r : Unit × Keg_S), pair.Inv (Keg_S := Keg_S) (pull_S := pull_S) me → (Keg.ABI.Inv (S := Keg_S)) keg → pair.call (Keg_S := Keg_S) (pull_S := pull_S) me keg = some (me', r) → (Keg.ABI.Inv (S := Keg_S)) r.2 := by
  intro me keg me' r _ ht hcall
  obtain ⟨r1, t1, r2, t2, h1, h2, i2, -⟩ := steps (pull_S := pull_S) keg ht
  simp [pair.call, h1, h2] at hcall
  obtain ⟨-, rfl⟩ := hcall
  exact i2

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : pair.Owed :=
  fun Keg_S _ _ pull_S _ _ => { new_safe := new_safe (Keg_S := Keg_S) (pull_S := pull_S), new_inv := new_inv (Keg_S := Keg_S) (pull_S := pull_S), call_safe := call_safe (Keg_S := Keg_S) (pull_S := pull_S), call_lent_keg := call_lent_keg (Keg_S := Keg_S) (pull_S := pull_S) }

end Proof
end pair
