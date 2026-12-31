import prepOwed

/-! The proofs about prep: drafted by draft.py; step, call_safe and call_lent_vat by hand, from ready's laws at a vat, which the vat's fit gives (REQ19/DOM-5, point 5). Nothing here is trusted, and nothing here says
what is owed: that is `prep.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace prep
namespace Proof

section
variable {Vat_S : Type} [Vat.ABI Vat_S] [laws_Vat : Vat.Laws Vat_S]
variable {ready_S : Type} [ready.ABI ready_S Vat_S] [laws_ready : ready.Laws ready_S Vat_S]
include laws_Vat laws_ready

theorem new_safe : (prep.new (Vat_S := Vat_S) (ready_S := ready_S)).isSome := by
  intros; simp_all [prep.Inv, prep.raw, prep.new, prep.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : prep), prep.new (Vat_S := Vat_S) (ready_S := ready_S) = some me → prep.Inv (Vat_S := Vat_S) (ready_S := ready_S) me := by
  intros; simp_all [prep.Inv, prep.raw, prep.new, prep.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- ready at a vat, by ready's laws alone, said of every source and had of a vat by its fit (the fit's
instance is the vat's ABI as a source's): it answers, the vat it gives back keeps Vats's invariant, and
holds a pull's water. -/
theorem step (t : Vat_S) (ht : (Vat.ABI.Inv (S := Vat_S)) t) :
    ∃ t1, (ready.ABI.call (S := ready_S)) (ready.ABI.raw (S := ready_S)) t = some ((ready.ABI.raw (S := ready_S)), ((), t1))
      ∧ (Vat.ABI.Inv (S := Vat_S)) t1
      ∧ ∃ l, (Vat.ABI.level (S := Vat_S)) t1 = some (t1, l) ∧ l ≥ 250#32 := by
  have hraw := ready.Laws.new_inv (S := ready_S) (Source_S := Vat_S) _ (ready.Laws.new_raw (S := ready_S) (Source_S := Vat_S))
  obtain ⟨t1, h1, ⟨l, hl, hge⟩, -⟩ := (ready.Laws.after_ready_a_pull_is_there (S := ready_S) (Source_S := Vat_S)).1 t ht
  have i1 := ready.Laws.call_lent_source (S := ready_S) (Source_S := Vat_S) _ t _ ((), t1) hraw ht h1
  exact ⟨t1, h1, i1, l, hl, hge⟩

theorem call_safe : ∀ (me : prep) (vat : Vat_S), prep.Inv (Vat_S := Vat_S) (ready_S := ready_S) me → (Vat.ABI.Inv (S := Vat_S)) vat → (prep.call (Vat_S := Vat_S) (ready_S := ready_S) me vat).isSome := by
  intro me vat _ ht
  obtain ⟨t1, h1, -, -⟩ := step (ready_S := ready_S) vat ht
  simp [prep.call, h1]

theorem call_lent_vat : ∀ (me : prep) (vat : Vat_S) (me' : prep) (r : Unit × Vat_S), prep.Inv (Vat_S := Vat_S) (ready_S := ready_S) me → (Vat.ABI.Inv (S := Vat_S)) vat → prep.call (Vat_S := Vat_S) (ready_S := ready_S) me vat = some (me', r) → (Vat.ABI.Inv (S := Vat_S)) r.2 := by
  intro me vat me' r _ ht hcall
  obtain ⟨t1, h1, i1, -⟩ := step (ready_S := ready_S) vat ht
  simp [prep.call, h1] at hcall
  obtain ⟨-, rfl⟩ := hcall
  exact i1

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : prep.Owed :=
  fun Vat_S _ _ ready_S _ _ => { new_safe := new_safe (Vat_S := Vat_S) (ready_S := ready_S), new_inv := new_inv (Vat_S := Vat_S) (ready_S := ready_S), call_safe := call_safe (Vat_S := Vat_S) (ready_S := ready_S), call_lent_vat := call_lent_vat (Vat_S := Vat_S) (ready_S := ready_S) }

end Proof
end prep
