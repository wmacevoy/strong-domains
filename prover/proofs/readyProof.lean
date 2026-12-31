import readyOwed

/-! The proofs about ready: drafted by draft.py; call_safe and call_lent_source by hand, from the vocabulary's laws alone. Nothing here is trusted, and nothing here says
what is owed: that is `ready.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace ready
namespace Proof

section
variable {Source_S : Type} [Source.ABI Source_S] [laws_Source : Source.Laws Source_S]
include laws_Source

theorem new_safe : (ready.new (Source_S := Source_S)).isSome := by
  intros; simp_all [ready.Inv, ready.raw, ready.new, ready.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : ready), ready.new (Source_S := Source_S) = some me → ready.Inv (Source_S := Source_S) me := by
  intros; simp_all [ready.Inv, ready.raw, ready.new, ready.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : ready) (source : Source_S), ready.Inv (Source_S := Source_S) me → (Source.ABI.Inv (S := Source_S)) source → (ready.call (Source_S := Source_S) me source).isSome := by
  intro me source _ hs
  obtain ⟨⟨s', a⟩, h⟩ := Option.isSome_iff_exists.mp (Source.Laws.level_safe (S := Source_S) source hs)
  have hsame := Source.Laws.level_same (S := Source_S) source s' a h
  subst hsame
  by_cases hlt : a < 250#32
  · obtain ⟨⟨s2, u⟩, hf⟩ := Option.isSome_iff_exists.mp (Source.Laws.fill_safe (S := Source_S) s' hs)
    simp [ready.call, h, hlt, hf]
  · simp [ready.call, h, hlt]

theorem call_lent_source : ∀ (me : ready) (source : Source_S) (me' : ready) (r : Unit × Source_S), ready.Inv (Source_S := Source_S) me → (Source.ABI.Inv (S := Source_S)) source → ready.call (Source_S := Source_S) me source = some (me', r) → (Source.ABI.Inv (S := Source_S)) r.2 := by
  intro me source me' r _ hs hcall
  obtain ⟨⟨s', a⟩, h⟩ := Option.isSome_iff_exists.mp (Source.Laws.level_safe (S := Source_S) source hs)
  have hsame := Source.Laws.level_same (S := Source_S) source s' a h
  subst hsame
  by_cases hlt : a < 250#32
  · obtain ⟨⟨s2, u⟩, hf⟩ := Option.isSome_iff_exists.mp (Source.Laws.fill_safe (S := Source_S) s' hs)
    -- (the source after fill keeps its invariant by the vocabulary's law fill_inv: no class is known here)
    simp [ready.call, h, hlt, hf] at hcall
    obtain ⟨-, rfl⟩ := hcall
    exact Source.Laws.fill_inv (S := Source_S) s' s2 u hs hf
  · simp [ready.call, h, hlt] at hcall
    obtain ⟨-, rfl⟩ := hcall
    exact hs

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : ready.Owed :=
  fun Source_S _ _ => { new_safe := new_safe (Source_S := Source_S), new_inv := new_inv (Source_S := Source_S), call_safe := call_safe (Source_S := Source_S), call_lent_source := call_lent_source (Source_S := Source_S) }

end Proof
end ready
