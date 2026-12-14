import pourOwed

/-! The proofs about pour: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `pour.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace pour
namespace Proof

section
variable {Jar_S : Type} [Jar.ABI Jar_S] [laws_Jar : Jar.Laws Jar_S]
include laws_Jar

theorem new_safe : (pour.new (Jar_S := Jar_S)).isSome := by
  intros; simp_all [pour.Inv, pour.raw, pour.new, pour.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : pour), pour.new (Jar_S := Jar_S) = some me → pour.Inv (Jar_S := Jar_S) me := by
  intros; simp_all [pour.Inv, pour.raw, pour.new, pour.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : pour) (first : Jar_S) (second : Jar_S) (want : BitVec 32), pour.Inv (Jar_S := Jar_S) me → (Jar.ABI.Inv (S := Jar_S)) first → (Jar.ABI.Inv (S := Jar_S)) second → (pour.call (Jar_S := Jar_S) me first second want).isSome := by
  intro me first second want _ hf hs
  obtain ⟨⟨f', a⟩, h2⟩ := Option.isSome_iff_exists.mp (Jar.Laws.roomFor_safe (S := Jar_S) first want hf)
  obtain ⟨⟨s', b⟩, h4⟩ := Option.isSome_iff_exists.mp (Jar.Laws.roomFor_safe (S := Jar_S) second (want - a) hs)
  simp [pour.call, h2, h4]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : pour.Owed :=
  fun Jar_S _ _ => { new_safe := new_safe (Jar_S := Jar_S), new_inv := new_inv (Jar_S := Jar_S), call_safe := call_safe (Jar_S := Jar_S) }

end Proof
end pour
