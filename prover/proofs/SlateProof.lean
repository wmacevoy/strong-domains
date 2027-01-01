import SlateOwed

/-! The proofs about Slate: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Slate.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Slate
namespace Proof

section
variable {Jug_S : Type} [Jug.ABI Jug_S] [laws_Jug : Jug.Laws Jug_S]
include laws_Jug

theorem new_safe : (Slate.new (Jug_S := Jug_S)).isSome := by
  intros; simp_all [Slate.Inv, Slate.raw, Slate.new, Slate.owed, Slate.pint, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Slate), Slate.new (Jug_S := Jug_S) = some me → Slate.Inv (Jug_S := Jug_S) me := by
  intros; simp_all [Slate.Inv, Slate.raw, Slate.new, Slate.owed, Slate.pint, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem owed_safe : ∀ (me : Slate), Slate.Inv (Jug_S := Jug_S) me → (Slate.owed (Jug_S := Jug_S) me).isSome := by
  intros; simp_all [Slate.Inv, Slate.raw, Slate.new, Slate.owed, Slate.pint, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem owed_same : ∀ (me : Slate) (me' : Slate) (r : BitVec 32), Slate.owed (Jug_S := Jug_S) me = some (me', r) → me' = me := by
  intros; simp_all [Slate.Inv, Slate.raw, Slate.new, Slate.owed, Slate.pint, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem pint_safe : ∀ (me : Slate), Slate.Inv (Jug_S := Jug_S) me → (Slate.pint (Jug_S := Jug_S) me).isSome := by
  intros; simp_all [Slate.Inv, Slate.raw, Slate.new, Slate.owed, Slate.pint, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem pint_inv : ∀ (me : Slate) (me' : Slate) (r : Unit), Slate.Inv (Jug_S := Jug_S) me → Slate.pint (Jug_S := Jug_S) me = some (me', r) → Slate.Inv (Jug_S := Jug_S) me' := by
  intros; simp_all [Slate.Inv, Slate.raw, Slate.new, Slate.owed, Slate.pint, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Slate.Owed :=
  fun Jug_S _ _ => { new_safe := new_safe (Jug_S := Jug_S), new_inv := new_inv (Jug_S := Jug_S), owed_safe := owed_safe (Jug_S := Jug_S), owed_same := owed_same (Jug_S := Jug_S), pint_safe := pint_safe (Jug_S := Jug_S), pint_inv := pint_inv (Jug_S := Jug_S) }

end Proof
end Slate
