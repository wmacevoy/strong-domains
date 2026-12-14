import KeeperOwed

/-! The proofs about Keeper: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Keeper.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Keeper
namespace Proof

section
variable {Mark_S : Type} [Mark.ABI Mark_S] [laws_Mark : Mark.Laws Mark_S]
include laws_Mark

theorem new_safe : (Keeper.new (Mark_S := Mark_S)).isSome := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Keeper), Keeper.new (Mark_S := Mark_S) = some me → Keeper.Inv (Mark_S := Mark_S) me := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem keep_safe : ∀ (me : Keeper) (p : Prooc.Bytes), Keeper.Inv (Mark_S := Mark_S) me → (Keeper.keep (Mark_S := Mark_S) me p).isSome := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem keep_inv : ∀ (me : Keeper) (p : Prooc.Bytes) (me' : Keeper) (r : Prooc.Outcome (Unit)), Keeper.Inv (Mark_S := Mark_S) me → Keeper.keep (Mark_S := Mark_S) me p = some (me', r) → Keeper.Inv (Mark_S := Mark_S) me' := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem kept_count_safe : ∀ (me : Keeper), Keeper.Inv (Mark_S := Mark_S) me → (Keeper.kept_count (Mark_S := Mark_S) me).isSome := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem kept_count_same : ∀ (me : Keeper) (me' : Keeper) (r : BitVec 64), Keeper.kept_count (Mark_S := Mark_S) me = some (me', r) → me' = me := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Keeper.Owed :=
  fun Mark_S _ _ => { new_safe := new_safe (Mark_S := Mark_S), new_inv := new_inv (Mark_S := Mark_S), keep_safe := keep_safe (Mark_S := Mark_S), keep_inv := keep_inv (Mark_S := Mark_S), kept_count_safe := kept_count_safe (Mark_S := Mark_S), kept_count_same := kept_count_same (Mark_S := Mark_S) }

end Proof
end Keeper
