import OpenerOwed

/-! The proofs about Opener: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Opener.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Opener
namespace Proof

section
variable {Mark_S : Type} [Mark.ABI Mark_S] [laws_Mark : Mark.Laws Mark_S]
include laws_Mark

theorem new_safe : (Opener.new (Mark_S := Mark_S)).isSome := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Opener), Opener.new (Mark_S := Mark_S) = some me → Opener.Inv (Mark_S := Mark_S) me := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem open_safe : ∀ (me : Opener) (p : Prooc.Bytes), Opener.Inv (Mark_S := Mark_S) me → (Opener.«open» (Mark_S := Mark_S) me p).isSome := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem open_inv : ∀ (me : Opener) (p : Prooc.Bytes) (me' : Opener) (r : Prooc.Outcome (Unit)), Opener.Inv (Mark_S := Mark_S) me → Opener.«open» (Mark_S := Mark_S) me p = some (me', r) → Opener.Inv (Mark_S := Mark_S) me' := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem again_safe : ∀ (me : Opener) (n : BitVec 64), Opener.Inv (Mark_S := Mark_S) me → (Opener.again (Mark_S := Mark_S) me n).isSome := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem again_inv : ∀ (me : Opener) (n : BitVec 64) (me' : Opener) (r : Prooc.Outcome (Unit)), Opener.Inv (Mark_S := Mark_S) me → Opener.again (Mark_S := Mark_S) me n = some (me', r) → Opener.Inv (Mark_S := Mark_S) me' := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem count_safe : ∀ (me : Opener), Opener.Inv (Mark_S := Mark_S) me → (Opener.count (Mark_S := Mark_S) me).isSome := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem count_same : ∀ (me : Opener) (me' : Opener) (r : BitVec 64), Opener.count (Mark_S := Mark_S) me = some (me', r) → me' = me := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Opener.Owed :=
  fun Mark_S _ _ => { new_safe := new_safe (Mark_S := Mark_S), new_inv := new_inv (Mark_S := Mark_S), open_safe := open_safe (Mark_S := Mark_S), open_inv := open_inv (Mark_S := Mark_S), again_safe := again_safe (Mark_S := Mark_S), again_inv := again_inv (Mark_S := Mark_S), count_safe := count_safe (Mark_S := Mark_S), count_same := count_same (Mark_S := Mark_S) }

end Proof
end Opener
