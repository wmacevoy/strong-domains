import TwiceOwed

/-! The proofs about Twice: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Twice.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Twice
namespace Proof

theorem new_safe : Twice.new.isSome := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Twice), Twice.new = some me → Twice.Inv me := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem gather_safe : ∀ (me : Twice) (world : Nat → BitVec 64), Twice.Inv me → (Twice.gather me world).isSome := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem gather_inv : ∀ (me : Twice) (world : Nat → BitVec 64) (me' : Twice) (r : BitVec 8), Twice.Inv me → Twice.gather me world = some (me', r) → Twice.Inv me' := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem forget_safe : ∀ (me : Twice) (world : Nat → BitVec 64), Twice.Inv me → (Twice.forget me world).isSome := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem forget_inv : ∀ (me : Twice) (world : Nat → BitVec 64) (me' : Twice) (r : Unit), Twice.Inv me → Twice.forget me world = some (me', r) → Twice.Inv me' := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem later_safe : ∀ (me : Twice), Twice.Inv me → (Twice.later me).isSome := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem later_same : ∀ (me : Twice) (me' : Twice) (r : Unit), Twice.later me = some (me', r) → me' = me := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem size_safe : ∀ (me : Twice), Twice.Inv me → (Twice.size me).isSome := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem size_same : ∀ (me : Twice) (me' : Twice) (r : BitVec 64), Twice.size me = some (me', r) → me' = me := by
  intros; simp_all [Twice.Inv, Twice.raw, Twice.new, Twice.gather, Twice.forget, Twice.later, Twice.size, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Twice.Owed :=
  { new_safe, new_inv, gather_safe, gather_inv, forget_safe, forget_inv, later_safe, later_same, size_safe, size_same }

end Proof
end Twice
