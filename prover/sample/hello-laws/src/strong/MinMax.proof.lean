import MinMaxOwed

/-! The proofs about MinMax: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `MinMax.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace MinMax
namespace Proof

theorem new_safe : MinMax.new.isSome := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : MinMax), MinMax.new = some me → MinMax.Inv me := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem new_first_safe : ∀ (first : BitVec 32), (MinMax.new_first first).isSome := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_first_inv : ∀ (first : BitVec 32) (me : MinMax), MinMax.new_first first = some me → MinMax.Inv me := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem add_safe : ∀ (me : MinMax) (x : BitVec 32), MinMax.Inv me → (MinMax.add me x).isSome := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem add_inv : ∀ (me : MinMax) (x : BitVec 32) (me' : MinMax) (r : Unit), MinMax.Inv me → MinMax.add me x = some (me', r) → MinMax.Inv me' := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem any_safe : ∀ (me : MinMax), MinMax.Inv me → (MinMax.any me).isSome := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem any_same : ∀ (me : MinMax) (me' : MinMax) (r : BitVec 8), MinMax.any me = some (me', r) → me' = me := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem least_safe : ∀ (me : MinMax), MinMax.Inv me → (MinMax.least me).isSome := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem least_same : ∀ (me : MinMax) (me' : MinMax) (r : Prooc.Outcome (BitVec 32)), MinMax.least me = some (me', r) → me' = me := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem greatest_safe : ∀ (me : MinMax), MinMax.Inv me → (MinMax.greatest me).isSome := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem greatest_same : ∀ (me : MinMax) (me' : MinMax) (r : Prooc.Outcome (BitVec 32)), MinMax.greatest me = some (me', r) → me' = me := by
  intros; simp_all [MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : MinMax.Owed :=
  { new_safe, new_inv, new_first_safe, new_first_inv, add_safe, add_inv, any_safe, any_same, least_safe, least_same, greatest_safe, greatest_same }

end Proof
end MinMax
