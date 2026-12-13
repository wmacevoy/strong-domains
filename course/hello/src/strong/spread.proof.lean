import spreadOwed

/-! The proofs about spread: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `spread.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace spread
namespace Proof

theorem new_safe : spread.new.isSome := by
  intros; simp_all [spread.Inv, spread.raw, spread.new, spread.call, MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : spread), spread.new = some me → spread.Inv me := by
  intros; simp_all [spread.Inv, spread.raw, spread.new, spread.call, MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : spread) (seen : MinMax), spread.Inv me → MinMax.Inv seen → (spread.call me seen).isSome := by
  intros; simp_all [spread.Inv, spread.raw, spread.new, spread.call, MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem call_never_throws : ∀ (me : spread) (seen : MinMax) (me' : spread) (r : Prooc.Outcome (BitVec 32)), spread.Inv me → MinMax.Inv seen → spread.call me seen = some (me', r) → r ≠ Prooc.Outcome.thrown := by
  intros; simp_all [spread.Inv, spread.raw, spread.new, spread.call, MinMax.Inv, MinMax.raw, MinMax.new, MinMax.new_first, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : spread.Owed :=
  { new_safe, new_inv, call_safe, call_never_throws }

end Proof
end spread
