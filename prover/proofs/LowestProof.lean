import LowestOwed

/-! The proofs about Lowest: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Lowest.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Lowest
namespace Proof

theorem new_safe : Lowest.new.isSome := by
  intros; simp_all [Lowest.Inv, Lowest.raw, Lowest.new, Lowest.add, Lowest.least, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Lowest), Lowest.new = some me → Lowest.Inv me := by
  intros; simp_all [Lowest.Inv, Lowest.raw, Lowest.new, Lowest.add, Lowest.least, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem add_safe : ∀ (me : Lowest) (x : BitVec 32), Lowest.Inv me → (Lowest.add me x).isSome := by
  intros; simp_all [Lowest.Inv, Lowest.raw, Lowest.new, Lowest.add, Lowest.least, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem add_inv : ∀ (me : Lowest) (x : BitVec 32) (me' : Lowest) (r : Unit), Lowest.Inv me → Lowest.add me x = some (me', r) → Lowest.Inv me' := by
  intros; simp_all [Lowest.Inv, Lowest.raw, Lowest.new, Lowest.add, Lowest.least, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem least_safe : ∀ (me : Lowest), Lowest.Inv me → (Lowest.least me).isSome := by
  intros; simp_all [Lowest.Inv, Lowest.raw, Lowest.new, Lowest.add, Lowest.least, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem least_same : ∀ (me : Lowest) (me' : Lowest) (r : Prooc.Outcome (BitVec 32)), Lowest.least me = some (me', r) → me' = me := by
  intros; simp_all [Lowest.Inv, Lowest.raw, Lowest.new, Lowest.add, Lowest.least, Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Lowest.Owed :=
  { new_safe, new_inv, add_safe, add_inv, least_safe, least_same }

end Proof
end Lowest
