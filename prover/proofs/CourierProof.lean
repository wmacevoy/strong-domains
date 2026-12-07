import CourierOwed

/-! The proofs about Courier: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Courier.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Courier
namespace Proof

theorem deliver_safe : ∀ (me : Courier) (world : Nat → BitVec 64) (n : BitVec 64), Courier.Inv me → (Courier.deliver me world n).isSome := by
  intros; simp_all [Courier.Inv, Courier.raw, Courier.deliver, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem deliver_inv : ∀ (me : Courier) (world : Nat → BitVec 64) (n : BitVec 64) (me' : Courier) (r : Prooc.Outcome (Unit)), Courier.Inv me → Courier.deliver me world n = some (me', r) → Courier.Inv me' := by
  intros; simp_all [Courier.Inv, Courier.raw, Courier.deliver, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Courier.Owed :=
  { deliver_safe, deliver_inv }

end Proof
end Courier
