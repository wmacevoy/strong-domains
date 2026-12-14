import ReceiverOwed

/-! The proofs about Receiver: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Receiver.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Receiver
namespace Proof

theorem new_safe : Receiver.new.isSome := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Receiver), Receiver.new = some me → Receiver.Inv me := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem receive_safe : ∀ (me : Receiver) (got : Network.Term), Receiver.Inv me → (Receiver.receive me got).isSome := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem receive_inv : ∀ (me : Receiver) (got : Network.Term) (me' : Receiver) (r : Network.Term), Receiver.Inv me → Receiver.receive me got = some (me', r) → Receiver.Inv me' := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem take_safe : ∀ (me : Receiver) (head : Prooc.Bytes) (body : Network.Term), Receiver.Inv me → (Receiver.take me head body).isSome := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem take_inv : ∀ (me : Receiver) (head : Prooc.Bytes) (body : Network.Term) (me' : Receiver) (r : Network.Term), Receiver.Inv me → Receiver.take me head body = some (me', r) → Receiver.Inv me' := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem act_safe : ∀ (me : Receiver) («given» : Network.Term), Receiver.Inv me → (Receiver.act me «given»).isSome := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem act_inv : ∀ (me : Receiver) («given» : Network.Term) (me' : Receiver) (r : Network.Term), Receiver.Inv me → Receiver.act me «given» = some (me', r) → Receiver.Inv me' := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem last_safe : ∀ (me : Receiver), Receiver.Inv me → (Receiver.last me).isSome := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem last_same : ∀ (me : Receiver) (me' : Receiver) (r : Network.Term), Receiver.last me = some (me', r) → me' = me := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem expects_safe : ∀ (me : Receiver), Receiver.Inv me → (Receiver.expects me).isSome := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem expects_same : ∀ (me : Receiver) (me' : Receiver) (r : BitVec 64), Receiver.expects me = some (me', r) → me' = me := by
  intros; simp_all [Receiver.Inv, Receiver.raw, Receiver.new, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.last, Receiver.expects, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Receiver.Owed :=
  { new_safe, new_inv, receive_safe, receive_inv, take_safe, take_inv, act_safe, act_inv, last_safe, last_same, expects_safe, expects_same }

end Proof
end Receiver
