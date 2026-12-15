import FramedSenderOwed

/-! The proofs about FramedSender: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `FramedSender.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace FramedSender
namespace Proof

theorem new_safe : FramedSender.new.isSome := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : FramedSender), FramedSender.new = some me → FramedSender.Inv me := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem act_gives_safe : ∀ (me : FramedSender) («given» : Network.Term), FramedSender.Inv me → (FramedSender.act_gives me «given»).isSome := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem act_gives_same : ∀ (me : FramedSender) («given» : Network.Term) (me' : FramedSender) (r : Network.Term), FramedSender.act_gives me «given» = some (me', r) → me' = me := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem act_safe : ∀ (me : FramedSender) («given» : Network.Term), FramedSender.Inv me → (FramedSender.act me «given»).isSome := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem act_inv : ∀ (me : FramedSender) («given» : Network.Term) (me' : FramedSender) (r : Unit), FramedSender.Inv me → FramedSender.act me «given» = some (me', r) → FramedSender.Inv me' := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem receive_gives_safe : ∀ (me : FramedSender) (got : Network.Term), FramedSender.Inv me → (FramedSender.receive_gives me got).isSome := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem receive_gives_same : ∀ (me : FramedSender) (got : Network.Term) (me' : FramedSender) (r : Network.Term), FramedSender.receive_gives me got = some (me', r) → me' = me := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem receive_safe : ∀ (me : FramedSender) (got : Network.Term), FramedSender.Inv me → (FramedSender.receive me got).isSome := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem receive_inv : ∀ (me : FramedSender) (got : Network.Term) (me' : FramedSender) (r : Unit), FramedSender.Inv me → FramedSender.receive me got = some (me', r) → FramedSender.Inv me' := by
  intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : FramedSender.Owed :=
  { new_safe, new_inv, act_gives_safe, act_gives_same, act_safe, act_inv, receive_gives_safe, receive_gives_same, receive_safe, receive_inv }

end Proof
end FramedSender
