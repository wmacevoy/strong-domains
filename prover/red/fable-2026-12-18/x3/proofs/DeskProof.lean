import DeskOwed

/-! The proofs about Desk: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Desk.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Desk
namespace Proof

theorem new_safe : Desk.new.isSome := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Desk), Desk.new = some me → Desk.Inv me := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem receive_safe : ∀ (me : Desk) (addr : BitVec 64) (got : Network.Term), Desk.Inv me → Desk.receive_pre me addr got → (Desk.receive me addr got).isSome := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem receive_inv : ∀ (me : Desk) (addr : BitVec 64) (got : Network.Term) (me' : Desk) (r : Network.Term), Desk.Inv me → Desk.receive_pre me addr got → Desk.receive me addr got = some (me', r) → Desk.Inv me' := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem act_safe : ∀ (me : Desk) («given» : Network.Term), Desk.Inv me → (Desk.act me «given»).isSome := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem act_inv : ∀ (me : Desk) («given» : Network.Term) (me' : Desk) (r : Network.Term), Desk.Inv me → Desk.act me «given» = some (me', r) → Desk.Inv me' := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem noted_safe : ∀ (me : Desk), Desk.Inv me → (Desk.noted me).isSome := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem noted_same : ∀ (me : Desk) (me' : Desk) (r : BitVec 64), Desk.noted me = some (me', r) → me' = me := by
  intros; simp_all [Desk.Inv, Desk.raw, Desk.new, Desk.receive_pre, Desk.receive, Desk.act, Desk.noted, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Desk.Owed :=
  { new_safe, new_inv, receive_safe, receive_inv, act_safe, act_inv, noted_safe, noted_same }

end Proof
end Desk
