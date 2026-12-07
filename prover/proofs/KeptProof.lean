import KeptOwed

/-! The proofs about Kept: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Kept.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Kept
namespace Proof

theorem new_safe : Kept.new.isSome := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Kept), Kept.new = some me → Kept.Inv me := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem new_data_safe : ∀ (data : Prooc.Bytes), (Kept.new_data data).isSome := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_data_inv : ∀ (data : Prooc.Bytes) (me : Kept), Kept.new_data data = some (.gave me) → Kept.Inv me := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem keep_safe : ∀ (me : Kept) (data : Prooc.Bytes), Kept.Inv me → (Kept.keep me data).isSome := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem keep_inv : ∀ (me : Kept) (data : Prooc.Bytes) (me' : Kept) (r : BitVec 32), Kept.Inv me → Kept.keep me data = some (me', r) → Kept.Inv me' := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem keep_from_safe : ∀ (me : Kept) (data : Prooc.Bytes), Kept.Inv me → (Kept.keep_from me data).isSome := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem keep_from_inv : ∀ (me : Kept) (data : Prooc.Bytes) (me' : Kept) (r : BitVec 32), Kept.Inv me → Kept.keep_from me data = some (me', r) → Kept.Inv me' := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem keep_all_safe : ∀ (me : Kept) (data : Prooc.Bytes), Kept.Inv me → (Kept.keep_all me data).isSome := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem keep_all_inv : ∀ (me : Kept) (data : Prooc.Bytes) (me' : Kept) (r : Unit), Kept.Inv me → Kept.keep_all me data = some (me', r) → Kept.Inv me' := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem forget_safe : ∀ (me : Kept) (forget : BitVec 32), Kept.Inv me → (Kept.forget me forget).isSome := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem forget_inv : ∀ (me : Kept) (forget : BitVec 32) (me' : Kept) (r : Unit), Kept.Inv me → Kept.forget me forget = some (me', r) → Kept.Inv me' := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem byte_safe : ∀ (me : Kept) (i : BitVec 32), Kept.Inv me → (Kept.byte me i).isSome := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem byte_same : ∀ (me : Kept) (i : BitVec 32) (me' : Kept) (r : BitVec 32), Kept.byte me i = some (me', r) → me' = me := by
  intros; simp_all [Kept.Inv, Kept.raw, Kept.new, Kept.new_data, Kept.take, Kept.keep, Kept.keep_from, Kept.keep_all, Kept.forget.block1, Kept.forget, Kept.byte, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Kept.Owed :=
  { new_safe, new_inv, new_data_safe, new_data_inv, keep_safe, keep_inv, keep_from_safe, keep_from_inv, keep_all_safe, keep_all_inv, forget_safe, forget_inv, byte_safe, byte_same }

end Proof
end Kept
