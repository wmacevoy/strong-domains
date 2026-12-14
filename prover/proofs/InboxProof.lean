import InboxOwed

/-! The proofs about Inbox: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Inbox.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Inbox
namespace Proof

section
variable {bounded_of_S : Type → Type} [bounded_of.ABI bounded_of_S] [laws_bounded_of : bounded_of.Laws bounded_of_S]
include laws_bounded_of

theorem new_safe : (Inbox.new (bounded_of_S := bounded_of_S)).isSome := by
  intros; simp_all [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Inbox), Inbox.new (bounded_of_S := bounded_of_S) = some me → Inbox.Inv (bounded_of_S := bounded_of_S) me := by
  intros; simp_all [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem keep_safe : ∀ (me : Inbox) (p : Prooc.Bytes), Inbox.Inv (bounded_of_S := bounded_of_S) me → 0#64 ≤ Prooc.Bytes.size p ∧ Prooc.Bytes.size p ≤ 64#64 → (Inbox.keep (bounded_of_S := bounded_of_S) me p).isSome := by
  intros; simp_all [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem keep_inv : ∀ (me : Inbox) (p : Prooc.Bytes) (me' : Inbox) (r : Unit), Inbox.Inv (bounded_of_S := bounded_of_S) me → 0#64 ≤ Prooc.Bytes.size p ∧ Prooc.Bytes.size p ≤ 64#64 → Inbox.keep (bounded_of_S := bounded_of_S) me p = some (me', r) → Inbox.Inv (bounded_of_S := bounded_of_S) me' := by
  intros; (try simp (disch := omega) [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

theorem at_safe : ∀ (me : Inbox) (i : BitVec 64), Inbox.Inv (bounded_of_S := bounded_of_S) me → (Inbox.«at» (bounded_of_S := bounded_of_S) me i).isSome := by
  intros; simp_all [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem at_same : ∀ (me : Inbox) (i : BitVec 64) (me' : Inbox) (r : BitVec 32), Inbox.«at» (bounded_of_S := bounded_of_S) me i = some (me', r) → me' = me := by
  intros; simp_all [Inbox.Inv, Inbox.raw, Inbox.new, Inbox.keep, Inbox.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Inbox.Owed :=
  fun bounded_of_S _ _ => { new_safe := new_safe (bounded_of_S := bounded_of_S), new_inv := new_inv (bounded_of_S := bounded_of_S), keep_safe := keep_safe (bounded_of_S := bounded_of_S), keep_inv := keep_inv (bounded_of_S := bounded_of_S), at_safe := at_safe (bounded_of_S := bounded_of_S), at_same := at_same (bounded_of_S := bounded_of_S) }

end Proof
end Inbox
