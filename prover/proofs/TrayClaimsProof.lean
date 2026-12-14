import TrayClaimsOwed
import TrayProof

/-! The proofs about TrayClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `TrayClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace TrayClaims
namespace Proof

theorem never_more_than_full : ((∀ (t1 : Tray), Tray.Inv t1 → ((∃ r2, Tray.held t1 = some (t1, r2) ∧ (r2 ≤ 40#32)) ∧ ((∃ r3, Tray.room t1 = some (t1, r3) ∧ (r3 ≤ 40#32)) ∧ True))) ∧ True) := by
  intros; simp_all [Tray.Inv, Tray.raw, Tray.new, Tray.held, Tray.room, Tray.add_pre, Tray.add, Tray.empty, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem empty_has_all_its_room : (∃ t1, Tray.new = some t1 ∧ ((∃ r2, Tray.room t1 = some (t1, r2) ∧ (r2 = 40#32)) ∧ True)) := by
  intros; simp_all [Tray.Inv, Tray.raw, Tray.new, Tray.held, Tray.room, Tray.add_pre, Tray.add, Tray.empty, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem new_is_empty : (∃ t1, Tray.new = some t1 ∧ ((∃ r2, Tray.held t1 = some (t1, r2) ∧ (r2 = 0#32)) ∧ True)) := by
  intros; simp_all [Tray.Inv, Tray.raw, Tray.new, Tray.held, Tray.room, Tray.add_pre, Tray.add, Tray.empty, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem emptied_is_empty : ((∀ (t1 : Tray), Tray.Inv t1 → (∃ t2, Tray.empty t1 = some (t2, ()) ∧ ((∃ r3, Tray.held t2 = some (t2, r3) ∧ (r3 = 0#32)) ∧ True))) ∧ True) := by
  intros; simp_all [Tray.Inv, Tray.raw, Tray.new, Tray.held, Tray.room, Tray.add_pre, Tray.add, Tray.empty, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem added_is_held_loop1 : ∀ (n : BitVec 32), 0#32 ≤ n → n ≤ 40#32 → (∃ t1, Tray.new = some t1 ∧ (∃ t2, Tray.add t1 (n) = some (t2, ()) ∧ ((∃ r3, Tray.held t2 = some (t2, r3) ∧ (r3 = n)) ∧ True))) := by
  intros; simp_all [Tray.Inv, Tray.raw, Tray.new, Tray.held, Tray.room, Tray.add_pre, Tray.add, Tray.empty, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem room_is_what_is_left : ((∀ (t1 : Tray), Tray.Inv t1 → ((∃ r2 r3, Tray.room t1 = some (t1, r2) ∧ Tray.held t1 = some (t1, r3) ∧ (r2 = (40#32 - r3))) ∧ True)) ∧ True) := by
  intros; simp_all [Tray.Inv, Tray.raw, Tray.new, Tray.held, Tray.room, Tray.add_pre, Tray.add, Tray.empty, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : TrayClaims.Owed :=
  { never_more_than_full, empty_has_all_its_room, new_is_empty, emptied_is_empty, added_is_held_loop1, room_is_what_is_left }

end Proof
end TrayClaims
