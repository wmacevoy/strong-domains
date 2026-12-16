import LampClaimsOwed
import LampProof

/-! The proofs about LampClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `LampClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace LampClaims
namespace Proof

theorem a_flip_turns_it_loop1 : ∀ (on : BitVec 8), 0#8 ≤ on → on ≤ 1#8 → (∃ lamp1, Lamp.new (on) = some lamp1 ∧ ((∃ r2, Lamp.on lamp1 = some (lamp1, r2) ∧ (r2 = on)) ∧ (∃ lamp3, Lamp.flip lamp1 = some (lamp3, ()) ∧ ((∃ r4, Lamp.on lamp3 = some (lamp3, r4) ∧ (r4 ≠ on)) ∧ True)))) := by
  intros; simp_all [Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem made_on_it_is_on : (∃ lit1, Lamp.new (1#8) = some lit1 ∧ ((∃ r2, Lamp.on lit1 = some (lit1, r2) ∧ (r2 ≠ 0#8)) ∧ (∃ dark3, Lamp.new (0#8) = some dark3 ∧ ((∃ r4, Lamp.on dark3 = some (dark3, r4) ∧ (¬ (r4 ≠ 0#8))) ∧ True)))) := by
  intros; simp_all [Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem a_toggle_says_what_it_left_loop1 : ∀ (on : BitVec 8), 0#8 ≤ on → on ≤ 1#8 → (∃ lamp1, Lamp.new (on) = some lamp1 ∧ (∃ lamp2 now'3, Lamp.toggle lamp1 = some (lamp2, now'3) ∧ ((now'3 ≠ on) ∧ ((∃ r4, Lamp.on lamp2 = some (lamp2, r4) ∧ (r4 = now'3)) ∧ True)))) := by
  intros; simp_all [Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : LampClaims.Owed :=
  { a_flip_turns_it_loop1, made_on_it_is_on, a_toggle_says_what_it_left_loop1 }

end Proof
end LampClaims
