import step3ClaimsOwed
import step3Proof
import LampProof
import clearProof

/-! The proofs about step3Claims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `step3Claims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace step3Claims
namespace Proof

theorem a_byte_stepped_by_three_is_never_two_loop2 : ∀ (b : Prooc.Bytes) (b'1 : Prooc.Bytes) (x : BitVec 32) (lamp'3 : Lamp), Lamp.Inv lamp'3 → ((¬ (0#64 < (Prooc.Bytes.size b'1))) ∨ (∃ v'4, Prooc.Bytes.read b'1 (0#64).toNat = some v'4 ∧ (v'4 ≠ 2#8))) → Prooc.Bytes.size b = 1#64 → clear.call clear.raw (b) = some (clear.raw, ((), b'1)) → 0#32 ≤ x → x ≤ 99#32 → (∃ b'5, step3.call step3.raw (b'1) = some (step3.raw, ((), b'5)) ∧ (∃ lamp'6, Lamp.flip lamp'3 = some (lamp'6, ()) ∧ ((x ≤ 99#32) ∧ (((¬ (0#64 < (Prooc.Bytes.size b'5))) ∨ (∃ v'7, Prooc.Bytes.read b'5 (0#64).toNat = some v'7 ∧ (v'7 ≠ 2#8))) ∧ (Lamp.Inv lamp'6 ∧ ((¬ (0#64 < (Prooc.Bytes.size b'5))) ∨ (∃ v'8, Prooc.Bytes.read b'5 (0#64).toNat = some v'8 ∧ (v'8 ≠ 2#8)))))))) := by
  intros; simp_all [step3.Inv, step3.raw, step3.new, step3.call, Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem a_byte_stepped_by_three_is_never_two_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 1#64 → (∃ b'1, clear.call clear.raw (b) = some (clear.raw, ((), b'1)) ∧ (∃ lamp'2, Lamp.new (0#8) = some lamp'2 ∧ ((Lamp.Inv lamp'2 ∧ ((¬ (0#64 < (Prooc.Bytes.size b'1))) ∨ (∃ v'10, Prooc.Bytes.read b'1 (0#64).toNat = some v'10 ∧ (v'10 ≠ 2#8)))) ∧ (∀ lamp'9 : Lamp, Lamp.Inv lamp'9 → ((¬ (0#64 < (Prooc.Bytes.size b'1))) ∨ (∃ v'11, Prooc.Bytes.read b'1 (0#64).toNat = some v'11 ∧ (v'11 ≠ 2#8))) → True)))) := by
  intros; simp_all [step3.Inv, step3.raw, step3.new, step3.call, Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : step3Claims.Owed :=
  { a_byte_stepped_by_three_is_never_two_loop2, a_byte_stepped_by_three_is_never_two_loop1 }

end Proof
end step3Claims
