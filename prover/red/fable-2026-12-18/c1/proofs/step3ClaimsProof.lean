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

theorem stepped_under_every_lamp_is_not_two_loop2 : ∀ (b : Prooc.Bytes) (b'1 : Prooc.Bytes) (x : BitVec 32) (b'3 : Prooc.Bytes) (lamp'4 : Lamp), Lamp.Inv lamp'4 → Prooc.Bytes.size b = 1#64 → clear.call clear.raw (b) = some (clear.raw, ((), b'1)) → 0#32 ≤ x → x ≤ 42#32 → Prooc.Bytes.size b'3 = Prooc.Bytes.size b'1 → (∃ b'5, step3.call step3.raw (b'3) = some (step3.raw, ((), b'5)) ∧ ((x ≤ 42#32) ∧ (Lamp.Inv lamp'4))) := by
  intros; (try simp (disch := omega) [step3.Inv, step3.raw, step3.new, step3.call, Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [step3.Inv, step3.raw, step3.new, step3.call, Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [step3.Inv, step3.raw, step3.new, step3.call, Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [step3.Inv, step3.raw, step3.new, step3.call, Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

theorem stepped_under_every_lamp_is_not_two_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 1#64 → (∃ b'1, clear.call clear.raw (b) = some (clear.raw, ((), b'1)) ∧ ((∀ (lamp'2 : Lamp), Lamp.Inv lamp'2 → (Lamp.Inv lamp'2 ∧ ((Lamp.Inv lamp'2) ∧ (∀ (lamp'6 : Lamp) (b'7 : Prooc.Bytes), Prooc.Bytes.size b'7 = Prooc.Bytes.size b'1 → Lamp.Inv lamp'6 → True)))) ∧ (((¬ (0#64 < (Prooc.Bytes.size b'1))) ∨ (∃ v'8, Prooc.Bytes.read b'1 (0#64).toNat = some v'8 ∧ (v'8 ≠ 2#8))) ∧ True))) := by
  intros; simp_all [step3.Inv, step3.raw, step3.new, step3.call, Lamp.Inv, Lamp.raw, Lamp.new, Lamp.on, Lamp.flip, Lamp.toggle, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : step3Claims.Owed :=
  { stepped_under_every_lamp_is_not_two_loop2, stepped_under_every_lamp_is_not_two_loop1 }

end Proof
end step3Claims
