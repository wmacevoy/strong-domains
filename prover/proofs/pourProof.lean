import pourOwed

/-! The proofs about pour: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `pour.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace pour
namespace Proof

theorem new_safe : pour.new.isSome := by
  intros; simp_all [pour.Inv, pour.raw, pour.new, pour.call, Jar.Inv, Jar.raw, Jar.new, Jar.add, Jar.count, Jar.roomFor, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : pour), pour.new = some me → pour.Inv me := by
  intros; simp_all [pour.Inv, pour.raw, pour.new, pour.call, Jar.Inv, Jar.raw, Jar.new, Jar.add, Jar.count, Jar.roomFor, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : pour) (first : Jar) (second : Jar) (want : BitVec 32), pour.Inv me → Jar.Inv first → Jar.Inv second → (pour.call me first second want).isSome := by
  intros; simp_all [pour.Inv, pour.raw, pour.new, pour.call, Jar.Inv, Jar.raw, Jar.new, Jar.add, Jar.count, Jar.roomFor, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : pour.Owed :=
  { new_safe, new_inv, call_safe }

end Proof
end pour
