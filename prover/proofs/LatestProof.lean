import LatestOwed

/-! The proofs about Latest: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Latest.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Latest
namespace Proof

section
variable {bounded_of_S : Type → Type} [bounded_of.ABI bounded_of_S] [laws_bounded_of : bounded_of.Laws bounded_of_S]
include laws_bounded_of

theorem new_safe : (Latest.new (bounded_of_S := bounded_of_S)).isSome := by
  intros; simp_all [Latest.Inv, Latest.raw, Latest.new, Latest.take, Latest.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Latest), Latest.new (bounded_of_S := bounded_of_S) = some me → Latest.Inv (bounded_of_S := bounded_of_S) me := by
  intros; simp_all [Latest.Inv, Latest.raw, Latest.new, Latest.take, Latest.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem take_safe : ∀ (me : Latest) (c : (bounded_of_S (BitVec 64))), Latest.Inv (bounded_of_S := bounded_of_S) me → (bounded_of.ABI.Inv (S := bounded_of_S)) 0#64 4611686018427387903#64 c → (Latest.take (bounded_of_S := bounded_of_S) me c).isSome := by
  intro me c _ hc
  have h := laws_bounded_of.number_safe (T := BitVec 64) 0#64 4611686018427387903#64 c hc
  unfold Latest.take
  cases hn : bounded_of.ABI.number (S := bounded_of_S) 0#64 4611686018427387903#64 c with
  | none => simp [hn] at h
  | some p => simp [hn]

theorem take_inv : ∀ (me : Latest) (c : (bounded_of_S (BitVec 64))) (me' : Latest) (r : Unit), Latest.Inv (bounded_of_S := bounded_of_S) me → (bounded_of.ABI.Inv (S := bounded_of_S)) 0#64 4611686018427387903#64 c → Latest.take (bounded_of_S := bounded_of_S) me c = some (me', r) → Latest.Inv (bounded_of_S := bounded_of_S) me' := by
  intro me c me' r _ hc htake
  have hl := (laws_bounded_of.every_number_is_within_its_bounds 0#64 4611686018427387903#64).1 c hc
  obtain ⟨r2, r3, hP, hQ, _, hS⟩ := hl.1
  simp [Latest.take, hQ] at htake
  obtain ⟨rfl, _⟩ := htake
  simp only [Latest.Inv]
  exact hS

theorem at_safe : ∀ (me : Latest), Latest.Inv (bounded_of_S := bounded_of_S) me → (Latest.«at» (bounded_of_S := bounded_of_S) me).isSome := by
  intros; simp_all [Latest.Inv, Latest.raw, Latest.new, Latest.take, Latest.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem at_same : ∀ (me : Latest) (me' : Latest) (r : BitVec 64), Latest.«at» (bounded_of_S := bounded_of_S) me = some (me', r) → me' = me := by
  intros; simp_all [Latest.Inv, Latest.raw, Latest.new, Latest.take, Latest.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Latest.Owed :=
  fun bounded_of_S _ _ => { new_safe := new_safe (bounded_of_S := bounded_of_S), new_inv := new_inv (bounded_of_S := bounded_of_S), take_safe := take_safe (bounded_of_S := bounded_of_S), take_inv := take_inv (bounded_of_S := bounded_of_S), at_safe := at_safe (bounded_of_S := bounded_of_S), at_same := at_same (bounded_of_S := bounded_of_S) }

end Proof
end Latest
