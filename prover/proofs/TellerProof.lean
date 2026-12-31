import TellerOwed
import BayProof

/-! The proofs about Teller: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Teller.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Teller
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem new_safe : (Teller.new (Keg_S := Keg_S)).isSome := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_S))
  simp [Teller.new, hb]

theorem new_inv : ∀ (me : (Teller Keg_S)), Teller.new (Keg_S := Keg_S) = some me → Teller.Inv (Keg_S := Keg_S) me := by
  intro me h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_S))
  have hbi := Bay.Proof.new_inv b hb
  simp [Teller.new, Teller.raw, hb] at h
  subst h
  exact ⟨hbi, trivial⟩

theorem receive_safe : ∀ (me : (Teller Keg_S)) (got : Network.Term), Teller.Inv (Keg_S := Keg_S) me → (Teller.receive (Keg_S := Keg_S) me got).isSome := by
  intro me got h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.refill_safe me.bay h.1)
  have hvi := Bay.Proof.refill_inv me.bay v.1 v.2 h.1 hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe v.1 hvi)
  by_cases c1 : ((Network.Ops.is_pub (Network.Ops.first got)) = true ∧ (Network.Ops.is_pub (Network.Ops.second got)) = true) <;>
    by_cases c2 : (Network.Ops.number (Network.Ops.first got)) = 1#64 <;>
    simp [Teller.receive, c1, c2, hv, hl]

theorem receive_inv : ∀ (me : (Teller Keg_S)) (got : Network.Term) (me' : (Teller Keg_S)) (r : Network.Term), Teller.Inv (Keg_S := Keg_S) me → Teller.receive (Keg_S := Keg_S) me got = some (me', r) → Teller.Inv (Keg_S := Keg_S) me' := by
  intro me got me' r h hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.refill_safe me.bay h.1)
  have hvi := Bay.Proof.refill_inv me.bay v.1 v.2 h.1 hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe v.1 hvi)
  by_cases c1 : ((Network.Ops.is_pub (Network.Ops.first got)) = true ∧ (Network.Ops.is_pub (Network.Ops.second got)) = true) <;>
    by_cases c2 : (Network.Ops.number (Network.Ops.first got)) = 1#64 <;>
    simp [Teller.receive, c1, c2, hv, hl] at hr <;> obtain ⟨rfl, -⟩ := hr
  · exact ⟨hvi, trivial⟩
  all_goals exact h

theorem act_safe : ∀ (me : (Teller Keg_S)) («given» : Network.Term), Teller.Inv (Keg_S := Keg_S) me → (Teller.act (Keg_S := Keg_S) me «given»).isSome := by
  intros; simp_all [Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.told, Teller.level, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem act_inv : ∀ (me : (Teller Keg_S)) («given» : Network.Term) (me' : (Teller Keg_S)) (r : Network.Term), Teller.Inv (Keg_S := Keg_S) me → Teller.act (Keg_S := Keg_S) me «given» = some (me', r) → Teller.Inv (Keg_S := Keg_S) me' := by
  intros; simp_all [Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.told, Teller.level, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem told_safe : ∀ (me : (Teller Keg_S)), Teller.Inv (Keg_S := Keg_S) me → (Teller.told (Keg_S := Keg_S) me).isSome := by
  intros; simp_all [Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.told, Teller.level, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem told_same : ∀ (me : (Teller Keg_S)) (me' : (Teller Keg_S)) (r : BitVec 64), Teller.told (Keg_S := Keg_S) me = some (me', r) → me' = me := by
  intros; simp_all [Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.told, Teller.level, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem level_safe : ∀ (me : (Teller Keg_S)), Teller.Inv (Keg_S := Keg_S) me → (Teller.level (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe _ h.1)
  simp [Teller.level, hv]

theorem level_same : ∀ (me : (Teller Keg_S)) (me' : (Teller Keg_S)) (r : BitVec 32), Teller.level (Keg_S := Keg_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Bay.level (Keg_S := Keg_S) me.bay with
  | none => simp [Teller.level, hv] at h
  | some v => simp [Teller.level, hv] at h; exact h.1.symm

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Teller.Owed :=
  fun Keg_S _ _ => { new_safe := new_safe (Keg_S := Keg_S), new_inv := new_inv (Keg_S := Keg_S), receive_safe := receive_safe (Keg_S := Keg_S), receive_inv := receive_inv (Keg_S := Keg_S), act_safe := act_safe (Keg_S := Keg_S), act_inv := act_inv (Keg_S := Keg_S), told_safe := told_safe (Keg_S := Keg_S), told_same := told_same (Keg_S := Keg_S), level_safe := level_safe (Keg_S := Keg_S), level_same := level_same (Keg_S := Keg_S) }

end Proof
end Teller
