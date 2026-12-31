import AskerOwed
import BayProof

/-! The proofs about Asker: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Asker.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Asker
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem new_safe : (Asker.new (Keg_S := Keg_S)).isSome := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_S))
  simp [Asker.new, hb]

theorem new_inv : ∀ (me : (Asker Keg_S)), Asker.new (Keg_S := Keg_S) = some me → Asker.Inv (Keg_S := Keg_S) me := by
  intro me h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_S))
  have hbi := Bay.Proof.new_inv b hb
  simp [Asker.new, Asker.raw, hb] at h
  subst h
  exact ⟨hbi, trivial⟩

theorem act_safe : ∀ (me : (Asker Keg_S)) («given» : Network.Term), Asker.Inv (Keg_S := Keg_S) me → (Asker.act (Keg_S := Keg_S) me «given»).isSome := by
  intro me g h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.refill_safe me.bay h.1)
  have hvi := Bay.Proof.refill_inv me.bay v.1 v.2 h.1 hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe v.1 hvi)
  simp [Asker.act, hv, hl]

theorem act_inv : ∀ (me : (Asker Keg_S)) («given» : Network.Term) (me' : (Asker Keg_S)) (r : Network.Term), Asker.Inv (Keg_S := Keg_S) me → Asker.act (Keg_S := Keg_S) me «given» = some (me', r) → Asker.Inv (Keg_S := Keg_S) me' := by
  intro me g me' r h hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.refill_safe me.bay h.1)
  have hvi := Bay.Proof.refill_inv me.bay v.1 v.2 h.1 hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe v.1 hvi)
  simp [Asker.act, hv, hl] at hr
  obtain ⟨rfl, -⟩ := hr
  exact ⟨hvi, trivial⟩

theorem receive_safe : ∀ (me : (Asker Keg_S)) (got : Network.Term), Asker.Inv (Keg_S := Keg_S) me → (Asker.receive (Keg_S := Keg_S) me got).isSome := by
  intros; simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem receive_inv : ∀ (me : (Asker Keg_S)) (got : Network.Term) (me' : (Asker Keg_S)) (r : Network.Term), Asker.Inv (Keg_S := Keg_S) me → Asker.receive (Keg_S := Keg_S) me got = some (me', r) → Asker.Inv (Keg_S := Keg_S) me' := by
  intros; simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem last_safe : ∀ (me : (Asker Keg_S)), Asker.Inv (Keg_S := Keg_S) me → (Asker.last (Keg_S := Keg_S) me).isSome := by
  intros; simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem last_same : ∀ (me : (Asker Keg_S)) (me' : (Asker Keg_S)) (r : BitVec 64), Asker.last (Keg_S := Keg_S) me = some (me', r) → me' = me := by
  intros; simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Asker.Owed :=
  fun Keg_S _ _ => { new_safe := new_safe (Keg_S := Keg_S), new_inv := new_inv (Keg_S := Keg_S), act_safe := act_safe (Keg_S := Keg_S), act_inv := act_inv (Keg_S := Keg_S), receive_safe := receive_safe (Keg_S := Keg_S), receive_inv := receive_inv (Keg_S := Keg_S), last_safe := last_safe (Keg_S := Keg_S), last_same := last_same (Keg_S := Keg_S) }

end Proof
end Asker
