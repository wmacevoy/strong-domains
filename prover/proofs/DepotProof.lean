import DepotOwed

/-! The proofs about Depot, of every state of a rack that keeps Stock's laws (and of a keg's, which its text
names and no statement here is of): by hand, as draft.py's automatic proofs know no law. -/

set_option maxHeartbeats 400000

namespace Depot
namespace Proof

section
variable {Rack_S : Type} [Rack.ABI Rack_S] [laws_Rack : Rack.Laws Rack_S]
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Rack laws_Keg

theorem new_safe : (Depot.new (Keg_S := Keg_S) (Rack_S := Rack_S)).isSome := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Rack.Laws.new_safe (S := Rack_S))
  simp [Depot.new, hk]

theorem new_inv : ∀ (me : (Depot Rack_S)), Depot.new (Keg_S := Keg_S) (Rack_S := Rack_S) = some me → Depot.Inv (Keg_S := Keg_S) (Rack_S := Rack_S) me := by
  intro me h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Rack.Laws.new_safe (S := Rack_S))
  have hki := laws_Rack.new_inv _ hk
  simp [Depot.new, Depot.raw, hk] at h
  subst h
  exact ⟨hki, by simp⟩

theorem level_safe : ∀ (me : (Depot Rack_S)), Depot.Inv (Keg_S := Keg_S) (Rack_S := Rack_S) me → (Depot.level (Keg_S := Keg_S) (Rack_S := Rack_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Rack.level_safe _ h.1)
  simp [Depot.level, hv]

theorem level_same : ∀ (me : (Depot Rack_S)) (me' : (Depot Rack_S)) (r : BitVec 32), Depot.level (Keg_S := Keg_S) (Rack_S := Rack_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Rack.ABI.level (S := Rack_S) me.rack with
  | none => simp [Depot.level, hv] at h
  | some v => simp [Depot.level, hv] at h; exact h.1.symm

theorem visit_safe : ∀ (me : (Depot Rack_S)), Depot.Inv (Keg_S := Keg_S) (Rack_S := Rack_S) me → (Depot.visit (Keg_S := Keg_S) (Rack_S := Rack_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Rack.refill_safe _ h.1)
  by_cases hlt : me.visits < 1000#32 <;> simp [Depot.visit, hv, hlt]

theorem visit_inv : ∀ (me : (Depot Rack_S)) (me' : (Depot Rack_S)) (r : Unit), Depot.Inv (Keg_S := Keg_S) (Rack_S := Rack_S) me → Depot.visit (Keg_S := Keg_S) (Rack_S := Rack_S) me = some (me', r) → Depot.Inv (Keg_S := Keg_S) (Rack_S := Rack_S) me' := by
  intro me me' r h hr
  obtain ⟨hk, ht⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Rack.refill_safe _ hk)
  have hvi := laws_Rack.refill_inv _ v.1 v.2 hk hv
  by_cases hlt : me.visits < 1000#32
  · simp [Depot.visit, hv, hlt] at hr
    subst hr
    refine ⟨hvi, ?_⟩
    show me.visits + 1#32 ≤ 1000#32
    bv_omega
  · simp [Depot.visit, hv, hlt] at hr
    subst hr
    exact ⟨hvi, ht⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Depot.Owed :=
  fun Rack_S _ _ Keg_S _ _ => { new_safe := new_safe (Rack_S := Rack_S) (Keg_S := Keg_S), new_inv := new_inv (Rack_S := Rack_S) (Keg_S := Keg_S), level_safe := level_safe (Rack_S := Rack_S) (Keg_S := Keg_S), level_same := level_same (Rack_S := Rack_S) (Keg_S := Keg_S), visit_safe := visit_safe (Rack_S := Rack_S) (Keg_S := Keg_S), visit_inv := visit_inv (Rack_S := Rack_S) (Keg_S := Keg_S) }

end Proof
end Depot
