import BayOwed

/-! The proofs about Bay. Nothing here is trusted, and nothing here says what is owed: that is
`Bay.Owed`, generated from the class. A bay has a keg, of another domain: of the keg these proofs
know its laws alone (`laws_Keg`), of every state that keeps them. -/

namespace Bay
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem new_safe : (Bay.new (Keg_S := Keg_S)).isSome := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Keg.Laws.new_safe (S := Keg_S))
  simp [Bay.new, hk]

theorem new_inv : ∀ (me : (Bay Keg_S)), Bay.new (Keg_S := Keg_S) = some me → Bay.Inv (Keg_S := Keg_S) me := by
  intro me h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Keg.Laws.new_safe (S := Keg_S))
  have hki := laws_Keg.new_inv _ hk
  simp [Bay.new, Bay.raw, hk] at h
  subst h
  exact ⟨hki, by simp⟩

theorem level_safe : ∀ (me : (Bay Keg_S)), Bay.Inv (Keg_S := Keg_S) me → (Bay.level (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Keg.level_safe _ h.1)
  simp [Bay.level, hv]

theorem level_same : ∀ (me : (Bay Keg_S)) (me' : (Bay Keg_S)) (r : BitVec 32), Bay.level (Keg_S := Keg_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Keg.ABI.level (S := Keg_S) me.keg with
  | none => simp [Bay.level, hv] at h
  | some v => simp [Bay.level, hv] at h; exact h.1.symm

theorem refill_safe : ∀ (me : (Bay Keg_S)), Bay.Inv (Keg_S := Keg_S) me → (Bay.refill (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Keg.fill_safe _ h.1)
  by_cases hlt : me.taken < 1000#32 <;> simp [Bay.refill, hv, hlt]

theorem refill_inv : ∀ (me : (Bay Keg_S)) (me' : (Bay Keg_S)) (r : Unit), Bay.Inv (Keg_S := Keg_S) me → Bay.refill (Keg_S := Keg_S) me = some (me', r) → Bay.Inv (Keg_S := Keg_S) me' := by
  intro me me' r h hr
  obtain ⟨hk, ht⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Keg.fill_safe _ hk)
  have hvi := laws_Keg.fill_inv _ v.1 v.2 hk hv
  by_cases hlt : me.taken < 1000#32
  · simp [Bay.refill, hv, hlt] at hr
    subst hr
    refine ⟨hvi, ?_⟩
    show me.taken + 1#32 ≤ 1000#32
    bv_omega
  · simp [Bay.refill, hv, hlt] at hr
    subst hr
    exact ⟨hvi, ht⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Bay.Owed :=
  fun Keg_S _ _ => { new_safe := new_safe (Keg_S := Keg_S), new_inv := new_inv (Keg_S := Keg_S), level_safe := level_safe (Keg_S := Keg_S), level_same := level_same (Keg_S := Keg_S), refill_safe := refill_safe (Keg_S := Keg_S), refill_inv := refill_inv (Keg_S := Keg_S) }

end Proof
end Bay
