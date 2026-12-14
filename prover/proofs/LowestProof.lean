import LowestOwed

/-! The proofs about Lowest: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Lowest.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Lowest
namespace Proof

section
variable {Pile_S : Type} [Pile.ABI Pile_S] [laws_Pile : Pile.Laws Pile_S]
include laws_Pile

theorem new_safe : (Lowest.new (Pile_S := Pile_S)).isSome := by
  have h := laws_Pile.new_safe
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  unfold Lowest.new
  simp [hp]

theorem new_inv : ∀ (me : (Lowest Pile_S)), Lowest.new (Pile_S := Pile_S) = some me → Lowest.Inv (Pile_S := Pile_S) me := by
  intro me h
  simp only [Lowest.new] at h
  cases hn : (Pile.ABI.new (S := Pile_S)) with
  | none => simp [hn] at h
  | some s =>
    simp [hn] at h
    subst h
    unfold Lowest.Inv
    exact ⟨laws_Pile.new_inv s hn, trivial⟩

theorem add_safe : ∀ (me : (Lowest Pile_S)) (x : BitVec 32), Lowest.Inv (Pile_S := Pile_S) me → (Lowest.add (Pile_S := Pile_S) me x).isSome := by
  intro me x h
  obtain ⟨p⟩ := me
  unfold Lowest.Inv at h
  have hs := Pile.Laws.add_safe (S := Pile_S) p x h.1
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  unfold Lowest.add
  simp [hr]

theorem add_inv : ∀ (me : (Lowest Pile_S)) (x : BitVec 32) (me' : (Lowest Pile_S)) (r : Unit), Lowest.Inv (Pile_S := Pile_S) me → Lowest.add (Pile_S := Pile_S) me x = some (me', r) → Lowest.Inv (Pile_S := Pile_S) me' := by
  intro me x me' r hinv hadd
  obtain ⟨f1⟩ := me
  obtain ⟨f1'⟩ := me'
  simp only [Lowest.Inv] at hinv ⊢
  simp only [Lowest.add] at hadd
  cases hp : (Pile.ABI.add (S := Pile_S)) f1 x with
  | none => simp [hp] at hadd
  | some q =>
    obtain ⟨p, u⟩ := q
    have hinv' := Pile.Laws.add_inv (S := Pile_S) f1 x p u hinv.1 hp
    simp_all

theorem least_safe : ∀ (me : (Lowest Pile_S)), Lowest.Inv (Pile_S := Pile_S) me → (Lowest.least (Pile_S := Pile_S) me).isSome := by
  intro me h
  obtain ⟨f1⟩ := me
  simp only [Lowest.Inv] at h
  have hl := Pile.Laws.least_safe (S := Pile_S) f1 h.1
  obtain ⟨⟨s, r⟩, hs⟩ := Option.isSome_iff_exists.mp hl
  simp only [Lowest.least, hs]
  cases r <;> simp

theorem least_same : ∀ (me : (Lowest Pile_S)) (me' : (Lowest Pile_S)) (r : Prooc.Outcome (BitVec 32)), Lowest.least (Pile_S := Pile_S) me = some (me', r) → me' = me := by
  intro me me' r h
  obtain ⟨p⟩ := me
  obtain ⟨p'⟩ := me'
  unfold Lowest.least at h
  cases hl : (Pile.ABI.least (S := Pile_S)) p with
  | none => simp [hl] at h
  | some q =>
    obtain ⟨p2, r2⟩ := q
    have hp := laws_Pile.least_same p p2 r2 hl
    subst hp
    simp [hl] at h
    all_goals (try split at h)
    all_goals simp_all

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Lowest.Owed :=
  fun Pile_S _ _ => { new_safe := new_safe (Pile_S := Pile_S), new_inv := new_inv (Pile_S := Pile_S), add_safe := add_safe (Pile_S := Pile_S), add_inv := add_inv (Pile_S := Pile_S), least_safe := least_safe (Pile_S := Pile_S), least_same := least_same (Pile_S := Pile_S) }

end Proof
end Lowest
