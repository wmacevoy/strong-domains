import pullClaimsOwed
import pullProof

/-! The proof of what Tap::pull claims, of every keg that keeps Kegs's laws. What the keg answers
after a pull is known by Keg's own laws of draw (draw_pre_is, draw_safe, after_draw_level): nothing
of how a keg is kept is opened. Nothing here is trusted: Lean checks it, and the audit. -/

set_option maxHeartbeats 400000

namespace pullClaims
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

/-- What pull does to a keg whose level is `a`: nothing below 250 ml; else it is 250 ml lower after. -/
theorem pull_of (t : Keg_S) (a : BitVec 32) (ht : (Keg.ABI.Inv (S := Keg_S)) t)
    (h : (Keg.ABI.level (S := Keg_S)) t = some (t, a)) :
    (a < 250#32 → (pull.call (Keg_S := Keg_S)) (pull.raw (Keg_S := Keg_S)) t = some ((pull.raw (Keg_S := Keg_S)), (0#8, t)))
    ∧ (¬ a < 250#32 → ∃ t2, (pull.call (Keg_S := Keg_S)) (pull.raw (Keg_S := Keg_S)) t = some ((pull.raw (Keg_S := Keg_S)), (1#8, t2))
        ∧ (Keg.ABI.level (S := Keg_S)) t2 = some (t2, a - 250#32)) := by
  refine ⟨fun hlt => by simp [pull.call, pull.raw, h, hlt], fun hlt => ?_⟩
  have hpre : (Keg.ABI.draw_pre (S := Keg_S)) t 250#32 :=
    (Keg.Laws.draw_pre_is (S := Keg_S) t 250#32 ht).mpr ⟨a, h, BitVec.not_lt.mp hlt⟩
  obtain ⟨⟨t2, u⟩, hd⟩ := Option.isSome_iff_exists.mp (Keg.Laws.draw_safe (S := Keg_S) t 250#32 ht hpre)
  obtain ⟨g, hg, hafter⟩ := Keg.Laws.after_draw_level (S := Keg_S) t 250#32 t2 u ht hpre hd
  have e : g = a := by simpa using hg.symm.trans h
  rw [e] at hafter
  exact ⟨t2, by simp [pull.call, pull.raw, h, hlt, hd], hafter⟩

theorem a_pull_from_a_full_keg : (∃ t'1, (Keg.ABI.new (S := Keg_S)) = some t'1 ∧ (∃ t'2, (Keg.ABI.fill (S := Keg_S)) t'1 = some (t'2, ()) ∧ (∃ r'4 t'3, (pull.call (Keg_S := Keg_S)) (pull.raw (Keg_S := Keg_S)) (t'2) = some ((pull.raw (Keg_S := Keg_S)), (r'4, t'3)) ∧ ((∃ r'5, (Keg.ABI.level (S := Keg_S)) t'3 = some (t'3, r'5) ∧ (r'5 = 1750#32)) ∧ True)))) := by
  obtain ⟨t1, h1⟩ := Option.isSome_iff_exists.mp (Keg.Laws.new_safe (S := Keg_S))
  have i1 := Keg.Laws.new_inv (S := Keg_S) t1 h1
  obtain ⟨⟨t2, ⟨⟩⟩, h2⟩ := Option.isSome_iff_exists.mp (Keg.Laws.fill_safe (S := Keg_S) t1 i1)
  have i2 := Keg.Laws.fill_inv (S := Keg_S) t1 t2 () i1 h2
  have l2 := Keg.Laws.after_fill_level (S := Keg_S) t1 t2 () i1 h2
  obtain ⟨t3, h3, l3⟩ := (pull_of t2 2000#32 i2 l2).2 (by decide)
  exact ⟨t1, h1, t2, h2, 1#8, t3, h3, ⟨_, l3, by decide⟩, trivial⟩

theorem after_a_pull_at_most_1750 : ((∀ (t'1 : Keg_S), (Keg.ABI.Inv (S := Keg_S)) t'1 → (∃ r'3 t'2, (pull.call (Keg_S := Keg_S)) (pull.raw (Keg_S := Keg_S)) (t'1) = some ((pull.raw (Keg_S := Keg_S)), (r'3, t'2)) ∧ ((∃ r'4, (Keg.ABI.level (S := Keg_S)) t'2 = some (t'2, r'4) ∧ (r'4 ≤ 1750#32)) ∧ True))) ∧ True) := by
  refine ⟨fun t ht => ?_, trivial⟩
  obtain ⟨⟨a, h, hfull⟩, -⟩ := (Keg.Laws.never_more_than_full (S := Keg_S)).1 t ht
  by_cases hlt : a < 250#32
  · exact ⟨0#8, t, (pull_of t a ht h).1 hlt, ⟨a, h, by bv_omega⟩, trivial⟩
  · obtain ⟨t2, h2, l2⟩ := (pull_of t a ht h).2 hlt
    exact ⟨1#8, t2, h2, ⟨_, l2, by bv_omega⟩, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : pullClaims.Owed :=
  fun Keg_S _ _ => { a_pull_from_a_full_keg := a_pull_from_a_full_keg (Keg_S := Keg_S), after_a_pull_at_most_1750 := after_a_pull_at_most_1750 (Keg_S := Keg_S) }

end Proof
end pullClaims
