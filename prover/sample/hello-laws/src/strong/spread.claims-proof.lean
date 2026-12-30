import spreadClaimsOwed
import spreadProof

/-! The proofs about spreadClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `spreadClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace spreadClaims
namespace Proof

section
variable {MinMax_S : Type} [MinMax.ABI MinMax_S] [laws_MinMax : MinMax.Laws MinMax_S]
include laws_MinMax

theorem a_number_has_no_spread_loop1 : ∀ (a : BitVec 32), (∃ none1, (MinMax.ABI.new (S := MinMax_S)) = some none1 ∧ (∃ seen2, (MinMax.ABI.new (S := MinMax_S)) = some seen2 ∧ (∃ seen3, (MinMax.ABI.add (S := MinMax_S)) seen2 (a) = some (seen3, ()) ∧ ((∃ r4, (spread.call (MinMax_S := MinMax_S)) (spread.raw (MinMax_S := MinMax_S)) (none1) = some ((spread.raw (MinMax_S := MinMax_S)), Prooc.Outcome.gave r4) ∧ (r4 = 0#32)) ∧ ((∃ r5, (spread.call (MinMax_S := MinMax_S)) (spread.raw (MinMax_S := MinMax_S)) (seen3) = some ((spread.raw (MinMax_S := MinMax_S)), Prooc.Outcome.gave r5) ∧ (r5 = 0#32)) ∧ True))))) := by
  intro a
  obtain ⟨none1, hnew⟩ := Option.isSome_iff_exists.mp laws_MinMax.new_safe
  have hinv := laws_MinMax.new_inv none1 hnew
  obtain ⟨⟨seen3, ⟨⟩⟩, hadd⟩ := Option.isSome_iff_exists.mp (laws_MinMax.add_safe none1 a hinv)
  refine ⟨none1, hnew, none1, hnew, seen3, hadd, ?_, ?_, trivial⟩
  · -- a fresh number gives nothing: the first `if` of call returns 0
    obtain ⟨m1, hm1, ⟨r2, hany1, hr2⟩, -⟩ := laws_MinMax.nothing_given_is_none
    have hm : m1 = none1 := Option.some.inj (hm1.symm.trans hnew)
    rw [hm] at hany1
    replace hr2 : r2 = 0#8 := by simpa using hr2
    subst hr2
    exact ⟨0#32, by simp [spread.call, hany1], rfl⟩
  · -- one number: least and greatest are both a, so most - least is 0
    obtain ⟨m1, hm1, m2, hadd2, ⟨⟨r3, r4, hl, hg, hr3, hr4⟩, -⟩⟩ :=
      laws_MinMax.one_number_is_both_loop1 a
    have hm : m1 = none1 := Option.some.inj (hm1.symm.trans hnew)
    rw [hm] at hadd2
    have hs2 : m2 = seen3 := by simpa using hadd2.symm.trans hadd
    rw [hs2] at hl hg
    obtain ⟨hgo, -⟩ := laws_MinMax.given_one_it_has_one_loop1 a
    obtain ⟨m3, hadd3, ⟨r6, hany6, hr6⟩, -⟩ := hgo none1 hinv
    have hs3 : m3 = seen3 := by simpa using hadd3.symm.trans hadd
    rw [hs3] at hany6
    exact ⟨0#32, by simp [spread.call, hany6, hr6, hl, hg, hr3, hr4], rfl⟩

-- (max is of another domain: what the claim says of it is known from max's laws alone, never its model)
variable {max_S : Type} [max.ABI max_S] [laws_max : max.Laws max_S]
include laws_max

theorem spread_is_at_most_the_larger_loop2 : ∀ (a : BitVec 32) (b : BitVec 32), (∃ ab1, (MinMax.ABI.new (S := MinMax_S)) = some ab1 ∧ (∃ ab2, (MinMax.ABI.add (S := MinMax_S)) ab1 (a) = some (ab2, ()) ∧ (∃ ab3, (MinMax.ABI.add (S := MinMax_S)) ab2 (b) = some (ab3, ()) ∧ (∃ ba4, (MinMax.ABI.new (S := MinMax_S)) = some ba4 ∧ (∃ ba5, (MinMax.ABI.add (S := MinMax_S)) ba4 (b) = some (ba5, ()) ∧ (∃ ba6, (MinMax.ABI.add (S := MinMax_S)) ba5 (a) = some (ba6, ()) ∧ ((∃ r7 r8, (spread.call (MinMax_S := MinMax_S)) (spread.raw (MinMax_S := MinMax_S)) (ab3) = some ((spread.raw (MinMax_S := MinMax_S)), Prooc.Outcome.gave r7) ∧ (max.ABI.call (S := max_S)) (max.ABI.raw (S := max_S)) (a) (b) = some ((max.ABI.raw (S := max_S)), r8) ∧ (r7 ≤ r8)) ∧ ((∃ r9 r10, (spread.call (MinMax_S := MinMax_S)) (spread.raw (MinMax_S := MinMax_S)) (ab3) = some ((spread.raw (MinMax_S := MinMax_S)), Prooc.Outcome.gave r9) ∧ (spread.call (MinMax_S := MinMax_S)) (spread.raw (MinMax_S := MinMax_S)) (ba6) = some ((spread.raw (MinMax_S := MinMax_S)), Prooc.Outcome.gave r10) ∧ (r9 = r10)) ∧ True)))))))) := by
  intro a b
  -- What two adds of a and b give, and what the laws say of its least and greatest.
  have hpair : ∀ (x y : BitVec 32) (s1 s2 s3 : MinMax_S),
      (MinMax.ABI.new (S := MinMax_S)) = some s1 →
      (MinMax.ABI.add (S := MinMax_S)) s1 x = some (s2, ()) →
      (MinMax.ABI.add (S := MinMax_S)) s2 y = some (s3, ()) →
      ∃ l g, (MinMax.ABI.least (S := MinMax_S)) s3 = some (s3, Prooc.Outcome.gave l) ∧
        (MinMax.ABI.greatest (S := MinMax_S)) s3 = some (s3, Prooc.Outcome.gave g) ∧
        (l ≤ x ∧ l ≤ y) ∧ (l = x ∨ l = y) ∧ (x ≤ g ∧ y ≤ g) ∧ (g = x ∨ g = y) := by
    intro x y s1 s2 s3 hs1 hs2 hs3
    obtain ⟨m1, hm1, m2, hm2, m3, hm3, hX, hY, hZ, -⟩ := laws_MinMax.two_numbers_are_ordered_loop2 x y
    obtain ⟨r4, r5, hl4, hl5, hr4, hr5⟩ := hX
    obtain ⟨r6, r7, hg6, hg7, hr6, hr7⟩ := hY
    obtain ⟨r9, r11, hl9, hg11, hd9, hd11⟩ := hZ
    have e1 : m1 = s1 := Option.some.inj (hm1.symm.trans hs1)
    subst e1
    have e2 : m2 = s2 := congrArg Prod.fst (Option.some.inj (hm2.symm.trans hs2))
    subst e2
    have e3 : m3 = s3 := congrArg Prod.fst (Option.some.inj (hm3.symm.trans hs3))
    subst e3
    rw [hl9] at hl4 hl5
    rw [hg11] at hg6 hg7
    simp at hl4 hl5 hg6 hg7
    refine ⟨r9, r11, hl9, hg11, ⟨by bv_omega, by bv_omega⟩, ?_, ⟨by bv_omega, by bv_omega⟩, ?_⟩
    · rcases hd9 with h | ⟨r8, hr8, h⟩
      · exact Or.inl h
      · rw [hl9] at hr8
        simp at hr8
        exact Or.inr (by bv_omega)
    · rcases hd11 with h | ⟨r10, hr10, h⟩
      · exact Or.inl h
      · rw [hg11] at hr10
        simp at hr10
        exact Or.inr (by bv_omega)
  -- Given one element, the state is nonempty: spread's `any` is not 0 (a witness for spread.call).
  have hcall : ∀ (m : MinMax_S) (x : BitVec 8) (g l : BitVec 32),
      (MinMax.ABI.any (S := MinMax_S)) m = some (m, x) → x ≠ 0#8 →
      (MinMax.ABI.greatest (S := MinMax_S)) m = some (m, Prooc.Outcome.gave g) →
      (MinMax.ABI.least (S := MinMax_S)) m = some (m, Prooc.Outcome.gave l) →
      spread.call (spread.raw (MinMax_S := MinMax_S)) m = some (spread.raw (MinMax_S := MinMax_S), Prooc.Outcome.gave (g - l)) := by
    intro m x g l hx hne hg hl
    simp [spread.call, hx, hne, hg, hl]
  obtain ⟨ab1, h1⟩ := Option.isSome_iff_exists.mp laws_MinMax.new_safe
  have hI1 := laws_MinMax.new_inv ab1 h1
  obtain ⟨⟨ab2, ⟨⟩⟩, h2⟩ := Option.isSome_iff_exists.mp (laws_MinMax.add_safe ab1 a hI1)
  have hI2 := laws_MinMax.add_inv ab1 a ab2 () hI1 h2
  obtain ⟨⟨ab3, ⟨⟩⟩, h3⟩ := Option.isSome_iff_exists.mp (laws_MinMax.add_safe ab2 b hI2)
  obtain ⟨⟨ba5, ⟨⟩⟩, h5⟩ := Option.isSome_iff_exists.mp (laws_MinMax.add_safe ab1 b hI1)
  have hI5 := laws_MinMax.add_inv ab1 b ba5 () hI1 h5
  obtain ⟨⟨ba6, ⟨⟩⟩, h6⟩ := Option.isSome_iff_exists.mp (laws_MinMax.add_safe ba5 a hI5)
  obtain ⟨m2, hm2, ⟨⟨x3, hx3, hne3⟩, -⟩⟩ := (laws_MinMax.given_one_it_has_one_loop1 b).1 ab2 hI2
  have e3 : m2 = ab3 := congrArg Prod.fst (Option.some.inj (hm2.symm.trans h3))
  rw [e3] at hx3
  obtain ⟨m6, hm6, ⟨⟨x6, hx6, hne6⟩, -⟩⟩ := (laws_MinMax.given_one_it_has_one_loop1 a).1 ba5 hI5
  have e6 : m6 = ba6 := congrArg Prod.fst (Option.some.inj (hm6.symm.trans h6))
  rw [e6] at hx6
  obtain ⟨lA, gA, hlA, hgA, hA1, hA2, hA3, hA4⟩ := hpair a b ab1 ab2 ab3 h1 h2 h3
  obtain ⟨lB, gB, hlB, hgB, hB1, hB2, hB3, hB4⟩ := hpair b a ab1 ba5 ba6 h1 h5 h6
  have hcA := hcall ab3 x3 gA lA hx3 hne3 hgA hlA
  have hcB := hcall ba6 x6 gB lB hx6 hne6 hgB hlB
  -- max's law: what it gives is at least each of the two.
  obtain ⟨⟨r1, r2, hc1, hc2, hge1, hge2⟩, -⟩ := laws_max.max_is_the_larger_loop2 a b
  have e12 : r1 = r2 := congrArg Prod.snd (Option.some.inj (hc1.symm.trans hc2))
  have hleA : gA - lA ≤ r1 := by bv_omega
  have eL : lB = lA := by bv_omega
  have eG : gB = gA := by bv_omega
  have heq : gA - lA = gB - lB := by rw [eL, eG]
  exact ⟨ab1, h1, ab2, h2, ab3, h3, ab1, h1, ba5, h5, ba6, h6,
    ⟨gA - lA, r1, hcA, hc1, hleA⟩, ⟨gA - lA, gB - lB, hcA, hcB, heq⟩, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : spreadClaims.Owed :=
  fun MinMax_S _ _ max_S _ _ => { a_number_has_no_spread_loop1 := a_number_has_no_spread_loop1 (MinMax_S := MinMax_S), spread_is_at_most_the_larger_loop2 := spread_is_at_most_the_larger_loop2 (MinMax_S := MinMax_S) (max_S := max_S) }

end Proof
end spreadClaims
