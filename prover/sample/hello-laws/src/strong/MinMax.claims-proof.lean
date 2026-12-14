import MinMaxClaimsOwed

/-! The proof of what MinMax.claims.cpp claims, as gen/MinMaxClaimsOwed.lean states it. Trusted
for nothing: checked against that statement and audited. A new MinMax is a known state, so each
claim is computed. The tests in `add` are taken both ways, and `bv_omega` does the comparisons.
The claims call `least` and `greatest`, which may throw, so they owe that each gives: a number
was given first. -/

namespace MinMaxClaims
namespace Proof

/-- Everything owed. -/
theorem owed : MinMaxClaims.Owed where
  one_number_is_both_loop1 := by
    intro x
    simp [MinMax.new, MinMax.add, MinMax.least, MinMax.greatest]
  two_numbers_are_ordered_loop2 := by
    intro a b
    simp only [MinMax.new, MinMax.add, MinMax.least, MinMax.greatest]
    by_cases h1 : b < a <;> by_cases h2 : b > a <;> simp [h1, h2] <;> bv_omega
  nothing_given_is_none := by
    intros; simp_all [MinMax.Inv, MinMax.new, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest] <;> (try split) <;> (try split at *) <;> grind
  given_one_it_has_one_loop1 := by
    intros; simp_all [MinMax.Inv, MinMax.new, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest] <;> (try split) <;> (try split at *) <;> grind
  least_at_most_greatest := by
    intros; simp_all [MinMax.Inv, MinMax.new, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest] <;> (try split) <;> (try split at *) <;> grind

end Proof
end MinMaxClaims
