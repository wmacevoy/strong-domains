import spreadClaimsOwed

/-! The proof of what spread.claims.cpp claims, as gen/spreadClaimsOwed.lean states it. Trusted
for nothing: checked against that statement and audited. Each MinMax the claims make, and each
call of spread they lend it to, is computed: the tests in MinMax's `add` and in `max` are taken
both ways, and `bv_omega` does the arithmetic. -/

namespace spreadClaims
namespace Proof

/-- Everything owed. -/
theorem owed : spreadClaims.Owed where
  a_number_has_no_spread_loop1 := by
    intro a
    simp [spread.call, spread.raw, MinMax.new, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest]
  spread_is_at_most_the_larger_loop2 := by
    intro a b
    simp only [spread.call, spread.raw, MinMax.new, MinMax.add, MinMax.any, MinMax.least, MinMax.greatest,
      max.call, max.raw]
    by_cases h1 : b < a <;> by_cases h2 : b > a <;> simp [h1, h2] <;> bv_omega

end Proof
end spreadClaims
