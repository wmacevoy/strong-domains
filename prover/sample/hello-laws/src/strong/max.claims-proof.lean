import maxClaimsOwed

/-! The proof of what max.claims.cpp claims, as gen/maxClaimsOwed.lean states it.
Trusted for nothing: checked against that statement and audited. It takes the one branch of
`max` both ways, and leaves the comparisons to `bv_omega`. -/

namespace maxClaims
namespace Proof

/-- Everything owed. -/
theorem owed : maxClaims.Owed where
  max_is_the_larger_loop2 := by
    intro a b
    simp only [max.call]
    by_cases h : a < b <;> simp [h] <;> bv_omega

end Proof
end maxClaims
