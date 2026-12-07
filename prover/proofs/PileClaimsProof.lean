import PileClaimsOwed

/-! The proof of what Pile.claims.cpp claims, as gen/PileClaimsOwed.lean states it. Trusted for
nothing: checked against that statement and audited. A new Pile given one number is a known
state, so the claim is computed. -/

namespace PileClaims
namespace Proof

/-- Everything owed. -/
theorem owed : PileClaims.Owed where
  one_number_is_the_least_loop1 := by
    intro x
    simp [Pile.new, Pile.add, Pile.least]

end Proof
end PileClaims
