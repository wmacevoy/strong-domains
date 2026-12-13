import pourClaimsOwed

/-! The proofs of what claims/pour.claims.cpp claims of the set {fits, Jar, pour}, as
gen/pourClaimsOwed.lean states it. Trusted for nothing: checked against that statement and audited.
The two jars are lent to pour (`const Jar&`): it is handed each as the claim made it. -/

namespace pourClaims
namespace Proof

/-- Everything owed. -/
theorem owed : pourClaims.Owed where
  two_jars_take_what_each_has_room_for_loop2 := by
    intro n want
    simp only [Jar.new, Jar.add, Jar.roomFor, pour.call, pour.raw]
    by_cases h : n > 100#32
    · by_cases h1 : 0#32 < want <;> by_cases h2 : 100#32 < want <;> simp [h, h1, h2] <;> bv_omega
    · by_cases h1 : 100#32 - n < want <;> by_cases h2 : 100#32 < want - (100#32 - n) <;>
        simp [h, h1, h2] <;> bv_omega

end Proof
end pourClaims
