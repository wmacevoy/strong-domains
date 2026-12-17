import BottleClaimsOwed

/-!
Lesson 5: the proofs of what Bottle.claims.cpp claims, as gen/BottleClaimsOwed.lean states it.
Trusted for nothing: checked against that statement and audited. Each is the same few steps:
run the methods (`simp_all`), take each branch (`split`), and leave the comparisons to `bv_omega`.
-/

namespace BottleClaims
namespace Proof

/-- Everything owed: each the same few steps. -/
theorem owed : BottleClaims.Owed := by
  constructor
  all_goals
    intros
    simp_all [Bottle.new, Bottle.raw, Bottle.getVolume, Bottle.getMaxVolume, Bottle.setVolume, Bottle.setMaxVolume, Bottle.Inv]
    all_goals (repeat' split)
    all_goals simp_all
    all_goals (try bv_omega)
    all_goals (repeat' split)
    all_goals (try simp_all)
    all_goals (try bv_omega)

end Proof
end BottleClaims
