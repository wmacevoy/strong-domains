import GaugeClaimsOwed

/-!
Proofs of what claims/Gauge.claims.cpp claims, as gen/GaugeClaimsOwed.lean states it. Written by an
agent, and trusted for nothing: prove.sh checks it against that statement and audits it.

Each is the same few steps: open the methods (they are a few lines each), let `simp` run them, and
leave what is left, comparisons of 32-bit numbers, to `bv_omega`.
-/

namespace GaugeClaims
namespace Proof

/-- Everything owed: each the same few steps. -/
theorem owed : GaugeClaims.Owed := by
  constructor
  all_goals
    intros
    simp_all [Gauge.new, Gauge.raw, Gauge.get, Gauge.getLimit, Gauge.set, Gauge.setLimit, Gauge.Inv]
    all_goals (repeat' split)
    all_goals simp_all
    all_goals (try bv_omega)
    all_goals (repeat' split)
    all_goals (try simp_all)
    all_goals (try bv_omega)

end Proof
end GaugeClaims
