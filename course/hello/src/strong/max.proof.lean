import maxOwed

/-! What max owes, proved: it ends with no memory error, for every two numbers. It has no
state, so it has no invariant to keep. -/

namespace max
namespace Proof

theorem new_safe : max.new.isSome := by simp [max.new]

theorem new_inv : ∀ (me : max), max.new = some me → Inv me := by
  intro me _; simp [Inv]

theorem call_safe : ∀ (me : max) (a b : BitVec 32), Inv me →
    (max.call me a b).isSome := by
  intro me a b _
  simp only [max.call]
  split <;> simp

/-- Everything owed. -/
theorem owed : max.Owed := { new_safe, new_inv, call_safe }

end Proof
end max
