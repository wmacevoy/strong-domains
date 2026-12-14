import Contract

/-!
# A user of Credit, proved from its contract alone

`buyWith` makes a credit, puts each coin in (recursively), and pays a price. Its proof imports
`Contract` and nothing else: no model, no language. It is proved once and holds of every
implementation that keeps `CreditLaws` (`All.lean` uses it for four).
-/

namespace User
open Contract

variable {S : Type} (A : CreditABI S)

/-- Each coin put in, in turn; one refused comes back, and the rest go on. -/
def insertAll : S → List Nat → Option S
  | c, [] => some c
  | c, x :: xs => do
    let (c', _) ← A.insert c x
    insertAll c' xs

def buyWith (coins : List Nat) (price : Nat) : Option Nat := do
  let c ← A.new
  let c ← insertAll A c coins
  let (_, change) ← A.pay c price
  return change

/-- The recursion, proved as a recursion: from any credit the invariant allows, coins that all
    fit are all taken. Only `CreditLaws.insert` is used, never what `A.insert` does. -/
theorem insertAll_takes (h : CreditLaws A) :
    ∀ (coins : List Nat) (c : S) (b : Nat), A.inv c → A.balance c = some b →
      (∀ x ∈ coins, coin x = true) → b + coins.sum ≤ 1000 →
      ∃ c', insertAll A c coins = some c' ∧ A.inv c' ∧ A.balance c' = some (b + coins.sum)
  | [], c, b, hi, hb, _, _ => ⟨c, rfl, hi, by simpa using hb⟩
  | x :: xs, c, b, hi, hb, hc, hs => by
    have hx : coin x = true := hc x (by simp)
    have hsum : (x :: xs).sum = x + xs.sum := by simp
    have fits : x ≤ 1000 - b := by omega
    have takes : Takes x := by unfold Takes; omega
    obtain ⟨c1, hins, hi1, hb1⟩ := h.insert c b x hi hb takes
    simp only [hx, fits, decide_true, Bool.and_self, ite_true] at hins hb1
    obtain ⟨c2, hrest, hi2, hb2⟩ :=
      insertAll_takes h xs c1 (b + x) hi1 hb1 (fun y hy => hc y (by simp [hy])) (by omega)
    refine ⟨c2, ?_, hi2, ?_⟩
    · simp [insertAll, hins, hrest]
    · rw [hb2, hsum, Nat.add_assoc]

/-- Pay with coins that all fit, a price they cover: the change is what is left over. -/
theorem buyWith_change (h : CreditLaws A) (coins : List Nat) (price : Nat)
    (hc : ∀ x ∈ coins, coin x = true) (hs : coins.sum ≤ 1000) (hp : price ≤ coins.sum) :
    buyWith A coins price = some (coins.sum - price) := by
  obtain ⟨c0, hnew, hi0, hb0⟩ := h.new
  obtain ⟨c1, hall, hi1, hb1⟩ := insertAll_takes A h coins c0 0 hi0 hb0 hc (by omega)
  simp only [Nat.zero_add] at hb1
  obtain ⟨c2, hpay, _, _⟩ := h.pay c1 coins.sum price hi1 hb1 (by unfold Takes; omega)
  simp [buyWith, hnew, hall, hpay, hp]

end User
