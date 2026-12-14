import Contract

/-!
# Credit in JavaScript

```js
class Credit {
  #balance = 0;                       // private for real (ES2022): no one outside can reach it
  insert(cents) {
    if (![5, 10, 25, 100].includes(cents)) return false;
    if (cents > 1000 - this.#balance) return false;
    this.#balance += cents;
    return true;
  }
  pay(price) {
    if (price < 0 || price > this.#balance) return 0;
    const change = this.#balance - price;
    this.#balance = 0;
    return change;
  }
  refund() { const all = this.#balance; this.#balance = 0; return all; }
}
```

A `Number` is a double. It is an exact integer only while it stays a safe integer
(|x| ≤ 2^53 - 1); past that, `+` and `-` round, silently. The model is the integer, and a result
that is not safe is a failure (`none`): the JavaScript kind of memory error, owed never to happen.
The laws show it does not, here. The model holds only of an argument that is a number: `"5"`,
`5.5`, `NaN` and `undefined` are refused at the edge before the domain sees them.
-/
namespace JS

/-- An arithmetic result, kept only while it is exact. -/
def safe (x : Int) : Option Int := if -(2 ^ 53 - 1) ≤ x ∧ x ≤ 2 ^ 53 - 1 then some x else none

theorem safe_eq {x : Int} (h : -(2 ^ 53 - 1) ≤ x ∧ x ≤ 2 ^ 53 - 1) : safe x = some x := by
  unfold safe
  split
  · rfl
  · contradiction

structure Credit where
  balance : Int

def new : Option Credit := some ⟨0⟩

def insert (c : Credit) (cents : Int) : Option (Credit × Bool) := do
  if cents ≠ 5 ∧ cents ≠ 10 ∧ cents ≠ 25 ∧ cents ≠ 100 then return (c, false)
  let room ← safe (1000 - c.balance)
  if cents > room then return (c, false)
  let b ← safe (c.balance + cents)
  return (⟨b⟩, true)

def pay (c : Credit) (price : Int) : Option (Credit × Int) := do
  if price < 0 ∨ price > c.balance then return (c, 0)
  let change ← safe (c.balance - price)
  return (⟨0⟩, change)

def refund (c : Credit) : Option (Credit × Int) := some (⟨0⟩, c.balance)

def Inv (c : Credit) : Prop := 0 ≤ c.balance ∧ c.balance ≤ 1000

def abi : Contract.CreditABI Credit where
  new := new
  inv := Inv
  balance c := some c.balance.toNat
  insert c n := insert c n
  pay c n := (pay c n).map fun r => (r.1, r.2.toNat)
  refund c := (refund c).map fun r => (r.1, r.2.toNat)

theorem laws : Contract.CreditLaws abi where
  new := ⟨⟨0⟩, rfl, by simp [abi, Inv], by simp [abi]⟩
  balance c h := ⟨c.balance.toNat, rfl, by simp [abi, Inv] at h; omega⟩
  insert c b n h hb ht := by
    simp [abi] at hb; subst hb
    simp only [abi, Inv, Contract.Takes] at h ht ⊢
    have hcn := Contract.coin_iff n
    have s1 : safe (1000 - c.balance) = some (1000 - c.balance) := safe_eq (by omega)
    have s2 : safe (c.balance + n) = some (c.balance + n) := safe_eq (by omega)
    by_cases hc : Contract.coin n = true
    · have hd := hcn.mp hc
      have nc : ¬ ((n : Int) ≠ 5 ∧ (n : Int) ≠ 10 ∧ (n : Int) ≠ 25 ∧ (n : Int) ≠ 100) := by omega
      by_cases hf : n ≤ 1000 - c.balance.toNat
      · have hw : ¬ ((n : Int) > 1000 - c.balance) := by omega
        refine ⟨⟨c.balance + n⟩, by simp [insert, nc, s1, hw, s2, hc, hf], by dsimp only; omega, ?_⟩
        simp [hc, hf]; omega
      · have hw : (n : Int) > 1000 - c.balance := by omega
        exact ⟨c, by simp [insert, nc, s1, hw, hc, hf], h, by simp [hc, hf]⟩
    · have hd : ¬ (n = 5 ∨ n = 10 ∨ n = 25 ∨ n = 100) := fun x => hc (hcn.mpr x)
      have nc : (n : Int) ≠ 5 ∧ (n : Int) ≠ 10 ∧ (n : Int) ≠ 25 ∧ (n : Int) ≠ 100 := by omega
      exact ⟨c, by simp [insert, nc, hc], h, by simp [hc]⟩
  pay c b n h hb ht := by
    simp [abi] at hb; subst hb
    simp only [abi, Inv, Contract.Takes] at h ht ⊢
    by_cases hp : n ≤ c.balance.toNat
    · have hgt : ¬ ((n : Int) < 0 ∨ (n : Int) > c.balance) := by omega
      have s : safe (c.balance - n) = some (c.balance - n) := safe_eq (by omega)
      refine ⟨⟨0⟩, ?_, by dsimp only; omega, by simp [hp]⟩
      simp [pay, hgt, s, hp]
      all_goals omega
    · have hgt : (n : Int) < 0 ∨ (n : Int) > c.balance := by omega
      exact ⟨c, by simp [pay, hgt, hp], h, by simp [hp]⟩
  refund c b h hb := by
    simp [abi] at hb; subst hb
    exact ⟨⟨0⟩, by simp [abi, refund], by simp [abi, Inv], by simp [abi]⟩

end JS
