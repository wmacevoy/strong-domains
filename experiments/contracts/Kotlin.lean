import Contract

/-!
# Credit in Kotlin (`experiments/kotlin-coffee/src/strong/Coffee.kt`)

Kotlin's `Int` is a signed 32-bit integer whose `+` and `-` wrap, defined (where C++'s signed
overflow is undefined): an integer, wrapped after each operation. A negative argument is possible,
so each entry refuses one (`price < 0`): the type says less than C++'s `uint32_t`, so a branch says
it. Nothing here throws, so every operation is `some`.
-/
namespace Kotlin

/-- Kotlin's `Int` arithmetic: the integer, wrapped to 32 bits, two's complement. -/
def wrap (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

structure Credit where
  balance : Int

def new : Option Credit := some ⟨0⟩

def insert (c : Credit) (cents : Int) : Option (Credit × Bool) :=
  if cents ≠ 5 ∧ cents ≠ 10 ∧ cents ≠ 25 ∧ cents ≠ 100 then some (c, false)
  else if cents > wrap (1000 - c.balance) then some (c, false)
  else some (⟨wrap (c.balance + cents)⟩, true)

def pay (c : Credit) (price : Int) : Option (Credit × Int) :=
  if price < 0 ∨ price > c.balance then some (c, 0) else some (⟨0⟩, wrap (c.balance - price))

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
    by_cases hc : Contract.coin n = true
    · have hd := hcn.mp hc
      have nc : ¬ ((n : Int) ≠ 5 ∧ (n : Int) ≠ 10 ∧ (n : Int) ≠ 25 ∧ (n : Int) ≠ 100) := by omega
      by_cases hf : n ≤ 1000 - c.balance.toNat
      · have hw : ¬ ((n : Int) > wrap (1000 - c.balance)) := by ((try dsimp only at *); (try simp only [wrap] at *); omega)
        refine ⟨⟨wrap (c.balance + n)⟩, by simp [insert, nc, hw, hc, hf], by ((try dsimp only at *); (try simp only [wrap] at *); omega), ?_⟩
        simp [hc, hf]
        all_goals ((try dsimp only at *); (try simp only [wrap] at *); omega)
      · have hw : (n : Int) > wrap (1000 - c.balance) := by ((try dsimp only at *); (try simp only [wrap] at *); omega)
        exact ⟨c, by simp [insert, nc, hw, hc, hf], h, by simp [hc, hf]⟩
    · have hd : ¬ (n = 5 ∨ n = 10 ∨ n = 25 ∨ n = 100) := fun x => hc (hcn.mpr x)
      have nc : (n : Int) ≠ 5 ∧ (n : Int) ≠ 10 ∧ (n : Int) ≠ 25 ∧ (n : Int) ≠ 100 := by omega
      exact ⟨c, by simp [insert, nc, hc], h, by simp [hc]⟩
  pay c b n h hb ht := by
    simp [abi] at hb; subst hb
    simp only [abi, Inv, Contract.Takes] at h ht ⊢
    by_cases hp : n ≤ c.balance.toNat
    · have hgt : ¬ ((n : Int) < 0 ∨ (n : Int) > c.balance) := by omega
      refine ⟨⟨0⟩, ?_, by ((try dsimp only at *); (try simp only [wrap] at *); omega), by simp [hp]⟩
      simp [pay, hgt, hp]
      all_goals ((try dsimp only at *); (try simp only [wrap] at *); omega)
    · have hgt : (n : Int) < 0 ∨ (n : Int) > c.balance := by omega
      exact ⟨c, by simp [pay, hgt, hp], h, by simp [hp]⟩
  refund c b h hb := by
    simp [abi] at hb; subst hb
    exact ⟨⟨0⟩, by simp [abi, refund], by simp [abi, Inv], by simp [abi]⟩

end Kotlin
