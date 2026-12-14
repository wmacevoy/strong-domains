import Contract

/-!
# Credit in C++ (strong-coffee's `src/strong/credit.h`), as the prover models it

`uint32_t` is `BitVec 32`: unsigned, and `+` and `-` wrap. Nothing here can fail, so every
operation is `some`. The contract's numbers are its `toNat`.
-/
namespace Cpp

structure Credit where
  balance : BitVec 32

def new : Option Credit := some ⟨0#32⟩

def insert (c : Credit) (cents : BitVec 32) : Option (Credit × Bool) :=
  if cents ≠ 5#32 ∧ cents ≠ 10#32 ∧ cents ≠ 25#32 ∧ cents ≠ 100#32 then some (c, false)
  else if cents > 1000#32 - c.balance then some (c, false)
  else some (⟨c.balance + cents⟩, true)

def pay (c : Credit) (price : BitVec 32) : Option (Credit × BitVec 32) :=
  if price > c.balance then some (c, 0#32) else some (⟨0#32⟩, c.balance - price)

def refund (c : Credit) : Option (Credit × BitVec 32) := some (⟨0#32⟩, c.balance)

def Inv (c : Credit) : Prop := c.balance ≤ 1000#32

def abi : Contract.CreditABI Credit where
  new := new
  inv := Inv
  balance c := some c.balance.toNat
  insert c n := insert c (BitVec.ofNat 32 n)
  pay c n := (pay c (BitVec.ofNat 32 n)).map fun r => (r.1, r.2.toNat)
  refund c := (refund c).map fun r => (r.1, r.2.toNat)

theorem ofNat_eq_iff {n k : Nat} (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    BitVec.ofNat 32 n = BitVec.ofNat 32 k ↔ n = k := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · rintro rfl; rfl

/-- The C++ test of a coin, said of the contract's number. -/
theorem not_coin_iff {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n ≠ 5#32 ∧ BitVec.ofNat 32 n ≠ 10#32 ∧ BitVec.ofNat 32 n ≠ 25#32 ∧
      BitVec.ofNat 32 n ≠ 100#32) ↔ Contract.coin n = false := by
  have := Contract.coin_iff n
  simp only [ne_eq, ofNat_eq_iff hn (k := 5) (by omega), ofNat_eq_iff hn (k := 10) (by omega),
    ofNat_eq_iff hn (k := 25) (by omega), ofNat_eq_iff hn (k := 100) (by omega)]
  cases h : Contract.coin n <;> simp_all <;> omega

theorem laws : Contract.CreditLaws abi where
  new := ⟨⟨0#32⟩, rfl, by simp [abi, Inv], by simp [abi]⟩
  balance c h := ⟨c.balance.toNat, rfl, by simp [abi, Inv] at h; bv_omega⟩
  insert c b n h hb ht := by
    simp [abi] at hb; subst hb
    simp only [abi, Inv, Contract.Takes] at h ht ⊢
    by_cases hf : n ≤ 1000 - c.balance.toNat
    · have hgt : ¬ (BitVec.ofNat 32 n > 1000#32 - c.balance) := by bv_omega
      cases hc : Contract.coin n
      · have nc := (not_coin_iff ht).mpr hc
        exact ⟨c, by simp [insert, nc], h, by simp⟩
      · have nc : ¬ (BitVec.ofNat 32 n ≠ 5#32 ∧ BitVec.ofNat 32 n ≠ 10#32 ∧ BitVec.ofNat 32 n ≠ 25#32 ∧
            BitVec.ofNat 32 n ≠ 100#32) := fun x => by simp [(not_coin_iff ht).mp x] at hc
        refine ⟨⟨c.balance + BitVec.ofNat 32 n⟩, by simp [insert, nc, hgt, hf], by bv_omega, ?_⟩
        simp [hf]; bv_omega
    · have hgt : BitVec.ofNat 32 n > 1000#32 - c.balance := by bv_omega
      refine ⟨c, ?_, h, by simp [hf]⟩
      by_cases nc : (BitVec.ofNat 32 n ≠ 5#32 ∧ BitVec.ofNat 32 n ≠ 10#32 ∧ BitVec.ofNat 32 n ≠ 25#32 ∧
          BitVec.ofNat 32 n ≠ 100#32) <;> simp [insert, nc, hgt, hf]
  pay c b n h hb ht := by
    simp [abi] at hb; subst hb
    simp only [abi, Inv, Contract.Takes] at h ht ⊢
    by_cases hp : n ≤ c.balance.toNat
    · have hgt : ¬ (BitVec.ofNat 32 n > c.balance) := by bv_omega
      refine ⟨⟨0#32⟩, ?_, by bv_omega, by simp [hp]⟩
      simp [pay, hgt, hp]; bv_omega
    · have hgt : BitVec.ofNat 32 n > c.balance := by bv_omega
      exact ⟨c, by simp [pay, hgt, hp], h, by simp [hp]⟩
  refund c b h hb := by
    simp [abi] at hb; subst hb
    exact ⟨⟨0#32⟩, by simp [abi, refund], by simp [abi, Inv], by simp [abi]⟩

end Cpp
