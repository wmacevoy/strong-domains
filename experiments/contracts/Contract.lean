/-!
# Credit's contract, over an abstract interface

What a user of Credit may know, and nothing else: its ABI as operations on a state nobody outside
sees (`S`), and the laws those operations keep. No model is named here. An implementation, in any
language, is a `CreditABI S` for its own `S` with a proof of `CreditLaws` of it; a user is proved
from `CreditLaws` alone (`User.lean`), so any two implementations are interchangeable to it.

- Every operation may fail (`none`): the language's own failure, whatever that is: a memory error
  (C++), an exception (Kotlin, Python), an integer no longer exact (JavaScript). The laws say it
  does not, from any state the invariant allows.
- The numbers are mathematical (`Nat`). What a machine number means is the implementation's to say.
- A query (`balance`) gives no state back, so it changes none: what `const` says in C++, said by
  the signature, in every language.
- The invariant (`inv`) is the implementation's, and opaque here: a user carries it, never opens it.
-/
namespace Contract

/-- The numbers every implementation must take: a signed 32-bit int, a C++ `uint32_t`, a
    JavaScript safe integer and a Python `int` all hold every one of them. An implementation may
    take more; a user generic over implementations passes only these. -/
def Takes (n : Nat) : Prop := n < 2 ^ 31

/-- The coins the machine takes. -/
def coin (n : Nat) : Bool := n == 5 || n == 10 || n == 25 || n == 100

theorem coin_iff (n : Nat) : coin n = true ↔ (n = 5 ∨ n = 10 ∨ n = 25 ∨ n = 100) := by
  simp [coin]; omega

structure CreditABI (S : Type) where
  new : Option S
  inv : S → Prop
  balance : S → Option Nat
  insert : S → Nat → Option (S × Bool)
  pay : S → Nat → Option (S × Nat)
  refund : S → Option (S × Nat)

/-- What every Credit keeps, in any language. -/
structure CreditLaws {S : Type} (A : CreditABI S) : Prop where
  new : ∃ c, A.new = some c ∧ A.inv c ∧ A.balance c = some 0
  balance : ∀ c, A.inv c → ∃ b, A.balance c = some b ∧ b ≤ 1000
  /-- A coin is taken while the balance stays at most 1000; anything else comes back. -/
  insert : ∀ c b cents, A.inv c → A.balance c = some b → Takes cents →
    ∃ c', A.insert c cents = some (c', coin cents && decide (cents ≤ 1000 - b)) ∧ A.inv c' ∧
      A.balance c' = some (if coin cents && decide (cents ≤ 1000 - b) then b + cents else b)
  /-- A price covered is paid: the rest comes back as change, and nothing is left. -/
  pay : ∀ c b price, A.inv c → A.balance c = some b → Takes price →
    ∃ c', A.pay c price = some (c', if price ≤ b then b - price else 0) ∧ A.inv c' ∧
      A.balance c' = some (if price ≤ b then 0 else b)
  /-- Everything put in, given back. -/
  refund : ∀ c b, A.inv c → A.balance c = some b →
    ∃ c', A.refund c = some (c', b) ∧ A.inv c' ∧ A.balance c' = some 0

end Contract
