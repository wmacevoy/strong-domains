import User
import Cpp
import Kotlin
import Python
import JS
import Jump

/-!
# One user, four implementations

`User.buyWith_change` was proved once, from `CreditLaws` alone. Each language's Credit is an
instance of it with nothing proved again: they are interchangeable to the user.
-/

theorem cpp_change (coins : List Nat) (price : Nat) (hc : ∀ x ∈ coins, Contract.coin x = true)
    (hs : coins.sum ≤ 1000) (hp : price ≤ coins.sum) :
    User.buyWith Cpp.abi coins price = some (coins.sum - price) :=
  User.buyWith_change Cpp.abi Cpp.laws coins price hc hs hp

theorem kotlin_change (coins : List Nat) (price : Nat) (hc : ∀ x ∈ coins, Contract.coin x = true)
    (hs : coins.sum ≤ 1000) (hp : price ≤ coins.sum) :
    User.buyWith Kotlin.abi coins price = some (coins.sum - price) :=
  User.buyWith_change Kotlin.abi Kotlin.laws coins price hc hs hp

theorem python_change (coins : List Nat) (price : Nat) (hc : ∀ x ∈ coins, Contract.coin x = true)
    (hs : coins.sum ≤ 1000) (hp : price ≤ coins.sum) :
    User.buyWith Python.abi coins price = some (coins.sum - price) :=
  User.buyWith_change Python.abi Python.laws coins price hc hs hp

theorem js_change (coins : List Nat) (price : Nat) (hc : ∀ x ∈ coins, Contract.coin x = true)
    (hs : coins.sum ≤ 1000) (hp : price ≤ coins.sum) :
    User.buyWith JS.abi coins price = some (coins.sum - price) :=
  User.buyWith_change JS.abi JS.laws coins price hc hs hp

/-- And the models run: a quarter, a dollar and a quarter, for a price of 1.25. -/
example : User.buyWith Cpp.abi [25, 100, 25] 125 = some 25 := by decide
example : User.buyWith Kotlin.abi [25, 100, 25] 125 = some 25 := by decide
example : User.buyWith Python.abi [25, 100, 25] 125 = some 25 := by decide
example : User.buyWith JS.abi [25, 100, 25] 125 = some 25 := by decide

#print axioms cpp_change
#print axioms kotlin_change
#print axioms python_change
#print axioms js_change
#print axioms Jump.jump
