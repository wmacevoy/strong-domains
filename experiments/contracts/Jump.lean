/-!
# A language jump: C++ Credit's claims, and a Kotlin caller's

Claims are written in the domain's own language, for its authors. Credit is written in C++, so its
claims speak `uint32_t`: unsigned, and nothing below zero. A Kotlin caller over it (JNI, or the
JVM's foreign-function API) writes its claims in Kotlin: `Int`, signed, where `-5` is a value.
The jump hands Kotlin's `Int` to C++ as its 32 bits. That the two sets of claims say the same is
not given; it is proved here (`jump`), both ways.

Nothing here is a model of either language: each side is an abstract interface and its laws, as
each side's claims would generate them.
-/
namespace Jump

/-! ## The domain's claims, in C++'s terms -/

structure CppABI (S : Type) where
  new : Option S
  inv : S → Prop
  balance : S → Option (BitVec 32)
  insert : S → BitVec 32 → Option (S × Bool)
  pay : S → BitVec 32 → Option (S × BitVec 32)
  refund : S → Option (S × BitVec 32)

def coin32 (x : BitVec 32) : Bool := x == 5#32 || x == 10#32 || x == 25#32 || x == 100#32

structure CppLaws {S : Type} (A : CppABI S) : Prop where
  new : ∃ c, A.new = some c ∧ A.inv c ∧ A.balance c = some 0#32
  balance : ∀ c, A.inv c → ∃ b, A.balance c = some b ∧ b ≤ 1000#32
  insert : ∀ c b x, A.inv c → A.balance c = some b →
    ∃ c', A.insert c x = some (c', coin32 x && decide (x ≤ 1000#32 - b)) ∧ A.inv c' ∧
      A.balance c' = some (if coin32 x && decide (x ≤ 1000#32 - b) then b + x else b)
  pay : ∀ c b x, A.inv c → A.balance c = some b →
    ∃ c', A.pay c x = some (c', if x ≤ b then b - x else 0#32) ∧ A.inv c' ∧
      A.balance c' = some (if x ≤ b then 0#32 else b)
  refund : ∀ c b, A.inv c → A.balance c = some b →
    ∃ c', A.refund c = some (c', b) ∧ A.inv c' ∧ A.balance c' = some 0#32

/-! ## The same claims, in the Kotlin caller's terms -/

/-- A Kotlin `Int`. -/
def KInt (n : Int) : Prop := -2 ^ 31 ≤ n ∧ n < 2 ^ 31

structure KtABI (S : Type) where
  new : Option S
  inv : S → Prop
  balance : S → Option Int
  insert : S → Int → Option (S × Bool)
  pay : S → Int → Option (S × Int)
  refund : S → Option (S × Int)

def coin (n : Int) : Bool := n == 5 || n == 10 || n == 25 || n == 100

structure KtLaws {S : Type} (A : KtABI S) : Prop where
  new : ∃ c, A.new = some c ∧ A.inv c ∧ A.balance c = some 0
  balance : ∀ c, A.inv c → ∃ b, A.balance c = some b ∧ 0 ≤ b ∧ b ≤ 1000
  insert : ∀ c b n, A.inv c → A.balance c = some b → KInt n →
    ∃ c', A.insert c n = some (c', coin n && decide (n ≤ 1000 - b)) ∧ A.inv c' ∧
      A.balance c' = some (if coin n && decide (n ≤ 1000 - b) then b + n else b)
  /-- A negative price is never paid: Kotlin's caller can say one, so its claims must say this. -/
  pay : ∀ c b n, A.inv c → A.balance c = some b → KInt n →
    ∃ c', A.pay c n = some (c', if 0 ≤ n ∧ n ≤ b then b - n else 0) ∧ A.inv c' ∧
      A.balance c' = some (if 0 ≤ n ∧ n ≤ b then 0 else b)
  refund : ∀ c b, A.inv c → A.balance c = some b →
    ∃ c', A.refund c = some (c', b) ∧ A.inv c' ∧ A.balance c' = some 0

/-! ## The jump -/

/-- A Kotlin `Int` handed to C++ as a `uint32_t`: its bits. -/
def bits (n : Int) : BitVec 32 := BitVec.ofInt 32 n

/-- A C++ `uint32_t` handed back to Kotlin, where every one this domain gives is at most 1000. -/
def back (x : BitVec 32) : Int := x.toNat

def bridge {S : Type} (A : CppABI S) : KtABI S where
  new := A.new
  inv := A.inv
  balance c := (A.balance c).map back
  insert c n := A.insert c (bits n)
  pay c n := (A.pay c (bits n)).map fun r => (r.1, back r.2)
  refund c := (A.refund c).map fun r => (r.1, back r.2)

/-! ## How numbers cross -/

theorem toNat_bits (n : Int) (h : KInt n) :
    ((bits n).toNat : Int) = if 0 ≤ n then n else n + 2 ^ 32 := by
  unfold KInt at h
  simp only [bits, BitVec.toNat_ofInt]
  split <;> omega

theorem kint_toInt (x : BitVec 32) : KInt x.toInt := by
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x); simp [KInt] at *; omega

theorem coin_bits (n : Int) (h : KInt n) : coin32 (bits n) = coin n := by
  have t := toNat_bits n h
  unfold KInt at h
  simp only [coin32, coin]
  have e : ∀ k : Nat, k < 2 ^ 31 → (bits n == BitVec.ofNat 32 k) = (n == (k : Int)) := by
    intro k hk
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    constructor <;> intro e' <;> split at t <;> omega
  rw [e 5 (by omega), e 10 (by omega), e 25 (by omega), e 100 (by omega)]
  rfl

theorem coin_pos {n : Int} (h : coin n = true) : 0 < n ∧ n ≤ 100 := by
  simp [coin] at h; omega

theorem le_bits (n : Int) (h : KInt n) (b : BitVec 32) (hb : b ≤ 1000#32) :
    (bits n ≤ b) ↔ (0 ≤ n ∧ n ≤ back b) := by
  have t := toNat_bits n h
  unfold KInt at h
  simp only [back, BitVec.le_def]
  have : b.toNat ≤ 1000 := by bv_omega
  split at t <;> omega

/-- The two claims' condition for a coin taken is one condition. -/
theorem taken (n : Int) (h : KInt n) (b : BitVec 32) (hb : b ≤ 1000#32) :
    (coin32 (bits n) && decide (bits n ≤ 1000#32 - b)) = (coin n && decide (n ≤ 1000 - back b)) := by
  rw [coin_bits n h]
  cases hc : coin n
  · rfl
  · have p := coin_pos hc
    have t := toNat_bits n h
    rw [ite_eq_left (by omega)] at t
    have h1000 : (1000#32).toNat = 1000 := rfl
    simp only [Bool.true_and]
    apply decide_eq_decide.mpr
    rw [BitVec.le_def, BitVec.toNat_sub_of_le hb, h1000]
    simp only [back]
    omega

theorem back_add (n : Int) (h : KInt n) (b : BitVec 32) (hb : b ≤ 1000#32) (hc : coin n = true)
    (hf : n ≤ 1000 - back b) : back (b + bits n) = back b + n := by
  have p := coin_pos hc
  have t := toNat_bits n h
  rw [ite_eq_left (by omega)] at t
  simp only [back] at *
  rw [BitVec.toNat_add]
  have : b.toNat ≤ 1000 := by bv_omega
  omega

theorem back_sub (n : Int) (h : KInt n) (b : BitVec 32) (hn : 0 ≤ n ∧ n ≤ back b) :
    back (b - bits n) = back b - n := by
  have t := toNat_bits n h
  rw [ite_eq_left hn.1] at t
  simp only [back] at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

theorem back_inj {x y : BitVec 32} (e : back x = back y) : x = y := by
  simp only [back] at e; exact BitVec.toNat_inj.mp (by omega)

theorem map_back {o : Option (BitVec 32)} {k : Int} :
    o.map back = some k ↔ ∃ y, o = some y ∧ back y = k := by
  cases o <;> simp

/-! ## The jump: the domain's claims and the caller's say the same -/

theorem to_kotlin {S : Type} (A : CppABI S) (h : CppLaws A) : KtLaws (bridge A) where
  new := by
    obtain ⟨c, e, i, b⟩ := h.new
    exact ⟨c, e, i, by simp [bridge, b, back]⟩
  balance c i := by
    obtain ⟨b, e, le⟩ := h.balance c i
    exact ⟨back b, by simp [bridge, e], by simp [back], by simp only [back]; bv_omega⟩
  insert c b n i hb hn := by
    obtain ⟨b32, e, le⟩ := h.balance c i
    simp only [bridge, e, Option.map_some, Option.some.injEq] at hb; subst hb
    obtain ⟨c', e1, i1, e2⟩ := h.insert c b32 (bits n) i e
    rw [taken n hn b32 le] at e1 e2
    refine ⟨c', e1, i1, ?_⟩
    simp only [bridge, e2, Option.map_some]
    by_cases hC : (coin n && decide (n ≤ 1000 - back b32)) = true
    · rw [ite_eq_left hC, ite_eq_left hC]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
      rw [back_add n hn b32 le hC.1 hC.2]
    · rw [ite_eq_right hC, ite_eq_right hC]
  pay c b n i hb hn := by
    obtain ⟨b32, e, le⟩ := h.balance c i
    simp only [bridge, e, Option.map_some, Option.some.injEq] at hb; subst hb
    obtain ⟨c', e1, i1, e2⟩ := h.pay c b32 (bits n) i e
    have hl := le_bits n hn b32 le
    refine ⟨c', ?_, i1, ?_⟩
    · simp only [bridge, e1, Option.map_some]
      by_cases hp : 0 ≤ n ∧ n ≤ back b32
      · rw [ite_eq_left (hl.mpr hp), ite_eq_left hp, back_sub n hn b32 hp]
      · rw [ite_eq_right (fun x => hp (hl.mp x)), ite_eq_right hp]; rfl
    · simp only [bridge, e2, Option.map_some]
      by_cases hp : 0 ≤ n ∧ n ≤ back b32
      · rw [ite_eq_left (hl.mpr hp), ite_eq_left hp]; rfl
      · rw [ite_eq_right (fun x => hp (hl.mp x)), ite_eq_right hp]
  refund c b i hb := by
    obtain ⟨b32, e, le⟩ := h.balance c i
    simp only [bridge, e, Option.map_some, Option.some.injEq] at hb; subst hb
    obtain ⟨c', e1, i1, e2⟩ := h.refund c b32 i e
    exact ⟨c', by simp [bridge, e1], i1, by simp [bridge, e2, back]⟩

theorem to_cpp {S : Type} (A : CppABI S) (k : KtLaws (bridge A)) : CppLaws A := by
  have bal : ∀ c, A.inv c → ∃ b, A.balance c = some b ∧ b ≤ 1000#32 := by
    intro c i
    obtain ⟨b, e, lo, hi⟩ := k.balance c i
    obtain ⟨y, ey, by'⟩ := map_back.mp e
    exact ⟨y, ey, by simp only [back] at by'; bv_omega⟩
  refine ⟨?_, bal, ?_, ?_, ?_⟩
  · obtain ⟨c, e, i, b⟩ := k.new
    obtain ⟨y, ey, by'⟩ := map_back.mp b
    have hy : y = 0#32 := back_inj (by simpa [back] using by')
    exact ⟨c, e, i, by rw [ey, hy]⟩
  · intro c b x i hb
    obtain ⟨b', eb', hle⟩ := bal c i
    rw [hb, Option.some.injEq] at eb'; subst eb'
    have hn := kint_toInt x
    have hx : bits x.toInt = x := BitVec.ofInt_toInt
    have tk := taken x.toInt hn b hle; rw [hx] at tk
    obtain ⟨c', e1, i1, e2⟩ := k.insert c (back b) x.toInt i (by simp [bridge, hb]) hn
    simp only [bridge, hx] at e1 e2
    rw [← tk] at e1 e2
    refine ⟨c', e1, i1, ?_⟩
    obtain ⟨y, ey, by'⟩ := map_back.mp e2
    rw [ey]; congr 1; apply back_inj; rw [by']
    by_cases hC : (coin32 x && decide (x ≤ 1000#32 - b)) = true
    · rw [ite_eq_left hC, ite_eq_left hC]
      rw [tk] at hC
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
      have := back_add x.toInt hn b hle hC.1 hC.2; rw [hx] at this; exact this.symm
    · rw [ite_eq_right hC, ite_eq_right hC]
  · intro c b x i hb
    obtain ⟨b', eb', hle⟩ := bal c i
    rw [hb, Option.some.injEq] at eb'; subst eb'
    have hn := kint_toInt x
    have hx : bits x.toInt = x := BitVec.ofInt_toInt
    have hl := le_bits x.toInt hn b hle; rw [hx] at hl
    obtain ⟨c', e1, i1, e2⟩ := k.pay c (back b) x.toInt i (by simp [bridge, hb]) hn
    simp only [bridge, hx] at e1 e2
    cases ep : A.pay c x with
    | none => simp [ep] at e1
    | some r =>
      obtain ⟨r1, r2⟩ := r
      simp only [ep, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, e3⟩ := e1
      refine ⟨r1, ?_, i1, ?_⟩
      · congr 2
        apply back_inj; rw [e3]
        by_cases hp : 0 ≤ x.toInt ∧ x.toInt ≤ back b
        · rw [ite_eq_left hp, ite_eq_left (hl.mpr hp)]
          have := back_sub x.toInt hn b hp; rw [hx] at this; exact this.symm
        · rw [ite_eq_right hp, ite_eq_right (fun y => hp (hl.mp y))]; rfl
      · obtain ⟨y, ey, by'⟩ := map_back.mp e2
        rw [ey]; congr 1; apply back_inj; rw [by']
        by_cases hp : 0 ≤ x.toInt ∧ x.toInt ≤ back b
        · rw [ite_eq_left hp, ite_eq_left (hl.mpr hp)]; rfl
        · rw [ite_eq_right hp, ite_eq_right (fun y => hp (hl.mp y))]
  · intro c b i hb
    obtain ⟨c', e1, i1, e2⟩ := k.refund c (back b) i (by simp [bridge, hb])
    simp only [bridge] at e1 e2
    cases ep : A.refund c with
    | none => simp [ep] at e1
    | some r =>
      obtain ⟨r1, r2⟩ := r
      simp only [ep, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, e3⟩ := e1
      refine ⟨r1, by rw [back_inj e3], i1, ?_⟩
      obtain ⟨y, ey, by'⟩ := map_back.mp e2
      have hy : y = 0#32 := back_inj (by simpa [back] using by')
      rw [ey, hy]

/-- **The jump.** Over the bits a Kotlin `Int` is, the C++ domain's claims and the Kotlin caller's
    are the same claims: each follows from the other. -/
theorem jump {S : Type} (A : CppABI S) : CppLaws A ↔ KtLaws (bridge A) :=
  ⟨to_kotlin A, to_cpp A⟩


/-! ## Where a jump does not carry a claim over

The jump above holds because every negative `Int` becomes a `uint32_t` above 2^31, and Credit
refuses those too. It is not so for every domain. WaterTank's `fill( uint32_t ml )` fills to
2000 ml whatever it is given. The Kotlin WaterTank (`kotlin-coffee`) pours nothing for a negative
`ml`, so a Kotlin author would write that as a claim; over the C++ tank, through the same bits,
`fill(-100)` fills the tank. So that claim is false across the jump, and only a proof shows it.
-/

structure Tank where
  level : BitVec 32

/-- strong-coffee's `WaterTank::fill`, as the prover models it. -/
def cppFill (t : Tank) (ml : BitVec 32) : Tank :=
  if ml > 2000#32 - t.level then ⟨2000#32⟩ else ⟨t.level + ml⟩

/-- A Kotlin caller pours "-100 ml" into a tank holding 1000: the C++ tank is full. -/
example : (cppFill ⟨1000#32⟩ (bits (-100))).level = 2000#32 := by decide

/-- So "a negative pours nothing", a claim a Kotlin author would write, is false over the jump. -/
example : ¬ ∀ (t : Tank) (n : Int), KInt n → n < 0 → (cppFill t (bits n)).level = t.level :=
  fun h => absurd (h ⟨1000#32⟩ (-100) (by unfold KInt; omega) (by omega)) (by decide)
end Jump
