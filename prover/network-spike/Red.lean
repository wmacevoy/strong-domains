import Toy
open Network

/-! Red cases: each a fault in the toy, and the attack on it, proved: a run where the claim fails. -/

/-- The sender forgets to count: two terms sealed under one key and nonce. The network learns the key. -/
def forgetful : End Nat where
  start := some 0
  receive _ _ := none
  act c i := some (c, [.pair (.pub c) (.seal K (.pub c) (.secret (i + 1)))])

theorem forgetful_loses_key : ∃ w, Reach forgetful receiver w ∧ Knows w.seen K := by
  have h1 : Reach forgetful receiver ⟨0, ⟨0, []⟩, [sent 0 (.secret 1)]⟩ := by
    have := Reach.a_acts (ea := forgetful) (eb := receiver) (i := 0) (a' := 0)
      (out := [sent 0 (.secret 1)]) (.start rfl rfl) rfl
    simpa using this
  have h2 : Reach forgetful receiver ⟨0, ⟨0, []⟩, [sent 0 (.secret 2), sent 0 (.secret 1)]⟩ := by
    have := Reach.a_acts (i := 1) (a' := 0) (out := [sent 0 (.secret 2)]) h1 rfl
    simpa using this
  refine ⟨_, h2, ?_⟩
  show Knows [sent 0 (.secret 2), sent 0 (.secret 1)] K
  have s1 : Knows [sent 0 (.secret 2), sent 0 (.secret 1)] (.seal K (.pub 0) (.secret 1)) :=
    .snd (a := .pub 0) (.sent (by simp [sent]))
  have s2 : Knows [sent 0 (.secret 2), sent 0 (.secret 1)] (.seal K (.pub 0) (.secret 2)) :=
    .snd (a := .pub 0) (.sent (by simp [sent]))
  exact .twice s1 s2 (by simp)

/-- The receiver takes a plain term as well as a sealed one: the network makes one up. -/
def credulous : End Rx where
  start := some ⟨0, []⟩
  receive r t := match t with
    | .pair (.pub n) (.seal (.secret 0) (.pub m) p) =>
        if n = m ∧ r.next ≤ n then some (⟨n + 1, (n, p) :: r.got⟩, []) else none
    | .pair (.pub n) p => if r.next ≤ n then some (⟨n + 1, (n, p) :: r.got⟩, []) else none
    | _ => none
  act _ _ := none

theorem credulous_keeps_a_forgery :
    ∃ w, Reach sender credulous w ∧ ∃ n p, (n, p) ∈ w.b.got ∧ sent n p ∉ w.seen := by
  have := Reach.to_b (ea := sender) (eb := credulous) (t := .pair (.pub 0) (.pub 7))
    (b' := ⟨1, [(0, .pub 7)]⟩) (out := []) (.start rfl rfl) (.pair (.pub 0) (.pub 7)) (by simp [credulous])
  exact ⟨_, this, 0, .pub 7, by simp, by simp⟩

/-- The receiver does not look at the count: a term sent again is kept again. -/
def forgetting : End Rx where
  start := some ⟨0, []⟩
  receive r t := match t with
    | .pair (.pub n) (.seal (.secret 0) (.pub m) p) =>
        if n = m then some (⟨n + 1, (n, p) :: r.got⟩, []) else none
    | _ => none
  act _ _ := none

theorem forgetting_keeps_twice :
    ∃ w, Reach sender forgetting w ∧ ¬ w.b.got.Pairwise (fun x y => y.1 < x.1) := by
  have h1 : Reach sender forgetting ⟨1, ⟨0, []⟩, [sent 0 (.secret 1)]⟩ := by
    have := Reach.a_acts (ea := sender) (eb := forgetting) (i := 0) (a' := 1)
      (out := [sent 0 (.secret 1)]) (.start rfl rfl) rfl
    simpa using this
  have m : Knows [sent 0 (.secret 1)] (sent 0 (.secret 1)) := .sent (by simp)
  have h2 := Reach.to_b (b' := ⟨1, [(0, .secret 1)]⟩) (out := []) h1 m (by simp [forgetting, sent, K])
  have h3 := Reach.to_b (b' := ⟨1, [(0, .secret 1), (0, .secret 1)]⟩) (out := []) h2 (by simpa using m)
    (by simp [forgetting, sent, K])
  exact ⟨_, h3, by simp⟩

/-- The sender sends the key beside what it seals. -/
def careless : End Nat where
  start := some 0
  receive _ _ := none
  act c i := some (c + 1, [K, .pair (.pub c) (.seal K (.pub c) (.secret (i + 1)))])

theorem careless_loses_plaintext : ∃ w, Reach careless receiver w ∧ Knows w.seen (.secret 1) := by
  have := Reach.a_acts (ea := careless) (eb := receiver) (i := 0) (a' := 1)
      (out := [K, sent 0 (.secret 1)]) (.start rfl rfl) rfl
  refine ⟨_, this, ?_⟩
  show Knows [K, sent 0 (.secret 1)] (.secret 1)
  exact .opened (k := K) (n := .pub 0) (.snd (a := .pub 0) (.sent (by simp [sent]))) (.sent (by simp))
