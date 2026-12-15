import Network
open Network

/-! A toy exchange, by hand, to see what proving against the network costs. The key is `secret 0`,
shared at the start. The sender seals what its user gives it under the key, with its count as the
nonce, and sends the count beside it. The receiver opens a term sealed under the key whose nonce is
the count beside it, and is not behind the last it accepted, and keeps (count, plaintext). -/

def K : Term := .secret 0

def sender : End Nat where
  start := some 0
  receive _ _ _ := none
  act c i := some (c + 1, [.pair (.pub c) (.seal K (.pub c) (.secret (i + 1)))])

structure Rx where
  next : Nat
  got : List (Nat × Term)

def receiver : End Rx where
  start := some ⟨0, []⟩
  receive r _ t := match t with
    | .pair (.pub n) (.seal (.secret 0) (.pub m) p) =>
        if n = m ∧ r.next ≤ n then some (⟨n + 1, (n, p) :: r.got⟩, []) else none
    | _ => none
  act _ _ := none

/-- Nothing of ours, plain. A term sealed under the key may hold anything; its nonce is plain. -/
def ok : Term → Prop
  | .pub _ => True
  | .secret _ => False
  | .pair a b => ok a ∧ ok b
  | .seal k n p => ok n ∧ ((ok k ∧ ok p) ∨ k = K)

/-- Every term sealed under the key, anywhere in a term, is one the sender sent. -/
def mine (seen : List Term) : Term → Prop
  | .pub _ => True
  | .secret _ => True
  | .pair a b => mine seen a ∧ mine seen b
  | .seal k n p => (k = K → ∃ c i, n = .pub c ∧ p = .secret (i + 1) ∧
        Term.pair (.pub c) (.seal K (.pub c) p) ∈ seen) ∧ mine seen k ∧ mine seen n ∧ mine seen p

def sent (c : Nat) (p : Term) : Term := .pair (.pub c) (.seal K (.pub c) p)

/-- What the network has: only what the sender sent, each count below the sender's, once. -/
def Held (a : Nat) (seen : List Term) : Prop :=
  (∀ t ∈ seen, ∃ c i, c < a ∧ t = sent c (.secret (i + 1))) ∧
  (∀ c p q, sent c p ∈ seen → sent c q ∈ seen → p = q)

theorem known (hi : Held a seen) (h : Knows seen t) : ok t ∧ mine seen t := by
  induction h with
  | sent m =>
    obtain ⟨c, i, -, rfl⟩ := hi.1 _ m
    refine ⟨by simp [ok, sent], ?_⟩
    simp only [mine, sent]
    exact ⟨trivial, fun _ => ⟨c, i, rfl, rfl, m⟩, trivial, trivial, trivial⟩
  | pub => exact ⟨trivial, trivial⟩
  | pair _ _ ia ib => exact ⟨⟨ia.1, ib.1⟩, ⟨ia.2, ib.2⟩⟩
  | fst _ ih => exact ⟨ih.1.1, ih.2.1⟩
  | snd _ ih => exact ⟨ih.1.2, ih.2.2⟩
  | @make k n p _ _ _ ik inn ip =>
    have hk : k ≠ K := by rintro rfl; simp [ok, K] at ik
    exact ⟨⟨inn.1, .inl ⟨ik.1, ip.1⟩⟩, ⟨fun e => absurd e hk, ik.2, inn.2, ip.2⟩⟩
  | @opened k n p _ _ is ik =>
    refine ⟨?_, is.2.2.2.2⟩
    rcases is.1.2 with h | h
    · exact h.2
    · subst h; simp [ok, K] at ik
  | nonce _ is => exact ⟨is.1.1, is.2.2.2.1⟩
  | @twice k n p q _ _ ne ip iq =>
    by_cases e : k = K
    · obtain ⟨c, i, rfl, rfl, mp⟩ := ip.2.1 e
      obtain ⟨c', i', hc, rfl, mq⟩ := iq.2.1 e
      cases hc
      exact absurd (hi.2 c _ _ mp mq) ne
    · rcases ip.1.2 with h | h
      · exact ⟨h.1, ip.2.2.1⟩
      · exact absurd h e

/-- What holds of every world a run reaches: the invariant, and the receiver's keeping. -/
def good_world (w : World Nat Rx) : Prop :=
  Held w.a w.seen ∧
  (∀ n p, (n, p) ∈ w.b.got → sent n p ∈ w.seen) ∧
  (∀ n p, (n, p) ∈ w.b.got → n < w.b.next) ∧
  w.b.got.Pairwise (fun x y => y.1 < x.1)

theorem good (h : Reach sender receiver w) : good_world w := by
  induction h with
  | start ha hb =>
    simp only [sender, receiver, Option.some.injEq] at ha hb
    subst ha hb
    simp [good_world, Held]
  | to_a _ _ hr => simp [sender] at hr
  | b_acts _ hr => simp [receiver] at hr
  | @a_acts w i a' out _ hr ih =>
    simp only [sender, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨⟨hs, hu⟩, hg, hn, hp⟩ := ih
    refine ⟨⟨?_, ?_⟩, ?_, hn, hp⟩
    · intro t ht
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨w.a, i, by dsimp only; omega, rfl⟩
      · obtain ⟨c, j, hc, rfl⟩ := hs t ht
        exact ⟨c, j, by dsimp only; omega, rfl⟩
    · intro c p q mp mq
      simp only [List.cons_append, List.nil_append, List.mem_cons] at mp mq
      have below : ∀ r, sent c r ∈ w.seen → c < w.a := fun r m => by
        obtain ⟨c', j, hc, e⟩ := hs _ m
        simp [sent] at e; omega
      rcases mp with e | mp <;> rcases mq with e' | mq
      · simp [sent] at e e'; rw [e.2, e'.2]
      · simp [sent] at e; have := below _ mq; omega
      · simp [sent] at e'; have := below _ mp; omega
      · exact hu c p q mp mq
    · intro n p m
      exact List.mem_cons_of_mem _ (hg n p m)
  | @to_b w t x b' out _ hk hr ih =>
    obtain ⟨hi, hg, hn, hp⟩ := ih
    have hm := (known hi hk).2
    simp only [receiver] at hr
    split at hr
    · rename_i n m p
      split at hr
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨rfl, hle⟩ := hc
        simp only [List.nil_append]
        refine ⟨hi, ?_, ?_, ?_⟩
        · intro n' p' h'
          simp only [List.mem_cons, Prod.mk.injEq] at h'
          rcases h' with ⟨rfl, rfl⟩ | h'
          · obtain ⟨c, i, hc, rfl, mm⟩ := hm.2.1 rfl
            cases hc; exact mm
          · exact hg n' p' h'
        · intro n' p' h'
          simp only [List.mem_cons, Prod.mk.injEq] at h'
          dsimp only
          rcases h' with ⟨rfl, rfl⟩ | h'
          · omega
          · have := hn n' p' h'; omega
        · refine List.Pairwise.cons ?_ hp
          intro y hy
          have := hn y.1 y.2 hy; omega
      · simp at hr
    · simp at hr

/-- The key is never the network's. -/
theorem key_secret (h : Reach sender receiver w) : ¬ Knows w.seen K :=
  fun k => (known (good h).1 k).1

/-- No plaintext the sender was given is ever the network's. -/
theorem plaintext_secret (h : Reach sender receiver w) (i : Nat) :
    ¬ Knows w.seen (.secret (i + 1)) :=
  fun k => (known (good h).1 k).1

/-- The receiver keeps only what the sender sealed. -/
theorem only_sealed (h : Reach sender receiver w) :
    ∀ n p, (n, p) ∈ w.b.got → sent n p ∈ w.seen :=
  (good h).2.1

/-- No count is kept twice: a term sent again changes nothing kept. -/
theorem once (h : Reach sender receiver w) : w.b.got.Pairwise (fun x y => y.1 < x.1) :=
  (good h).2.2.2

/-- No key and nonce seal two terms. -/
theorem no_nonce_twice (h : Reach sender receiver w) :
    ∀ c p q, sent c p ∈ w.seen → sent c q ∈ w.seen → p = q :=
  (good h).1.2

/-- And it runs: honestly, the receiver keeps something. -/
theorem runs : ∃ w, Honest sender receiver w ∧ w.b.got ≠ [] := by
  have h1 : Honest sender receiver
      { a := 1, b := ⟨0, []⟩, seen := [sent 0 (.secret 1)], given_a := [.secret 1] } := by
    have := Honest.a_acts (ea := sender) (eb := receiver) (i := 0) (a' := 1)
      (out := [sent 0 (.secret 1)]) (.start rfl rfl) rfl
    simpa [receiver, «given»] using this
  refine ⟨_, .to_b (t := sent 0 (.secret 1)) (x := 0) h1 (by simp) rfl, by simp⟩
