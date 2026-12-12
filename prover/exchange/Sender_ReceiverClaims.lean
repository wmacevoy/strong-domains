import Sender_ReceiverExchange
open Network Sender_Receiver

set_option linter.unusedSimpArgs false

/-! What is claimed of the exchange of Sender and Receiver (prover/sample/exchange), proved of their
models as the generator read them from the C++, against the network. -/

namespace Sender_Receiver

def K : Term := .secret 0

/-- What the sender sends for its count `c`: the count, beside `p` sealed under the key with it. -/
def sent (c : Nat) (p : Term) : Term := .pair (.pub c) (.seal K (.pub c) p)

def ok : Term → Prop
  | .pub _ => True
  | .secret _ => False
  | .pair a b => ok a ∧ ok b
  | .seal k n p => (ok k ∧ ok n ∧ ok p) ∨ k = K

def mine (seen : List Term) : Term → Prop
  | .pub _ => True
  | .secret _ => True
  | .pair a b => mine seen a ∧ mine seen b
  | .seal k n p => (k = K → ∃ c i, n = .pub c ∧ p = given i ∧ sent c p ∈ seen) ∧
      mine seen k ∧ mine seen n ∧ mine seen p

/-- What the network has: what the ends said when they had nothing to say, and what the sender sent,
each count below its own, once. -/
def Held (cnt : Nat) (seen : List Term) : Prop :=
  (∀ t ∈ seen, t = .pub 0 ∨ ∃ c i, c < cnt ∧ t = sent c (given i)) ∧
  (∀ c p q, sent c p ∈ seen → sent c q ∈ seen → p = q)

theorem known (hi : Held cnt seen) (h : Knows seen t) : ok t ∧ mine seen t := by
  induction h with
  | sent m =>
    rcases hi.1 _ m with rfl | ⟨c, i, -, rfl⟩
    · exact ⟨trivial, trivial⟩
    · refine ⟨by simp [ok, sent], ?_⟩
      simp only [mine, sent]
      exact ⟨trivial, fun _ => ⟨c, i, rfl, rfl, m⟩, trivial, trivial, trivial⟩
  | pub => exact ⟨trivial, trivial⟩
  | pair _ _ ia ib => exact ⟨⟨ia.1, ib.1⟩, ⟨ia.2, ib.2⟩⟩
  | fst _ ih => exact ⟨ih.1.1, ih.2.1⟩
  | snd _ ih => exact ⟨ih.1.2, ih.2.2⟩
  | @make k n p _ _ _ ik inn ip =>
    have hk : k ≠ K := by rintro rfl; simp [ok, K] at ik
    exact ⟨.inl ⟨ik.1, inn.1, ip.1⟩, ⟨fun e => absurd e hk, ik.2, inn.2, ip.2⟩⟩
  | @opened k n p _ _ is ik =>
    refine ⟨?_, is.2.2.2.2⟩
    rcases is.1 with h | h
    · exact h.2.2
    · subst h; simp [ok, K] at ik
  | @twice k n p q _ _ ne ip iq =>
    by_cases e : k = K
    · obtain ⟨c, i, rfl, rfl, mp⟩ := ip.2.1 e
      obtain ⟨c', i', hc, rfl, mq⟩ := iq.2.1 e
      cases hc
      exact absurd (hi.2 c _ _ mp mq) ne
    · rcases ip.1 with h | h
      · exact ⟨h.1, ip.2.2.1⟩
      · exact absurd h e

/-- What holds of every world a run reaches. -/
def good (w : World Sender Receiver) : Prop :=
  w.a.key = K ∧ w.b.key = K ∧ Held w.a.count.toNat w.seen ∧
  (w.b.kept = .pub 0 ∨ ∃ c, c < w.b.next.toNat ∧ sent c w.b.kept ∈ w.seen)

theorem step (x : BitVec 64) (h : ¬ x = -1#64) : (x + 1#64).toNat = x.toNat + 1 := by
  bv_omega

theorem held_more (hi : Held cnt seen) (h : cnt ≤ cnt') : Held cnt' seen :=
  ⟨fun t m => (hi.1 t m).imp id fun ⟨c, i, hc, e⟩ => ⟨c, i, by omega, e⟩, hi.2⟩

theorem held_pub (hi : Held cnt seen) : Held cnt (.pub 0 :: seen) := by
  refine ⟨?_, ?_⟩
  · intro t m
    simp only [List.mem_cons] at m
    rcases m with rfl | m
    · exact .inl rfl
    · exact hi.1 t m
  · intro c p q mp mq
    simp only [List.mem_cons, sent] at mp mq
    rcases mp with e | mp
    · cases e
    rcases mq with e | mq
    · cases e
    exact hi.2 c p q mp mq

theorem reached (h : Reach sender receiver w) : good w := by
  induction h with
  | start ha hb =>
    simp [sender, receiver, Sender.new, Receiver.new, Ops.key, Ops.pub, pure] at ha hb
    subst ha hb
    refine ⟨rfl, rfl, ⟨by simp, by simp⟩, .inl ?_⟩
    simp
  | @to_a w t a' out _ _ hr ih =>
    simp [sender, Sender.receive, Ops.pub] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hka, hkb, hi, hk⟩ := ih
    refine ⟨hka, hkb, held_pub hi, ?_⟩
    rcases hk with hk | ⟨c, hc, m⟩
    · exact .inl hk
    · exact .inr ⟨c, hc, List.mem_cons_of_mem _ m⟩
  | @b_acts w i b' out _ hr ih =>
    simp [receiver, Receiver.act, Ops.pub] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hka, hkb, hi, hk⟩ := ih
    refine ⟨hka, hkb, held_pub hi, ?_⟩
    rcases hk with hk | ⟨c, hc, m⟩
    · exact .inl hk
    · exact .inr ⟨c, hc, List.mem_cons_of_mem _ m⟩
  | @a_acts w i a' out _ hr ih =>
    obtain ⟨hka, hkb, hi, hk⟩ := ih
    simp only [sender, Sender.act] at hr
    by_cases hc : w.a.count = -1#64
    · simp [hc, Ops.pub] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨hka, hkb, held_pub hi, ?_⟩
      rcases hk with hk | ⟨c, hc, m⟩
      · exact .inl hk
      · exact .inr ⟨c, hc, List.mem_cons_of_mem _ m⟩
    · have hc' : ¬ w.a.count = 18446744073709551615#64 := by simpa using hc
      simp [hc', Ops.pub, Ops.pair, Ops.«seal», hka] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hs := step _ hc
      have below : ∀ r, sent w.a.count.toNat r ∉ w.seen := fun r m => by
        rcases hi.1 _ m with e | ⟨c, j, hc', e⟩
        · simp [sent] at e
        · simp [sent] at e; omega
      refine ⟨rfl, hkb, ⟨?_, ?_⟩, ?_⟩
      · intro t m
        simp only [List.cons_append, List.nil_append, List.mem_cons] at m
        rcases m with rfl | m
        · exact .inr ⟨w.a.count.toNat, i, by simp only []; omega, by simp [sent, K]⟩
        · rcases hi.1 t m with e | ⟨c, j, hc', e⟩
          · exact .inl e
          · exact .inr ⟨c, j, by simp only []; omega, e⟩
      · intro c p q mp mq
        simp only [List.cons_append, List.nil_append, List.mem_cons] at mp mq
        have fresh : ∀ r, sent c r = Term.pair (.pub w.a.count.toNat) (.seal (.secret 0) (.pub w.a.count.toNat) (given i)) →
            c = w.a.count.toNat ∧ r = given i := fun r e => by simp [sent, K] at e; exact ⟨e.1, e.2⟩
        rcases mp with e | mp <;> rcases mq with e' | mq
        · rw [(fresh _ e).2, (fresh _ e').2]
        · obtain ⟨rfl, -⟩ := fresh _ e; exact absurd mq (below _)
        · obtain ⟨rfl, -⟩ := fresh _ e'; exact absurd mp (below _)
        · exact hi.2 c p q mp mq
      · rcases hk with hk | ⟨c, hc', m⟩
        · exact .inl hk
        · exact .inr ⟨c, hc', List.mem_cons_of_mem _ m⟩
  | @to_b w t b' out _ hkn hr ih =>
    obtain ⟨hka, hkb, hi, hk⟩ := ih
    have hm := (known hi hkn).2
    simp [receiver, Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, hkb] at hr
    obtain ⟨b, o, hab, rfl, rfl⟩ := hr
    have keep : ∀ (b : Receiver), (b.kept = .pub 0 ∨ ∃ c, c < b.next.toNat ∧ sent c b.kept ∈ w.seen) →
        (b.kept = .pub 0 ∨ ∃ c, c < b.next.toNat ∧ sent c b.kept ∈ [Term.pub 0] ++ w.seen) :=
      fun b h => h.imp id fun ⟨c, hc, m⟩ => ⟨c, hc, List.mem_cons_of_mem _ m⟩
    split at hab
    · rename_i c1
      -- what passes is a count beside a term sealed under the key with it
      obtain ⟨m, p, rfl⟩ : ∃ m p, t = .pair (.pub m) (.seal K (.pub m) p) := by
        rcases c1 with ⟨c1, c2⟩
        cases t with
        | pair x y =>
          cases x <;> simp [Ops.first, Ops.is_pub] at c1
          cases y <;> simp [Ops.first, Ops.second, Ops.opens] at c2
          rename_i m k n p
          obtain ⟨rfl, rfl⟩ := c2
          exact ⟨m, p, rfl⟩
        | _ => simp [Ops.first, Ops.second, Ops.is_pub, Ops.opens] at c1 c2
      obtain ⟨c, i, hc, rfl, ms⟩ := hm.2.1 rfl
      simp only [Term.pub.injEq] at hc
      subst hc
      have hlt : m < 2 ^ 64 := by
        rcases hi.1 _ ms with e | ⟨c', j, hc', e⟩
        · simp [sent] at e
        · simp [sent] at e
          have := w.a.count.isLt
          omega
      simp only [Ops.first, Ops.second, Ops.number, Ops.opened, K, beq_self_eq_true, Bool.and_self,
        ite_true] at hab
      split at hab
      · rename_i c2
        simp at hab
        obtain ⟨rfl, rfl⟩ := hab
        refine ⟨hka, rfl, held_pub hi, .inr ⟨m, ?_, List.mem_cons_of_mem _ (by simpa [K] using ms)⟩⟩
        have e1 : (BitVec.ofNat 64 m).toNat = m := by simp; omega
        have e2 : (BitVec.ofNat 64 m) ≠ -1#64 := by
          intro h; rw [h] at c2; exact absurd c2.2 (by decide)
        rw [step _ e2, e1]; omega
      · simp at hab
        obtain ⟨rfl, rfl⟩ := hab
        exact ⟨hka, hkb, held_pub hi, keep _ hk⟩
    · simp at hab
      obtain ⟨rfl, rfl⟩ := hab
      exact ⟨hka, hkb, held_pub hi, keep _ hk⟩

/-- The key is never the network's. -/
theorem key_secret (h : Reach sender receiver w) : ¬ Knows w.seen K :=
  fun k => (known (reached h).2.2.1 k).1

/-- Nothing the sender's user gave it is ever the network's. -/
theorem given_secret (h : Reach sender receiver w) (i : Nat) : ¬ Knows w.seen (given i) :=
  fun k => (known (reached h).2.2.1 k).1

/-- The receiver keeps only what the sender sealed, under a count it has passed. -/
theorem kept_sealed (h : Reach sender receiver w) :
    w.b.kept = .pub 0 ∨ ∃ c, c < w.b.next.toNat ∧ sent c w.b.kept ∈ w.seen :=
  (reached h).2.2.2

/-- No key and nonce seal two terms. -/
theorem no_nonce_twice (h : Reach sender receiver w) :
    ∀ c p q, sent c p ∈ w.seen → sent c q ∈ w.seen → p = q :=
  (reached h).2.2.1.2

/-- A term the sender sent under a count the receiver has passed, handed to it again, changes
nothing it holds. -/
theorem sent_again (h : Reach sender receiver w) (c : Nat) (p : Term) (hc : c < w.b.next.toNat) :
    receiver.receive w.b (sent c p) = some (w.b, [.pub 0]) := by
  have hkb := (reached h).2.1
  have hlt := w.b.next.isLt
  have e1 : (BitVec.ofNat 64 c).toNat = c := by simp; omega
  have nle : ¬ w.b.next ≤ BitVec.ofNat 64 c := by
    rw [BitVec.le_def, e1]; omega
  simp [receiver, Receiver.receive, Receiver.receive.block1, hkb, sent, K, Ops.first, Ops.second,
    Ops.is_pub, Ops.opens, Ops.number, Ops.pub, nle]

/-- And it runs: honestly, the receiver keeps something the sender sealed. -/
theorem runs : ∃ w, Honest sender receiver w ∧ w.b.kept ≠ .pub 0 := by
  have h0 : Honest sender receiver ⟨⟨K, 0#64⟩, ⟨K, 0#64, .pub 0⟩, []⟩ :=
    .start (by simp [sender, Sender.new, Ops.key, K, pure]) (by simp [receiver, Receiver.new, Ops.key, Ops.pub, K, pure])
  have h1 : Honest sender receiver ⟨⟨K, 1#64⟩, ⟨K, 0#64, .pub 0⟩, [sent 0 (given 0)]⟩ := by
    have := Honest.a_acts (i := 0) (a' := ⟨K, 1#64⟩) (out := [sent 0 (given 0)]) h0
      (by simp [sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», sent, K])
    simpa using this
  have h2 := Honest.to_b (t := sent 0 (given 0)) (b' := ⟨K, 1#64, given 0⟩) (out := [.pub 0]) h1 (by simp)
    (by simp [receiver, Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, sent, K,
      Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub])
  exact ⟨_, h2, by simp [given]⟩

end Sender_Receiver
