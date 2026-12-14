import Sender_ReceiverClaimsOwed
open Network Sender_Receiver

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/-! The proof of what claims/Sender_Receiver.claims.cpp claims of the exchange of Sender and
Receiver (sample/exchange), as the generator read them, against the network. Trusted for nothing:
the audit asks that `Sender_ReceiverClaims.Proof.owed` proves the generated statement, with Lean's
axioms only. -/

namespace Sender_ReceiverClaims.Proof
def K : Term := .secret 0

/-- What an end sends when it has nothing to say: a count of 0 beside nothing. -/
def Q : Term := .pair (.pub 0) (.pub 0)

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
  (∀ t ∈ seen, t = Q ∨ ∃ c i, c < cnt ∧ t = sent c (given i)) ∧
  (∀ c p q, sent c p ∈ seen → sent c q ∈ seen → p = q)

theorem known (hi : Held cnt seen) (h : Knows seen t) : ok t ∧ mine seen t := by
  induction h with
  | sent m =>
    rcases hi.1 _ m with rfl | ⟨c, i, -, rfl⟩
    · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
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

theorem step (x : BitVec 64) (h : ¬ x = -1#64) : (x + 1#64).toNat = x.toNat + 1 := by
  bv_omega

theorem held_more (hi : Held cnt seen) (h : cnt ≤ cnt') : Held cnt' seen :=
  ⟨fun t m => (hi.1 t m).imp id fun ⟨c, i, hc, e⟩ => ⟨c, i, by omega, e⟩, hi.2⟩

theorem held_pub (hi : Held cnt seen) : Held cnt (Q :: seen) := by
  refine ⟨?_, ?_⟩
  · intro t m
    simp only [List.mem_cons] at m
    rcases m with rfl | m
    · exact .inl rfl
    · exact hi.1 t m
  · intro c p q mp mq
    simp only [List.mem_cons, sent, Q] at mp mq
    rcases mp with e | mp
    · simp at e
    rcases mq with e | mq
    · simp at e
    exact hi.2 c p q mp mq

/-- A term the receiver has been handed that it would not take again: no public count beside it,
or a count it has passed or the last there is, or not sealed under its key with that count. -/
def Inert (b : Receiver) (t : Term) : Prop :=
  ¬ (Ops.is_pub (Ops.first t) = true) ∨
  ¬ (b.next ≤ Ops.number (Ops.first t) ∧ Ops.number (Ops.first t) < 18446744073709551615#64) ∨
  ¬ (Ops.opens b.cipher (Ops.pub (Ops.number (Ops.first t))) (Ops.second t) = true)

theorem inert_receive (h : Inert b t) : Receiver.receive b x t = some (b, Ops.pair (Ops.pub 0#64) (Ops.pub 0#64)) := by
  unfold Inert at h
  rcases h with h | h | h
  · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, Ops.opened_in, h]
  · simp only [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, Ops.opened_in]
    by_cases hp : Ops.is_pub (Ops.first t) = true <;> simp [hp, h]
  · simp_all [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, Ops.opened_in]

theorem inert_mono (hk : b'.cipher = b.cipher) (hn : b.next ≤ b'.next) (h : Inert b t) : Inert b' t := by
  unfold Inert at *
  rw [hk]
  rcases h with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    rintro ⟨h1, h2⟩
    exact h ⟨BitVec.le_trans hn h1, h2⟩
  · exact Or.inr (Or.inr h)

/-- One step of the receiver: it sends nothing, keeps its key, never moves its count back, would
not take the same term again, and either changes nothing or took a count it had not passed. -/
theorem receive_step (h : Receiver.receive b x t = some (b', o)) :
    o = Ops.pair (Ops.pub 0#64) (Ops.pub 0#64) ∧ b'.cipher = b.cipher ∧ b.next ≤ b'.next ∧ Inert b' t ∧
    (b' = b ∨ (Ops.is_pub (Ops.first t) = true ∧
      Ops.opens b.cipher (Ops.pub (Ops.number (Ops.first t))) (Ops.second t) = true ∧
      b'.kept = Ops.opened b.cipher (Ops.pub (Ops.number (Ops.first t))) (Ops.second t) ∧
      b'.next = Ops.number (Ops.first t) + 1#64 ∧ b.next ≤ Ops.number (Ops.first t) ∧
      Ops.number (Ops.first t) < 18446744073709551615#64)) := by
  have hneg : (-1#64 : BitVec 64) = 18446744073709551615#64 := by decide
  unfold Receiver.receive Receiver.receive.block1 Receiver.receive.block2 Receiver.receive.block3 at h
  by_cases hp : Ops.is_pub (Ops.first t) = true
  · by_cases hr : b.next ≤ Ops.number (Ops.first t) ∧ Ops.number (Ops.first t) < -1#64
    · have hn : Ops.number (Ops.first t) < 18446744073709551615#64 := by
        rw [← hneg]; exact hr.2
      by_cases ho : Ops.opens b.cipher (Ops.pub (Ops.number (Ops.first t))) (Ops.second t) = true
      · simp [hp, hr, ho, hn, Ops.opened_in, hneg] at h
        obtain ⟨rfl, rfl⟩ := h
        have hle : b.next ≤ Ops.number (Ops.first t) + 1#64 := by
          have := hr.1; bv_omega
        refine ⟨rfl, rfl, hle, ?_, Or.inr ⟨hp, ho, rfl, rfl, hr.1, hn⟩⟩
        unfold Inert
        refine Or.inr (Or.inl (fun hc => ?_))
        have h1 : Ops.number (Ops.first t) + 1#64 ≤ Ops.number (Ops.first t) := hc.1
        bv_omega
      · simp [hp, hr, ho, hn, Ops.opened_in, hneg] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, rfl, by bv_omega, ?_, Or.inl rfl⟩
        unfold Inert
        exact Or.inr (Or.inr ho)
    · have hr' : ¬ (b.next ≤ Ops.number (Ops.first t) ∧ Ops.number (Ops.first t) < 18446744073709551615#64) := by
        rw [← hneg]; exact hr
      simp [hp, hr'] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, by bv_omega, ?_, Or.inl rfl⟩
      unfold Inert
      refine Or.inr (Or.inl (fun hc => hr ⟨hc.1, ?_⟩))
      rw [hneg]; exact hc.2
  · simp [hp] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, by bv_omega, ?_, Or.inl rfl⟩
    unfold Inert
    exact Or.inl hp

/-- What the receiver takes, of what the network can make, is a count beside a term the sender
sealed under the key with that count: it opens to what the sender's user gave it. -/
theorem taken (hi : Held cnt seen) (hcnt : cnt ≤ 2 ^ 64) (hm : mine seen t)
    (c1 : Ops.is_pub (Ops.first t) = true)
    (c2 : Ops.opens K (Ops.pub (Ops.number (Ops.first t))) (Ops.second t) = true) :
    ∃ c i, c < 2 ^ 64 ∧ sent c (given i) ∈ seen ∧ Ops.number (Ops.first t) = BitVec.ofNat 64 c ∧
      Ops.opened K (Ops.pub (Ops.number (Ops.first t))) (Ops.second t) = given i := by
  cases t with
  | pub n => simp [Ops.second, Ops.opens] at c2
  | secret n => simp [Ops.first, Ops.is_pub] at c1
  | «seal» k n p => simp [Ops.first, Ops.is_pub] at c1
  | pair x y =>
    cases x with
    | pub m =>
      cases y with
      | pub n => simp [Ops.second, Ops.opens] at c2
      | secret n => simp [Ops.second, Ops.opens] at c2
      | pair a b => simp [Ops.second, Ops.opens] at c2
      | «seal» k n p =>
        simp only [Ops.first, Ops.second, Ops.opens, Ops.number, Ops.pub, Bool.and_eq_true,
          beq_iff_eq] at c2
        obtain ⟨rfl, hn⟩ := c2
        obtain ⟨c, i, hc, hp, ms⟩ := hm.2.1 rfl
        have hcm : (BitVec.ofNat 64 m).toNat = c := Term.pub.inj (hn.symm.trans hc)
        subst hcm
        subst hp
        refine ⟨(BitVec.ofNat 64 m).toNat, i, (BitVec.ofNat 64 m).isLt, ms, ?_, ?_⟩
        · show BitVec.ofNat 64 m = BitVec.ofNat 64 (BitVec.ofNat 64 m).toNat
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        · simp [Ops.first, Ops.second, Ops.number, Ops.pub, Ops.opened, K, hn]
    | secret n => simp [Ops.first, Ops.is_pub] at c1
    | pair a b => simp [Ops.first, Ops.is_pub] at c1
    | «seal» k n p => simp [Ops.first, Ops.is_pub] at c1

/-- A count below the last, moved on by one, is past it. -/
theorem next_after (hc : c < 2 ^ 64) (hlt : BitVec.ofNat 64 c < 18446744073709551615#64) :
    c < (BitVec.ofNat 64 c + 1#64).toNat := by
  rw [BitVec.lt_def] at hlt
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at hlt ⊢
  omega

/-- What holds of every world a run reaches. -/
def good (w : World Sender Receiver) : Prop :=
  w.a.cipher = K ∧ w.b.cipher = K ∧ Held w.a.count.toNat w.seen ∧
  (w.b.kept = .pub 0 ∨ ∃ c, c < w.b.next.toNat ∧ sent c w.b.kept ∈ w.seen) ∧
  (∀ c p, sent c p ∈ w.seen → p ∈ w.given_a) ∧
  (∀ t ∈ w.handed_b, Inert w.b t)

theorem given_pub {seen given_a : List Term} (hg : ∀ c p, sent c p ∈ seen → p ∈ given_a) :
    ∀ c p, sent c p ∈ [Q] ++ seen → p ∈ given_a := by
  intro c p m
  simp only [List.cons_append, List.nil_append, List.mem_cons] at m
  rcases m with e | m
  · simp [sent, Q] at e
  · exact hg c p m

theorem kept_pub {b : Receiver} {seen : List Term} (hk : b.kept = .pub 0 ∨ ∃ c, c < b.next.toNat ∧ sent c b.kept ∈ seen) :
    b.kept = .pub 0 ∨ ∃ c, c < b.next.toNat ∧ sent c b.kept ∈ [Q] ++ seen :=
  hk.imp id fun ⟨c, hc, m⟩ => ⟨c, hc, List.mem_cons_of_mem _ m⟩

theorem reached (h : Reach sender receiver w) : good w := by
  induction h with
  | start ha hb =>
    simp [sender, receiver, Sender.new, Receiver.new, Ops.key, Ops.pub, pure] at ha hb
    subst ha hb
    refine ⟨rfl, rfl, ⟨by simp, by simp⟩, .inl ?_, by simp, by simp⟩
    simp
  | @to_a w t x a' out _ _ hr ih =>
    simp [sender, Sender.receive, Ops.pub, Ops.pair] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hka, hkb, hi, hk, hg, hin⟩ := ih
    exact ⟨hka, hkb, held_pub hi, kept_pub hk, given_pub hg, hin⟩
  | @b_acts w i b' out _ hr ih =>
    simp [receiver, Receiver.act, Ops.pub, Ops.pair] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hka, hkb, hi, hk, hg, hin⟩ := ih
    exact ⟨hka, hkb, held_pub hi, kept_pub hk, given_pub hg, hin⟩
  | @a_acts w i a' out _ hr ih =>
    obtain ⟨hka, hkb, hi, hk, hg, hin⟩ := ih
    simp only [sender, Sender.act] at hr
    by_cases hc : w.a.count = -1#64
    · simp [hc, Ops.pub, Ops.pair] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hka, hkb, held_pub hi, kept_pub hk,
        fun c p m => List.mem_cons_of_mem _ (given_pub hg c p m), hin⟩
    · have hc' : ¬ w.a.count = 18446744073709551615#64 := by simpa using hc
      simp [hc', Ops.pub, Ops.pair, Ops.«seal», hka] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hs := step _ hc
      have below : ∀ r, sent w.a.count.toNat r ∉ w.seen := fun r m => by
        rcases hi.1 _ m with e | ⟨c, j, hc', e⟩
        · simp [sent, Q] at e
        · simp [sent] at e; omega
      have fresh : ∀ c r, sent c r = Term.pair (.pub w.a.count.toNat) (.seal (.secret 0) (.pub w.a.count.toNat) (given i)) →
          c = w.a.count.toNat ∧ r = given i := fun c r e => by simp [sent, K] at e; exact ⟨e.1, e.2⟩
      refine ⟨rfl, hkb, ⟨?_, ?_⟩, ?_, ?_, hin⟩
      · intro t m
        simp only [List.cons_append, List.nil_append, List.mem_cons] at m
        rcases m with rfl | m
        · exact .inr ⟨w.a.count.toNat, i, by simp only []; omega, by simp [sent, K]⟩
        · rcases hi.1 t m with e | ⟨c, j, hc', e⟩
          · exact .inl e
          · exact .inr ⟨c, j, by simp only []; omega, e⟩
      · intro c p q mp mq
        simp only [List.cons_append, List.nil_append, List.mem_cons] at mp mq
        rcases mp with e | mp <;> rcases mq with e' | mq
        · rw [(fresh _ _ e).2, (fresh _ _ e').2]
        · obtain ⟨rfl, -⟩ := fresh _ _ e; exact absurd mq (below _)
        · obtain ⟨rfl, -⟩ := fresh _ _ e'; exact absurd mp (below _)
        · exact hi.2 c p q mp mq
      · rcases hk with hk | ⟨c, hc', m⟩
        · exact .inl hk
        · exact .inr ⟨c, hc', List.mem_cons_of_mem _ m⟩
      · intro c p m
        simp only [List.cons_append, List.nil_append, List.mem_cons] at m
        rcases m with e | m
        · rw [(fresh _ _ e).2]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hg c p m)
  | @to_b w t x b' out _ hkn hr ih =>
    obtain ⟨hka, hkb, hi, hk, hg, hin⟩ := ih
    have hm := (known hi hkn).2
    simp only [receiver, Option.map_eq_some_iff] at hr
    obtain ⟨⟨b'', o⟩, hr, e⟩ := hr
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, hkey, hle, hint, hcase⟩ := receive_step hr
    refine ⟨hka, hkey.trans hkb, held_pub hi, ?_, given_pub hg, ?_⟩
    · rcases hcase with rfl | ⟨c1, c2, hkept, hnext, hge, hlt⟩
      · exact kept_pub hk
      rw [hkb] at c2 hkept
      obtain ⟨c, i, hc, ms, hn, ho⟩ := taken hi (by have := w.a.count.isLt; omega) hm c1 c2
      rw [hkept, ho]
      refine .inr ⟨c, ?_, List.mem_cons_of_mem _ ms⟩
      rw [hnext, hn]
      rw [hn] at hlt
      exact next_after hc hlt
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hint
      · exact inert_mono hkey hle (hin x hx)

/-- The parts of what the sender sends that are sealed under the key: the one it sealed. -/
theorem part_sent (h : Part (.seal K n p) (sent c (given i))) : n = .pub c ∧ p = given i := by
  simp only [sent] at h
  cases h with
  | first h => cases h
  | second h =>
    cases h with
    | self => exact ⟨rfl, rfl⟩
    | key h => cases h
    | nonce h => cases h
    | plain h => cases h

theorem part_pub (h : Part (.seal K n p) Q) : False := by
  cases h with
  | first h => cases h
  | second h => cases h

/-! Of the datagrams (from/Sender_Receiver: `codec Head`): the codec reads back what it writes,
each end is its end of terms read through it, and an honest run of datagrams accepts. -/

/-- The 8 bytes of n, most significant first: the head `Head.set` writes for n. -/
def bytesOf (n : BitVec 64) : List (BitVec 8) :=
  [(n >>> 56).setWidth 8, (n >>> 48).setWidth 8, (n >>> 40).setWidth 8, (n >>> 32).setWidth 8,
   (n >>> 24).setWidth 8, (n >>> 16).setWidth 8, (n >>> 8).setWidth 8, n.setWidth 8]

theorem decode_bytesOf (n : BitVec 64) : decode (bytesOf n) = some n.toNat := by
  have hlen : (bytesOf n).length = 8 := rfl
  unfold decode
  rw [dite_eq_left_of_eq_true (eq_true hlen)]
  simp only [Head.new, Head.load, Head.number, Prooc.Bytes.byte, bytesOf, bind, pure, Option.bind, Option.map, Option.some.injEq, Array.getD]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    Nat.zero_lt_succ, ↓reduceDIte, Array.getInternal_eq_getElem, List.getElem_toArray, List.getElem_cons_zero,
    Nat.reduceLT, List.getElem_cons_succ, Nat.lt_add_one]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
  have hx := n.isLt
  generalize n.toNat = x at *
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [-Nat.reducePow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  · simp [-Nat.reducePow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hi]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Read through the codec, the head an end writes of a number beside a body, and the body, are
that number beside the body. -/
theorem term_bytesOf (n : BitVec 64) (b : Term) : codec.term (bytesOf n, b) = .pair (.pub n.toNat) b := by
  simp [Codec.term, codec, decode_bytesOf]

/-- Of a number beside a body, an end writes the head of the number and gives back the body: read
through the codec, the term it was. -/
theorem framed (m : Nat) (hm : m < 2 ^ 64) (b : Term) :
    codec.term (bytesOf (Ops.number (Ops.first (.pair (.pub m) b))), Ops.second (.pair (.pub m) b)) = .pair (.pub m) b := by
  have h : (BitVec.ofNat 64 m).toNat = m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  simp only [Ops.number, Ops.first, Ops.second]
  rw [term_bytesOf, h]

/-- The sender, lent the blank head, writes the head of n into it, and changes nothing else. -/
theorem sender_writes (s : Sender) (n : BitVec 64) :
    ∃ b : Prooc.Bytes, Sender.write_head s n blank = some (s, (), b) ∧ b.bytes.toList = bytesOf n := by
  unfold Sender.write_head
  simp [blank, Prooc.Bytes.write, Prooc.Bytes.size, bytesOf, bind, pure, Option.bind]

/-- The receiver, lent the blank head, writes the head of n into it, and changes nothing else. -/
theorem receiver_writes (s : Receiver) (n : BitVec 64) :
    ∃ b : Prooc.Bytes, Receiver.write_head s n blank = some (s, (), b) ∧ b.bytes.toList = bytesOf n := by
  unfold Receiver.write_head
  simp [blank, Prooc.Bytes.write, Prooc.Bytes.size, bytesOf, bind, pure, Option.bind]


theorem sA_num0 : Ops.number (Ops.first (Ops.pair (Ops.pub 0#64) (Ops.pub 0#64))) = 0#64 := by
  first | rfl | decide | simp [Ops.number, Ops.first, Ops.pub]

/-- The sender, handed a datagram, takes it: it writes the head of 0 and gives back `pub 0`. -/
theorem sA_take (s : Sender) (hd : Prooc.Bytes) (body : Term) :
    ∃ b : Prooc.Bytes, b.bytes.toList = bytesOf 0#64 ∧
      Sender.take s hd body blank = some (s, Ops.pub 0#64, b) := by
  obtain ⟨b, hb, hbs⟩ := sender_writes s 0#64
  refine ⟨b, hbs, ?_⟩
  have hr : Sender.receive s body = some (s, Ops.pair (Ops.pub 0#64) (Ops.pub 0#64)) := by
    first | rfl | simp [Sender.receive]
  simp [Sender.take, hr, sA_num0, hb] <;> rfl

/-- What the sender's act gives, written as a datagram: the head of the number and the body. -/
theorem sA_send (s : Sender) (g : Term) (s' : Sender) (t : Term) (h : Sender.act s g = some (s', t)) :
    ∃ b : Prooc.Bytes, Sender.send s g blank = some (s', Ops.second t, b) ∧
      b.bytes.toList = bytesOf (Ops.number (Ops.first t)) := by
  obtain ⟨b, hb, hbs⟩ := sender_writes s' (Ops.number (Ops.first t))
  refine ⟨b, ?_, hbs⟩
  simp [Sender.send, h, hb, Option.bind]

/-- Every term the sender's act gives is a number beside a body. -/
theorem sA_form (s : Sender) (g : Term) (s' : Sender) (t : Term) (h : Sender.act s g = some (s', t)) :
    ∃ (m : Nat) (b0 : Term), m < 2 ^ 64 ∧ t = .pair (.pub m) b0 := by
  unfold Sender.act at h
  dsimp only at h
  split at h
  · simp at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨(0#64).toNat, _, BitVec.isLt _, rfl⟩
  · simp at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨_, _, BitVec.isLt _, rfl⟩

theorem sender_is : Codec.Is codec sender wireSender := by
  have hlen : ∀ bs : List (BitVec 8), codec.decode bs ≠ none → bs.length = 8 := by
    intro bs hb
    by_cases hl : bs.length = 8
    · exact hl
    · exact absurd (by simp [codec, decode, hl]) hb
  have hsome : ∀ bs : List (BitVec 8), bs.length = 8 → codec.decode bs ≠ none := by
    intro bs h
    simp [codec, decode, h, Head.new, Head.load, Head.number]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro s x d s' out hr hm
    have h8 := hlen _ hm
    obtain ⟨b, hbs, hb⟩ := sA_take s ⟨d.1.toArray, by simp [h8]⟩ d.2
    simp only [wireSender] at hr
    rw [dif_pos h8, hb] at hr
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hrv : Sender.receive s (codec.term d) = some (s, Ops.pair (Ops.pub 0#64) (Ops.pub 0#64)) := by
      first | rfl | simp [Sender.receive]
    simp [sender, hrv, hbs, term_bytesOf, Ops.pub] <;> rfl
  · intro s x d s' out hr hm
    by_cases h8 : d.1.length = 8
    · exact absurd hm (hsome _ h8)
    · simp [wireSender, h8] at hr
  · intro s i s' out hr
    simp only [wireSender] at hr
    cases hA : Sender.act s (given i) with
    | none => simp [Sender.send, hA] at hr
    | some p =>
      obtain ⟨s1, t⟩ := p
      obtain ⟨b, hs, hbs⟩ := sA_send s (given i) s1 t hA
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hsa : sender.act s i = some (s1, [t]) := by
        simp [sender, hA]
      rw [hsa]
      obtain ⟨m, b0, hm, rfl⟩ := sA_form s _ s1 t hA
      simp only [List.map_cons, List.map_nil, hbs, framed m hm b0]


/-- The number the head of 8 bytes reads as, most significant first (as `decode`, `Head.number`). -/
def hdNum (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  ((((((b0.setWidth 64 <<< 56) ||| (b1.setWidth 64 <<< 48)) ||| (b2.setWidth 64 <<< 40)) |||
    (b3.setWidth 64 <<< 32)) ||| (b4.setWidth 64 <<< 24)) ||| (b5.setWidth 64 <<< 16)) |||
    (b6.setWidth 64 <<< 8) ||| (b7.setWidth 64)

theorem receiver_is : Codec.Is codec receiver wireReceiver := by
  have hlen : ∀ bs : List (BitVec 8), Sender_Receiver.decode bs ≠ none → bs.length = 8 := by
    intro bs hb
    by_cases hl : bs.length = 8
    · exact hl
    · exact absurd (by simp [Sender_Receiver.decode, hl]) hb
  have shape : ∀ bs : List (BitVec 8), bs.length = 8 →
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    intro bs h
    match bs, h with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  have dec_eq : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8,
      Sender_Receiver.decode [b0, b1, b2, b3, b4, b5, b6, b7] = some (hdNum b0 b1 b2 b3 b4 b5 b6 b7).toNat := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    simp [Sender_Receiver.decode, Head.new, Head.load, Head.number, Prooc.Bytes.byte, hdNum]
  have take_eq : ∀ (me : Receiver) (f : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (body : Term) (out : Prooc.Bytes),
      Receiver.take me f ⟨[b0, b1, b2, b3, b4, b5, b6, b7].toArray, by simp⟩ body out =
        (Receiver.receive me f (.pair (.pub (hdNum b0 b1 b2 b3 b4 b5 b6 b7).toNat) body)) >>= fun c =>
          (Receiver.write_head c.1 (Ops.number (Ops.first c.2)) out) >>= fun w =>
            some (w.1, (Ops.second c.2, w.2.2)) := by
    intro me f b0 b1 b2 b3 b4 b5 b6 b7 body out
    simp [Receiver.take, Prooc.Bytes.byte, hdNum, Ops.pub] <;> rfl
  have z : Ops.number (Ops.first (Ops.pair (Ops.pub 0#64) (Ops.pub 0#64))) = 0#64 := by decide
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro s x d s' out hE hne
    obtain ⟨bs, body⟩ := d
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := shape bs (hlen _ hne)
    have hd := dec_eq b0 b1 b2 b3 b4 b5 b6 b7
    simp only [wireReceiver, dif_pos (show [b0, b1, b2, b3, b4, b5, b6, b7].length = 8 from rfl),
      take_eq] at hE
    simp only [Codec.term, codec, hd, receiver]
    cases hR : Receiver.receive s (BitVec.ofNat 64 x) (.pair (.pub (hdNum b0 b1 b2 b3 b4 b5 b6 b7).toNat) body) with
    | none => simp [hR] at hE
    | some r =>
      obtain ⟨s1, t⟩ := r
      have ht := (receive_step hR).1
      subst ht
      obtain ⟨b0', h0, hb0⟩ := receiver_writes s1 0#64
      rw [hR] at hE
      simp [z, h0] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rw [hb0]
      simp only [List.map_cons, List.map_nil]
      rfl
  · intro s x d s' out hE hne
    obtain ⟨bs, body⟩ := d
    by_cases hl : bs.length = 8
    · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := shape bs hl
      have hd := dec_eq b0 b1 b2 b3 b4 b5 b6 b7
      dsimp only [codec] at hne
      rw [hd] at hne
      simp at hne
    · simp [wireReceiver, hl] at hE
  · intro s i s' out hE
    obtain ⟨b0, h0, hb0⟩ := receiver_writes s 0#64
    have hS : Receiver.send s (given i) blank =
        some (s, (Ops.second (Ops.pair (Ops.pub 0#64) (Ops.pub 0#64)), b0)) := by
      simp [Receiver.send, Receiver.act, z, h0]
    have hA : Receiver.act s (given i) = some (s, Ops.pair (Ops.pub 0#64) (Ops.pub 0#64)) := rfl
    simp only [wireReceiver, receiver] at hE ⊢
    rw [hS] at hE
    rw [hA]
    simp at hE
    obtain ⟨rfl, rfl⟩ := hE
    simp only [List.map_cons, List.map_nil]
    rw [hb0, term_bytesOf]
    rfl

theorem wire_accepts : Codec.Accepts codec wireSender wireReceiver := by
  have h0 : Codec.Honest codec wireSender wireReceiver
      { a := ⟨.secret 0, 0#64⟩, b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩, seen := [] } :=
    Codec.Honest.start (by first | rfl | decide | simp [wireSender, Sender.new, Ops.key, pure])
      (by first | rfl | decide | simp [wireReceiver, Receiver.new, Ops.key, Ops.pub, pure])
  have hs : wireSender.act ⟨.secret 0, 0#64⟩ 0 =
      some (⟨.secret 0, 1#64⟩, [(bytesOf 0#64, .seal (.secret 0) (.pub 0) (Network.given 0))]) := by
    first | rfl | decide | simp [wireSender, Sender.send, Sender.act, Ops.pub, Ops.pair, Ops.«seal», Ops.key, Ops.first, Ops.second, Ops.number, Network.given]
  have hr : wireReceiver.receive ⟨.secret 0, 0#64, .pub 0, 0#64⟩ 0
      (bytesOf 0#64, .seal (.secret 0) (.pub 0) (Network.given 0)) =
      some (⟨.secret 0, 1#64, .secret 1, 0#64⟩, [(bytesOf 0#64, .pub 0)]) := by
    first | rfl | decide | simp [wireReceiver, Receiver.take, Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub, Ops.pair, Network.given, bytesOf, blank, Prooc.Bytes.byte, Prooc.Bytes.write]
  have h1 := Codec.Honest.a_acts h0 hs
  refine ⟨_, (bytesOf 0#64, .seal (.secret 0) (.pub 0) (Network.given 0)), 0, h1, ?_,
    Or.inr ⟨⟨.secret 0, 1#64, .secret 1, 0#64⟩, [(bytesOf 0#64, .pub 0)], hr, ?_⟩⟩
  · simp [term_bytesOf]
  · intro h
    have := congrArg Receiver.next h
    simp at this

theorem owed : Sender_ReceiverClaims.Owed where
  «Sender reads datagrams through the codec» := sender_is
  «Receiver reads datagrams through the codec» := receiver_is
  «an honest run of datagrams accepts» := wire_accepts
  «an honest run accepts» := by
    let m : Term := .pair (.pub 0) (.seal (.secret 0) (.pub 0) («given» 0))
    have h0 := Honest.start (ea := sender) (eb := receiver) (a := ⟨.secret 0, 0#64⟩)
      (b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩) (by simp [sender, Sender.new, Ops.key, pure])
      (by simp [receiver, Receiver.new, Ops.key, Ops.pub, pure])
    have h1 := Honest.a_acts (i := 0) (a' := ⟨.secret 0, 1#64⟩) (out := [m]) h0
      (by simp [sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m])
    refine ⟨_, m, 0, h1, by simp, .inr ⟨⟨.secret 0, 1#64, «given» 0, 0#64⟩, [Q], ?_, ?_⟩⟩
    · simp [receiver, Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, Ops.opened_in, m, Ops.first,
        Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub, Ops.pair, Q]
    · simp [«given»]
  «secrets_are_kept» w h := by
    refine ⟨fun k => (known (reached h).2.2.1 k).1, fun t ht k => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, t = given i := by
      clear k
      induction h with
      | start => simp at ht
      | to_a _ _ _ ih => exact ih ht
      | to_b _ _ _ ih => exact ih ht
      | b_acts _ _ ih => exact ih ht
      | @a_acts w i a' out _ _ ih =>
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨i, rfl⟩
        · exact ih ht
    exact (known (reached h).2.2.1 k).1
  «no_nonce_twice» w h := by
    intro n p q s s' ms ms' ps ps'
    have hi := (reached h).2.2.1
    rcases hi.1 s ms with rfl | ⟨c, i, -, rfl⟩
    · exact (part_pub ps).elim
    rcases hi.1 s' ms' with rfl | ⟨c', i', -, rfl⟩
    · exact (part_pub ps').elim
    obtain ⟨rfl, rfl⟩ := part_sent ps
    obtain ⟨e, rfl⟩ := part_sent ps'
    simp only [Term.pub.injEq] at e
    subst e
    exact hi.2 _ _ _ ms ms'
  «only_what_was_given_is_kept» w h := by
    obtain ⟨-, -, -, hk, hg, -⟩ := reached h
    simp only [Holds, After, Receiver.last, Option.map, Option.bind, pure, Ops.pub, id]
    rcases hk with hk | ⟨c, -, m⟩
    · simp [hk]
    · exact .inr (hg c _ m)
  «a_term_again_changes_nothing» w h t ht x := by
    have e := inert_receive (x := x) ((reached h).2.2.2.2.2 t ht)
    simp only [e, Holds, After, Receiver.last, Receiver.expects, Receiver.replies_to, Option.map, Option.bind, pure, id]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  «what_is_sent_is_kept» := by
    simp [Holds, After, Sender.new, Receiver.new, Sender.act, Receiver.receive, Receiver.receive.block1,
      Receiver.receive.block2, Receiver.receive.block3, Ops.opened_in, Receiver.last, Receiver.replies_to, Ops.key, Ops.pub, Ops.pair, Ops.«seal», Ops.first,
      Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, pure, Option.map, Option.bind]

end Sender_ReceiverClaims.Proof
