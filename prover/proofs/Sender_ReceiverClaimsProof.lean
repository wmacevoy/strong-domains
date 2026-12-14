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

/-- A term the receiver has been handed that it would not take again: not sealed under its key with
the public count beside it, or a count it has passed, or the last count there is. -/
def Inert (b : Receiver) (t : Term) : Prop :=
  ¬ (Ops.is_pub (Ops.first t) = true ∧ Ops.opens b.key (Ops.first t) (Ops.second t) = true) ∨
  ¬ (b.next ≤ Ops.number (Ops.first t) ∧ Ops.number (Ops.first t) < 18446744073709551615#64)

theorem inert_receive (h : Inert b t) : Receiver.receive b t = some (b, Ops.pub 0#64) := by
  rcases h with h | h
  · simp [Receiver.receive, h]
  · by_cases c : Ops.is_pub (Ops.first t) = true ∧ Ops.opens b.key (Ops.first t) (Ops.second t) = true
    · simp [Receiver.receive, Receiver.receive.block1, c, h]
    · simp [Receiver.receive, c]

theorem inert_mono (hk : b'.key = b.key) (hn : b.next ≤ b'.next) (h : Inert b t) : Inert b' t := by
  rcases h with h | h
  · exact .inl (by rw [hk]; exact h)
  · refine .inr fun ⟨h1, h2⟩ => h ⟨?_, h2⟩
    exact BitVec.le_trans hn h1

/-- One step of the receiver: it sends `pub 0`, keeps its key, never moves its count back, would
not take the same term again, and either changes nothing or took a count it had not passed. -/
theorem receive_step (h : Receiver.receive b t = some (b', o)) :
    o = Ops.pub 0#64 ∧ b'.key = b.key ∧ b.next ≤ b'.next ∧ Inert b' t ∧
    (b' = b ∨ (Ops.is_pub (Ops.first t) = true ∧ Ops.opens b.key (Ops.first t) (Ops.second t) = true ∧
      b'.kept = Ops.opened b.key (Ops.first t) (Ops.second t) ∧
      b'.next = Ops.number (Ops.first t) + 1#64 ∧ b.next ≤ Ops.number (Ops.first t) ∧
      Ops.number (Ops.first t) < 18446744073709551615#64)) := by
  by_cases c : Ops.is_pub (Ops.first t) = true ∧ Ops.opens b.key (Ops.first t) (Ops.second t) = true
  · by_cases d : b.next ≤ Ops.number (Ops.first t) ∧ Ops.number (Ops.first t) < 18446744073709551615#64
    · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, c, d] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, ?_, .inr ?_, .inr ⟨c.1, c.2, rfl, rfl, d.1, d.2⟩⟩
      · have := d.1; have := d.2; bv_omega
      · intro ⟨h1, h2⟩; have := d.2; simp only [] at h1; bv_omega
    · simp [Receiver.receive, Receiver.receive.block1, c, d] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, BitVec.le_refl _, .inr d, .inl rfl⟩
  · simp [Receiver.receive, c] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, BitVec.le_refl _, .inl c, .inl rfl⟩

/-- What holds of every world a run reaches. -/
def good (w : World Sender Receiver) : Prop :=
  w.a.key = K ∧ w.b.key = K ∧ Held w.a.count.toNat w.seen ∧
  (w.b.kept = .pub 0 ∨ ∃ c, c < w.b.next.toNat ∧ sent c w.b.kept ∈ w.seen) ∧
  (∀ c p, sent c p ∈ w.seen → p ∈ w.given_a) ∧
  (∀ t ∈ w.handed_b, Inert w.b t)

theorem given_pub {seen given_a : List Term} (hg : ∀ c p, sent c p ∈ seen → p ∈ given_a) :
    ∀ c p, sent c p ∈ [Term.pub 0] ++ seen → p ∈ given_a := by
  intro c p m
  simp only [List.cons_append, List.nil_append, List.mem_cons] at m
  rcases m with e | m
  · simp [sent] at e
  · exact hg c p m

theorem kept_pub {b : Receiver} {seen : List Term} (hk : b.kept = .pub 0 ∨ ∃ c, c < b.next.toNat ∧ sent c b.kept ∈ seen) :
    b.kept = .pub 0 ∨ ∃ c, c < b.next.toNat ∧ sent c b.kept ∈ [Term.pub 0] ++ seen :=
  hk.imp id fun ⟨c, hc, m⟩ => ⟨c, hc, List.mem_cons_of_mem _ m⟩

theorem reached (h : Reach sender receiver w) : good w := by
  induction h with
  | start ha hb =>
    simp [sender, receiver, Sender.new, Receiver.new, Ops.key, Ops.pub, pure] at ha hb
    subst ha hb
    refine ⟨rfl, rfl, ⟨by simp, by simp⟩, .inl ?_, by simp, by simp⟩
    simp
  | @to_a w t a' out _ _ hr ih =>
    simp [sender, Sender.receive, Ops.pub] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hka, hkb, hi, hk, hg, hin⟩ := ih
    exact ⟨hka, hkb, held_pub hi, kept_pub hk, given_pub hg, hin⟩
  | @b_acts w i b' out _ hr ih =>
    simp [receiver, Receiver.act, Ops.pub] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hka, hkb, hi, hk, hg, hin⟩ := ih
    exact ⟨hka, hkb, held_pub hi, kept_pub hk, given_pub hg, hin⟩
  | @a_acts w i a' out _ hr ih =>
    obtain ⟨hka, hkb, hi, hk, hg, hin⟩ := ih
    simp only [sender, Sender.act] at hr
    by_cases hc : w.a.count = -1#64
    · simp [hc, Ops.pub] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hka, hkb, held_pub hi, kept_pub hk,
        fun c p m => List.mem_cons_of_mem _ (given_pub hg c p m), hin⟩
    · have hc' : ¬ w.a.count = 18446744073709551615#64 := by simpa using hc
      simp [hc', Ops.pub, Ops.pair, Ops.«seal», hka] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hs := step _ hc
      have below : ∀ r, sent w.a.count.toNat r ∉ w.seen := fun r m => by
        rcases hi.1 _ m with e | ⟨c, j, hc', e⟩
        · simp [sent] at e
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
  | @to_b w t b' out _ hkn hr ih =>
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
      -- what passes is a count beside a term sealed under the key with it
      obtain ⟨m, p, rfl⟩ : ∃ m p, t = .pair (.pub m) (.seal K (.pub m) p) := by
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
      have hlt' : m < 2 ^ 64 := by
        rcases hi.1 _ ms with e | ⟨c', j, hc', e⟩
        · simp [sent] at e
        · simp [sent] at e
          have := w.a.count.isLt
          omega
      simp only [Ops.first, Ops.second, Ops.number, Ops.opened, K, beq_self_eq_true, Bool.and_self,
        ite_true] at hkept hnext hlt
      refine .inr ⟨m, ?_, ?_⟩
      · have e1 : (BitVec.ofNat 64 m).toNat = m := by simp; omega
        have e2 : (BitVec.ofNat 64 m) ≠ -1#64 := by intro h; rw [h] at hlt; exact absurd hlt (by decide)
        rw [hnext, step _ e2, e1]; omega
      · rw [hkept]; exact List.mem_cons_of_mem _ (by simpa [K] using ms)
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

theorem part_pub (h : Part (.seal K n p) (.pub 0)) : False := by cases h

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

theorem back : Codec.Back codec := by
  intro n
  have key : ∃ bs, decode bs = some n.toNat := ⟨bytesOf n, decode_bytesOf n⟩
  show decode (encode n.toNat) = some n.toNat
  unfold encode
  rw [dite_eq_left]
  exact Classical.choose_spec key

theorem sender_is : Codec.Is codec sender wireSender := by
  have hdn : codec.decode [] = none := by simp [codec, decode]
  have ht : ∀ t, codec.term (codec.datagram t) = t := fun t => Codec.term_datagram codec hdn t
  have hsome : ∀ bs : List (BitVec 8), bs.length = 8 → codec.decode bs ≠ none := by
    intro bs h
    simp [codec, decode, h, Head.new, Head.load, Head.number]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro s d s' out hr _
    simp only [wireSender] at hr
    split at hr
    · simp [Sender.take, Sender.receive, sender] at hr ⊢
      obtain ⟨rfl, rfl⟩ := hr
      simp [ht]
    · simp at hr
  · intro s d s' out hr hm
    simp only [wireSender] at hr
    split at hr
    · exact absurd hm (hsome _ ‹_›)
    · simp at hr
  · intro s i s' out hr
    change (Sender.act s (given i)).map (fun r => (r.1, [codec.datagram r.2])) = some (s', out) at hr
    change (Sender.act s (given i)).map (fun r => (r.1, [r.2])) = some (s', out.map codec.term)
    cases h : Sender.act s (given i) with
    | none => simp [h] at hr
    | some p =>
      obtain ⟨a, b⟩ := p
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr ⊢
      obtain ⟨rfl, rfl⟩ := hr
      simp [ht]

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
      Sender_Receiver.decode [b0, b1, b2, b3, b4, b5, b6, b7] = some ((((((((((b0.setWidth 64) <<< 56) ||| ((b1.setWidth 64) <<< 48)) ||| ((b2.setWidth 64) <<< 40)) ||| ((b3.setWidth 64) <<< 32)) ||| ((b4.setWidth 64) <<< 24)) ||| ((b5.setWidth 64) <<< 16)) ||| ((b6.setWidth 64) <<< 8)) ||| (b7.setWidth 64)).toNat) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    simp [Sender_Receiver.decode, Head.new, Head.load, Head.number, Prooc.Bytes.byte]
  have bind_id : ∀ x : Option (Receiver × Term), x.bind (fun c => some (c.1, c.2)) = x := by
    intro x
    cases x <;> simp
  have h0 : codec.decode [] = none := by simp [codec, Sender_Receiver.decode]
  have wire_recv : ∀ (s : Receiver) (t : Term) (s' : Receiver) (out : List Datagram),
      Option.map (fun r => (r.1, [codec.datagram r.2])) (Receiver.receive s t) = some (s', out) →
      Option.map (fun r => (r.1, [r.2])) (Receiver.receive s t) = some (s', out.map codec.term) := by
    intro s t s' out h
    cases hR : Receiver.receive s t with
    | none => simp [hR] at h
    | some r =>
      simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.map_cons, List.map_nil, Codec.term_datagram codec h0, and_self]
  have take_eq : ∀ (me : Receiver) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (body : Term),
      Receiver.take me ⟨[b0, b1, b2, b3, b4, b5, b6, b7].toArray, by simp⟩ body =
        Receiver.receive me (.pair (.pub (((((((((b0.setWidth 64) <<< 56) ||| ((b1.setWidth 64) <<< 48)) ||| ((b2.setWidth 64) <<< 40)) ||| ((b3.setWidth 64) <<< 32)) ||| ((b4.setWidth 64) <<< 24)) ||| ((b5.setWidth 64) <<< 16)) ||| ((b6.setWidth 64) <<< 8)) ||| (b7.setWidth 64)).toNat) body) := by
    intro me b0 b1 b2 b3 b4 b5 b6 b7 body
    simp [Receiver.take, Prooc.Bytes.byte, Ops.pub]
    exact bind_id _
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro s d s' out hE hne
    obtain ⟨bs, body⟩ := d
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := shape bs (hlen _ hne)
    simp only [wireReceiver] at hE
    rw [dif_pos (by simp)] at hE
    rw [take_eq] at hE
    simp only [Codec.term, codec, dec_eq, receiver]
    exact wire_recv _ _ _ _ hE
  · intro s d s' out hE hne
    obtain ⟨bs, body⟩ := d
    by_cases hl : bs.length = 8
    · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := shape bs hl
      have hd := dec_eq b0 b1 b2 b3 b4 b5 b6 b7
      dsimp only [codec] at hne
      rw [hd] at hne
      simp at hne
    · simp [wireReceiver, hl] at hE
  · intro s i s' out hE
    simp only [wireReceiver, receiver] at hE ⊢
    cases hA : Receiver.act s (Network.given i) with
    | none => simp [hA] at hE
    | some r =>
      simp [hA] at hE ⊢
      obtain ⟨rfl, rfl⟩ := hE
      simp only [List.map_cons, List.map_nil, Codec.term_datagram codec h0, and_self]

/-- The number Head reads a head as (`Head.load`, then `Head.number`, as `decode`): the bytes
most significant first, which is how `Receiver.take` reads them too. -/
def numOf (bs : List (BitVec 8)) : BitVec 64 :=
  ((bs.toArray.getD 0 0).setWidth 64 <<< 56) ||| ((bs.toArray.getD 1 0).setWidth 64 <<< 48) |||
  ((bs.toArray.getD 2 0).setWidth 64 <<< 40) ||| ((bs.toArray.getD 3 0).setWidth 64 <<< 32) |||
  ((bs.toArray.getD 4 0).setWidth 64 <<< 24) ||| ((bs.toArray.getD 5 0).setWidth 64 <<< 16) |||
  ((bs.toArray.getD 6 0).setWidth 64 <<< 8) ||| (bs.toArray.getD 7 0).setWidth 64

theorem decode_numOf (bs : List (BitVec 8)) (h : bs.length = 8) :
    decode bs = some (numOf bs).toNat := by
  unfold decode
  rw [dif_pos h]
  rfl

theorem take_numOf (s : Receiver) (hp : (encode 0).length = 8) (body : Term) :
    Receiver.take s ⟨(encode 0).toArray, by simp [hp]⟩ body
      = (Receiver.receive s (.pair (.pub (numOf (encode 0)).toNat) body)) >>= fun c => some (c.1, c.2) := by
  rfl

theorem wire_accepts : Codec.Accepts codec wireSender wireReceiver := by
  have hb : decode (encode 0) = some 0 := by
    have := back 0#64
    simpa [codec] using this
  have hlen : (encode 0).length = 8 := by
    unfold decode at hb
    split at hb
    · assumption
    · simp at hb
  have hz : numOf (encode 0) = 0 := by
    have h := decode_numOf _ hlen
    rw [hb] at h
    have h2 := (Option.some.inj h).symm
    exact BitVec.eq_of_toNat_eq (by simpa using h2)
  let m : Term := .pair (.pub 0) (.seal (.secret 0) (.pub 0) («given» 0))
  have h0 := Codec.Honest.start (c := codec) (ea := wireSender) (eb := wireReceiver) (a := ⟨.secret 0, 0#64⟩)
      (b := ⟨.secret 0, 0#64, .pub 0⟩) (by simp [wireSender, Sender.new, Ops.key, pure])
      (by simp [wireReceiver, Receiver.new, Ops.key, Ops.pub, pure])
  have h1 := Codec.Honest.a_acts (c := codec) (i := 0) (a' := ⟨.secret 0, 1#64⟩) (out := [codec.datagram m]) h0
      (by simp [wireSender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m, codec, Codec.datagram, hb, «given»])
  have hd : codec.datagram m = (encode 0, .seal (.secret 0) (.pub 0) («given» 0)) := by
    simp [Codec.datagram, m, codec, hb]
  have hr : wireReceiver.receive ⟨.secret 0, 0#64, .pub 0⟩ (encode 0, .seal (.secret 0) (.pub 0) («given» 0))
      = some (⟨.secret 0, 1#64, .secret 1⟩, [([], .pub 0)]) := by
    simp only [wireReceiver, hlen]
    simp only [take_numOf _ hlen]
    simp only [hz]
    simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Ops.first, Ops.second,
      Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub, Codec.datagram, codec, decode, «given»]
  refine ⟨_, codec.datagram m, h1, ?_, Or.inr ⟨⟨.secret 0, 1#64, .secret 1⟩, [([], .pub 0)], ?_, ?_⟩⟩
  · simp [Codec.term, Codec.datagram, m, codec, hb]
  · rw [hd]; exact hr
  · intro h
    have := congrArg Receiver.kept h
    simp at this

theorem owed : Sender_ReceiverClaims.Owed where
  «the codec reads back every head it writes» := back
  «Sender reads datagrams through the codec» := sender_is
  «Receiver reads datagrams through the codec» := receiver_is
  «an honest run of datagrams accepts» := wire_accepts
  «an honest run accepts» := by
    let m : Term := .pair (.pub 0) (.seal (.secret 0) (.pub 0) («given» 0))
    have h0 := Honest.start (ea := sender) (eb := receiver) (a := ⟨.secret 0, 0#64⟩)
      (b := ⟨.secret 0, 0#64, .pub 0⟩) (by simp [sender, Sender.new, Ops.key, pure])
      (by simp [receiver, Receiver.new, Ops.key, Ops.pub, pure])
    have h1 := Honest.a_acts (i := 0) (a' := ⟨.secret 0, 1#64⟩) (out := [m]) h0
      (by simp [sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m])
    refine ⟨_, m, h1, by simp, .inr ⟨⟨.secret 0, 1#64, «given» 0⟩, [.pub 0], ?_, ?_⟩⟩
    · simp [receiver, Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, m, Ops.first,
        Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub]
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
  «a_term_again_changes_nothing» w h t ht := by
    have e := inert_receive ((reached h).2.2.2.2.2 t ht)
    simp only [e, Holds, After, Receiver.last, Receiver.expects, Option.map, Option.bind, pure, id]
    exact ⟨rfl, rfl⟩
  «what_is_sent_is_kept» := by
    simp [Holds, After, Sender.new, Receiver.new, Sender.act, Receiver.receive, Receiver.receive.block1,
      Receiver.receive.block2, Receiver.last, Ops.key, Ops.pub, Ops.pair, Ops.«seal», Ops.first,
      Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, pure, Option.map, Option.bind]

end Sender_ReceiverClaims.Proof
