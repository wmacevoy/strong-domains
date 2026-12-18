import Sender_ReceiverClaimsOwed
import NetworkFacts

/-! The proof of what claims/Sender_Receiver.claims.cpp claims of the exchange: a DRAFT by draft.py. Nothing
here is trusted, and nothing here says what is owed: that is `Sender_ReceiverClaims.Owed`. Each statement was tried
by the automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sender_ReceiverClaims
namespace Proof

/-- What every run sends: each term covered (no secret but under the key), and no nonce twice under
the key. Once this is proved, every claim that the network knows no secret follows by
`Network.Sent.unknown` (NetworkFacts.lean); a proof of it reasons about what the ends send, by
induction over `Network.Reach`, and never about `Network.Knows`. -/
theorem sent : Network.Sent Sender_Receiver.sender Sender_Receiver.receiver 0 := by
  have leaf : ∀ {t : Network.Term} {n : Nat}, Network.Part t (.pub n) → t = .pub n := by
    intro t n h; cases h; rfl
  have leafS : ∀ {t : Network.Term} {n : Nat}, Network.Part t (.secret n) → t = .secret n := by
    intro t n h; cases h; rfl
  have partPair : ∀ {t a b : Network.Term}, Network.Part t (.pair a b) →
      t = .pair a b ∨ Network.Part t a ∨ Network.Part t b := by
    intro t a b h
    cases h with
    | self => exact Or.inl rfl
    | first h => exact Or.inr (Or.inl h)
    | second h => exact Or.inr (Or.inr h)
  have partSeal : ∀ {t k n p : Network.Term}, Network.Part t (.seal k n p) →
      t = .seal k n p ∨ Network.Part t k ∨ Network.Part t n ∨ Network.Part t p := by
    intro t k n p h
    cases h with
    | self => exact Or.inl rfl
    | key h => exact Or.inr (Or.inl h)
    | nonce h => exact Or.inr (Or.inr (Or.inl h))
    | plain h => exact Or.inr (Or.inr (Or.inr h))
  -- the receiver's receive always gives the constant pair of zeros
  have hr0 : ∀ (s : Receiver) (f : BitVec 64) (t : Network.Term) (s' : Receiver) (o : Network.Term),
      Receiver.receive s f t = some (s', o) → o = .pair (.pub 0) (.pub 0) := by
    intro s f t s' o h
    unfold Receiver.receive at h
    dsimp only at h
    split at h
    · rcases hb : Receiver.receive.block1 0 s f t (Network.Ops.first t) (Network.Ops.second t) with _ | ⟨x, y⟩ <;>
        simp_all [Network.Ops.pub, Network.Ops.pair]
    · simp_all [Network.Ops.pub, Network.Ops.pair]
  have recvEnd : ∀ (s : Receiver) (x : Nat) (t : Network.Term) (s' : Receiver) (out : List Network.Term),
      Sender_Receiver.receiver.receive s x t = some (s', out) → out = [.pair (.pub 0) (.pub 0)] := by
    intro s x t s' out h
    simp only [Sender_Receiver.receiver] at h
    cases hr : Receiver.receive s (BitVec.ofNat 64 x) t with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨s'', o''⟩ := p
      have ho := hr0 _ _ _ _ _ hr
      simp_all
  -- a sender's history: the constant, or one seal per nonce (the count), each below the count
  have constStep : ∀ (cnt : BitVec 64) (seen : List Network.Term),
      (∀ s ∈ seen, s = .pair (.pub 0) (.pub 0) ∨
        ∃ c i, c < cnt.toNat ∧ s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1)))) →
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1))) →
        s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i' + 1))) → i = i') →
      (∀ s ∈ [.pair (.pub 0) (.pub 0)] ++ seen, s = .pair (.pub 0) (.pub 0) ∨
        ∃ c i, c < cnt.toNat ∧ s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1)))) ∧
      (∀ s ∈ [.pair (.pub 0) (.pub 0)] ++ seen, ∀ s' ∈ [.pair (.pub 0) (.pub 0)] ++ seen, ∀ c i i',
        s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1))) →
        s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i' + 1))) → i = i') := by
    intro cnt seen i1 i2
    refine ⟨fun s hs => ?_, fun s hs s' hs' c j j' h1 h2 => ?_⟩
    · rcases List.mem_append.mp hs with hL | hL
      · exact Or.inl (List.mem_singleton.mp hL)
      · exact i1 s hL
    · rcases List.mem_append.mp hs with hL | hL <;> rcases List.mem_append.mp hs' with hL' | hL' <;>
        first
        | exact i2 s hL s' hL' c j j' h1 h2
        | (rw [List.mem_singleton.mp hL] at h1; cases h1)
        | (rw [List.mem_singleton.mp hL'] at h2; cases h2)
  -- one more seal, under the next count, which is above every nonce sent so far
  have grow : ∀ (cnt : BitVec 64) (seen : List Network.Term) (j : Nat), ¬ cnt = -1#64 →
      (∀ s ∈ seen, s = .pair (.pub 0) (.pub 0) ∨
        ∃ c i, c < cnt.toNat ∧ s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1)))) →
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1))) →
        s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i' + 1))) → i = i') →
      (∀ s ∈ [.pair (.pub cnt.toNat) (.seal (.secret 0) (.pub cnt.toNat) (.secret (j + 1)))] ++ seen,
        s = .pair (.pub 0) (.pub 0) ∨
        ∃ c i, c < (cnt + 1#64).toNat ∧ s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1)))) ∧
      (∀ s ∈ [.pair (.pub cnt.toNat) (.seal (.secret 0) (.pub cnt.toNat) (.secret (j + 1)))] ++ seen,
        ∀ s' ∈ [.pair (.pub cnt.toNat) (.seal (.secret 0) (.pub cnt.toNat) (.secret (j + 1)))] ++ seen,
        ∀ c i i', s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1))) →
        s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i' + 1))) → i = i') := by
    intro cnt seen j hc i1 i2
    have hcnt : (cnt + 1#64).toNat = cnt.toNat + 1 := by bv_omega
    refine ⟨fun s hs => ?_, fun s hs s' hs' c k k' h1 h2 => ?_⟩
    · rcases List.mem_append.mp hs with hL | hL
      · exact Or.inr ⟨cnt.toNat, j, by rw [hcnt]; omega, List.mem_singleton.mp hL⟩
      · rcases i1 s hL with h | ⟨c, k, hlt, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨c, k, by rw [hcnt]; omega, h⟩
    · rcases List.mem_append.mp hs with hL | hL <;> rcases List.mem_append.mp hs' with hL' | hL'
      · rw [List.mem_singleton.mp hL] at h1
        rw [List.mem_singleton.mp hL'] at h2
        simp at h1 h2
        omega
      · rw [List.mem_singleton.mp hL] at h1
        rcases i1 s' hL' with h | ⟨c3, k3, hlt, h3⟩
        · rw [h] at h2; simp at h2
        · rw [h3] at h2; simp at h1 h2; omega
      · rw [List.mem_singleton.mp hL'] at h2
        rcases i1 s hL with h | ⟨c3, k3, hlt, h3⟩
        · rw [h] at h1; simp at h1
        · rw [h3] at h1; simp at h1 h2; omega
      · exact i2 s hL s' hL' c k k' h1 h2
  -- what every run has sent: the claim holds of each world a run reaches
  have inv : ∀ w : Network.World Sender Receiver,
      Network.Reach Sender_Receiver.sender Sender_Receiver.receiver w →
      (∀ s ∈ w.seen, s = .pair (.pub 0) (.pub 0) ∨
        ∃ c i, c < w.a.count.toNat ∧ s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1)))) ∧
      (∀ s ∈ w.seen, ∀ s' ∈ w.seen, ∀ c i i', s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1))) →
        s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i' + 1))) → i = i') ∧
      w.a.cipher = .secret 0 := by
    intro w h
    induction h with
    | start sa sb =>
      simp [Sender_Receiver.sender, Sender.new, Network.Ops.key] at sa
      subst sa
      simp
    | @to_a w' t x a' out hr hk hrecv ih =>
      obtain ⟨i1, i2, hcip⟩ := ih
      simp [Sender_Receiver.sender, Sender.receive] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨(constStep _ _ i1 i2).1, (constStep _ _ i1 i2).2, hcip⟩
    | @to_b w' t x b' out hr hk hrecv ih =>
      obtain ⟨i1, i2, hcip⟩ := ih
      have ho := recvEnd _ _ _ _ _ hrecv
      subst ho
      exact ⟨(constStep _ _ i1 i2).1, (constStep _ _ i1 i2).2, hcip⟩
    | @a_acts w' i a' out hr hact ih =>
      obtain ⟨i1, i2, hcip⟩ := ih
      by_cases hc : w'.a.count = -1#64
      · simp [Sender_Receiver.sender, Sender.act, Network.given, hc] at hact
        obtain ⟨rfl, rfl⟩ := hact
        exact ⟨(constStep _ _ i1 i2).1, (constStep _ _ i1 i2).2, hcip⟩
      · simp [Sender_Receiver.sender, Sender.act, Network.given] at hact
        obtain ⟨a, b, hab, rfl, rfl⟩ := hact
        split at hab
        · next h => exact absurd h hc
        · next =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          rw [hcip]
          exact ⟨(grow _ _ i hc i1 i2).1, (grow _ _ i hc i1 i2).2, rfl⟩
    | @b_acts w' i b' out hr hact ih =>
      obtain ⟨i1, i2, hcip⟩ := ih
      simp [Sender_Receiver.receiver, Receiver.act, Network.given] at hact
      obtain ⟨rfl, rfl⟩ := hact
      exact ⟨(constStep _ _ i1 i2).1, (constStep _ _ i1 i2).2, hcip⟩
  unfold Network.Sent
  intro w hw
  obtain ⟨P, Q, _⟩ := inv w hw
  -- a seal under the key is one of the sender's, with its nonce and its payload
  have hpick : ∀ s ∈ w.seen, ∀ n p, Network.Part (.seal (.secret 0) n p) s →
      ∃ c i, n = .pub c ∧ p = .secret (i + 1) ∧ s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.secret (i + 1))) := by
    intro s hs n p hp
    rcases P s hs with rfl | ⟨c, i, _, rfl⟩
    · exfalso
      rcases partPair hp with h | h | h
      · cases h
      · have h2 := leaf h; cases h2
      · have h2 := leaf h; cases h2
    · rcases partPair hp with h | h | h
      · cases h
      · have h2 := leaf h; cases h2
      · rcases partSeal h with h' | h' | h' | h'
        · obtain ⟨-, rfl, rfl⟩ := Network.Term.seal.inj h'
          exact ⟨c, i, rfl, rfl, rfl⟩
        · have h2 := leafS h'; cases h2
        · have h2 := leaf h'; cases h2
        · have h2 := leafS h'; cases h2
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases P s hs with rfl | ⟨c, i, _, rfl⟩ <;> simp [Network.Covered]
  · unfold Network.SealedOnce
    intro n p q s s' hs hs' hp hq
    obtain ⟨c, i, rfl, rfl, rfl⟩ := hpick s hs n p hp
    obtain ⟨c', i', hn, rfl, rfl⟩ := hpick s' hs' _ q hq
    obtain rfl := Network.Term.pub.inj hn
    have hi : i = i' := Q _ hs _ hs' _ _ _ rfl rfl
    rw [hi]

theorem accepts : Network.Accepts Sender_Receiver.sender Sender_Receiver.receiver := by
  first | (refine Network.accepts_a_to_b (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h) | (refine Network.accepts_b_to_a (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h)

theorem wireSender_start : Sender_Receiver.wireSender.start = Sender_Receiver.sender.start := by
  rfl

theorem wireSender_receive : ∀ s x d s' out, Sender_Receiver.wireSender.receive s x d = some (s', out) → Sender_Receiver.codec.decode d.1 ≠ none → Sender_Receiver.sender.receive s x (Sender_Receiver.codec.term d) = some (s', out.map Sender_Receiver.codec.term) := by
  intro s x d s' out h hd
  obtain ⟨dh, db⟩ := d
  have hz : Sender_Receiver.decode (List.replicate 8 0#8) = some 0 := by decide
  have hterm : ∀ bs t, bs = List.replicate 8 0#8 → Network.Codec.term Sender_Receiver.codec (bs, t) = .pair (.pub 0) t := by
    intro bs t hb
    subst hb
    simp only [Network.Codec.term, Sender_Receiver.codec, hz]
  simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Head.new, Head.load, Head.number, Head.same, Head.raw, Head.set, Head.Inv, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Prooc.get, Prooc.set, Prooc.Bytes.byte, Prooc.Bytes.write, Prooc.Bytes.size, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, Array.toList_replicate, bind, Option.bind, pure, Option.map, BitVec.lt_def, BitVec.le_def] at h hd ⊢
  have hb : (Array.replicate 8 0#8).toList = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := rfl
  have hterm' : ∀ t, Network.Codec.term { decode := Sender_Receiver.decode } ((Array.replicate 8 0#8).toList, t) = (Network.Term.pub 0).pair t :=
    fun t => hterm _ t hb
  repeat (split at h)
  all_goals (try simp_all [hb, Sender_Receiver.codec])
  all_goals (try subst_vars)
  all_goals (try dsimp only at *)
  all_goals (try obtain ⟨rfl, rfl⟩ := h)
  all_goals (try simp only [List.map_cons, List.map_nil, List.append_nil, hterm'])
  all_goals (try simp only [List.map_cons, List.map_nil, List.append_nil, hterm'] at *)
  -- the codec's term of 8 zero bytes, written as the unfolded codec: `grind` cannot match it with the
  -- `0#8` the goal has (they differ in syntax only), but `exact` does, up to definitional equality
  have heq2 : [(Network.Term.pub 0).pair (Network.Term.pub 0)] = List.map (Network.Codec.term { decode := Sender_Receiver.decode }) [((Array.replicate 8 0).toList, Network.Term.pub 0)] := by rfl
  all_goals (first | exact absurd heq2 (by assumption) | exact ⟨rfl, heq2⟩ | skip)
  all_goals grind

theorem wireSender_garbage : ∀ s x d s' out, Sender_Receiver.wireSender.receive s x d = some (s', out) → Sender_Receiver.codec.decode d.1 = none → s' = s ∧ out = [] := by
  first | (intros; simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind)

theorem wireSender_act : ∀ s i s' out, Sender_Receiver.wireSender.act s i = some (s', out) → Sender_Receiver.sender.act s i = some (s', out.map Sender_Receiver.codec.term) := by
  have hw : ∀ (me : Sender) (n : BitVec 64) (r : Sender × Unit × Prooc.Bytes), Sender.write_head me n Sender_Receiver.blank = some r → r.1 = me ∧ r.2.2.bytes.toList = [((n >>> 56).setWidth 8), ((n >>> 48).setWidth 8), ((n >>> 40).setWidth 8), ((n >>> 32).setWidth 8), ((n >>> 24).setWidth 8), ((n >>> 16).setWidth 8), ((n >>> 8).setWidth 8), (n.setWidth 8)] := by
    intro me n r hr
    simp [Sender.write_head, Prooc.Bytes.write, Sender_Receiver.blank, Prooc.Bytes.size] at hr
    subst hr
    simp
  have hdec : ∀ n : BitVec 64, Sender_Receiver.decode [((n >>> 56).setWidth 8), ((n >>> 48).setWidth 8), ((n >>> 40).setWidth 8), ((n >>> 32).setWidth 8), ((n >>> 24).setWidth 8), ((n >>> 16).setWidth 8), ((n >>> 8).setWidth 8), (n.setWidth 8)] = some n.toNat := by
    intro n
    have num : ((((n >>> 56).setWidth 8).setWidth 64) <<< 56) ||| ((((n >>> 48).setWidth 8).setWidth 64) <<< 48) ||| ((((n >>> 40).setWidth 8).setWidth 64) <<< 40) ||| ((((n >>> 32).setWidth 8).setWidth 64) <<< 32) ||| ((((n >>> 24).setWidth 8).setWidth 64) <<< 24) ||| ((((n >>> 16).setWidth 8).setWidth 64) <<< 16) ||| ((((n >>> 8).setWidth 8).setWidth 64) <<< 8) ||| ((n.setWidth 8).setWidth 64) = n := by
      ext i hi
      simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat] <;> grind
    simp [Sender_Receiver.decode, Head.new, Head.load, Head.number, Prooc.Bytes.byte, num]
  intro s i s' out h
  obtain ⟨cipher, count⟩ := s
  simp only [Sender_Receiver.wireSender, Sender_Receiver.sender, Sender.send] at h ⊢
  cases hact : Sender.act { cipher := cipher, count := count } (Network.given i) with
  | none => simp [hact] at h
  | some p =>
    obtain ⟨me1, t⟩ := p
    have ht : ∃ c body, t = Network.Ops.pair (Network.Ops.pub c) body := by
      simp [Sender.act] at hact
      split at hact
      · simp only [Option.some.injEq, Prod.mk.injEq] at hact
        exact ⟨0#64, _, hact.2.symm⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hact
        exact ⟨count, _, hact.2.symm⟩
    obtain ⟨c, body, rfl⟩ := ht
    have hn : Network.Ops.number (Network.Ops.first (Network.Ops.pair (Network.Ops.pub c) body)) = c := by
      show Network.Ops.number (Network.Term.pub c.toNat) = c
      simp [Network.Ops.number]
    simp only [hact, hn, bind, Option.bind, pure, Option.map, Network.Ops.second] at h ⊢
    cases hb : Sender.write_head me1 c Sender_Receiver.blank with
    | none => simp [hb] at h
    | some r =>
      obtain ⟨hr1, hr2⟩ := hw _ _ _ hb
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      subst h1
      rw [hr1, hr2]
      simp only [List.map_cons, List.map_nil, Sender_Receiver.codec, Network.Codec.term, hdec]
      rfl

theorem wireReceiver_start : Sender_Receiver.wireReceiver.start = Sender_Receiver.receiver.start := by
  rfl

theorem wireReceiver_receive : ∀ s x d s' out, Sender_Receiver.wireReceiver.receive s x d = some (s', out) → Sender_Receiver.codec.decode d.1 ≠ none → Sender_Receiver.receiver.receive s x (Sender_Receiver.codec.term d) = some (s', out.map Sender_Receiver.codec.term) := by
  intro s x d s' out h hd
  obtain ⟨dh, db⟩ := d
  have hd' : Sender_Receiver.decode dh ≠ none := hd
  have hlen : dh.length = 8 := by
    by_cases hne : dh.length = 8
    · exact hne
    · simp [Sender_Receiver.decode, hne] at hd'
  rcases dh with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, dh⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [Sender_Receiver.wireReceiver, Sender_Receiver.receiver, Sender_Receiver.codec, Sender_Receiver.decode, Sender_Receiver.blank, Network.Codec.term, Network.Ops.pub, Network.Ops.first, Network.Ops.second, Network.Ops.number, Network.Ops.pair, Network.Ops.is_pub, Receiver.take, Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, Receiver.write_head, Head.new, Head.load, Head.number, Prooc.Bytes.byte, Prooc.Bytes.write, Prooc.Bytes.size, BitVec.lt_def, BitVec.le_def] at h hd' ⊢
  have hz : Sender_Receiver.decode [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] = some 0 := by decide
  repeat (first | split at h | split)
  all_goals (try obtain ⟨rfl, rfl⟩ := h)
  all_goals (try simp_all [hz, Network.Codec.term, Sender_Receiver.codec])
  all_goals grind

theorem wireReceiver_garbage : ∀ s x d s' out, Sender_Receiver.wireReceiver.receive s x d = some (s', out) → Sender_Receiver.codec.decode d.1 = none → s' = s ∧ out = [] := by
  first | (intros; simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind)

theorem wireReceiver_act : ∀ s i s' out, Sender_Receiver.wireReceiver.act s i = some (s', out) → Sender_Receiver.receiver.act s i = some (s', out.map Sender_Receiver.codec.term) := by
  intro s i s' out h
  have hw : Sender_Receiver.wireReceiver.act s i = some (s, [(List.replicate 8 0#8, Network.Term.pub 0)]) := by
    simp [Sender_Receiver.wireReceiver, Receiver.send, Receiver.act, Receiver.write_head, Prooc.Bytes.write, Prooc.Bytes.size, Network.Ops.number, Network.Ops.first, Network.Ops.second, Network.Ops.pub, Network.Ops.pair, Network.given, Sender_Receiver.blank, Array.size_replicate]
  rw [hw] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem datagrams_accept : Network.Codec.Accepts Sender_Receiver.codec Sender_Receiver.wireSender Sender_Receiver.wireReceiver := by
  first | (refine Network.Codec.accepts_a_to_b (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h) | (refine Network.Codec.accepts_b_to_a (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h)

theorem secrets_are_kept : 
    ∀ «w» : Network.World Sender Receiver, Network.Reach Sender_Receiver.sender Sender_Receiver.receiver «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) ∧
      ∀ «t» ∈ «w».given_a,
      ¬ (Network.Knows «w».seen «t») := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem no_nonce_twice : 
    ∀ «w» : Network.World Sender Receiver, Network.Reach Sender_Receiver.sender Sender_Receiver.receiver «w» →
      (Network.SealedOnce «w».seen Network.Ops.key) := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem only_what_was_given_is_kept : 
    ∀ «w» : Network.World Sender Receiver, Network.Reach Sender_Receiver.sender Sender_Receiver.receiver «w» →
      Network.Holds ((((Receiver.«last» «w».b).map (·.2)) >>= fun «·1» => some ((«·1» = (Network.Ops.pub (0#64))))) >>= fun «·3» => ((((Receiver.«last» «w».b).map (·.2)) >>= fun «·2» => some ((«·2» ∈ «w».given_a))) >>= fun «·4» => some ((«·3» ∨ «·4»)))) := by
  have pp_pub : ∀ (t : Network.Term) (c : Nat), Network.Part t (.pub c) → t = .pub c := by
    intro t c hp
    cases hp
    rfl
  have pp_secret : ∀ (t : Network.Term) (c : Nat), Network.Part t (.secret c) → t = .secret c := by
    intro t c hp
    cases hp
    rfl
  have pp_pair : ∀ (t a b : Network.Term), Network.Part t (.pair a b) →
      t = .pair a b ∨ Network.Part t a ∨ Network.Part t b := by
    intro t a b hp
    cases hp with
    | self => exact Or.inl rfl
    | first h1 => exact Or.inr (Or.inl h1)
    | second h1 => exact Or.inr (Or.inr h1)
  have pp_seal : ∀ (t k n p : Network.Term), Network.Part t (.seal k n p) →
      t = .seal k n p ∨ Network.Part t k ∨ Network.Part t n ∨ Network.Part t p := by
    intro t k n p hp
    cases hp with
    | self => exact Or.inl rfl
    | key h1 => exact Or.inr (Or.inl h1)
    | nonce h1 => exact Or.inr (Or.inr (Or.inl h1))
    | plain h1 => exact Or.inr (Or.inr (Or.inr h1))
  have pubinj : ∀ (a b : BitVec 64), Network.Ops.pub a = Network.Ops.pub b → a.toNat = b.toNat := by
    intro a b e
    unfold Network.Ops.pub at e
    exact Network.Term.pub.inj e
  have mapinv : ∀ {α β : Type} (f : α → β) (o : Option α) (b : β), Option.map f o = some b →
      ∃ x, o = some x ∧ f x = b := by
    intro α β f o b hm
    cases o with
    | none => simp at hm
    | some x => exact ⟨x, rfl, Option.some.inj hm⟩
  have memo : ∀ (X : Network.Term) (l : List Network.Term) (s : Network.Term), s ∈ [X] ++ l → s = X ∨ s ∈ l := by
    intro X l s hs
    rcases List.mem_append.mp hs with h1 | h1
    · exact Or.inl (List.mem_singleton.mp h1)
    · exact Or.inr h1
  have noseal0 : ∀ (n p : Network.Term),
      ¬ Network.Part (.seal (.secret 0) n p) (.pair (Network.Ops.pub 0#64) (Network.Ops.pub 0#64)) := by
    intro n p hp
    rcases pp_pair _ _ _ hp with e | e | e
    · cases e
    · have e' := pp_pub _ _ e
      simp [Network.Ops.pub] at e'
    · have e' := pp_pub _ _ e
      simp [Network.Ops.pub] at e'
  have actS : ∀ (me : Sender) (x : Network.Term) (r : Sender × Network.Term),
      me.cipher = .secret 0 → Sender.act me x = some r →
      (me.count = -1#64 ∧ r = (me, .pair (Network.Ops.pub 0#64) (Network.Ops.pub 0#64))) ∨
      (me.count ≠ -1#64 ∧ r = ({ me with count := me.count + 1#64 },
          .pair (Network.Ops.pub me.count) (.seal me.cipher (Network.Ops.pub me.count) x))) := by
    intro me x r hc h
    by_cases hk : me.count = -1#64
    · left
      refine ⟨hk, ?_⟩
      simp [Sender.act, hk, Network.Ops.pub, Network.Ops.pair] at h
      subst h
      rfl
    · right
      refine ⟨hk, ?_⟩
      unfold Sender.act at h
      rw [if_neg hk] at h
      simp [Network.Ops.pub, Network.Ops.seal, hc] at h
      subst h
      simp [Network.Ops.pub, Network.Ops.seal, Network.Ops.pair, hc]
  have recvS : ∀ (me : Sender) (t : Network.Term) (r : Sender × Network.Term),
      Sender.receive me t = some r → r.1 = me ∧ r.2 = .pair (Network.Ops.pub 0#64) (Network.Ops.pub 0#64) := by
    intro me t r h
    simp [Sender.receive, Network.Ops.pub, Network.Ops.pair] at h
    subst h
    simp [Network.Ops.pub, Network.Ops.pair]
  have actR : ∀ (me : Receiver) (x : Network.Term) (r : Receiver × Network.Term),
      Receiver.act me x = some r → r.1 = me ∧ r.2 = .pair (Network.Ops.pub 0#64) (Network.Ops.pub 0#64) := by
    intro me x r h
    simp [Receiver.act, Network.Ops.pub, Network.Ops.pair] at h
    subst h
    simp [Network.Ops.pub, Network.Ops.pair]
  have oi : ∀ (k n t : Network.Term), Network.Ops.opens k n t = true →
      ∃ k' n' p, t = .seal k' n' p ∧ k' = k ∧ n' = n ∧ Network.Ops.opened_in k n t = p := by
    intro k n t h
    cases t with
    | pub m => simp [Network.Ops.opens] at h
    | secret m => simp [Network.Ops.opens] at h
    | pair a b => simp [Network.Ops.opens] at h
    | «seal» k' n' p =>
      simp [Network.Ops.opens] at h
      obtain ⟨⟨hs, h1⟩, h2⟩ := h
      exact ⟨k', n', p, rfl, h1, h2, by simp [Network.Ops.opened_in, Network.Ops.opens, Network.Ops.opened, hs, h1, h2]⟩
  have recvR : ∀ (me : Receiver) (x : BitVec 64) (got : Network.Term) (r : Receiver × Network.Term),
      me.cipher = .secret 0 → Receiver.receive me x got = some r →
      r.2 = .pair (Network.Ops.pub 0#64) (Network.Ops.pub 0#64) ∧ r.1.cipher = me.cipher ∧
      (r.1.kept = me.kept ∨ ∃ a n p, got = .pair a (.seal (.secret 0) (Network.Ops.pub n) p) ∧ r.1.kept = p) := by
    intro me x got r hc h
    unfold Receiver.receive at h
    cases got with
    | pub m =>
      simp [Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.pub, Network.Ops.opens, Network.Ops.opened_in, Network.Ops.opened] at h
      subst h
      exact ⟨rfl, rfl, Or.inl rfl⟩
    | secret m =>
      simp [Network.Ops.first, Network.Ops.second, Network.Ops.is_pub] at h
      subst h
      exact ⟨rfl, rfl, Or.inl rfl⟩
    | pair a b =>
      cases a with
      | pub m =>
        simp [Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number] at h
        split at h
        · by_cases hop : Network.Ops.opens me.cipher (Network.Ops.pub (BitVec.ofNat 64 m)) b = true
          · obtain ⟨k', n', p, rfl, h1, h2, hk⟩ := oi _ _ _ hop
            have hk0 : k' = .secret 0 := h1.trans hc
            subst hk0
            subst h2
            simp [hop, hk] at h
            subst h
            exact ⟨rfl, rfl, Or.inr ⟨Network.Term.pub m, BitVec.ofNat 64 m, p, rfl, rfl⟩⟩
          · simp [hop, Network.Ops.opened_in] at h
            subst h
            exact ⟨rfl, rfl, Or.inl rfl⟩
        · simp at h
          subst h
          exact ⟨rfl, rfl, Or.inl rfl⟩
      | secret m =>
        simp [Network.Ops.first, Network.Ops.second, Network.Ops.is_pub] at h
        subst h
        exact ⟨rfl, rfl, Or.inl rfl⟩
      | pair c d =>
        simp [Network.Ops.first, Network.Ops.second, Network.Ops.is_pub] at h
        subst h
        exact ⟨rfl, rfl, Or.inl rfl⟩
      | «seal» k n p =>
        simp [Network.Ops.first, Network.Ops.second, Network.Ops.is_pub] at h
        subst h
        exact ⟨rfl, rfl, Or.inl rfl⟩
    | «seal» k n p =>
      simp [Network.Ops.first, Network.Ops.second, Network.Ops.is_pub] at h
      subst h
      exact ⟨rfl, rfl, Or.inl rfl⟩
  have inv : ∀ (w : Network.World Sender Receiver),
      Network.Reach Sender_Receiver.sender Sender_Receiver.receiver w →
      (∀ s ∈ w.seen, Network.Covered 0 s) ∧
      (∀ s ∈ w.seen, ∀ n p, Network.Part (.seal (.secret 0) n p) s →
        (∃ c : BitVec 64, n = Network.Ops.pub c ∧ c.toNat < w.a.count.toNat) ∧ p ∈ w.given_a) ∧
      Network.SealedOnce w.seen (.secret 0) ∧
      w.a.cipher = .secret 0 ∧ w.b.cipher = .secret 0 ∧
      (w.b.kept = Network.Ops.pub 0#64 ∨ w.b.kept ∈ w.given_a) := by
    intro w hw
    induction hw with
    | @start a b sa sb =>
      have ea : Sender.new = some a := sa
      have eb : Receiver.new = some b := sb
      simp [Sender.new, Sender.raw, Receiver.new, Receiver.raw, Network.Ops.key, Network.Ops.pub] at ea eb
      subst ea eb
      simp [Network.SealedOnce, Network.Ops.key, Network.Ops.pub]
    | @to_a w t x a' out hprev hk hr ih =>
      obtain ⟨hA, hB, hC, hca, hcb, hF⟩ := ih
      have hr' : (Sender.receive w.a t).map (fun r => (r.1, [r.2])) = some (a', out) := hr
      obtain ⟨r, hr1, hr2⟩ := mapinv _ _ _ hr'
      obtain ⟨e1, e2⟩ := recvS _ _ _ hr1
      rw [e1, e2] at hr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr2
      dsimp only
      refine ⟨?_, ?_, ?_, hca, hcb, hF⟩
      · intro s hs
        rcases memo _ _ _ hs with rfl | hs
        · simp [Network.Covered, Network.Ops.pub]
        · exact hA s hs
      · intro s hs n p hp
        rcases memo _ _ _ hs with rfl | hs
        · exact absurd hp (noseal0 n p)
        · exact hB s hs n p hp
      · unfold Network.SealedOnce
        intro n p q s s' hs hs' hp hq
        rcases memo _ _ _ hs with rfl | hs
        · exact absurd hp (noseal0 n p)
        · rcases memo _ _ _ hs' with rfl | hs'
          · exact absurd hq (noseal0 n q)
          · exact hC n p q s s' hs hs' hp hq
    | @to_b w t x b' out hprev hk hr ih =>
      obtain ⟨hA, hB, hC, hca, hcb, hF⟩ := ih
      have hr' : (Receiver.receive w.b (BitVec.ofNat 64 x) t).map (fun r => (r.1, [r.2])) = some (b', out) := hr
      obtain ⟨r, hr1, hr2⟩ := mapinv _ _ _ hr'
      obtain ⟨e2, e1, ek⟩ := recvR _ _ _ _ hcb hr1
      rw [e2] at hr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr2
      dsimp only
      refine ⟨?_, ?_, ?_, hca, e1.trans hcb, ?_⟩
      · intro s hs
        rcases memo _ _ _ hs with rfl | hs
        · simp [Network.Covered, Network.Ops.pub]
        · exact hA s hs
      · intro s hs n p hp
        rcases memo _ _ _ hs with rfl | hs
        · exact absurd hp (noseal0 n p)
        · exact hB s hs n p hp
      · unfold Network.SealedOnce
        intro n p q s s' hs hs' hp hq
        rcases memo _ _ _ hs with rfl | hs
        · exact absurd hp (noseal0 n p)
        · rcases memo _ _ _ hs' with rfl | hs'
          · exact absurd hq (noseal0 n q)
          · exact hC n p q s s' hs hs' hp hq
      · rcases ek with e | ⟨a0, n, p, hgot, e⟩
        · rw [e]
          exact hF
        · subst hgot
          obtain ⟨s, hs, hps⟩ := Network.known_sealed hA hC (Network.Knows.snd hk)
          obtain ⟨_, hpg⟩ := hB s hs (Network.Ops.pub n) p hps
          rw [e]
          exact Or.inr hpg
    | @b_acts w i b' out hprev hr ih =>
      obtain ⟨hA, hB, hC, hca, hcb, hF⟩ := ih
      have hr' : (Receiver.act w.b (Network.given i)).map (fun r => (r.1, [r.2])) = some (b', out) := hr
      obtain ⟨r, hr1, hr2⟩ := mapinv _ _ _ hr'
      obtain ⟨e1, e2⟩ := actR _ _ _ hr1
      rw [e1, e2] at hr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr2
      dsimp only
      refine ⟨?_, ?_, ?_, hca, hcb, hF⟩
      · intro s hs
        rcases memo _ _ _ hs with rfl | hs
        · simp [Network.Covered, Network.Ops.pub]
        · exact hA s hs
      · intro s hs n p hp
        rcases memo _ _ _ hs with rfl | hs
        · exact absurd hp (noseal0 n p)
        · exact hB s hs n p hp
      · unfold Network.SealedOnce
        intro n p q s s' hs hs' hp hq
        rcases memo _ _ _ hs with rfl | hs
        · exact absurd hp (noseal0 n p)
        · rcases memo _ _ _ hs' with rfl | hs'
          · exact absurd hq (noseal0 n q)
          · exact hC n p q s s' hs hs' hp hq
    | @a_acts w i a' out hprev hr ih =>
      obtain ⟨hA, hB, hC, hca, hcb, hF⟩ := ih
      have hr' : (Sender.act w.a (Network.given i)).map (fun r => (r.1, [r.2])) = some (a', out) := hr
      obtain ⟨r, hr1, hr2⟩ := mapinv _ _ _ hr'
      rcases actS _ _ _ hca hr1 with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr2
        dsimp only
        refine ⟨?_, ?_, ?_, hca, hcb, ?_⟩
        · intro s hs
          rcases memo _ _ _ hs with rfl | hs
          · simp [Network.Covered, Network.Ops.pub]
          · exact hA s hs
        · intro s hs n p hp
          rcases memo _ _ _ hs with rfl | hs
          · exact absurd hp (noseal0 n p)
          · obtain ⟨hc, hpg⟩ := hB s hs n p hp
            exact ⟨hc, List.mem_cons_of_mem _ hpg⟩
        · unfold Network.SealedOnce
          intro n p q s s' hs hs' hp hq
          rcases memo _ _ _ hs with rfl | hs
          · exact absurd hp (noseal0 n p)
          · rcases memo _ _ _ hs' with rfl | hs'
            · exact absurd hq (noseal0 n q)
            · exact hC n p q s s' hs hs' hp hq
        · rcases hF with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr2
        dsimp only
        have Yinv : ∀ n p, Network.Part (.seal (.secret 0) n p)
            (.pair (Network.Ops.pub w.a.count) (.seal w.a.cipher (Network.Ops.pub w.a.count) (Network.given i))) →
            n = Network.Ops.pub w.a.count ∧ p = Network.given i := by
          intro n p hp
          rw [hca] at hp
          rcases pp_pair _ _ _ hp with e | e | e
          · cases e
          · have e' := pp_pub _ _ e
            simp [Network.Ops.pub] at e'
          · rcases pp_seal _ _ _ _ e with e2 | e2 | e2 | e2
            · obtain ⟨_, h2, h3⟩ := Network.Term.seal.inj e2
              exact ⟨h2, h3⟩
            · have e' := pp_secret _ _ e2
              simp at e'
            · have e' := pp_pub _ _ e2
              simp [Network.Ops.pub] at e'
            · unfold Network.given at e2
              have e' := pp_secret _ _ e2
              simp at e'
        refine ⟨?_, ?_, ?_, hca, hcb, ?_⟩
        · intro s hs
          rcases memo _ _ _ hs with rfl | hs
          · simp [Network.Covered, Network.Ops.pub, hca]
          · exact hA s hs
        · intro s hs n p hp
          rcases memo _ _ _ hs with rfl | hs
          · obtain ⟨hn, hp'⟩ := Yinv n p hp
            refine ⟨⟨w.a.count, hn, ?_⟩, ?_⟩
            · bv_omega
            · simp [hp']
          · obtain ⟨⟨c', hc', lt⟩, hpg⟩ := hB s hs n p hp
            exact ⟨⟨c', hc', by bv_omega⟩, List.mem_cons_of_mem _ hpg⟩
        · unfold Network.SealedOnce
          intro n p q s s' hs hs' hp hq
          rcases memo _ _ _ hs with rfl | hs
          · obtain ⟨hn, hp'⟩ := Yinv n p hp
            rcases memo _ _ _ hs' with rfl | hs'
            · obtain ⟨_, hq'⟩ := Yinv n q hq
              rw [hp', hq']
            · obtain ⟨⟨c', hc', lt⟩, _⟩ := hB s' hs' n q hq
              have h4 := pubinj _ _ (hn.symm.trans hc')
              exfalso
              omega
          · rcases memo _ _ _ hs' with rfl | hs'
            · obtain ⟨hn, hq'⟩ := Yinv n q hq
              obtain ⟨⟨c', hc', lt⟩, _⟩ := hB s hs n p hp
              have h4 := pubinj _ _ (hc'.symm.trans hn)
              exfalso
              omega
            · exact hC n p q s s' hs hs' hp hq
        · rcases hF with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h1)
  intro w h
  have hF := (inv w h).2.2.2.2.2
  rcases hF with e | e <;> simp [Receiver.last, Network.Holds, Network.After, e]

theorem a_term_again_changes_nothing : 
    ∀ «w» : Network.World Sender Receiver, Network.Reach Sender_Receiver.sender Sender_Receiver.receiver «w» →
      ∀ «t» ∈ «w».handed_b,
      ∀ «from» : BitVec 64,
      let «r» := «w».b;
      Network.After (Receiver.«receive» «r» «from» «t») fun («r», _) =>
      («r» = «w».b) := by
  -- What one receive does: it returns a state, and either leaves the state as it was, or accepts
  -- the term (its nonce is new and it opens under the key), and then the next nonce is past it.
  have L : ∀ (r : Receiver) («from» : BitVec 64) (x : Network.Term),
      ∃ r' o, Receiver.receive r «from» x = some (r', o) ∧
      ((r' = r ∧ ¬ (Network.Ops.is_pub (Network.Ops.first x) = true ∧ r.next ≤ Network.Ops.number (Network.Ops.first x) ∧ Network.Ops.number (Network.Ops.first x) < 18446744073709551615#64 ∧ Network.Ops.opens r.cipher (Network.Ops.pub (Network.Ops.number (Network.Ops.first x))) (Network.Ops.second x) = true)) ∨
      (Network.Ops.is_pub (Network.Ops.first x) = true ∧ r.next ≤ Network.Ops.number (Network.Ops.first x) ∧ Network.Ops.number (Network.Ops.first x) < 18446744073709551615#64 ∧ Network.Ops.opens r.cipher (Network.Ops.pub (Network.Ops.number (Network.Ops.first x))) (Network.Ops.second x) = true ∧ r'.cipher = r.cipher ∧ r'.next = Network.Ops.number (Network.Ops.first x) + 1#64)) := by
    intro r «from» x
    by_cases hp : Network.Ops.is_pub (Network.Ops.first x) = true
    · by_cases hb : r.next ≤ Network.Ops.number (Network.Ops.first x) ∧ Network.Ops.number (Network.Ops.first x) < 18446744073709551615#64
      · by_cases ho : Network.Ops.opens r.cipher (Network.Ops.pub (Network.Ops.number (Network.Ops.first x))) (Network.Ops.second x) = true
        · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, hp, hb.1, hb.2, ho]
        · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, hp, hb.1, hb.2, ho]
      · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, hp, hb]
        exact Or.inl (fun h1 h2 => absurd ⟨h1, h2⟩ hb)
    · simp [Receiver.receive, hp]
  -- The invariant: no term handed to the receiver is one it would take again.
  have inv : ∀ w0 : Network.World Sender Receiver, Network.Reach Sender_Receiver.sender Sender_Receiver.receiver w0 →
      ∀ t0 ∈ w0.handed_b, ¬ (Network.Ops.is_pub (Network.Ops.first t0) = true ∧ w0.b.next ≤ Network.Ops.number (Network.Ops.first t0) ∧ Network.Ops.number (Network.Ops.first t0) < 18446744073709551615#64 ∧ Network.Ops.opens w0.b.cipher (Network.Ops.pub (Network.Ops.number (Network.Ops.first t0))) (Network.Ops.second t0) = true) := by
    intro w0 h0
    induction h0 with
    | start => intro t0 ht0; simp at ht0
    | to_a hw hk hr ih => dsimp only; exact ih
    | @to_b w1 t1 x1 b1 o1 hw hk hr ih =>
      dsimp only
      have hr2 : Option.map (fun r => (r.1, [r.2])) (Receiver.receive w1.b (BitVec.ofNat 64 x1) t1) = some (b1, o1) := hr
      obtain ⟨r2, o2, hq, hd⟩ := L w1.b (BitVec.ofNat 64 x1) t1
      have hb1 : r2 = b1 := by
        rw [hq] at hr2
        simp at hr2
        exact hr2.1
      subst hb1
      rcases hd with ⟨e, hn⟩ | ⟨c1, c2, c3, c4, hcip, hnext⟩
      · subst e
        intro t0 ht0
        rcases List.mem_cons.mp ht0 with h0 | h0
        · subst h0; exact hn
        · exact ih t0 h0
      · intro t0 ht0
        rcases List.mem_cons.mp ht0 with h0 | h0
        · subst h0
          rintro ⟨p1, p2, p3, p4⟩
          bv_omega
        · rintro ⟨q1, q2, q3, q4⟩
          exact ih t0 h0 ⟨q1, by bv_omega, q3, by rw [← hcip]; exact q4⟩
    | a_acts hw hact ih => dsimp only; exact ih
    | @b_acts w1 i1 b1 o1 hw hact ih =>
      dsimp only
      have hb1 : w1.b = b1 := by
        have h2 : Option.map (fun r => (r.1, [r.2])) (Receiver.act w1.b (Network.given i1)) = some (b1, o1) := hact
        simp [Receiver.act] at h2
        exact h2.1
      subst hb1
      exact ih
  intro w h t ht «from»
  dsimp only
  obtain ⟨r', o', hq, hd⟩ := L w.b «from» t
  have hC := inv w h t ht
  rw [hq]
  rcases hd with ⟨e, _⟩ | ⟨c1, c2, c3, c4, _, _⟩
  · exact e
  · exact (hC ⟨c1, c2, c3, c4⟩).elim

theorem nothing_the_network_makes_is_kept_but_what_was_given : 
    ∀ «w» : Network.World Sender Receiver, Network.Reach Sender_Receiver.sender Sender_Receiver.receiver «w» →
      ∀ «t» : Network.Term, Network.Knows «w».seen «t» →
      ∀ «from» : BitVec 64,
      let «taken» := «w».b;
      Network.After (Receiver.«receive» «taken» «from» «t») fun («taken», _) =>
      Network.Holds ((((Receiver.«last» «taken»).map (·.2)) >>= fun «·1» => some ((«·1» = (Network.Ops.pub (0#64))))) >>= fun «·3» => ((((Receiver.«last» «taken»).map (·.2)) >>= fun «·2» => some ((«·2» ∈ «w».given_a))) >>= fun «·4» => some ((«·3» ∨ «·4»)))) := by
  intro w h t ht «from»
  dsimp only
  have L : ∀ (r : Receiver) («from» : BitVec 64) (x : Network.Term),
      ∃ r' o, Receiver.receive r «from» x = some (r', o) ∧
      ((r' = r ∧ ¬ (Network.Ops.is_pub (Network.Ops.first x) = true ∧ r.next ≤ Network.Ops.number (Network.Ops.first x) ∧ Network.Ops.number (Network.Ops.first x) < 18446744073709551615#64 ∧ Network.Ops.opens r.cipher (Network.Ops.pub (Network.Ops.number (Network.Ops.first x))) (Network.Ops.second x) = true)) ∨
      (Network.Ops.is_pub (Network.Ops.first x) = true ∧ r.next ≤ Network.Ops.number (Network.Ops.first x) ∧ Network.Ops.number (Network.Ops.first x) < 18446744073709551615#64 ∧ Network.Ops.opens r.cipher (Network.Ops.pub (Network.Ops.number (Network.Ops.first x))) (Network.Ops.second x) = true ∧ r'.cipher = r.cipher ∧ r'.next = Network.Ops.number (Network.Ops.first x) + 1#64)) := by
    intro r «from» x
    by_cases hp : Network.Ops.is_pub (Network.Ops.first x) = true
    · by_cases hb : r.next ≤ Network.Ops.number (Network.Ops.first x) ∧ Network.Ops.number (Network.Ops.first x) < 18446744073709551615#64
      · by_cases ho : Network.Ops.opens r.cipher (Network.Ops.pub (Network.Ops.number (Network.Ops.first x))) (Network.Ops.second x) = true
        · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, hp, hb.1, hb.2, ho]
        · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, hp, hb.1, hb.2, ho]
      · simp [Receiver.receive, Receiver.receive.block1, Receiver.receive.block2, Receiver.receive.block3, hp, hb]
        exact Or.inl (fun h1 h2 => absurd ⟨h1, h2⟩ hb)
    · simp [Receiver.receive, hp]
  obtain ⟨r', o', hq, _⟩ := L w.b «from» t
  have hr : Sender_Receiver.receiver.receive w.b «from».toNat t = some (r', [o']) := by
    show Option.map (fun r => (r.1, [r.2])) (Receiver.receive w.b (BitVec.ofNat 64 «from».toNat) t) = some (r', [o'])
    have hf : BitVec.ofNat 64 «from».toNat = «from» := by simp
    rw [hf, hq] <;> rfl
  have h2 := only_what_was_given_is_kept _ (Network.Reach.to_b h ht hr)
  rw [hq]
  exact h2

theorem what_is_sent_is_kept : 
    Network.After Sender.new fun «s» =>
      Network.After Receiver.new fun «r» =>
      Network.After (Sender.«act» «s» (Network.Ops.pub (7#64))) fun («s», «m») =>
      Network.After (Receiver.«receive» «r» (5#64) «m») fun («r», _) =>
      Network.Holds ((((Receiver.«last» «r»).map (·.2)) >>= fun «·1» => some ((«·1» = (Network.Ops.pub (7#64))))) >>= fun «·3» => ((((Receiver.«replies_to» «r»).map (·.2)) >>= fun «·2» => some ((«·2» = (5#64)))) >>= fun «·4» => some ((«·3» ∧ «·4»)))) := by
  first | (intros; simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind)

theorem a_receiver_never_replies_to_1000 :
    ∀ «from» : BitVec 64,
      Network.After Sender.new fun «s» =>
      Network.After Receiver.new fun «r» =>
      let «q» := «r»;
      Network.After (Sender.«act» «s» (Network.Ops.pub (7#64))) fun («s», «m») =>
      Network.After (Receiver.«receive» «q» «from» «m») fun («q», _) =>
      Network.Holds (((Receiver.«replies_to» «r»).map (·.2)) >>= fun «·1» => some ((«·1» ≠ (1000#64)))) := by
  first | (intros; simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind)

/-- Everything owed. -/
theorem owed : Sender_ReceiverClaims.Owed where
  «an honest run accepts» := accepts
  «Sender reads datagrams through the codec» := ⟨wireSender_start, wireSender_receive, wireSender_garbage, wireSender_act⟩
  «Receiver reads datagrams through the codec» := ⟨wireReceiver_start, wireReceiver_receive, wireReceiver_garbage, wireReceiver_act⟩
  «an honest run of datagrams accepts» := datagrams_accept
  «secrets_are_kept» := secrets_are_kept
  «no_nonce_twice» := no_nonce_twice
  «only_what_was_given_is_kept» := only_what_was_given_is_kept
  «a_term_again_changes_nothing» := a_term_again_changes_nothing
  «nothing_the_network_makes_is_kept_but_what_was_given» := nothing_the_network_makes_is_kept_but_what_was_given
  «what_is_sent_is_kept» := what_is_sent_is_kept
  «a_receiver_never_replies_to_1000» := a_receiver_never_replies_to_1000

end Proof
end Sender_ReceiverClaims
