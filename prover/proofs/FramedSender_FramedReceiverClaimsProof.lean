import FramedSender_FramedReceiverClaimsOwed
import NetworkFacts

/-! The proof of what claims/FramedSender_FramedReceiver.claims.cpp claims of the exchange: a DRAFT by draft.py. Nothing
here is trusted, and nothing here says what is owed: that is `FramedSender_FramedReceiverClaims.Owed`. Each statement was tried
by the automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FramedSender_FramedReceiverClaims
namespace Proof

/-- What every run sends: each term covered (no secret but under the key), and no nonce twice under
the key. Once this is proved, every claim that the network knows no secret follows by
`Network.Sent.unknown` (NetworkFacts.lean); a proof of it reasons about what the ends send, by
induction over `Network.Reach`, and never about `Network.Knows`. -/
theorem sent : Network.Sent FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver 0 := by
  -- what the sender's act_gives gives back: the state unchanged, and the term
  have hG : ∀ (me : FramedSender) (g : Network.Term) (me' : FramedSender) (t : Network.Term),
      FramedSender.act_gives me g = some (me', t) →
      me' = me ∧ ((me.count = -1#64 ∧ t = Network.Ops.pub 0#64) ∨
        (me.count ≠ -1#64 ∧ t = Network.Ops.pair (Network.Ops.pub me.count)
          (Network.Ops.pair (Network.Ops.pub me.count) (Network.Ops.pair (Network.Ops.pub 1#64) g)))) := by
    intro me g me' t h
    simp [FramedSender.act_gives] at h
    split at h
    · simp_all
    · obtain ⟨rfl, rfl⟩ := h
      simp_all
  -- what the sender's act gives back: its count moves on by one, unless it is spent
  have hU : ∀ (me : FramedSender) (g : Network.Term) (me' : FramedSender) (u : Unit),
      FramedSender.act me g = some (me', u) →
      (me.count = -1#64 ∧ me' = me) ∨ (me.count ≠ -1#64 ∧ me' = { me with count := me.count + 1#64 }) := by
    intro me g me' u h
    simp [FramedSender.act] at h
    split at h <;> simp_all
  -- what the sender's step gives back: nothing once its count is spent, else one frame under its count
  have hact : ∀ (me : FramedSender) (i : Nat) (me' : FramedSender) (out : List Network.Term),
      FramedSender_FramedReceiver.framedSender.act me i = some (me', out) →
      (me.count = -1#64 ∧ me' = me ∧ out = []) ∨
      (me.count ≠ -1#64 ∧ me' = { me with count := me.count + 1#64 } ∧
        out = [.pair (.pub me.count.toNat) (.seal (.secret 0) (.pub me.count.toNat)
          (.pair (.pub me.count.toNat) (.pair (.pub 1) (Network.given i))))]) := by
    intro me i me' out h
    have hlt : me.count.toNat < 2 ^ 64 := me.count.isLt
    rcases hg : FramedSender.act_gives me (Network.given i) with _ | ⟨me2, t⟩
    · simp [FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedSenderInner,
        Network.Frames.terms, hg, bind, Option.bind, pure, Option.map] at h
    · rcases ha : FramedSender.act me (Network.given i) with _ | ⟨me3, u⟩
      · simp [FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedSenderInner,
          Network.Frames.terms, hg, ha, bind, Option.bind, pure, Option.map] at h
      · obtain ⟨rfl, hcase⟩ := hG _ _ _ _ hg
        rcases hU _ _ _ _ ha with ⟨hc3, rfl⟩ | ⟨hc3, rfl⟩ <;>
          rcases hcase with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;>
          simp [FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedSenderInner,
            Network.Frames.terms, hg, ha, Network.Frames.sends, Network.Frames.toSend,
            Network.Frames.sealed, Network.Frames.K, Network.Ops.pub, Network.Ops.pair, hlt,
            bind, Option.bind, pure, Option.map] at h <;>
          simp_all
  -- the sender's receive gives back nothing and keeps its state
  have hrecvS : ∀ (me : FramedSender) (x : Nat) (t : Network.Term) (me' : FramedSender)
      (out : List Network.Term),
      FramedSender_FramedReceiver.framedSender.receive me x t = some (me', out) → me' = me ∧ out = [] := by
    intro me x t me' out h
    simp [FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedSenderInner,
      Network.Frames.terms, FramedSender.receive_gives, FramedSender.receive, Network.Frames.sends,
      Network.Frames.toSend, Network.Ops.pub, bind, Option.bind, pure, Option.map] at h
    simp_all
  -- the receiver's receive gives the constant pub 0 (which sends nothing), and keeps what it says
  have hRecvR : ∀ (me : FramedReceiver) (x : Nat) (t : Network.Term) (me' : FramedReceiver)
      (out : List Network.Term),
      FramedSender_FramedReceiver.framedReceiver.receive me x t = some (me', out) → out = [] := by
    intro me x t me' out h
    rcases hq : FramedReceiver.receive me (BitVec.ofNat 64 x) (Network.Frames.unframe t) with _ | ⟨me2, o⟩
    · simp [FramedSender_FramedReceiver.framedReceiver, FramedSender_FramedReceiver.framedReceiverInner,
        Network.Frames.terms, FramedReceiver.receive_gives, hq, bind, Option.bind, pure, Option.map] at h
    · simp [FramedSender_FramedReceiver.framedReceiver, FramedSender_FramedReceiver.framedReceiverInner,
        Network.Frames.terms, FramedReceiver.receive_gives, hq, Network.Frames.sends,
        Network.Frames.toSend, Network.Ops.pub, bind, Option.bind, pure, Option.map] at h
      simp_all
  have hActR : ∀ (me : FramedReceiver) (i : Nat) (me' : FramedReceiver) (out : List Network.Term),
      FramedSender_FramedReceiver.framedReceiver.act me i = some (me', out) → out = [] := by
    intro me i me' out h
    simp [FramedSender_FramedReceiver.framedReceiver, FramedSender_FramedReceiver.framedReceiverInner,
      Network.Frames.terms, FramedReceiver.act_gives, FramedReceiver.act, Network.Frames.sends,
      Network.Frames.toSend, Network.Ops.pub, bind, Option.bind, pure, Option.map] at h
    simp_all
  -- one more frame, under the count the sender has just spent: every count sent is below the next
  have grow : ∀ (cnt : BitVec 64) (seen : List Network.Term) (i : Nat), cnt ≠ -1#64 →
      (∀ s ∈ seen, ∃ c j, c < cnt.toNat ∧
        s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j + 1)))))) →
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c j j', s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j + 1))))) →
        s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j' + 1))))) → j = j') →
      (∀ s ∈ Network.Term.pair (.pub cnt.toNat) (.seal (.secret 0) (.pub cnt.toNat)
          (.pair (.pub cnt.toNat) (.pair (.pub 1) (.secret (i + 1))))) :: seen,
        ∃ c j, c < (cnt + 1#64).toNat ∧
          s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j + 1)))))) ∧
      (∀ s ∈ Network.Term.pair (.pub cnt.toNat) (.seal (.secret 0) (.pub cnt.toNat)
          (.pair (.pub cnt.toNat) (.pair (.pub 1) (.secret (i + 1))))) :: seen,
        ∀ s' ∈ Network.Term.pair (.pub cnt.toNat) (.seal (.secret 0) (.pub cnt.toNat)
          (.pair (.pub cnt.toNat) (.pair (.pub 1) (.secret (i + 1))))) :: seen,
        ∀ c j j', s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j + 1))))) →
          s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j' + 1))))) → j = j') := by
    intro cnt seen i hc i1 i2
    have hcnt : (cnt + 1#64).toNat = cnt.toNat + 1 := by bv_omega
    refine ⟨fun s hs => ?_, fun s hs s' hs' c j j' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hL
      · exact ⟨cnt.toNat, i, by omega, rfl⟩
      · obtain ⟨c, j, hlt, h⟩ := i1 s hL
        exact ⟨c, j, by omega, h⟩
    · rcases List.mem_cons.mp hs with rfl | hL <;> rcases List.mem_cons.mp hs' with rfl | hL'
      · simp only [Network.Term.pair.injEq, Network.Term.pub.injEq, Network.Term.seal.injEq,
          Network.Term.secret.injEq, true_and, and_true] at h1 h2
        omega
      · obtain ⟨c3, j3, hlt, h3⟩ := i1 s' hL'
        subst h3
        simp only [Network.Term.pair.injEq, Network.Term.pub.injEq, Network.Term.seal.injEq,
          Network.Term.secret.injEq, true_and, and_true] at h1 h2
        omega
      · obtain ⟨c3, j3, hlt, h3⟩ := i1 s hL
        subst h3
        simp only [Network.Term.pair.injEq, Network.Term.pub.injEq, Network.Term.seal.injEq,
          Network.Term.secret.injEq, true_and, and_true] at h1 h2
        omega
      · exact i2 s hL s' hL' c j j' h1 h2
  -- what every run has sent: each frame is the sender's under a count below its own, no count twice
  have inv : ∀ w : Network.World FramedSender FramedReceiver,
      Network.Reach FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver w →
      (∀ s ∈ w.seen, ∃ c j, c < w.a.count.toNat ∧
        s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j + 1)))))) ∧
      (∀ s ∈ w.seen, ∀ s' ∈ w.seen, ∀ c j j', s = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j + 1))))) →
        s' = .pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j' + 1))))) → j = j') := by
    intro w h
    induction h with
    | start sa sb =>
      simp
    | @to_a w' t x a' out hr hk hrecv ih =>
      obtain ⟨rfl, rfl⟩ := hrecvS _ _ _ _ _ hrecv
      exact ih
    | @to_b w' t x b' out hr hk hrecv ih =>
      have ho := hRecvR _ _ _ _ _ hrecv
      subst ho
      exact ih
    | @a_acts w' i a' out hr hact' ih =>
      obtain ⟨i1, i2⟩ := ih
      rcases hact _ _ _ _ hact' with ⟨hc, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
      · exact ⟨i1, i2⟩
      · exact grow _ _ _ hc i1 i2
    | @b_acts w' i b' out hr hact' ih =>
      have ho := hActR _ _ _ _ hact'
      subst ho
      exact ih
  unfold Network.Sent
  intro w hw
  obtain ⟨P, Q⟩ := inv w hw
  -- a seal under the key, in a frame the sender sent, is its own nonce and payload
  have pick : ∀ (c j : Nat) (n p : Network.Term),
      Network.Part (.seal (.secret 0) n p)
        (.pair (.pub c) (.seal (.secret 0) (.pub c) (.pair (.pub c) (.pair (.pub 1) (.secret (j + 1)))))) →
      n = .pub c ∧ p = .pair (.pub c) (.pair (.pub 1) (.secret (j + 1))) := by
    intro c j n p h
    cases h with
    | first h1 => cases h1
    | second h2 =>
      cases h2 with
      | self => exact ⟨rfl, rfl⟩
      | key h3 => cases h3
      | nonce h3 => cases h3
      | plain h3 =>
        cases h3 with
        | first h4 => cases h4
        | second h4 =>
          cases h4 with
          | first h5 => cases h5
          | second h5 => cases h5
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨c, j, _, rfl⟩ := P s hs
    simp [Network.Covered]
  · unfold Network.SealedOnce
    intro n p q s s' hs hs' hp hq
    obtain ⟨c, j, _, rfl⟩ := P s hs
    obtain ⟨c', j', _, rfl⟩ := P s' hs'
    obtain ⟨hn, hp'⟩ := pick c j n p hp
    obtain ⟨hn', hq'⟩ := pick c' j' n q hq
    have hcc : c = c' := Network.Term.pub.inj (hn.symm.trans hn')
    subst hcc
    have hjj : j = j' := Q _ hs _ hs' _ _ _ rfl rfl
    rw [hp', hq', hjj]

theorem accepts : Network.Accepts FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver := by
  refine Network.accepts_a_to_b (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_
  intro h
  simp [Network.Frames.terms, Network.Frames.sends, Network.Frames.toSend, Network.Frames.unframe, Network.Frames.sealed, Network.Frames.K, FramedSender_FramedReceiver.framedSenderInner, FramedSender_FramedReceiver.framedReceiverInner, FramedSender.act_gives, FramedSender.act, FramedSender.new, FramedSender.raw, FramedReceiver.receive_gives, FramedReceiver.receive, FramedReceiver.receive.block1, FramedReceiver.receive.block2, FramedReceiver.new, FramedReceiver.raw, Network.given, Network.Ops.pub, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», BitVec.lt_def, BitVec.le_def] at h

theorem frames_reach : ∀ (F : Network.Frames.Spec), Network.Frames.Laws F →
    ∀ w, Network.Frames.Reach F (FramedSender_FramedReceiver.bytesFramedSender F) (FramedSender_FramedReceiver.bytesFramedReceiver F) w → Network.Reach FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver w := by
  exact fun _ hl _ h => Network.Frames.framed_reach hl h

theorem secrets_are_kept : 
    ∀ «w» : Network.World FramedSender FramedReceiver, Network.Reach FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) ∧
      ∀ «t» ∈ «w».given_a,
      ¬ (Network.Knows «w».seen «t») := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, FramedReceiver.Inv, FramedReceiver.raw, FramedReceiver.new, FramedReceiver.receive_gives, FramedReceiver.receive.block2, FramedReceiver.receive.block1, FramedReceiver.receive, FramedReceiver.act_gives, FramedReceiver.act, FramedReceiver.last, FramedReceiver.expects, FramedReceiver.replies_to, FramedSender_FramedReceiver.framedSenderInner, FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedReceiverInner, FramedSender_FramedReceiver.framedReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, FramedReceiver.Inv, FramedReceiver.raw, FramedReceiver.new, FramedReceiver.receive_gives, FramedReceiver.receive.block2, FramedReceiver.receive.block1, FramedReceiver.receive, FramedReceiver.act_gives, FramedReceiver.act, FramedReceiver.last, FramedReceiver.expects, FramedReceiver.replies_to, FramedSender_FramedReceiver.framedSenderInner, FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedReceiverInner, FramedSender_FramedReceiver.framedReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, FramedReceiver.Inv, FramedReceiver.raw, FramedReceiver.new, FramedReceiver.receive_gives, FramedReceiver.receive.block2, FramedReceiver.receive.block1, FramedReceiver.receive, FramedReceiver.act_gives, FramedReceiver.act, FramedReceiver.last, FramedReceiver.expects, FramedReceiver.replies_to, FramedSender_FramedReceiver.framedSenderInner, FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedReceiverInner, FramedSender_FramedReceiver.framedReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem no_nonce_twice : 
    ∀ «w» : Network.World FramedSender FramedReceiver, Network.Reach FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver «w» →
      (Network.SealedOnce «w».seen Network.Ops.key) := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, FramedReceiver.Inv, FramedReceiver.raw, FramedReceiver.new, FramedReceiver.receive_gives, FramedReceiver.receive.block2, FramedReceiver.receive.block1, FramedReceiver.receive, FramedReceiver.act_gives, FramedReceiver.act, FramedReceiver.last, FramedReceiver.expects, FramedReceiver.replies_to, FramedSender_FramedReceiver.framedSenderInner, FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedReceiverInner, FramedSender_FramedReceiver.framedReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, FramedReceiver.Inv, FramedReceiver.raw, FramedReceiver.new, FramedReceiver.receive_gives, FramedReceiver.receive.block2, FramedReceiver.receive.block1, FramedReceiver.receive, FramedReceiver.act_gives, FramedReceiver.act, FramedReceiver.last, FramedReceiver.expects, FramedReceiver.replies_to, FramedSender_FramedReceiver.framedSenderInner, FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedReceiverInner, FramedSender_FramedReceiver.framedReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [FramedSender.Inv, FramedSender.raw, FramedSender.new, FramedSender.act_gives, FramedSender.act, FramedSender.receive_gives, FramedSender.receive, FramedReceiver.Inv, FramedReceiver.raw, FramedReceiver.new, FramedReceiver.receive_gives, FramedReceiver.receive.block2, FramedReceiver.receive.block1, FramedReceiver.receive, FramedReceiver.act_gives, FramedReceiver.act, FramedReceiver.last, FramedReceiver.expects, FramedReceiver.replies_to, FramedSender_FramedReceiver.framedSenderInner, FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedReceiverInner, FramedSender_FramedReceiver.framedReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem owgk_sealed_covered (c : Nat) (g : Network.Term) :
    Network.Covered 0 (Network.Frames.sealed c g) := by
  simp [Network.Frames.sealed, Network.Frames.K, Network.Covered]

theorem owgk_unframe (t : Network.Term) :
    Network.Frames.unframe t = .pub 0 ∨
      ∃ n q, t = .pair (.pub n) (.seal (.secret 0) (.pub n) q) ∧
        Network.Frames.unframe t = .pair (.pub n) q := by
  cases t with
  | pub m => exact Or.inl rfl
  | secret m => exact Or.inl rfl
  | «seal» k n p => exact Or.inl rfl
  | pair a b =>
    cases a with
    | pub n =>
      cases b with
      | «seal» k nn p =>
        cases k with
        | secret j =>
          by_cases hj : j = 0
          · subst hj
            cases nn with
            | pub m =>
              by_cases hn : n = m
              · subst hn
                exact Or.inr ⟨n, p, rfl, by simp [Network.Frames.unframe]⟩
              · exact Or.inl (by simp [Network.Frames.unframe, hn])
            | _ => exact Or.inl rfl
          · exact Or.inl (by simp [Network.Frames.unframe, hj])
        | _ => exact Or.inl rfl
      | _ => exact Or.inl rfl
    | _ => exact Or.inl rfl

/-- A payload the sender seals has no seal in it: the one thing the claim's sealed part can be. -/
theorem owgk_no_seal {k n q : Network.Term} {c i : Nat} :
    ¬ Network.Part (.seal k n q) (.pair (.pub c) (.pair (.pub 1) (Network.given i))) := by
  intro h
  cases h with
  | first h1 => cases h1
  | second h1 =>
    cases h1 with
    | first h2 => cases h2
    | second h2 =>
      unfold Network.given at h2
      cases h2

theorem owgk_sealed_part {c i : Nat} {n q : Network.Term}
    (h : Network.Part (.seal (.secret 0) n q) (Network.Frames.sealed c (.pair (.pub c) (.pair (.pub 1) (Network.given i))))) :
    n = .pub c ∧ q = .pair (.pub c) (.pair (.pub 1) (Network.given i)) := by
  simp only [Network.Frames.sealed, Network.Frames.K] at h
  cases h with
  | first h1 => cases h1
  | second h1 =>
    cases h1 with
    | self => exact ⟨rfl, rfl⟩
    | key h2 => cases h2
    | nonce h2 => cases h2
    | plain h2 => exact (owgk_no_seal h2).elim

/-- What the receiver keeps of a term it is handed: nothing new, or the second of the second of
the payload, which the claim's invariant says is a given value. -/
theorem owgk_fr (me : FramedReceiver) (y : BitVec 64) (got : Network.Term) (me' : FramedReceiver)
    (hg : got = .pub 0 ∨ ∃ a q, got = .pair a q)
    (h : FramedReceiver.receive me y got = some (me', ())) :
    me'.kept = me.kept ∨ ∃ a q, got = .pair a q ∧ me'.kept = Network.Ops.second (Network.Ops.second q) := by
  rcases hg with rfl | ⟨a, q, rfl⟩
  · simp [FramedReceiver.receive, Network.Ops.is_pub] at h
    subst h
    simp
  · simp [FramedReceiver.receive, FramedReceiver.receive.block1, FramedReceiver.receive.block2,
      Network.Ops.is_pub, Network.Ops.first, Network.Ops.second, Network.Ops.number, Network.Ops.pub] at h
    repeat' split at h
    all_goals (try simp at h)
    all_goals first
      | (simp_all [Network.Ops.second, Network.Ops.first, Network.Ops.pub]; done)
      | (right; refine ⟨_, _, rfl, ?_⟩; subst h; simp_all [Network.Ops.second])

theorem owgk_recv_b (s : FramedReceiver) (x : Nat) (t : Network.Term) (s' : FramedReceiver)
    (out : List Network.Term)
    (h : FramedSender_FramedReceiver.framedReceiver.receive s x t = some (s', out)) :
    out = [] ∧ (s'.kept = s.kept ∨ ∃ a q, Network.Frames.unframe t = .pair a q ∧
      s'.kept = Network.Ops.second (Network.Ops.second q)) := by
  have hg : Network.Frames.unframe t = .pub 0 ∨ ∃ a q, Network.Frames.unframe t = .pair a q := by
    rcases owgk_unframe t with h0 | ⟨n, q, _, h0⟩
    · exact Or.inl h0
    · exact Or.inr ⟨_, _, h0⟩
  cases hR : FramedReceiver.receive s (BitVec.ofNat 64 x) (Network.Frames.unframe t) with
  | none =>
    simp [FramedSender_FramedReceiver.framedReceiver, FramedSender_FramedReceiver.framedReceiverInner,
      Network.Frames.terms, FramedReceiver.receive_gives, hR] at h
  | some p =>
    obtain ⟨s2, ⟨⟩⟩ := p
    have hkept := owgk_fr _ _ _ _ hg hR
    simp [FramedSender_FramedReceiver.framedReceiver, FramedSender_FramedReceiver.framedReceiverInner,
      Network.Frames.terms, Network.Frames.sends, Network.Frames.toSend, FramedReceiver.receive_gives, hR,
      Network.Ops.pub] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, hkept⟩

theorem owgk_recv_act (s : FramedReceiver) (i : Nat) (s' : FramedReceiver) (out : List Network.Term)
    (h : FramedSender_FramedReceiver.framedReceiver.act s i = some (s', out)) :
    s' = s ∧ out = [] := by
  simp [FramedSender_FramedReceiver.framedReceiver, FramedSender_FramedReceiver.framedReceiverInner,
    Network.Frames.terms, FramedReceiver.act_gives, FramedReceiver.act, Network.Frames.sends,
    Network.Frames.toSend, Network.Ops.pub] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem owgk_sender_recv (s : FramedSender) (x : Nat) (t : Network.Term) (s' : FramedSender)
    (out : List Network.Term)
    (h : FramedSender_FramedReceiver.framedSender.receive s x t = some (s', out)) :
    s' = s ∧ out = [] := by
  simp [FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedSenderInner,
    Network.Frames.terms, FramedSender.receive_gives, FramedSender.receive, Network.Frames.sends,
    Network.Frames.toSend, Network.Ops.pub] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem owgk_sender_act (s : FramedSender) (i : Nat) (s' : FramedSender) (out : List Network.Term)
    (h : FramedSender_FramedReceiver.framedSender.act s i = some (s', out)) :
    (s.count = -1#64 ∧ s' = s ∧ out = []) ∨
      (s.count ≠ -1#64 ∧ s'.count = s.count + 1#64 ∧
        out = [Network.Frames.sealed s.count.toNat
          (.pair (.pub s.count.toNat) (.pair (.pub 1) (Network.given i)))]) := by
  by_cases hk : s.count = -1#64
  · left
    have hk' : s.count = 18446744073709551615#64 := hk
    simp [FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedSenderInner,
      Network.Frames.terms, FramedSender.act_gives, FramedSender.act, hk, Network.Frames.sends,
      Network.Frames.toSend, Network.Ops.pub, hk'] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hk, rfl, rfl⟩
  · right
    have hk' : ¬ s.count = 18446744073709551615#64 := hk
    have hlt : s.count.toNat < 18446744073709551616 := s.count.isLt
    simp [FramedSender_FramedReceiver.framedSender, FramedSender_FramedReceiver.framedSenderInner,
      Network.Frames.terms, FramedSender.act_gives, FramedSender.act, hk, Network.Frames.sends,
      Network.Frames.toSend, Network.Ops.pub, Network.Ops.pair, hlt, hk'] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hk, rfl, rfl⟩

theorem owgk_lt {x : BitVec 64} (h : x ≠ -1#64) : x.toNat < (x + 1#64).toNat := by
  bv_omega

theorem owgk_inv (w : Network.World FramedSender FramedReceiver)
    (h : Network.Reach FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver w) :
    (∀ s ∈ w.seen, Network.Covered 0 s) ∧
    (∀ s ∈ w.seen, ∀ n q, Network.Part (.seal (.secret 0) n q) s →
        ∃ c : Nat, n = .pub c ∧ c < w.a.count.toNat ∧
          ∃ g, q = .pair (.pub c) (.pair (.pub 1) g) ∧ g ∈ w.given_a) ∧
    Network.SealedOnce w.seen (.secret 0) ∧
    (w.b.kept = .pub 0 ∨ w.b.kept ∈ w.given_a) := by
  induction h with
  | @start a b sa sb =>
    have ea : FramedSender.new = some a := sa
    have eb : FramedReceiver.new = some b := sb
    simp [FramedSender.new, FramedSender.raw, FramedReceiver.new, FramedReceiver.raw,
      Network.Ops.pub] at ea eb
    subst ea eb
    simp [Network.SealedOnce, Network.Ops.pub]
  | @to_a w t x a' out hprev hk hr ih =>
    obtain ⟨hA, hB, hC, hF⟩ := ih
    obtain ⟨rfl, rfl⟩ := owgk_sender_recv _ _ _ _ _ hr
    exact ⟨hA, hB, hC, hF⟩
  | @to_b w t x b' out hprev hk hr ih =>
    obtain ⟨hA, hB, hC, hF⟩ := ih
    obtain ⟨rfl, hkey⟩ := owgk_recv_b _ _ _ _ _ hr
    have hfin : b'.kept = .pub 0 ∨ b'.kept ∈ w.given_a := by
      rcases hkey with e | ⟨a, q, hu, e⟩
      · rw [e]; exact hF
      · rcases owgk_unframe t with h0 | ⟨n, q2, ht, h2⟩
        · rw [h0] at hu; cases hu
        · rw [h2] at hu
          obtain ⟨-, hq⟩ := Network.Term.pair.inj hu
          rw [hq] at ht
          subst ht
          have hk2 : Network.Knows w.seen (.seal (.secret 0) (.pub n) q) := Network.Knows.snd hk
          obtain ⟨s, hs, hps⟩ := Network.known_sealed hA hC hk2
          obtain ⟨c, -, -, g, hqg, hgm⟩ := hB s hs (.pub n) q hps
          right
          rw [e, hqg]
          simpa [Network.Ops.second] using hgm
    exact ⟨hA, hB, hC, hfin⟩
  | @a_acts w i a' out hprev hr ih =>
    obtain ⟨hA, hB, hC, hF⟩ := ih
    rcases owgk_sender_act _ _ _ _ hr with ⟨hk, rfl, rfl⟩ | ⟨hk, hc', rfl⟩
    · refine ⟨hA, ?_, hC, ?_⟩
      · intro s hs n q hp
        obtain ⟨c, h1, h2, g, hq, hg⟩ := hB s hs n q hp
        exact ⟨c, h1, h2, g, hq, List.mem_cons_of_mem _ hg⟩
      · exact hF.elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m))
    · have hlt : w.a.count.toNat < a'.count.toNat := by
        rw [hc']; exact owgk_lt hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h1 | h1
        · obtain rfl := List.mem_singleton.mp h1
          exact owgk_sealed_covered _ _
        · exact hA s h1
      · intro s hs n q hp
        rcases List.mem_append.mp hs with h1 | h1
        · obtain rfl := List.mem_singleton.mp h1
          obtain ⟨e1, e2⟩ := owgk_sealed_part hp
          exact ⟨w.a.count.toNat, e1, hlt, _, e2, List.mem_cons_self⟩
        · obtain ⟨c, h2, h3, g, hq, hg⟩ := hB s h1 n q hp
          exact ⟨c, h2, Nat.lt_trans h3 hlt, g, hq, List.mem_cons_of_mem _ hg⟩
      · unfold Network.SealedOnce
        intro n p q s s' hs hs' hp hq
        rcases List.mem_append.mp hs with h1 | h1 <;> rcases List.mem_append.mp hs' with h2 | h2
        · obtain rfl := List.mem_singleton.mp h1
          obtain rfl := List.mem_singleton.mp h2
          obtain ⟨_, hp'⟩ := owgk_sealed_part hp
          obtain ⟨_, hq'⟩ := owgk_sealed_part hq
          rw [hp', hq']
        · obtain rfl := List.mem_singleton.mp h1
          exfalso
          obtain ⟨hn, _⟩ := owgk_sealed_part hp
          obtain ⟨c', hc'', hlt', -⟩ := hB s' h2 n q hq
          rw [hn] at hc''
          have := Network.Term.pub.inj hc''
          omega
        · obtain rfl := List.mem_singleton.mp h2
          exfalso
          obtain ⟨hn, _⟩ := owgk_sealed_part hq
          obtain ⟨c', hc'', hlt', -⟩ := hB s h1 n p hp
          rw [hn] at hc''
          have := Network.Term.pub.inj hc''
          omega
        · exact hC n p q s s' h1 h2 hp hq
      · exact hF.elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m))
  | @b_acts w i b' out hprev hr ih =>
    obtain ⟨hA, hB, hC, hF⟩ := ih
    obtain ⟨rfl, rfl⟩ := owgk_recv_act _ _ _ _ hr
    exact ⟨hA, hB, hC, hF⟩

theorem only_what_was_given_is_kept :
    ∀ «w» : Network.World FramedSender FramedReceiver, Network.Reach FramedSender_FramedReceiver.framedSender FramedSender_FramedReceiver.framedReceiver «w» →
      Network.Holds ((((FramedReceiver.«last» «w».b).map (·.2)) >>= fun «·1» => some ((«·1» = (Network.Ops.pub (0#64))))) >>= fun «·3» => ((((FramedReceiver.«last» «w».b).map (·.2)) >>= fun «·2» => some ((«·2» ∈ «w».given_a))) >>= fun «·4» => some ((«·3» ∨ «·4»)))) := by
  intro w h
  obtain ⟨_, _, _, hF⟩ := owgk_inv w h
  rcases hF with e | e <;> simp [FramedReceiver.«last», Network.Ops.pub, Network.Holds, Network.After, e]

/-- Everything owed. -/
theorem owed : FramedSender_FramedReceiverClaims.Owed where
  «an honest run accepts» := accepts
  «every run of the frames is a run of the terms» := frames_reach
  «secrets_are_kept» := secrets_are_kept
  «no_nonce_twice» := no_nonce_twice
  «only_what_was_given_is_kept» := only_what_was_given_is_kept

end Proof
end FramedSender_FramedReceiverClaims
