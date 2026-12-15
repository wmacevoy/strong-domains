import Forgetful_ReceiverClaimsOwed
import Sender_ForgettingClaimsOwed
import Sender_DeafClaimsOwed
import Sender_CredulousClaimsOwed
import Sender_MisreadClaimsOwed
import Miswrite_ReceiverClaimsOwed
import Sender_RoamingClaimsOwed
import Sender_NotingClaimsOwed
import Nonced_ReceiverClaimsOwed
import Echoing_DeafExchange
open Network

/-! Each fault of prover/sample/exchange/red, and the attack on it proved: what claims/
Sender_Receiver.claims.cpp claims, said of the faulty end in place of its own and generated as for
the sample (exchange/check.sh), is false: a run the network can make of the ends, read by the
generator from the C++, where a claim fails. -/

/-- A sender that does not count: two terms sealed under the key and nonce 0, and the network has
the key. -/
theorem forgetful_fails : ¬ Forgetful_ReceiverClaims.Owed := by
  intro o
  let m (i : Nat) : Term := .pair (.pub 0) (.seal (.secret 0) (.pub 0) («given» i))
  have h0 := Reach.start (ea := Forgetful_Receiver.forgetful) (eb := Forgetful_Receiver.receiver)
    (a := ⟨.secret 0, 0#64⟩) (b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩)
    (by simp [Forgetful_Receiver.forgetful, Forgetful.new, Ops.key, pure])
    (by simp [Forgetful_Receiver.receiver, Receiver.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.a_acts (i := 0) (a' := ⟨.secret 0, 0#64⟩) (out := [m 0]) h0
    (by simp [Forgetful_Receiver.forgetful, Forgetful.act, Ops.pub, Ops.pair, Ops.«seal», m])
  have h2 := Reach.a_acts (i := 1) (a' := ⟨.secret 0, 0#64⟩) (out := [m 1]) h1
    (by simp [Forgetful_Receiver.forgetful, Forgetful.act, Ops.pub, Ops.pair, Ops.«seal», m])
  apply (o.secrets_are_kept _ h2).1
  show Knows ([m 1] ++ ([m 0] ++ [])) (.secret 0)
  exact .twice (n := .pub 0) (p := «given» 0) (q := «given» 1) (.snd (a := .pub 0) (.sent (by simp [m])))
    (.snd (a := .pub 0) (.sent (by simp [m]))) (by simp [«given»])

/-- A receiver that does not compare the count: having taken counts 0 and then 1, it is handed
count 0 again, and what it keeps changes. -/
theorem forgetting_fails : ¬ Sender_ForgettingClaims.Owed := by
  intro o
  let m (c i : Nat) : Term := .pair (.pub c) (.seal (.secret 0) (.pub c) («given» i))
  have h0 := Reach.start (ea := Sender_Forgetting.sender) (eb := Sender_Forgetting.forgetting)
    (a := ⟨.secret 0, 0#64⟩) (b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩)
    (by simp [Sender_Forgetting.sender, Sender.new, Ops.key, pure])
    (by simp [Sender_Forgetting.forgetting, Forgetting.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.a_acts (i := 0) (a' := ⟨.secret 0, 1#64⟩) (out := [m 0 0]) h0
    (by simp [Sender_Forgetting.sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m])
  have h2 := Reach.a_acts (i := 1) (a' := ⟨.secret 0, 2#64⟩) (out := [m 1 1]) h1
    (by simp [Sender_Forgetting.sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m])
  have h3 := Reach.to_b (x := 0) (t := m 0 0) (b' := ⟨.secret 0, 1#64, «given» 0, 0#64⟩) (out := [.pub 0]) h2
    (.sent (by simp [m]))
    (by simp [Sender_Forgetting.forgetting, Forgetting.receive, Forgetting.receive.block1,
      Forgetting.receive.block2, m, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub])
  have h4 := Reach.to_b (x := 0) (t := m 1 1) (b' := ⟨.secret 0, 2#64, «given» 1, 0#64⟩) (out := [.pub 0]) h3
    (.sent (by simp [m]))
    (by simp [Sender_Forgetting.forgetting, Forgetting.receive, Forgetting.receive.block1,
      Forgetting.receive.block2, m, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub])
  have := o.a_term_again_changes_nothing _ h4 (m 0 0) (by simp) 0
  simp [After, Holds, Forgetting.receive, Forgetting.receive.block1, Forgetting.receive.block2,
    Forgetting.last, Forgetting.expects, Forgetting.replies_to, m, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.number,
    Ops.opened, Ops.pub, «given»] at this

/-- A receiver that takes nothing: no honest run reaches a step where either end accepts what it is
handed, so what is owed is refused (REQ8/PRO-2), whatever else holds of it. -/
theorem deaf_fails : ¬ Sender_DeafClaims.Owed := by
  intro o
  obtain ⟨w, t, x, -, h⟩ := o.«an honest run accepts»
  rcases h with ⟨_, a', out, ha, ne⟩ | ⟨_, b', out, hb, ne⟩
  · simp [Sender_Deaf.sender, Sender.receive] at ha
    exact ne ha.1.symm
  · simp [Sender_Deaf.deaf, Deaf.receive] at hb
    exact ne hb.1.symm

/-- A sender that seals with what its user gave it as the nonce (docs/reviews/2026-12-15-codex-
trusted-part.md, finding 4): a seal's nonce is not hidden, and the network has what was given. -/
theorem nonced_fails : ¬ Nonced_ReceiverClaims.Owed := by
  intro o
  have h0 := Reach.start (ea := Nonced_Receiver.nonced) (eb := Nonced_Receiver.receiver)
    (a := ⟨.secret 0⟩) (b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩)
    (by simp [Nonced_Receiver.nonced, Nonced.new, Ops.key, pure])
    (by simp [Nonced_Receiver.receiver, Receiver.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.a_acts (i := 0) (a' := ⟨.secret 0⟩) (out := [.seal (.secret 0) («given» 0) (.pub 0)]) h0
    (by simp [Nonced_Receiver.nonced, Nonced.act, Ops.pub, Ops.«seal»])
  exact (o.secrets_are_kept _ h1).2 («given» 0) (by simp) (.nonce (k := .secret 0) (p := .pub 0) (.sent (by simp)))

/-- An end changed only by a sealed term it sent itself, beside a peer that takes nothing (finding
6a): no end accepts what the other sent. (Before the fix, `Accepts` held of these two: the end
handed its own term back.) -/
theorem echoing_deaf_accepts_nothing : ¬ Accepts Echoing_Deaf.echoing Echoing_Deaf.deaf := by
  rintro ⟨w, t, x, _, h⟩
  rcases h with ⟨hs, a', o, ha, ne⟩ | ⟨_, b', o, hb, ne⟩
  · obtain ⟨s', out, ht, hs⟩ := hs
    have hp : t = .pub 0 := by
      rcases hs with ⟨i, hs⟩ | ⟨y, u, _, hs⟩ <;>
      · simp [Echoing_Deaf.deaf, Deaf.act, Deaf.receive, pure] at hs
        rw [← hs.2] at ht; simpa [Ops.pub] using ht
    subst hp
    simp [Echoing_Deaf.echoing, Echoing.receive, Ops.second, Ops.is_pub, pure] at ha
    exact ne ha.1.symm
  · simp [Echoing_Deaf.deaf, Deaf.receive, pure] at hb
    exact ne hb.1.symm

section
open Sender_Misread

/-- A receiver that reads a head least significant byte first is not its end of terms read through
the codec: handed the head of the count 1 beside a term sealed with 1, it reads 2^56, and leaves
its state as it was; handed the term, it opens it. -/
theorem misread_fails : ¬ Sender_MisreadClaims.Owed := by
  intro o
  have hi := o.«Misread reads datagrams through the codec»
  have hw : wireMisread.receive { key := Term.secret 0, next := 0#64, kept := Term.pub 0, peer := 0#64 } 0
      ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8], Term.seal (.secret 0) (.pub 1) (.pub 5)) = some ({ key := Term.secret 0, next := 0#64, kept := Term.pub 0, peer := 0#64 }, [([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8], Term.pub 0)]) := by
    rfl
  have hdec : codec.decode ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8], Term.seal (.secret 0) (.pub 1) (.pub 5)).1 = some 1 := by
    rfl
  have he := hi.receive _ _ _ _ _ hw (by rw [hdec]; simp)
  have hm : misread.receive { key := Term.secret 0, next := 0#64, kept := Term.pub 0, peer := 0#64 } 0 (codec.term ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8], Term.seal (.secret 0) (.pub 1) (.pub 5)))
      = some ({ key := Term.secret 0, next := 2#64, kept := Term.pub 5, peer := 0#64 }, [Term.pair (.pub 0) (.pub 0)]) := by
    rfl
  rw [hm] at he
  have := congrArg (fun x => x.map (·.1.next)) he
  simp at this

end

section
open Miswrite_Receiver

/-- A sender that writes its head least significant byte first is not its end of terms read through
the codec (G1, docs/QUEUE.md item 56): at its count 1, the head it writes is read as 2^56. -/
theorem miswrite_fails : ¬ Miswrite_ReceiverClaims.Owed := by
  intro o
  have hi := o.«Miswrite reads datagrams through the codec»
  have hw : wireMiswrite.act { key := Term.secret 0, count := 1#64 } 0 = some ({ key := Term.secret 0, count := 2#64 },
      [([1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8], Term.seal (.secret 0) (.pub 1) («given» 0))]) := by
    rfl
  have he := hi.act _ _ _ _ hw
  have hm : miswrite.act { key := Term.secret 0, count := 1#64 } 0 = some ({ key := Term.secret 0, count := 2#64 },
      [Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) («given» 0))]) := by
    rfl
  have ht : codec.term ([1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8], Term.seal (.secret 0) (.pub 1) («given» 0))
      = Term.pair (.pub 72057594037927936) (.seal (.secret 0) (.pub 1) («given» 0)) := by
    rfl
  rw [hm] at he
  simp [ht] at he

end

/-- A receiver that keeps what its cipher was lent whether or not it opened (G4): handed a count
beside a term the network made, not sealed, it keeps that term, which nobody gave the sender. -/
theorem credulous_fails : ¬ Sender_CredulousClaims.Owed := by
  intro o
  have h0 := Reach.start (ea := Sender_Credulous.sender) (eb := Sender_Credulous.credulous)
    (a := ⟨.secret 0, 0#64⟩) (b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩)
    (by simp [Sender_Credulous.sender, Sender.new, Ops.key, pure])
    (by simp [Sender_Credulous.credulous, Credulous.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.to_b (x := 0) (t := .pair (.pub 0) (.pub 1)) (b' := ⟨.secret 0, 1#64, .pub 1, 0#64⟩)
    (out := [.pair (.pub 0) (.pub 0)]) h0 (.pair (.pub 0) (.pub 1))
    (by simp [Sender_Credulous.credulous, Credulous.receive, Credulous.receive.block1,
      Credulous.receive.block2, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.opened_in,
      Ops.number, Ops.pub, Ops.pair])
  have := o.only_what_was_given_is_kept _ h1
  simp [Holds, After, Credulous.last, Ops.pub] at this

/-- A receiver that moves where it replies on any count it is handed, before it looks whether it
takes it (G3, docs/QUEUE.md item 56): having taken count 0 from address 1, it is handed that term
again from address 2, and replies to 2: a datagram sent again moves where its replies go. -/
theorem roaming_fails : ¬ Sender_RoamingClaims.Owed := by
  intro o
  let m : Term := .pair (.pub 0) (.seal (.secret 0) (.pub 0) («given» 0))
  have h0 := Reach.start (ea := Sender_Roaming.sender) (eb := Sender_Roaming.roaming)
    (a := ⟨.secret 0, 0#64⟩) (b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩)
    (by simp [Sender_Roaming.sender, Sender.new, Ops.key, pure])
    (by simp [Sender_Roaming.roaming, Roaming.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.a_acts (i := 0) (a' := ⟨.secret 0, 1#64⟩) (out := [m]) h0
    (by simp [Sender_Roaming.sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m])
  have h2 := Reach.to_b (x := 1) (t := m) (b' := ⟨.secret 0, 1#64, «given» 0, 1#64⟩)
    (out := [.pair (.pub 0) (.pub 0)]) h1 (.sent (by simp))
    (by simp [Sender_Roaming.roaming, Roaming.receive, Roaming.receive.block1, Roaming.receive.block2,
      Roaming.receive.block3, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.opened_in, Ops.number,
      Ops.opened, Ops.pub, Ops.pair, m])
  have := o.a_term_again_changes_nothing _ h2 m (by simp) 2
  simp [Holds, After, Roaming.receive, Roaming.receive.block1, Roaming.receive.block2,
    Roaming.receive.block3, Roaming.last, Roaming.expects, Roaming.replies_to, Ops.first, Ops.second,
    Ops.is_pub, Ops.opens, Ops.opened_in, Ops.number, Ops.opened, Ops.pub, Ops.pair, m] at this

/-- A receiver that notes every term it is handed in a field no method shows (G5): handed a count
beside a term it cannot open, then handed it again, its note moves; compared whole, it is not as it
was, though what it keeps, expects and replies to are. -/
theorem noting_fails : ¬ Sender_NotingClaims.Owed := by
  intro o
  let t : Term := .pair (.pub 0) (.pub 0)
  have h0 := Reach.start (ea := Sender_Noting.sender) (eb := Sender_Noting.noting)
    (a := ⟨.secret 0, 0#64⟩) (b := ⟨.secret 0, 0#64, .pub 0, 0#64, 0#64⟩)
    (by simp [Sender_Noting.sender, Sender.new, Ops.key, pure])
    (by simp [Sender_Noting.noting, Noting.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.to_b (x := 0) (t := t) (b' := ⟨.secret 0, 0#64, .pub 0, 0#64, 1#64⟩)
    (out := [.pair (.pub 0) (.pub 0)]) h0 (.pair (.pub 0) (.pub 0))
    (by simp [Sender_Noting.noting, Noting.receive, Noting.receive.block1, Noting.receive.block2,
      Noting.receive.block3, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.opened_in, Ops.number,
      Ops.opened, Ops.pub, Ops.pair, t])
  have := o.a_term_again_changes_nothing _ h1 t (by simp) 0
  simp [Holds, After, Noting.receive, Noting.receive.block1, Noting.receive.block2,
    Noting.receive.block3, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.opened_in, Ops.number,
    Ops.opened, Ops.pub, Ops.pair, t] at this
