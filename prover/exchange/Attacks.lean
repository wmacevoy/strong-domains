import Forgetful_ReceiverExchange
import Sender_ForgettingExchange
open Network

/-! Each fault of prover/sample/exchange/red, and the attack on it proved: a run of the exchange,
read by the generator from the C++, where a claim of sender.h and receiver.h fails. -/

/-- A sender that does not count: two terms sealed under the key and nonce 0, and the network has
the key. -/
theorem forgetful_gives_the_key :
    ∃ w, Reach Forgetful_Receiver.forgetful Forgetful_Receiver.receiver w ∧ Knows w.seen (.secret 0) := by
  let m (i : Nat) : Term := .pair (.pub 0) (.seal (.secret 0) (.pub 0) (given i))
  have h0 : Reach Forgetful_Receiver.forgetful Forgetful_Receiver.receiver
      ⟨⟨.secret 0, 0#64⟩, ⟨.secret 0, 0#64, .pub 0⟩, []⟩ :=
    .start (by simp [Forgetful_Receiver.forgetful, Forgetful.new, Ops.key, pure])
      (by simp [Forgetful_Receiver.receiver, Receiver.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.a_acts (i := 0) (a' := ⟨.secret 0, 0#64⟩) (out := [m 0]) h0
    (by simp [Forgetful_Receiver.forgetful, Forgetful.act, Ops.pub, Ops.pair, Ops.«seal», m])
  have h2 := Reach.a_acts (i := 1) (a' := ⟨.secret 0, 0#64⟩) (out := [m 1]) h1
    (by simp [Forgetful_Receiver.forgetful, Forgetful.act, Ops.pub, Ops.pair, Ops.«seal», m])
  refine ⟨_, h2, ?_⟩
  show Knows ([m 1] ++ ([m 0] ++ [])) (.secret 0)
  exact .twice (n := .pub 0) (p := given 0) (q := given 1) (.snd (a := .pub 0) (.sent (by simp [m])))
    (.snd (a := .pub 0) (.sent (by simp [m]))) (by simp [given])

/-- A receiver that does not compare the count: having kept count 1, it is handed count 0 again,
and what it keeps changes. -/
theorem forgetting_changes_on_a_term_sent_again :
    ∃ w, Reach Sender_Forgetting.sender Sender_Forgetting.forgetting w ∧ ∃ c p,
      c < w.b.next.toNat ∧ Term.pair (.pub c) (.seal (.secret 0) (.pub c) p) ∈ w.seen ∧
      Sender_Forgetting.forgetting.receive w.b (.pair (.pub c) (.seal (.secret 0) (.pub c) p)) ≠ some (w.b, [.pub 0]) := by
  let m (c i : Nat) : Term := .pair (.pub c) (.seal (.secret 0) (.pub c) (given i))
  have h0 : Reach Sender_Forgetting.sender Sender_Forgetting.forgetting
      ⟨⟨.secret 0, 0#64⟩, ⟨.secret 0, 0#64, .pub 0⟩, []⟩ :=
    .start (by simp [Sender_Forgetting.sender, Sender.new, Ops.key, pure])
      (by simp [Sender_Forgetting.forgetting, Forgetting.new, Ops.key, Ops.pub, pure])
  have h1 := Reach.a_acts (i := 0) (a' := ⟨.secret 0, 1#64⟩) (out := [m 0 0]) h0
    (by simp [Sender_Forgetting.sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m])
  have h2 := Reach.a_acts (i := 1) (a' := ⟨.secret 0, 2#64⟩) (out := [m 1 1]) h1
    (by simp [Sender_Forgetting.sender, Sender.act, Ops.pub, Ops.pair, Ops.«seal», m])
  have h3 := Reach.to_b (t := m 1 1) (b' := ⟨.secret 0, 2#64, given 1⟩) (out := [.pub 0]) h2
    (.sent (by simp))
    (by simp [Sender_Forgetting.forgetting, Forgetting.receive, Forgetting.receive.block1,
      Forgetting.receive.block2, m, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub])
  refine ⟨_, h3, 0, given 0, by decide, by simp [m], ?_⟩
  simp [Sender_Forgetting.forgetting, Forgetting.receive, Forgetting.receive.block1,
    Forgetting.receive.block2, Ops.first, Ops.second, Ops.is_pub, Ops.opens, Ops.number, Ops.opened, Ops.pub, given]
