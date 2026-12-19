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

theorem a_receiver_handed_nothing_replies_nowhere : 
    Network.After Sender.new fun «s» =>
      Network.After Receiver.new fun «r» =>
      Network.After (Sender.«act» «s» (Network.Ops.pub (7#64))) fun («s», «m») =>
      ∀ «from» : BitVec 64,
      Network.Holds ((((Receiver.«replies_to» «r»).map (·.2)) >>= fun «·1» => some ((«·1» ≠ «from»))) >>= fun «·2» => some ((«·2» ∨ («from» = (0#64))))) := by
  first | (intros; simp only [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sender.Inv, Sender.raw, Sender.new, Sender.write_head, Sender.act, Sender.receive, Sender.take, Sender.send, Receiver.Inv, Receiver.raw, Receiver.new, Receiver.write_head, Receiver.receive.block3, Receiver.receive.block2, Receiver.receive.block1, Receiver.receive, Receiver.take, Receiver.act, Receiver.send, Receiver.last, Receiver.expects, Receiver.replies_to, Head.Inv, Head.raw, Head.new, Head.set, Head.load, Head.number, Head.same, Sender_Receiver.sender, Sender_Receiver.receiver, Sender_Receiver.decode, Sender_Receiver.codec, Sender_Receiver.blank, Sender_Receiver.wireSender, Sender_Receiver.wireReceiver, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind)

/-- Everything owed. -/
theorem owed : Sender_ReceiverClaims.Owed where
  «an honest run accepts» := accepts
  «Sender reads datagrams through the codec» := ⟨wireSender_start, wireSender_receive, wireSender_garbage, wireSender_act⟩
  «Receiver reads datagrams through the codec» := ⟨wireReceiver_start, wireReceiver_receive, wireReceiver_garbage, wireReceiver_act⟩
  «an honest run of datagrams accepts» := datagrams_accept
  «a_receiver_handed_nothing_replies_nowhere» := a_receiver_handed_nothing_replies_nowhere

end Proof
end Sender_ReceiverClaims
