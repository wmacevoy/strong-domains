/-! The network, and the perfect cipher: what every protocol claim is proved against
(docs/REQUIREMENTS_v8.md, REQ8/PRO-1 to REQ8/PRO-3). Written by hand, once, read by a person, as Prooc.lean is;
it names no program. A proof uses these and no other: what is owed of an exchange is stated with
`Network.Reach`, and the audit refuses a proof of anything else.

What the ends and the network send each other are terms, not bytes (a symbolic model): a sealed
term can be opened only by one who knows its key, and can be made only by one who knows its key,
which is what "the perfect cipher" means (v8's glossary). Bytes, lengths and how a term is laid out
are the ends' own business, and proved of their domains as any code is; a datagram's head of bytes
is carried to its terms by a codec (`Codec.reach`, below). -/
namespace Network

/-- A term: what is sent, and what it is made of. -/
inductive Term where
  /-- Anything anyone may know or guess: a number, a counter, a public name. -/
  | pub : Nat → Term
  /-- A value one of the ends made and the network did not: a key, or what an end's user gave it
  to send. Each number is one such value. -/
  | secret : Nat → Term
  | pair : Term → Term → Term
  /-- `seal k n p`: `p` sealed under the key `k` and the nonce `n`. -/
  | seal : Term → Term → Term → Term
  deriving DecidableEq, Repr

/-- What the network knows, given everything it has been sent (`seen`): it may take apart, put
together, seal, and open what it has the key for. And one thing more, which is the perfect cipher's
one condition (v8's glossary): if two different terms were ever sealed under one key and nonce,
the network knows the key. A real cipher used so loses less, or more (OCB loses the means to
forge), so this is the network at its strongest that any claim here must withstand; a claim that
rests on the cipher therefore owes, with it, that no key and nonce seal two terms. A seal's nonce is
not hidden (`nonce`): a real cipher's is sent beside, or within, what it seals. -/
inductive Knows (seen : List Term) : Term → Prop where
  | sent : t ∈ seen → Knows seen t
  | pub (n : Nat) : Knows seen (.pub n)
  | pair : Knows seen a → Knows seen b → Knows seen (.pair a b)
  | fst : Knows seen (.pair a b) → Knows seen a
  | snd : Knows seen (.pair a b) → Knows seen b
  | make : Knows seen k → Knows seen n → Knows seen p → Knows seen (.seal k n p)
  | opened : Knows seen (.seal k n p) → Knows seen k → Knows seen p
  | nonce : Knows seen (.seal k n p) → Knows seen n
  | twice : Knows seen (.seal k n p) → Knows seen (.seal k n q) → p ≠ q → Knows seen k

/-- `t` is a part of `s`: `s` itself, or a part of one of what it is made of. -/
inductive Part (t : Term) : Term → Prop where
  | self : Part t t
  | first : Part t a → Part t (.pair a b)
  | second : Part t b → Part t (.pair a b)
  | key : Part t k → Part t (.seal k n p)
  | nonce : Part t n → Part t (.seal k n p)
  | plain : Part t p → Part t (.seal k n p)

/-- No two different terms are sealed under the key `k` with one nonce, anywhere in what has been
sent: what the perfect cipher's one condition asks of the ends (`Knows.twice`). -/
def SealedOnce (seen : List Term) (k : Term) : Prop :=
  ∀ n p q s s', s ∈ seen → s' ∈ seen → Part (.seal k n p) s → Part (.seal k n q) s' → p = q

/-- The user of an end hands it what to send: a value of its own, which the network does not know
(`secret (i + 1)`; `secret 0` is the key). How a generated end's `act` is called. -/
def given (i : Nat) : Term := .secret (i + 1)

/-- One end of an exchange, as its domain's ABI is read from its code: from a state, what it does
when the network hands it a term from an address (`receive`: the address is the network's to write,
as a datagram's source is), and when its own user or its own clock asks it to
act (`act`, with a number for which thing it is asked: what to send, or that time has passed).
Any may give `none` (a generated model does where the C++ would commit a memory error): then
the step does not happen, and the end does not start. So `Reach` says nothing of such a step: that no
method of an end commits a memory error is proved of its class, in what is owed of it (the glossary's
"owed", docs/REQUIREMENTS_v12.md; REQ8/SHAPE-3), not here (docs/reviews/2026-12-15-codex-trusted-part.md, 6c). What it sends is every term in the list. -/
structure End (S : Type) where
  start : Option S
  receive : S → Nat → Term → Option (S × List Term)
  act : S → Nat → Option (S × List Term)

/-- Where an exchange of two ends can be: each end's state, and everything either has sent, all of
which the network has; and, the latest first, every term the network has handed each end, and every
value each end's user has handed it (`given i`). -/
structure World (A B : Type) where
  a : A
  b : B
  seen : List Term
  handed_a : List Term := []
  handed_b : List Term := []
  given_a : List Term := []
  given_b : List Term := []

/-- Every world a run can reach, in any number of steps, the network choosing each: it may hand
either end anything it knows, from any address, at any time, as often as it likes, or nothing (so it
drops, holds, reorders, sends again and readdresses whatever it likes); and either end may act at any
time. -/
inductive Reach (ea : End A) (eb : End B) : World A B → Prop where
  | start : ea.start = some a → eb.start = some b → Reach ea eb { a := a, b := b, seen := [] }
  | to_a : Reach ea eb w → Knows w.seen t → ea.receive w.a x t = some (a', out) →
      Reach ea eb { w with a := a', seen := out ++ w.seen, handed_a := t :: w.handed_a }
  | to_b : Reach ea eb w → Knows w.seen t → eb.receive w.b x t = some (b', out) →
      Reach ea eb { w with b := b', seen := out ++ w.seen, handed_b := t :: w.handed_b }
  | a_acts : Reach ea eb w → ea.act w.a i = some (a', out) →
      Reach ea eb { w with a := a', seen := out ++ w.seen, given_a := «given» i :: w.given_a }
  | b_acts : Reach ea eb w → eb.act w.b i = some (b', out) →
      Reach ea eb { w with b := b', seen := out ++ w.seen, given_b := «given» i :: w.given_b }

/-- An honest run: the network hands each term on as it was sent, and does nothing else (from any
address: where a datagram seems to come from is the path's, not the ends'). What a protocol claim is
about must be reached by one (REQ8/PRO-2), or the claim proves nothing. -/
inductive Honest (ea : End A) (eb : End B) : World A B → Prop where
  | start : ea.start = some a → eb.start = some b → Honest ea eb { a := a, b := b, seen := [] }
  | to_a : Honest ea eb w → t ∈ w.seen → ea.receive w.a x t = some (a', out) →
      Honest ea eb { w with a := a', seen := out ++ w.seen, handed_a := t :: w.handed_a }
  | to_b : Honest ea eb w → t ∈ w.seen → eb.receive w.b x t = some (b', out) →
      Honest ea eb { w with b := b', seen := out ++ w.seen, handed_b := t :: w.handed_b }
  | a_acts : Honest ea eb w → ea.act w.a i = some (a', out) →
      Honest ea eb { w with a := a', seen := out ++ w.seen, given_a := «given» i :: w.given_a }
  | b_acts : Honest ea eb w → eb.act w.b i = some (b', out) →
      Honest ea eb { w with b := b', seen := out ++ w.seen, given_b := «given» i :: w.given_b }

/-- An honest run is a run. -/
theorem Honest.reach (h : Honest ea eb w) : Reach ea eb w := by
  induction h with
  | start ha hb => exact .start ha hb
  | to_a _ m hr ih => exact .to_a ih (.sent m) hr
  | to_b _ m hr ih => exact .to_b ih (.sent m) hr
  | a_acts _ hr ih => exact .a_acts ih hr
  | b_acts _ hr ih => exact .b_acts ih hr

/-- `t` is one of what the end `e`, from the state `s`, sends in one step of an honest run whose
network has `seen`: asked to act, or handed a term sent. -/
def Sends (e : End S) (s : S) (seen : List Term) (t : Term) : Prop :=
  ∃ s' out, t ∈ out ∧ ((∃ i, e.act s i = some (s', out)) ∨ (∃ x u, u ∈ seen ∧ e.receive s x u = some (s', out)))

/-- Some honest run reaches a step where one end sends a term and the other, handed it next, takes
it: its state changes. Every protocol claim is proved together with this (REQ8/PRO-2): of ends that
never accept anything, every claim of what they keep holds, and says nothing; their claims are
refused, as this cannot be proved of them. A change on a term the end sent itself is not this. -/
def Accepts (ea : End A) (eb : End B) : Prop :=
  ∃ w t x, Honest ea eb w ∧
    ((Sends eb w.b w.seen t ∧ ∃ a' out, ea.receive w.a x t = some (a', out) ∧ a' ≠ w.a) ∨
     (Sends ea w.a w.seen t ∧ ∃ b' out, eb.receive w.b x t = some (b', out) ∧ b' ≠ w.b))

/-! Datagrams: a head of bytes in the clear, and a body, a term (docs/PROPOSAL_protocol-claims.md,
steps 3 and 4). The network may write any head it likes; a body it may send only if it knows it.
An end that reads datagrams is proved to be an end of terms, read through its codec: then every
claim of the exchange of terms holds of the exchange of datagrams, as `Codec.reach` says. A wire
end writes the head of each datagram it sends itself (its own code, exchange.py), so `Codec.Is`
owes that what it writes, read through the codec, is what its end of terms sends. What an exchange
of wire ends owes besides its claims (exchange_claims.py): `Codec.Is` of each end, and
`Codec.Accepts`. -/

/-- A datagram: its head's bytes, and its body. -/
abbrev Datagram := List (BitVec 8) × Term

/-- How a head is read: the number it is, or `none` if it is none. -/
structure Codec where
  decode : List (BitVec 8) → Option Nat

/-- What a datagram is as a term: a head read as the number `n`, `pair (pub n) body`; a head that
is no number, the body alone (a head's bytes are the network's anyway). -/
def Codec.term (c : Codec) (d : Datagram) : Term :=
  match c.decode d.1 with
  | some n => .pair (.pub n) d.2
  | none => d.2

/-- What an end handed `d` is recorded as handed: its term, if its head is a number. -/
def Codec.handed (c : Codec) (d : Datagram) : List Term :=
  match c.decode d.1 with
  | some _ => [c.term d]
  | none => []

/-- One end of an exchange of datagrams: as `End`, with datagrams for terms (a datagram is handed
with the address it came from, the network's to write). -/
structure Wire (S : Type) where
  start : Option S
  receive : S → Nat → Datagram → Option (S × List Datagram)
  act : S → Nat → Option (S × List Datagram)

/-- A wire end is the end of terms `e`, read through the codec `c`: it starts as `e` does; handed
a datagram whose head is a number, it does what `e` does handed that datagram's term from the same
address; handed one whose head is none, it changes nothing and sends nothing, or the step does not
happen; asked to act, it does what `e` does; and what it sends is, read through the codec, what `e`
sends. -/
structure Codec.Is (c : Codec) (e : End S) (E : Wire S) : Prop where
  start : E.start = e.start
  receive : ∀ s x d s' out, E.receive s x d = some (s', out) → c.decode d.1 ≠ none →
    e.receive s x (c.term d) = some (s', out.map c.term)
  garbage : ∀ s x d s' out, E.receive s x d = some (s', out) → c.decode d.1 = none →
    s' = s ∧ out = []
  act : ∀ s i s' out, E.act s i = some (s', out) → e.act s i = some (s', out.map c.term)

/-- Every world a run of two wire ends can reach: as `Reach`, the network handing either end any
datagram whose body it knows, under any head, from any address. What the network knows is every datagram sent, read
through the codec; what an end is handed is recorded as its term, when its head is a number. -/
inductive Codec.Reach (c : Codec) (ea : Wire A) (eb : Wire B) : World A B → Prop where
  | start : ea.start = some a → eb.start = some b → Codec.Reach c ea eb { a := a, b := b, seen := [] }
  | to_a : Codec.Reach c ea eb w → Knows w.seen d.2 → ea.receive w.a x d = some (a', out) →
      Codec.Reach c ea eb { w with a := a', seen := out.map c.term ++ w.seen, handed_a := c.handed d ++ w.handed_a }
  | to_b : Codec.Reach c ea eb w → Knows w.seen d.2 → eb.receive w.b x d = some (b', out) →
      Codec.Reach c ea eb { w with b := b', seen := out.map c.term ++ w.seen, handed_b := c.handed d ++ w.handed_b }
  | a_acts : Codec.Reach c ea eb w → ea.act w.a i = some (a', out) →
      Codec.Reach c ea eb { w with a := a', seen := out.map c.term ++ w.seen, given_a := «given» i :: w.given_a }
  | b_acts : Codec.Reach c ea eb w → eb.act w.b i = some (b', out) →
      Codec.Reach c ea eb { w with b := b', seen := out.map c.term ++ w.seen, given_b := «given» i :: w.given_b }

/-- Every world two wire ends can reach, their ends of terms can reach: so every claim proved of
the exchange of terms, over every world it can reach, holds of the exchange of datagrams. -/
theorem Codec.reach {c : Codec} {ea : End A} {eb : End B} {EA : Wire A} {EB : Wire B}
    (ha : c.Is ea EA) (hb : c.Is eb EB) (h : Codec.Reach c EA EB w) : Network.Reach ea eb w := by
  induction h with
  | start sa sb => exact .start (ha.start ▸ sa) (hb.start ▸ sb)
  | @to_a w d x a' out _ k r ih =>
    cases m : c.decode d.1 with
    | none =>
      obtain ⟨rfl, rfl⟩ := ha.garbage _ _ _ _ _ r m
      simpa [Codec.handed, m] using ih
    | some n =>
      have g : c.decode d.1 ≠ none := by simp [m]
      have kt : c.term d = .pair (.pub n) d.2 := by simp [Codec.term, m]
      have e := Network.Reach.to_a ih (kt ▸ Knows.pair (.pub n) k) (ha.receive _ _ _ _ _ r g)
      simpa [Codec.handed, m, kt] using e
  | @to_b w d x b' out _ k r ih =>
    cases m : c.decode d.1 with
    | none =>
      obtain ⟨rfl, rfl⟩ := hb.garbage _ _ _ _ _ r m
      simpa [Codec.handed, m] using ih
    | some n =>
      have g : c.decode d.1 ≠ none := by simp [m]
      have kt : c.term d = .pair (.pub n) d.2 := by simp [Codec.term, m]
      have e := Network.Reach.to_b ih (kt ▸ Knows.pair (.pub n) k) (hb.receive _ _ _ _ _ r g)
      simpa [Codec.handed, m, kt] using e
  | a_acts _ r ih => exact .a_acts ih (ha.act _ _ _ _ r)
  | b_acts _ r ih => exact .b_acts ih (hb.act _ _ _ _ r)

/-- An honest run of two wire ends: the network hands each end a datagram whose term was sent, and
does nothing else. -/
inductive Codec.Honest (c : Codec) (ea : Wire A) (eb : Wire B) : World A B → Prop where
  | start : ea.start = some a → eb.start = some b → Codec.Honest c ea eb { a := a, b := b, seen := [] }
  | to_a : Codec.Honest c ea eb w → c.term d ∈ w.seen → ea.receive w.a x d = some (a', out) →
      Codec.Honest c ea eb { w with a := a', seen := out.map c.term ++ w.seen, handed_a := c.handed d ++ w.handed_a }
  | to_b : Codec.Honest c ea eb w → c.term d ∈ w.seen → eb.receive w.b x d = some (b', out) →
      Codec.Honest c ea eb { w with b := b', seen := out.map c.term ++ w.seen, handed_b := c.handed d ++ w.handed_b }
  | a_acts : Codec.Honest c ea eb w → ea.act w.a i = some (a', out) →
      Codec.Honest c ea eb { w with a := a', seen := out.map c.term ++ w.seen, given_a := «given» i :: w.given_a }
  | b_acts : Codec.Honest c ea eb w → eb.act w.b i = some (b', out) →
      Codec.Honest c ea eb { w with b := b', seen := out.map c.term ++ w.seen, given_b := «given» i :: w.given_b }

/-- As `Sends`, of a wire end: `d` is one of what it sends in one step of an honest run. -/
def Codec.Sends (c : Codec) (e : Wire S) (s : S) (seen : List Term) (d : Datagram) : Prop :=
  ∃ s' out, d ∈ out ∧ ((∃ i, e.act s i = some (s', out)) ∨
    (∃ x u, c.term u ∈ seen ∧ e.receive s x u = some (s', out)))

/-- As `Accepts`, of two wire ends: some honest run reaches a step where one end sends a datagram
and the other, handed it next, takes it: its state changes (REQ8/PRO-2, of the datagrams). -/
def Codec.Accepts (c : Codec) (ea : Wire A) (eb : Wire B) : Prop :=
  ∃ w d x, Codec.Honest c ea eb w ∧
    ((c.Sends eb w.b w.seen d ∧ ∃ a' out, ea.receive w.a x d = some (a', out) ∧ a' ≠ w.a) ∨
     (c.Sends ea w.a w.seen d ∧ ∃ b' out, eb.receive w.b x d = some (b', out) ∧ b' ≠ w.b))

/-! What is owed of a claims file of an exchange (exchange_claims.py) is said with these two: a value
there is an Option, `none` where the C++ would commit a memory error. -/

/-- `x` gives something (it ends, with no memory error), and `k` holds of what it gives. -/
def After (x : Option α) (k : α → Prop) : Prop :=
  match x with
  | some v => k v
  | none => False

/-- `x` gives something, and it is true: a HOLDS. -/
def Holds (x : Option Prop) : Prop := After x id

/-! What C++ may do to a term (prover/trusted/term.h), each the function of the same name there, as
the generator reads it; `secret` and `secret_number` in a payload codec alone, never an end (exchange.py). -/
namespace Ops

def pub (n : BitVec 64) : Term := .pub n.toNat
def key : Term := .secret 0
def pair (a b : Term) : Term := .pair a b
def first : Term → Term
  | .pair a _ => a
  | t => t
def second : Term → Term
  | .pair _ b => b
  | t => t
def is_pub : Term → Bool
  | .pub _ => true
  | _ => false
def number : Term → BitVec 64
  | .pub n => BitVec.ofNat 64 n
  | _ => 0
def secret (k : BitVec 64) : Term := if k = 0 then .pub 0 else .secret k.toNat
def is_pair : Term → Bool
  | .pair _ _ => true
  | _ => false
def is_secret : Term → Bool
  | .secret k => k != 0
  | _ => false
def secret_number : Term → BitVec 64
  | .secret k => if k = 0 then 0 else BitVec.ofNat 64 k
  | _ => 0
/-- What may be a seal's key and nonce: the nonce a `pub`, the key the key or a `pub`; never a user's
value (the owner, 2026-12-15). So no comparison `opens` makes is of two users' values: with one, an
end could put in the clear whether two of them are equal (docs/reviews/2026-12-15-fresh-review-
frames-sound.md). Of anything else, `seal` gives `pub 0` and `opens` false. Not an operation of an
end's own (term.h's `seal` and `opens` ask it). -/
@[simp] def sealable : Term → Term → Bool
  | .secret 0, .pub _ => true
  | .pub _, .pub _ => true
  | _, _ => false
def «seal» (k n p : Term) : Term := if sealable k n then .seal k n p else .pub 0
def opens (k n : Term) : Term → Bool
  | .seal k' n' _ => sealable k n && k' == k && n' == n
  | _ => false
/-- As the cipher: nothing is opened without its key. -/
def opened (k n t : Term) : Term :=
  match t with
  | .seal k' n' p => if sealable k n && k' == k && n' == n then p else .pub 0
  | _ => .pub 0

/-- What a term lent to a cipher's `open` is after it (trusted/term.h, `Strong::Cipher::open`; a
handle's `seal` is `seal` above): what it was sealed from, if it was sealed under this key and nonce;
otherwise as it was. -/
def opened_in (k n t : Term) : Term := if opens k n t then opened k n t else t

end Ops

end Network
