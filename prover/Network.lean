/-! The network, and the perfect cipher: what every protocol claim is proved against
(docs/REQUIREMENTS_v8.md, REQ8/PRO-1 to REQ8/PRO-3). Written by hand, once, read by a person, as Prooc.lean is;
it names no program. A proof uses these and no other: what is owed of an exchange is stated with
`Network.Reach`, and the audit refuses a proof of anything else.

What the ends and the network send each other are terms, not bytes (a symbolic model): a sealed
term can be opened only by one who knows its key, and can be made only by one who knows its key,
which is what "the perfect cipher" means (v8's glossary). Bytes, lengths and how a term is laid out
are the ends' own business, and proved of their domains as any code is. -/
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
rests on the cipher therefore owes, with it, that no key and nonce seal two terms. -/
inductive Knows (seen : List Term) : Term → Prop where
  | sent : t ∈ seen → Knows seen t
  | pub (n : Nat) : Knows seen (.pub n)
  | pair : Knows seen a → Knows seen b → Knows seen (.pair a b)
  | fst : Knows seen (.pair a b) → Knows seen a
  | snd : Knows seen (.pair a b) → Knows seen b
  | make : Knows seen k → Knows seen n → Knows seen p → Knows seen (.seal k n p)
  | opened : Knows seen (.seal k n p) → Knows seen k → Knows seen p
  | twice : Knows seen (.seal k n p) → Knows seen (.seal k n q) → p ≠ q → Knows seen k

/-- One end of an exchange, as its domain's ABI is read from its code: from a state, what it does
when the network hands it a term (`receive`), and when its own user or its own clock asks it to
act (`act`, with a number for which thing it is asked: what to send, or that time has passed).
Either may give `none`: then the step does not happen. What it sends is every term in the list. -/
structure End (S : Type) where
  start : S
  receive : S → Term → Option (S × List Term)
  act : S → Nat → Option (S × List Term)

/-- Where an exchange of two ends can be: each end's state, and everything either has sent, all of
which the network has. -/
structure World (A B : Type) where
  a : A
  b : B
  seen : List Term

/-- Every world a run can reach, in any number of steps, the network choosing each: it may hand
either end anything it knows, at any time, as often as it likes, or nothing (so it drops, holds,
reorders and sends again whatever it likes); and either end may act at any time. -/
inductive Reach (ea : End A) (eb : End B) : World A B → Prop where
  | start : Reach ea eb ⟨ea.start, eb.start, []⟩
  | to_a : Reach ea eb w → Knows w.seen t → ea.receive w.a t = some (a', out) →
      Reach ea eb ⟨a', w.b, out ++ w.seen⟩
  | to_b : Reach ea eb w → Knows w.seen t → eb.receive w.b t = some (b', out) →
      Reach ea eb ⟨w.a, b', out ++ w.seen⟩
  | a_acts : Reach ea eb w → ea.act w.a i = some (a', out) → Reach ea eb ⟨a', w.b, out ++ w.seen⟩
  | b_acts : Reach ea eb w → eb.act w.b i = some (b', out) → Reach ea eb ⟨w.a, b', out ++ w.seen⟩

/-- An honest run: the network hands each term on as it was sent, and does nothing else. What a
protocol claim is about must be reached by one (REQ8/PRO-2), or the claim proves nothing. -/
inductive Honest (ea : End A) (eb : End B) : World A B → Prop where
  | start : Honest ea eb ⟨ea.start, eb.start, []⟩
  | to_a : Honest ea eb w → t ∈ w.seen → ea.receive w.a t = some (a', out) →
      Honest ea eb ⟨a', w.b, out ++ w.seen⟩
  | to_b : Honest ea eb w → t ∈ w.seen → eb.receive w.b t = some (b', out) →
      Honest ea eb ⟨w.a, b', out ++ w.seen⟩
  | a_acts : Honest ea eb w → ea.act w.a i = some (a', out) → Honest ea eb ⟨a', w.b, out ++ w.seen⟩
  | b_acts : Honest ea eb w → eb.act w.b i = some (b', out) → Honest ea eb ⟨w.a, b', out ++ w.seen⟩

/-- An honest run is a run. -/
theorem Honest.reach (h : Honest ea eb w) : Reach ea eb w := by
  induction h with
  | start => exact .start
  | to_a _ m hr ih => exact .to_a ih (.sent m) hr
  | to_b _ m hr ih => exact .to_b ih (.sent m) hr
  | a_acts _ hr ih => exact .a_acts ih hr
  | b_acts _ hr ih => exact .b_acts ih hr

end Network
