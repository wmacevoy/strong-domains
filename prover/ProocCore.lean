/-! THE NEUTRAL CORE of the primitives (issue #7, step 1): what a model of any language rests on,
with nothing of C++ in it. Failure is `none`; a loop says what happened (`Step`); what a counting
loop and a recursion rest on (`done_within`, `rec_within`); what a method gives (`Outcome`); an
array and what it holds, in order (a collection). Written by hand, once. C++'s own primitives,
its numbers (`BitVec`), its views of bytes (`Bytes`) and its copies, are `Prooc.lean`, which
imports this. -/
namespace Prooc


def get (v : Vector α n) (i : Nat) : Option α := v[i]?

def set (v : Vector α n) (i : Nat) (x : α) : Option (Vector α n) :=
  if h : i < n then some (v.set i x h) else none

/-- Inside the array, a read is the element. -/
theorem get_of_lt (v : Vector α n) (h : i < n) : get v i = some v[i] := by
  simp [get, h]

/-- Inside the array, a write is the array with that element changed. -/
theorem set_of_lt (v : Vector α n) (x : α) (h : i < n) : set v i x = some (v.set i x h) := by
  simp [set, h]

/-- n bytes of an array from k are read where they stand (by what is given them, unread): `none`
if they are not all in it. -/
def span (v : Vector α m) (k n : Nat) : Option Unit := if k + n ≤ m then some () else none

/-- What a round of a loop says: go round again, the loop is done, or the method returns. -/
inductive Step (σ ρ : Type) where
  | next : σ → Step σ ρ
  | done : σ → Step σ ρ
  | ret : ρ → Step σ ρ

/-- For proofs about a loop: it is done (it did not run out of rounds, commit a memory error, or
return), and what it hands back satisfies `P`. -/
def DoneWith (r : Option (Step σ ρ)) (P : σ → Prop) : Prop := ∃ s, r = some (.done s) ∧ P s

@[simp] theorem doneWith_done (s : σ) (P : σ → Prop) : DoneWith (ρ := ρ) (some (.done s)) P ↔ P s := by
  simp [DoneWith]

theorem DoneWith.some (h : DoneWith r P) : ∃ s, r = some (Step.done s) ∧ P s := h

/-- A call of a function outside the program, by its contract: `none` where what the call is
handed does not keep the contract (a memory error, as a read outside an array is); else its answer. -/
def outside (ok : Prop) [Decidable ok] (r : α) : Option α := if ok then some r else none

/-- What a counting loop rests on, said once for every loop: if each round, from a state where `P`
holds, either goes round again to a state where `P` holds and `measure` is less, or says the loop
is done in a state where `Q` holds, then within `measure + 1` rounds the loop is done, where `Q`
holds. For a loop `for ( i = a; i < b; i++ )` the measure is b less i. -/
theorem done_within {σ ρ : Type} (round : σ → Option (Step σ ρ)) (loop : Nat → σ → Option (Step σ ρ))
    (hs : ∀ left s, loop (left + 1) s = (round s).bind fun r => match r with
      | .next s' => loop left s' | .done s' => some (.done s') | .ret r => some (.ret r))
    (measure : σ → Nat) (P Q : σ → Prop)
    (hround : ∀ s, P s → (∃ s', round s = some (.next s') ∧ P s' ∧ measure s' < measure s) ∨
                          (∃ s', round s = some (.done s') ∧ Q s')) :
    ∀ left s, P s → measure s < left → DoneWith (loop left s) Q := by
  intro left
  induction left with
  | zero => intro s _ h; omega
  | succ left ih =>
    intro s hp hm
    rw [hs]
    rcases hround s hp with ⟨s', hr, hp', hm'⟩ | ⟨s', hr, hq⟩
    · simp [hr]; exact ih s' hp' (by omega)
    · simp [hr, hq]

/-- For proofs: there is a result (no memory error, and the rounds were enough), and it satisfies `P`. -/
def Ok (r : Option α) (P : α → Prop) : Prop := ∃ s, r = some s ∧ P s

@[simp] theorem ok_some (s : α) (P : α → Prop) : Ok (some s) P ↔ P s := by
  simp [Ok]

theorem Ok.isSome (h : Ok r P) : r.isSome := by
  obtain ⟨s, rfl, _⟩ := h; rfl

/-- What follows a step that is known to have a result. -/
theorem ok_bind {r : Option β} {f : β → Option α} {Q : β → Prop} {P : α → Prop}
    (h : Ok r Q) (hf : ∀ s, Q s → Ok (f s) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-- What a method that calls itself rests on, said once for every such method (since 2026-12-13): its
model is a step, handed what to call where it calls itself, and a knot, `f (fuel + 1)` the step at
`fuel` handed `f fuel` (model.py writes it so: `hs` is `rfl`). If one call, from where `P` holds and
with `measure` at most its fuel, has a result where `Q` holds whenever each call of itself it makes
does, from where `P` holds and with a smaller `measure`, then the method has such a result within
`measure + 1` of fuel. So that it ends is proved of one call: what it calls itself on is assumed.
For quicksort the measure is hi less lo. -/
theorem rec_within {α β : Type} (f : Nat → α → Option β) (step : Nat → (α → Option β) → α → Option β)
    (hs : ∀ n a, f (n + 1) a = step n (f n) a)
    (measure : α → Nat) (P : α → Prop) (Q : α → β → Prop)
    (hstep : ∀ n (g : α → Option β) a, P a → measure a ≤ n →
      (∀ a', P a' → measure a' < measure a → Ok (g a') (Q a')) → Ok (step n g a) (Q a)) :
    ∀ n a, P a → measure a ≤ n → Ok (f (n + 1) a) (Q a) := by
  intro n
  induction n with
  | zero =>
    intro a hp hm
    rw [hs]
    exact hstep 0 (f 0) a hp hm (fun a' _ h => absurd h (by omega))
  | succ n ih =>
    intro a hp hm
    rw [hs]
    exact hstep (n + 1) (f (n + 1)) a hp hm (fun a' hp' h => ih a' hp' (by omega))

/-- What follows a loop that is known to be done. -/
theorem ok_bind_done {r : Option (Step σ ρ)} {f : Step σ ρ → Option α} {Q : σ → Prop} {P : α → Prop}
    (h : DoneWith r Q) (hf : ∀ s, Q s → Ok (f (.done s)) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-- What a method that may throw, or end the process, gives back: what it returns; that it threw;
or that the process ended (`assert`, `exit`, `abort`). What is thrown is not read (it is made of
literals alone: the generator checked), so it says nothing of the state; the state a throw leaves
is the state the method had made by then. After an end nothing of the program runs, so nothing is
owed of the state it leaves. -/
inductive Outcome (α : Type) where
  | gave : α → Outcome α
  | thrown : Outcome α
  | ended : Outcome α

/-! A COLLECTION: an array whose first `c` elements are what it holds. Its view is that, as a list;
`Sorted r` is what the invariant's loop over neighbours says (`for ( i = 1; i < c; i++ ) if
( !( a[i - 1] < a[i] ) ) return false;`); and THE BRIDGE: for an order that is transitive, the
neighbours in order are the whole list in order, so what is proved of a collection is said of its
view by the lemmas of `List`. -/

/-- What an array holds, its first `c` elements, in order. -/
def view (v : Vector α n) (c : Nat) : List α := v.toList.take c

/-- Each element held is in order `r` with the next held. -/
def Sorted (r : α → α → Prop) (v : Vector α n) (c : Nat) : Prop :=
  ∀ i (h : i + 1 < n), i + 1 < c → r v[i] v[i + 1]

instance {α : Type} {n : Nat} {r : α → α → Prop} [DecidableRel r] (v : Vector α n) (c : Nat) : Decidable (Sorted r v c) :=
  decidable_of_iff (∀ i : Fin n, ∀ h : i.val + 1 < n, i.val + 1 < c → r v[i] v[i.val + 1])
    ⟨fun H i h hc => H ⟨i, by omega⟩ h hc, fun H i h hc => H i.val h hc⟩

theorem length_view (v : Vector α n) (h : c ≤ n) : (view v c).length = c := by
  simp [view]; omega

theorem getElem_view (v : Vector α n) (k : Nat) (hk : k < (view v c).length) :
    (view v c)[k] = v[k]'(by simp [view] at hk; omega) := by
  simp [view]

/-- THE BRIDGE: neighbours in order, so every pair in order. -/
theorem sorted_iff {α : Type} {n c : Nat} {r : α → α → Prop} (trans : ∀ a b d, r a b → r b d → r a d) (v : Vector α n) (h : c ≤ n) :
    Sorted r v c ↔ (view v c).Pairwise r := by
  have hl := length_view v h
  constructor
  · intro H
    have key : ∀ j (hj : j < c) i (hi : i < j), r (v[i]'(by omega)) (v[j]'(by omega)) := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ j ih =>
        intro hj i hi
        by_cases e : i = j
        · subst e; exact H i (by omega) hj
        · exact trans _ _ _ (ih (by omega) i (by omega)) (H j (by omega) hj)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [getElem_view, getElem_view]
    exact key j (by omega) i hij
  · intro H i hn hc
    rw [List.pairwise_iff_getElem] at H
    have := H i (i + 1) (by omega) (by omega) (by omega)
    rwa [getElem_view, getElem_view] at this


end Prooc
