import StationOwed

/-! The proofs about Station: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Station.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Station
namespace Proof

section
variable {Water_S : Type} [Water.ABI Water_S] [laws_Water : Water.Laws Water_S]
variable {Tray_S : Type} [Tray.ABI Tray_S] [laws_Tray : Tray.Laws Tray_S]
include laws_Water laws_Tray

theorem new_safe : (Station.new (Water_S := Water_S) (Tray_S := Tray_S)).isSome := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem new_inv : ∀ (me : (Station Water_S Tray_S)), Station.new (Water_S := Water_S) (Tray_S := Tray_S) = some me → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem pull_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.pull (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem pull_inv : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : BitVec 32), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → Station.pull (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me' := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem emptyTray_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.emptyTray (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem emptyTray_inv : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : Unit), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → Station.emptyTray (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me' := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem refill_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.refill (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem refill_inv : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : Unit), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → Station.refill (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me' := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem pulled_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.pulled (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  intros; simp_all [Station.Inv, Station.raw, Station.new, Station.pull, Station.emptyTray, Station.refill, Station.pulled, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem pulled_same : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : BitVec 32), Station.pulled (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → me' = me := by
  intros; simp_all [Station.Inv, Station.raw, Station.new, Station.pull, Station.emptyTray, Station.refill, Station.pulled, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Station.Owed :=
  fun Water_S _ _ Tray_S _ _ => { new_safe := new_safe (Water_S := Water_S) (Tray_S := Tray_S), new_inv := new_inv (Water_S := Water_S) (Tray_S := Tray_S), pull_safe := pull_safe (Water_S := Water_S) (Tray_S := Tray_S), pull_inv := pull_inv (Water_S := Water_S) (Tray_S := Tray_S), emptyTray_safe := emptyTray_safe (Water_S := Water_S) (Tray_S := Tray_S), emptyTray_inv := emptyTray_inv (Water_S := Water_S) (Tray_S := Tray_S), refill_safe := refill_safe (Water_S := Water_S) (Tray_S := Tray_S), refill_inv := refill_inv (Water_S := Water_S) (Tray_S := Tray_S), pulled_safe := pulled_safe (Water_S := Water_S) (Tray_S := Tray_S), pulled_same := pulled_same (Water_S := Water_S) (Tray_S := Tray_S) }

end Proof
end Station
