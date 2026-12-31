import Keg_fits_SourceOwed

/-! The proof that a keg fits the vocabulary Flow::Source: that Keg's own laws give Source's, each word of
Source read as Keg's of that name. Of every state of Keg that keeps Keg's laws: nothing of how a keg is
written is known here. Nothing here is trusted: Lean checks it, and the audit. -/

theorem Keg_fits_Source.Proof.owed : Keg_fits_Source.Owed := fun Keg_S _ _ =>
  { level_safe := Keg.Laws.level_safe (S := Keg_S)
    level_same := Keg.Laws.level_same (S := Keg_S)
    fill_safe := Keg.Laws.fill_safe (S := Keg_S)
    fill_inv := Keg.Laws.fill_inv (S := Keg_S)
    -- (filled, it holds 2000 ml, by Keg's own law of what level gives after fill: a pull and more)
    a_filled_source_holds_a_pull := ⟨fun s hs => by
        obtain ⟨⟨s2, u⟩, hf⟩ := Option.isSome_iff_exists.mp (Keg.Laws.fill_safe (S := Keg_S) s hs)
        exact ⟨s2, hf, ⟨2000#32, Keg.Laws.after_fill_level (S := Keg_S) s s2 u hs hf, by decide⟩, trivial⟩, trivial⟩ }
