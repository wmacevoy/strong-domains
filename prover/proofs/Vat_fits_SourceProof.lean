import Vat_fits_SourceOwed

/-! The proof that a vat fits the vocabulary Flow::Source: that Vat's own laws give Source's, each word of
Source read as Vat's of that name. Of every state of Vat that keeps Vat's laws: nothing of how a vat is
written is known here. Nothing here is trusted: Lean checks it, and the audit. -/

theorem Vat_fits_Source.Proof.owed : Vat_fits_Source.Owed := fun Vat_S _ _ =>
  { level_safe := Vat.Laws.level_safe (S := Vat_S)
    level_same := Vat.Laws.level_same (S := Vat_S)
    fill_safe := Vat.Laws.fill_safe (S := Vat_S)
    fill_inv := Vat.Laws.fill_inv (S := Vat_S)
    -- (filled, it holds 5000 ml, by Vat's own law of what level gives after fill: a pull and more)
    a_filled_source_holds_a_pull := ⟨fun s hs => by
        obtain ⟨⟨s2, u⟩, hf⟩ := Option.isSome_iff_exists.mp (Vat.Laws.fill_safe (S := Vat_S) s hs)
        exact ⟨s2, hf, ⟨5000#32, Vat.Laws.after_fill_level (S := Vat_S) s s2 u hs hf, by decide⟩, trivial⟩, trivial⟩ }
