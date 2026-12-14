import SP271.Within

/-
  machine-kit/SP271/Prop1.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f4edabe2.
-/

/-! Proposal 1: Boolean closure of `DecidableWithin`, with explicit times. Statement over Defs only. -/

theorem SP271.prop_within_bool {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : PEqualNP.CircuitLowerBounds.DecidableWithin ea S1 T1)
    (h2 : PEqualNP.CircuitLowerBounds.DecidableWithin ea S2 T2) :
    PEqualNP.CircuitLowerBounds.DecidableWithin ea (S1 ∩ S2)
        (fun a => T1 a + T2 a + 22 * (ea a).length + 51) ∧
      PEqualNP.CircuitLowerBounds.DecidableWithin ea (S1 ∪ S2)
        (fun a => T1 a + T2 a + 22 * (ea a).length + 51) ∧
      PEqualNP.CircuitLowerBounds.DecidableWithin ea S1ᶜ (fun a => T1 a + 8) :=
  ⟨SP271.within_inter ea S1 S2 T1 T2 h1 h2, SP271.within_union ea S1 S2 T1 T2 h1 h2,
    SP271.within_compl ea S1 T1 h1⟩

#print axioms SP271.prop_within_bool

-- End of machine-kit/SP271/Prop1.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f4edabe2
