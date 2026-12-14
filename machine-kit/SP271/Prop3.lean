import SP271.Within

/-
  machine-kit/SP271/Prop3.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bb2c3738.
-/

/-! Proposal 3: the per-input notions with a bound in the code length are the notions of `Defs.Base`. -/

theorem SP271.prop_bridge {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (S : Set α) (t : ℕ → ℕ) :
    ((∃ p : Polynomial ℕ, PEqualNP.CircuitLowerBounds.DecidableWithin ea S
        (fun a => p.eval (ea a).length)) ↔ PEqualNP.Library.DecidableInPolyTime ea S) ∧
    (PEqualNP.CircuitLowerBounds.DecidableWithin ea S (fun a => t (ea a).length) ↔
      PEqualNP.Library.DecidableInTime ea S t) ∧
    ((∃ p : Polynomial ℕ, PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f
        (fun a => p.eval (ea a).length)) ↔ PEqualNP.Library.ComputableInPolyTime ea eb f) ∧
    (PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f (fun a => t (ea a).length) ↔
      PEqualNP.Library.ComputableInTime ea eb f t) :=
  ⟨SP271.decWithin_poly_iff ea S, SP271.decWithin_time_iff ea S t, SP271.cw_poly_iff ea eb f,
    SP271.cw_time_iff ea eb f t⟩

#print axioms SP271.prop_bridge

-- End of machine-kit/SP271/Prop3.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bb2c3738
