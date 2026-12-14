import SP271.Within

/-
  machine-kit/SP271/Prop2.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_ea795053.
-/

/-! Proposal 2: composition for `ComputableWithin`, a decision after a computation, and monotonicity. -/

theorem SP271.prop_within_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (f : α → β) (g : β → γ) (S : Set β) (T1 : α → ℕ) (T2 : β → ℕ)
    (h1 : PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f T1) :
    (PEqualNP.CircuitLowerBounds.ComputableWithin eb ec g T2 →
      PEqualNP.CircuitLowerBounds.ComputableWithin ea ec (fun a => g (f a))
        (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a))) ∧
    (PEqualNP.CircuitLowerBounds.DecidableWithin eb S T2 →
      PEqualNP.CircuitLowerBounds.DecidableWithin ea {a | f a ∈ S}
        (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a))) ∧
    (∀ T1' : α → ℕ, (∀ a, T1 a ≤ T1' a) →
      PEqualNP.CircuitLowerBounds.ComputableWithin ea eb f T1') :=
  ⟨fun h2 => SP271.within_comp ea eb ec f g T1 T2 h1 h2,
    fun h2 => SP271.within_dec ea eb f S T1 T2 h1 h2,
    fun _ hT => SP271.CW.mono h1 hT⟩

#print axioms SP271.prop_within_comp

-- End of machine-kit/SP271/Prop2.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_ea795053
