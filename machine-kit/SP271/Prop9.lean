import SP271.FPT

/-
  machine-kit/SP271/Prop9.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_09da85d4.
-/

/-! Proposal 9: the fixed-parameter tractable sets are closed under parameterized reductions. -/

theorem SP271.prop_fpt_reduction (Q' : Set (List Bool × ℕ))
    (hQ' : ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q'
      (fun p => f p.2 * (p.1.length ^ c + 1)))
    (g : List Bool × ℕ → List Bool × ℕ) (h : ℕ → ℕ) (d : ℕ) (Tg : List Bool × ℕ → ℕ)
    (hg : PEqualNP.CircuitLowerBounds.ComputableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1)
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) g Tg)
    (hT : ∀ p, Tg p ≤ h p.2 * (p.1.length ^ d + 1))
    (hk : ∀ p, (g p).2 ≤ h p.2)
    (hx : ∀ p, (g p).1.length ≤ h p.2 * (p.1.length ^ d + 1)) :
    ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) {p | g p ∈ Q'}
      (fun p => f p.2 * (p.1.length ^ c + 1)) :=
  SP271.fpt_reduction (Q' := Q') hQ' g h d Tg hg hT hk hx

#print axioms SP271.prop_fpt_reduction

-- End of machine-kit/SP271/Prop9.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_09da85d4
