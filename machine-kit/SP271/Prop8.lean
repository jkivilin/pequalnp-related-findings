import SP271.FPT

/-
  machine-kit/SP271/Prop8.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8b6143ed.
-/

/-! Proposal 8: ways into the fixed-parameter tractable class. Polynomial time in the code length is FPT; and
a decider within `A k * (|x| + 1) ^ e` steps (a form closed under sums and products) is FPT. -/

theorem SP271.prop_fpt_intro (Q : Set (List Bool × ℕ)) :
    (PEqualNP.Library.DecidableInPolyTime
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q →
      ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q
        (fun p => f p.2 * (p.1.length ^ c + 1))) ∧
    (∀ (T : List Bool × ℕ → ℕ) (A : ℕ → ℕ) (e : ℕ),
      PEqualNP.CircuitLowerBounds.DecidableWithin
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q T →
      (∀ p, T p ≤ A p.2 * (p.1.length + 1) ^ e) →
      ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
        (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q
        (fun p => f p.2 * (p.1.length ^ c + 1))) :=
  ⟨fun h => SP271.fpt_of_polyTime (Q := Q) h,
    fun T A e h hT => SP271.fpt_of_bound (Q := Q) (T := T) A e h hT⟩

#print axioms SP271.prop_fpt_intro

-- End of machine-kit/SP271/Prop8.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8b6143ed
