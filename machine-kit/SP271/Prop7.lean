import SP271.FPT

/-
  machine-kit/SP271/Prop7.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f791d407.
-/

/-! Proposal 7: the fixed-parameter tractable sets are closed under intersection, union and complement.
Instances `(x, k)` are coded as `encodeNat k ++ x`; the class is written out inline. -/

theorem SP271.prop_fpt_closure (Q1 Q2 : Set (List Bool × ℕ))
    (h1 : ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q1
      (fun p => f p.2 * (p.1.length ^ c + 1)))
    (h2 : ∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q2
      (fun p => f p.2 * (p.1.length ^ c + 1))) :
    (∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) (Q1 ∩ Q2)
      (fun p => f p.2 * (p.1.length ^ c + 1))) ∧
    (∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) (Q1 ∪ Q2)
      (fun p => f p.2 * (p.1.length ^ c + 1))) ∧
    (∃ (f : ℕ → ℕ) (c : ℕ), PEqualNP.CircuitLowerBounds.DecidableWithin
      (fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1) Q1ᶜ
      (fun p => f p.2 * (p.1.length ^ c + 1))) :=
  ⟨SP271.fpt_inter (Q1 := Q1) (Q2 := Q2) h1 h2, SP271.fpt_union (Q1 := Q1) (Q2 := Q2) h1 h2,
    SP271.fpt_compl (Q := Q1) h1⟩

#print axioms SP271.prop_fpt_closure

-- End of machine-kit/SP271/Prop7.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f791d407
