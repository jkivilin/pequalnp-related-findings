import SP271.Circuits

/-
  machine-kit/SP271/Prop10.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_fbd8fea5.
-/

/-! Proposal 10: polynomial time has polynomial-size circuits, for languages and for pair relations.
The tableau construction is that of pequalnp-proofs main (Library/Helpers/Tableau*), restated over Defs. -/

theorem SP271.prop_P_sub_PPoly : PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly :=
  SP271.P_subset_PPoly

theorem SP271.prop_pair_circuit (R : Set (List Bool × List Bool))
    (hR : PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R) :
    ∃ c d : ℕ, ∀ n ℓ : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ c * (n + ℓ + 1) ^ d ∧
      ∀ x w : List Bool, x.length = n → w.length = ℓ → (C.eval (x ++ w) = true ↔ (x, w) ∈ R) :=
  SP271.pair_circuit R hR

theorem SP271.prop_dtime_size (t : ℕ → ℕ) (L : Language Bool)
    (hL : L ∈ PEqualNP.Library.DTIME t) :
    ∃ c : ℕ, L ∈ PEqualNP.CircuitLowerBounds.SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) :=
  SP271.Tableau.dtime_size t L hL

#print axioms SP271.prop_P_sub_PPoly
#print axioms SP271.prop_pair_circuit
#print axioms SP271.prop_dtime_size

-- End of machine-kit/SP271/Prop10.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_fbd8fea5
