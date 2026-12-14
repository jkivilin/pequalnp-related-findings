import SP271.Closure

/-
  machine-kit/SP271/Prop4.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7ffbb86d.
-/

/-! Proposal 4: Boolean closure of polynomial-time decidable relations on `encodePair`, and of P. -/

theorem SP271.prop_pair_closure (R1 R2 : Set (List Bool × List Bool))
    (h1 : PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R1)
    (h2 : PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R2) :
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair (R1 ∩ R2) ∧
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair (R1 ∪ R2) ∧
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R1ᶜ :=
  ⟨SP271.dipt_pair_inter R1 R2 h1 h2, SP271.dipt_pair_union R1 R2 h1 h2,
    SP271.dipt_pair_compl R1 h1⟩

theorem SP271.prop_P_closure (L1 L2 : Language Bool) (h1 : L1 ∈ PEqualNP.Library.P)
    (h2 : L2 ∈ PEqualNP.Library.P) :
    L1 ⊓ L2 ∈ PEqualNP.Library.P ∧ L1 + L2 ∈ PEqualNP.Library.P ∧ L1ᶜ ∈ PEqualNP.Library.P :=
  ⟨SP271.P_inter h1 h2, SP271.P_union h1 h2, SP271.P_compl h1⟩

#print axioms SP271.prop_pair_closure
#print axioms SP271.prop_P_closure

-- End of machine-kit/SP271/Prop4.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7ffbb86d
