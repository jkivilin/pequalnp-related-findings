/-
  nexp-ppoly-p-ne-np/Composition.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8110520a.
-/

/-!
# NEXP ⊆ P/poly implies P ≠ NP

The composition of three proved pieces on the house definitions:
* `SP83.target` (hub 19f700f5b349): if NEXP ⊆ P/poly, every language in EXP has the MA form;
* `SP87.MA_in_P`: if P = NP, every language with the MA form is in P;
* `PEqualNP.Library.Universal.expHierarchy`: a language in EXP outside P.
-/

namespace SP90

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words PEqualNP.Library

/-- A polynomial-time relation to fill the unused binders of `SP83.target`. -/
theorem empty_rel : DecidableInPolyTime encodePair (∅ : Set (List Bool × List Bool)) :=
  SP71.relOfB ∅ (fun _ => false) (fun _ => by simp) (bK false)

/-- **If NEXP ⊆ P/poly then P ≠ NP.** -/
theorem nexp_ppoly_imp_p_ne_np :
    PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly →
      PEqualNP.Library.P ≠ PEqualNP.Library.NP := by
  intro h hPNP
  obtain ⟨L, ⟨k, hk⟩, hnot⟩ := PEqualNP.Library.Universal.expHierarchy
  have hE : L ∈ PEqualNP.Library.EXP := ⟨k, hk⟩
  exact hnot (SP87.MA_in_P hPNP L (SP83.target h ∅ 0 empty_rel L hE))

/-- The hub's bridge ceda31bf4e84, exact statement. Its middle hypothesis is not needed. -/
theorem bridge : @@BRIDGE@@ :=
  fun h _ => nexp_ppoly_imp_p_ne_np h

end SP90

#print axioms SP90.nexp_ppoly_imp_p_ne_np
#print axioms SP90.bridge

-- End of nexp-ppoly-p-ne-np/Composition.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8110520a
