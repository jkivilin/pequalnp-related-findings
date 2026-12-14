import Mathlib

/-
  nexp-cards/c49508f66dc63.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_22c07fc0.
-/

/-- Card 49508f66dc63, the author's statement: for fixed correction coordinates and one fixed additive selector
`A`, "every correction `h` is met somewhere" holds exactly when one slice `x ↦ G s x - A x` is surjective. -/
theorem X : ∀ (S X : Type) [AddCommGroup X] (A : X →+ X) (G : S → X → X),
  (∀ h : S → X, ∃ s x, G s x = A x + h s) ↔
    ∃ s, Function.Surjective (fun x => G s x - A x) := by
  intro S X _ A G
  constructor
  · intro h
    by_contra hne
    have hmiss : ∀ s, ∃ y, ∀ x, G s x - A x ≠ y := by
      intro s
      by_contra hc
      apply hne
      refine ⟨s, fun y => ?_⟩
      by_contra hy
      exact hc ⟨y, fun x hx => hy ⟨x, hx⟩⟩
    choose hval hm using hmiss
    obtain ⟨s, x, hx⟩ := h hval
    exact hm s x (by rw [hx]; abel)
  · rintro ⟨s, hs⟩ h
    obtain ⟨x, hx⟩ := hs (h s)
    refine ⟨s, x, ?_⟩
    have hx' : G s x - A x = h s := hx
    rw [← hx']; abel

#print axioms X

-- End of nexp-cards/c49508f66dc63.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_22c07fc0
