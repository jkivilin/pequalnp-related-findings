import Mathlib

/-
  ma-advice-route/FixedCFree.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_d228a6e3.
-/

/-- S2 ("every fixed c is free"): for any family of orientations, some c-bit window pattern
at positions n … n+c−1 recurs at infinitely many lengths n. -/
theorem fixed_c_free (c : ℕ) (o : ℕ → ℕ → Bool) :
    ∃ σ : Fin c → Bool, ∀ M : ℕ, ∃ n, M ≤ n ∧ ∀ i : Fin c, o n (n + i) = σ i := by
  by_contra h
  push Not at h
  choose M hM using h
  set N := Finset.univ.sup M
  obtain ⟨i, hi⟩ := hM (fun i => o N (N + i)) N (Finset.le_sup (Finset.mem_univ _))
  exact hi rfl

#print axioms fixed_c_free

-- End of ma-advice-route/FixedCFree.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_d228a6e3
