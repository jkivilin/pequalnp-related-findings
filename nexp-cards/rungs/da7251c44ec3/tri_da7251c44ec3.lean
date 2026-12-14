import Mathlib
/-
  nexp-cards/rungs/da7251c44ec3/tri_da7251c44ec3.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_2af37839.
-/

open Finset

/-- Card da7251c44ec3, exact-rank control. `row i : Tape → ZMod 2` is the rejection row of stage `i`
(`1` = reject), `y j` the tape of stage `j`. Suppose that along `k` stages every stage rejects all earlier tapes
(`row i (y j) = 1` for `j < i`) while each tape passes its own and all earlier stages (`row i (y j) = 0` for
`i ≤ j`). If all rows lie in a subspace of dimension at most `d`, then `k ≤ d + 1`.
So with `F₂`-rank at most `n²`, among the first `n² + 2` stages some stage accepts an earlier tape. -/
theorem X {Tape : Type} (k d : ℕ) (row : Fin k → Tape → ZMod 2) (y : Fin k → Tape)
    (hrej : ∀ i j : Fin k, j < i → row i (y j) = 1)
    (hacc : ∀ i j : Fin k, i ≤ j → row i (y j) = 0)
    (W : Submodule (ZMod 2) (Tape → ZMod 2)) [FiniteDimensional (ZMod 2) W]
    (hW : ∀ i, row i ∈ W) (hd : Module.finrank (ZMod 2) W ≤ d) :
    k ≤ d + 1 := by
  classical
  by_cases hk : k = 0
  · omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  -- the rows of stages 2, ..., m+1 are linearly independent: evaluate at the tape of the previous stage
  have hli : LinearIndependent (ZMod 2) (fun i : Fin m => row i.succ) := by
    rw [linearIndependent_iff']
    intro s lam hsum
    by_contra hne
    simp only [not_forall] at hne
    obtain ⟨i0, hi0s, hi0⟩ := hne
    have hT : (s.filter (fun i => lam i ≠ 0)).Nonempty := ⟨i0, mem_filter.mpr ⟨hi0s, hi0⟩⟩
    obtain ⟨hjs, hjne⟩ := mem_filter.mp (Finset.max'_mem _ hT)
    have hev := congrFun hsum (y ((s.filter (fun i => lam i ≠ 0)).max' hT).castSucc)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single ((s.filter (fun i => lam i ≠ 0)).max' hT)] at hev
    · rw [hrej _ _ (Fin.castSucc_lt_succ), mul_one] at hev
      exact hjne hev
    · intro i his hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [hacc i.succ _ (by rw [Fin.le_def]; have := Fin.lt_def.mp h; simp; omega), mul_zero]
      · have hl : lam i = 0 := by
          by_contra hl
          exact absurd (Finset.le_max' _ i (mem_filter.mpr ⟨his, hl⟩)) (not_le.mpr h)
        rw [hl, zero_mul]
    · intro h
      exact absurd hjs h
  have hli' : LinearIndependent (ZMod 2) (fun i : Fin m => (⟨row i.succ, hW i.succ⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli
  have h1 := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  omega

-- End of nexp-cards/rungs/da7251c44ec3/tri_da7251c44ec3.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_2af37839
