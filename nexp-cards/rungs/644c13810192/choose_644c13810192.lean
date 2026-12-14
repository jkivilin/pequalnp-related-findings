import Mathlib
/-
  nexp-cards/rungs/644c13810192/choose_644c13810192.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c73e66c6.
-/

open Finset

/-- Card 644c13810192, the selection step. `Ω` is the set of orientations, `J` the programs processed at one
length, `g j ω` the score `yᵀ P_j y` of orientation `ω` against the frozen projector of program `j`, `r j > 0` a
bound on its average (the rank, or 1), `K j > 0` the allowed factor. If `Σ_j 1/K_j < 1` then one orientation has
`g j ω ≤ K_j · r_j` for every program simultaneously. With `K_j = 2^(d_j+1)` and a prefix-free code the
hypothesis is Kraft's inequality. -/
theorem X {Ω J : Type} [Fintype Ω] [Nonempty Ω] [Fintype J] (g : J → Ω → ℝ) (r K : J → ℝ)
    (hg : ∀ j ω, 0 ≤ g j ω) (hK : ∀ j, 0 < K j) (hr : ∀ j, 0 < r j)
    (havg : ∀ j, ∑ ω, g j ω ≤ Fintype.card Ω * r j) (hsum : ∑ j, 1 / K j < 1) :
    ∃ ω, ∀ j, g j ω ≤ K j * r j := by
  by_contra hcon
  simp only [not_exists, not_forall, not_le] at hcon
  have hN : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card Ω : ℝ) < ∑ ω : Ω, ∑ j, g j ω / (K j * r j) := by
    have hlt : ∀ ω : Ω, (1:ℝ) < ∑ j, g j ω / (K j * r j) := by
      intro ω
      obtain ⟨j, hj⟩ := hcon ω
      have hpos : 0 < K j * r j := mul_pos (hK j) (hr j)
      calc (1:ℝ) < g j ω / (K j * r j) := by rw [lt_div_iff₀ hpos]; linarith
        _ ≤ ∑ j, g j ω / (K j * r j) :=
          Finset.single_le_sum (f := fun j => g j ω / (K j * r j))
            (fun i _ => div_nonneg (hg i ω) (mul_pos (hK i) (hr i)).le) (Finset.mem_univ j)
    calc (Fintype.card Ω : ℝ) = ∑ _ω : Ω, (1:ℝ) := by simp
      _ < ∑ ω : Ω, ∑ j, g j ω / (K j * r j) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => hlt ω)
  have h2 : ∑ ω : Ω, ∑ j, g j ω / (K j * r j) ≤ Fintype.card Ω * ∑ j, 1 / K j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hpos : 0 < K j * r j := mul_pos (hK j) (hr j)
    rw [← Finset.sum_div, div_le_iff₀ hpos]
    have e : (Fintype.card Ω : ℝ) * (1 / K j) * (K j * r j) = Fintype.card Ω * r j := by
      have hKne : K j ≠ 0 := (hK j).ne'
      rw [one_div, mul_assoc, ← mul_assoc (K j)⁻¹, inv_mul_cancel₀ hKne, one_mul]
    rw [e]
    exact havg j
  nlinarith [mul_lt_mul_of_pos_left hsum hN]

-- End of nexp-cards/rungs/644c13810192/choose_644c13810192.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c73e66c6
