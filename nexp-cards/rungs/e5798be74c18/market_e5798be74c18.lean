import Mathlib
/-
  nexp-cards/rungs/e5798be74c18/market_e5798be74c18.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_67b60589.
-/

open Finset

/-- The selection lemma of rung 4 (card 644c13810192), repeated: if each `g j` has average at most `r j` over `Ω`
and `Σ_j 1/K_j < 1`, some point has `g j ω ≤ K_j · r_j` for all `j`. -/
theorem SP270M.choose {Ω J : Type} [Fintype Ω] [Nonempty Ω] [Fintype J] (g : J → Ω → ℝ) (r K : J → ℝ)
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

/-- Card e5798be74c18, the pooled price. `A s` is the list of accepted choices for seed `s`; the price of a choice
`y` relative to uniform is `W(y) = |Y| · (1/|Seed|) · Σ_s [y ∈ A s] / |A s|`. Its average over `y` is at most 1:
`Σ_y Σ_s [y ∈ A s]/|A s| ≤ |Seed|`. -/
theorem price_sum {Y Seed : Type} [Fintype Y] [Fintype Seed] [DecidableEq Y] (A : Seed → Finset Y) :
    ∑ y : Y, ∑ s : Seed, (if y ∈ A s then (1 : ℝ) / (A s).card else 0) ≤ Fintype.card Seed := by
  rw [Finset.sum_comm]
  calc ∑ s : Seed, ∑ y : Y, (if y ∈ A s then (1 : ℝ) / (A s).card else 0)
      ≤ ∑ _s : Seed, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s _
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun y => y ∈ A s) = A s := by ext y; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]
        by_cases h0 : (A s).card = 0
        · rw [h0]; simp
        · have hpos : (0 : ℝ) < (A s).card := by exact_mod_cast Nat.pos_of_ne_zero h0
          rw [mul_one_div, div_self hpos.ne']
    _ = Fintype.card Seed := by simp

/-- **The diagonal step.** For finitely many machines `j` with lists `A j s` and factors `K j > 0` with
`Σ_j 1/K_j < 1` (Kraft, with `K_j = 2^(d_j+1)`), some choice `y` has price at most `K j` against every machine:
`|Y| · Σ_s [y ∈ A j s]/|A j s| ≤ K_j · |Seed|`. -/
theorem X {Y Seed J : Type} [Fintype Y] [Nonempty Y] [Fintype Seed] [Fintype J] [DecidableEq Y]
    (A : J → Seed → Finset Y) (K : J → ℝ) (hK : ∀ j, 0 < K j) (hsum : ∑ j, 1 / K j < 1) :
    ∃ y : Y, ∀ j, (Fintype.card Y : ℝ) * ∑ s : Seed, (if y ∈ A j s then (1 : ℝ) / (A j s).card else 0)
      ≤ K j * Fintype.card Seed := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  by_cases hS : Fintype.card Seed = 0
  · haveI : IsEmpty Seed := Fintype.card_eq_zero_iff.mp hS
    exact ⟨Classical.arbitrary Y, fun j => by simp⟩
  have hSpos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Nat.pos_of_ne_zero hS
  obtain ⟨y, hy⟩ := SP270M.choose
    (fun j y => (Fintype.card Y : ℝ) * ∑ s : Seed, (if y ∈ A j s then (1 : ℝ) / (A j s).card else 0))
    (fun _ => (Fintype.card Seed : ℝ)) K
    (fun j y => mul_nonneg hY.le (Finset.sum_nonneg (fun s _ => by split_ifs <;> positivity)))
    hK (fun _ => hSpos)
    (fun j => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (price_sum (A j)) hY.le)
    hsum
  exact ⟨y, hy⟩

-- End of nexp-cards/rungs/e5798be74c18/market_e5798be74c18.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_67b60589
