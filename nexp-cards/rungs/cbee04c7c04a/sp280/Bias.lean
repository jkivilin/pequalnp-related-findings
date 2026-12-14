import Mathlib

/-
  nexp-cards/rungs/cbee04c7c04a/sp280/Bias.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_10049b2e.
-/

/-!
Card cbee04c7c04a. The character-expansion step of the rank sampler:
a random vector whose nonzero parities all have bias at most `e` lies in a
subspace of codimension `c` with probability at most `2^(-c) + e`.
The subspace is the kernel of `φ`; the parities are the `c`-bit combinations of `φ`.
-/
open Finset

namespace SP280

/-- sign of a bit -/
noncomputable def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem sum_sgn_mul (v : ZMod 2) : ∑ b : ZMod 2, sgn (b * v) = if v = 0 then 2 else 0 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h1 : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
  rw [hu, Finset.sum_pair (by decide)]
  by_cases hv : v = 0
  · subst hv; simp [sgn]; norm_num
  · have := h1 v hv; subst this; simp [sgn]

theorem orth (c : ℕ) (v : Fin c → ZMod 2) :
    ∑ y : Fin c → ZMod 2, ∏ i, sgn (y i * v i) = if v = 0 then (2:ℝ)^c else 0 := by
  have h := Finset.prod_univ_sum (fun _ : Fin c => (Finset.univ : Finset (ZMod 2)))
    (fun i b => sgn (b * v i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [sum_sgn_mul]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; push_neg at hc; exact hv (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem subspace_mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (c : ℕ) (φ : Ω → Fin c → ZMod 2) (e : ℝ) (he : 0 ≤ e)
    (bias : ∀ y : Fin c → ZMod 2, y ≠ 0 → |∑ ω, p ω * ∏ i, sgn (y i * φ ω i)| ≤ e) :
    ∑ ω, (if φ ω = 0 then p ω else 0) ≤ (∑ ω, p ω) / 2^c + e := by
  have h2pos : (0:ℝ) < 2^c := by positivity
  have h1 : (2:ℝ)^c * ∑ ω, (if φ ω = 0 then p ω else 0)
      = ∑ y : Fin c → ZMod 2, ∑ ω, p ω * ∏ i, sgn (y i * φ ω i) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, orth]
    split_ifs <;> ring
  have h2 : ∑ y : Fin c → ZMod 2, ∑ ω, p ω * ∏ i, sgn (y i * φ ω i)
      ≤ ∑ y : Fin c → ZMod 2, ((if y = 0 then ∑ ω, p ω else 0) + e) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y = 0
    · subst hy
      simp [sgn]
      exact he
    · rw [if_neg hy, zero_add]
      exact le_trans (le_abs_self _) (bias y hy)
  have h3 : ∑ y : Fin c → ZMod 2, ((if y = 0 then ∑ ω, p ω else 0) + e)
      = (∑ ω, p ω) + (2:ℝ)^c * e := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin c → ZMod 2)]
    simp [Finset.card_univ, ZMod.card]
  have h4 : (2:ℝ)^c * ∑ ω, (if φ ω = 0 then p ω else 0) ≤ (∑ ω, p ω) + (2:ℝ)^c * e := by
    rw [h1]; exact h2.trans_eq h3
  rw [div_add' _ _ _ (ne_of_gt h2pos), le_div_iff₀ h2pos]
  linarith

end SP280

#print axioms SP280.subspace_mass

-- End of nexp-cards/rungs/cbee04c7c04a/sp280/Bias.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_10049b2e
