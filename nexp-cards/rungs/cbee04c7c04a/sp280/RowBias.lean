import Mathlib

/-
  nexp-cards/rungs/cbee04c7c04a/sp280/RowBias.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_419a271c.
-/

/-!
Card cbee04c7c04a. Bias of one sampler row.  A row is the sequence of bits
`L (β * α^j)`, `j < a`, for uniform `α, β` in a finite field `K` and a nonzero additive
functional `L : K → F_2`.  The parity of the row along a nonzero `v` is `L (β * p_v(α))`
with `p_v = Σ v_j X^j`, a nonzero polynomial of degree below `a`.  Its signed sum over
all `(α, β)` is at most `deg p_v * |K|`, i.e. the bias is at most `(a-1)/|K|`.
-/
open Finset

namespace SP280

noncomputable def sgn' (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem sgn'_add (a b : ZMod 2) : sgn' (a + b) = sgn' a * sgn' b := by
  have key : ∀ a b : ZMod 2, (a + b = 0) ↔ (a = 0 ↔ b = 0) := by decide
  unfold sgn'
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [key, ha, hb]

theorem inner_zero {K : Type*} [Field K] [Fintype K] (L : K →+ ZMod 2) (nz : ∃ w, L w ≠ 0)
    (c : K) (hc : c ≠ 0) : ∑ β : K, sgn' (L (β * c)) = 0 := by
  obtain ⟨w, hw⟩ := nz
  have h1 : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
  have hw1 : L w = 1 := h1 _ hw
  have hshift : ∑ β : K, sgn' (L ((β + w / c) * c)) = ∑ β : K, sgn' (L (β * c)) :=
    Equiv.sum_comp (Equiv.addRight (w / c)) (fun β => sgn' (L (β * c)))
  have hneg : ∑ β : K, sgn' (L ((β + w / c) * c)) = - ∑ β : K, sgn' (L (β * c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have : (β + w / c) * c = β * c + w := by field_simp
    rw [this, map_add, sgn'_add, hw1]
    simp [sgn']
  linarith

theorem row_bias {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (L : K →+ ZMod 2) (nz : ∃ w, L w ≠ 0) (p : Polynomial K) (hp : p ≠ 0) :
    |∑ α : K, ∑ β : K, sgn' (L (β * p.eval α))| ≤ (p.natDegree : ℝ) * Fintype.card K := by
  have hin : ∀ α : K, ∑ β : K, sgn' (L (β * p.eval α))
      = if p.eval α = 0 then (Fintype.card K : ℝ) else 0 := by
    intro α
    by_cases h : p.eval α = 0
    · simp [h, sgn', Finset.card_univ]
    · rw [if_neg h]; exact inner_zero L nz _ h
  simp only [hin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hroots : (Finset.univ.filter (fun α : K => p.eval α = 0)).card ≤ p.natDegree := by
    calc (Finset.univ.filter (fun α : K => p.eval α = 0)).card
        ≤ p.roots.toFinset.card := by
          apply Finset.card_le_card
          intro α hα
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
          simp [Polynomial.mem_roots hp, Polynomial.IsRoot, hα]
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  rw [abs_of_nonneg (by positivity)]
  have : ((Finset.univ.filter (fun α : K => p.eval α = 0)).card : ℝ) ≤ p.natDegree := by
    exact_mod_cast hroots
  exact mul_le_mul_of_nonneg_right this (by positivity)

end SP280

#print axioms SP280.row_bias

-- End of nexp-cards/rungs/cbee04c7c04a/sp280/RowBias.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_419a271c
