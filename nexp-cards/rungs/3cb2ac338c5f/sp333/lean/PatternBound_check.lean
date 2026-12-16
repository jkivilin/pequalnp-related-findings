import Mathlib

/-
  nexp-cards/rungs/3cb2ac338c5f/sp333/lean/PatternBound_check.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5870442a.
-/

/-!
Upper bound for the pattern count of hub card 3cb2ac338c5f.

`K` a finite field that is a `ZMod 2`-algebra, `e j` (`j < n`) nonzero elements (for
instance a basis), `U` an `F2`-subspace of dimension `m`.  `J(d) = {j | d * e j ∈ U}`.
The number `P` of distinct sets `J(d)` (`d ≠ 0`) of size `m` satisfies
`m * P ≤ n * (2 ^ m - 1)`; for `n = 2 m`, `m > 0`, this is `P ≤ 2 ^ (m + 1) - 2`.
-/

open Finset

namespace SP333

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]

/-- `J(d) = {j | d * e j ∈ U}`. -/
def Jset {n : ℕ} (e : Fin n → K) (U : Submodule (ZMod 2) K) [DecidablePred (· ∈ U)] (d : K) :
    Finset (Fin n) :=
  univ.filter (fun j => d * e j ∈ U)

/-- The distinct sets `J(d)`, `d ≠ 0`, of size `m`. -/
def patterns {n : ℕ} (e : Fin n → K) (U : Submodule (ZMod 2) K) [DecidablePred (· ∈ U)]
    (m : ℕ) : Finset (Finset (Fin n)) :=
  ((univ.filter (fun d : K => d ≠ 0)).image (Jset e U)).filter (fun J => J.card = m)

omit [DecidableEq K] in
lemma card_filter_mul_mem (U : Submodule (ZMod 2) K) [DecidablePred (· ∈ U)] {b : K}
    (hb : b ≠ 0) :
    (univ.filter (fun d : K => d * b ∈ U)).card = (univ.filter (fun x : K => x ∈ U)).card := by
  apply Finset.card_nbij (fun d => d * b)
  · intro d hd
    simpa using hd
  · intro d₁ _ d₂ _ h
    exact mul_right_cancel₀ hb h
  · intro y hy
    refine ⟨y * b⁻¹, ?_, ?_⟩
    · simpa [mul_assoc, inv_mul_cancel₀ hb] using hy
    · simp [mul_assoc, inv_mul_cancel₀ hb]

omit [DecidableEq K] in
lemma card_submodule (U : Submodule (ZMod 2) K) [DecidablePred (· ∈ U)] {m : ℕ}
    (hU : Module.finrank (ZMod 2) U = m) :
    (univ.filter (fun x : K => x ∈ U)).card = 2 ^ m := by
  rw [← Fintype.card_subtype, ← hU]
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
  rw [ZMod.card] at h
  simpa using h

theorem mul_card_patterns_le {n m : ℕ} (e : Fin n → K) (he : ∀ j, e j ≠ 0)
    (U : Submodule (ZMod 2) K) [DecidablePred (· ∈ U)]
    (hU : Module.finrank (ZMod 2) U = m) :
    m * (patterns e U m).card ≤ n * (2 ^ m - 1) := by
  set D := univ.filter (fun d : K => d ≠ 0) with hD
  have h1 : m * (patterns e U m).card = ∑ J ∈ patterns e U m, J.card := by
    have h : ∑ J ∈ patterns e U m, J.card = ∑ _J ∈ patterns e U m, m :=
      Finset.sum_congr rfl (fun J hJ => by
        unfold patterns at hJ
        exact (Finset.mem_filter.1 hJ).2)
    rw [h, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ J ∈ patterns e U m, J.card ≤ ∑ J ∈ D.image (Jset e U), J.card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ J ∈ D.image (Jset e U), J.card ≤ ∑ d ∈ D, (Jset e U d).card :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have h4 : ∑ d ∈ D, (Jset e U d).card =
      ∑ j : Fin n, (D.filter (fun d => d * e j ∈ U)).card := by
    simp only [Jset, Finset.card_filter]
    exact Finset.sum_comm
  have h5 : ∀ j, (D.filter (fun d => d * e j ∈ U)).card = 2 ^ m - 1 := by
    intro j
    have hfe : D.filter (fun d => d * e j ∈ U) =
        (univ.filter (fun d : K => d * e j ∈ U)).erase 0 := by
      ext d
      simp [hD]
    rw [hfe, Finset.card_erase_of_mem (by simp), card_filter_mul_mem U (he j),
      card_submodule U hU]
  calc m * (patterns e U m).card
      = ∑ J ∈ patterns e U m, J.card := h1
    _ ≤ ∑ d ∈ D, (Jset e U d).card := h2.trans h3
    _ = ∑ j : Fin n, (2 ^ m - 1) := by rw [h4]; exact Finset.sum_congr rfl (fun j _ => h5 j)
    _ = n * (2 ^ m - 1) := by simp

/-- Card 3cb2ac338c5f setting: `n = 2 m`, `e` a basis, `U` any `m`-dimensional subspace
(in particular a coordinate one).  At most `2 ^ (m + 1) - 2` patterns. -/
theorem card_patterns_le {m : ℕ} (hm : 0 < m) (e : Module.Basis (Fin (2 * m)) (ZMod 2) K)
    (U : Submodule (ZMod 2) K) [DecidablePred (· ∈ U)]
    (hU : Module.finrank (ZMod 2) U = m) :
    (patterns (fun j => e j) U m).card ≤ 2 ^ (m + 1) - 2 := by
  have h := mul_card_patterns_le (fun j => e j) (fun j => e.ne_zero j) U hU
  have h' : m * (patterns (fun j => e j) U m).card ≤ m * (2 ^ (m + 1) - 2) := by
    have : 2 * m * (2 ^ m - 1) = m * (2 ^ (m + 1) - 2) := by
      rw [pow_succ, mul_comm (2 ^ m) 2, ← Nat.mul_sub_one]
      ring
    linarith
  exact Nat.le_of_mul_le_mul_left h' hm

end SP333

#print axioms SP333.mul_card_patterns_le
#print axioms SP333.card_patterns_le

-- End of nexp-cards/rungs/3cb2ac338c5f/sp333/lean/PatternBound_check.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5870442a
