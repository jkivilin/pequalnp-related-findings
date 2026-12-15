import Mathlib

/-!
# Expander hitting lemma, part 1: the analytic core

`A f = M f` for a symmetric matrix `M` with row sums 1 that contracts mean-zero vectors by `lam`.
`Inv g δ`: `|mean g| ≤ mu δ` and `∑ (g - mean g)^2 ≤ mu N δ^2`. Applying `A` keeps `Inv`; applying `A` and then
restricting to a set of density at most `mu` gives `Inv` with `(mu + lam) δ`.
-/

noncomputable section

namespace SP316

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def A (M : V → V → ℝ) (f : V → ℝ) : V → ℝ := fun u => ∑ v, M u v * f v
def mean (f : V → ℝ) : ℝ := (∑ v, f v) / (Fintype.card V : ℝ)
def dev (f : V → ℝ) : V → ℝ := fun v => f v - mean f
def Pr (B : Finset V) (f : V → ℝ) : V → ℝ := fun v => if v ∈ B then f v else 0
def sq (f : V → ℝ) : ℝ := ∑ v, f v ^ 2

theorem sq_nonneg' (f : V → ℝ) : 0 ≤ sq f := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem A_sub_const (M : V → V → ℝ) (hrow : ∀ u, ∑ v, M u v = 1) (f : V → ℝ) (c : ℝ) :
    A M (fun v => f v - c) = fun u => A M f u - c := by
  funext u
  unfold A
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]

theorem A_one (M : V → V → ℝ) (hrow : ∀ u, ∑ v, M u v = 1) : A M (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext u
  unfold A
  simp only [mul_one, hrow]

theorem sum_A (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (f : V → ℝ) :
    ∑ u, A M f u = ∑ v, f v := by
  unfold A
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ u, M u v = 1 := by rw [← hrow v]; exact Finset.sum_congr rfl fun u _ => hsym u v
  rw [this, one_mul]

theorem mean_A (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (f : V → ℝ) :
    mean (A M f) = mean f := by
  unfold mean; rw [sum_A M hsym hrow]

theorem dev_A (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (f : V → ℝ) :
    dev (A M f) = A M (dev f) := by
  unfold dev
  rw [A_sub_const M hrow, mean_A M hsym hrow]

variable [Nonempty V]

theorem card_pos' : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos

theorem sum_eq_mean (f : V → ℝ) : ∑ v, f v = (Fintype.card V : ℝ) * mean f := by
  unfold mean
  field_simp [(card_pos' (V := V)).ne']

theorem sum_dev (f : V → ℝ) : ∑ v, dev f v = 0 := by
  unfold dev
  rw [Finset.sum_sub_distrib, sum_eq_mean f]
  simp

theorem sq_dev (f : V → ℝ) : sq (dev f) = sq f - (Fintype.card V : ℝ) * mean f ^ 2 := by
  unfold sq dev
  have h : ∀ v, (f v - mean f) ^ 2 = f v ^ 2 - 2 * mean f * f v + mean f ^ 2 := fun v => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eq_mean f,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem sq_dev_le (f : V → ℝ) : sq (dev f) ≤ sq f := by
  rw [sq_dev]
  have := mul_nonneg (card_pos' (V := V)).le (sq_nonneg (mean f))
  linarith

theorem sq_A_dev (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (lam : ℝ)
    (H : ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ u, (∑ v, M u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2) (f : V → ℝ) :
    sq (dev (A M f)) ≤ lam ^ 2 * sq (dev f) := by
  rw [dev_A M hsym hrow]
  exact H (dev f) (sum_dev f)

theorem tri (u v : V → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : sq u ≤ a ^ 2) (hv : sq v ≤ b ^ 2) :
    sq (fun x => u x + v x) ≤ (a + b) ^ 2 := by
  have hcs : (∑ x, u x * v x) ^ 2 ≤ sq u * sq v := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 : (∑ x, u x * v x) ^ 2 ≤ (a * b) ^ 2 := by
    calc (∑ x, u x * v x) ^ 2 ≤ sq u * sq v := hcs
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hu hv (sq_nonneg' v) (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  have h2 : ∑ x, u x * v x ≤ a * b := (abs_le_of_sq_le_sq' h1 (mul_nonneg ha hb)).2
  have h3 : sq (fun x => u x + v x) = sq u + 2 * ∑ x, u x * v x + sq v := by
    unfold sq
    have h : ∀ x, (u x + v x) ^ 2 = u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := fun x => by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3]
  nlinarith

/-- The invariant. -/
def Inv (mu : ℝ) (g : V → ℝ) (δ : ℝ) : Prop :=
  |mean g| ≤ mu * δ ∧ sq (dev g) ≤ mu * (Fintype.card V : ℝ) * δ ^ 2

theorem inv_A (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (lam mu : ℝ)
    (hl1 : lam ≤ 1) (hl0 : 0 ≤ lam)
    (H : ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ u, (∑ v, M u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2)
    (g : V → ℝ) (δ : ℝ) (h : Inv mu g δ) : Inv mu (A M g) δ := by
  refine ⟨by rw [mean_A M hsym hrow]; exact h.1, ?_⟩
  have h1 := sq_A_dev M hsym hrow lam H g
  have h2 : lam ^ 2 ≤ 1 := by nlinarith
  have h3 := sq_nonneg' (dev g)
  have : lam ^ 2 * sq (dev g) ≤ sq (dev g) := by nlinarith
  exact (h1.trans this).trans h.2

end SP316

end
