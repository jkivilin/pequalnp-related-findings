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

/-!
# Expander hitting lemma, part 2: restriction to a small set
-/

noncomputable section

namespace SP316

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

theorem sum_Pr (B : Finset V) (f : V → ℝ) : ∑ v, Pr B f v = ∑ v ∈ B, f v := by
  unfold Pr
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem sq_Pr (B : Finset V) (f : V → ℝ) : sq (Pr B f) = ∑ v ∈ B, f v ^ 2 := by
  unfold sq
  rw [← sum_Pr B (fun v => f v ^ 2)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Pr
  split_ifs <;> simp

theorem sq_Pr_le (B : Finset V) (f : V → ℝ) : sq (Pr B f) ≤ sq f := by
  rw [sq_Pr]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

theorem mean_add (u w : V → ℝ) : mean (fun v => u v + w v) = mean u + mean w := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

theorem dev_add (u w : V → ℝ) : dev (fun v => u v + w v) = fun v => dev u v + dev w v := by
  funext v
  unfold dev
  rw [mean_add]
  ring

/-- The indicator of a small set satisfies the invariant with `δ = 1`. -/
theorem inv_base (mu : ℝ) (B : Finset V) (hB : (B.card : ℝ) ≤ mu * (Fintype.card V : ℝ)) :
    Inv mu (Pr B fun _ => (1 : ℝ)) 1 := by
  have hN := card_pos' (V := V)
  have hs : ∑ v, Pr B (fun _ => (1 : ℝ)) v = B.card := by rw [sum_Pr]; simp
  refine ⟨?_, ?_⟩
  · unfold mean
    rw [hs, mul_one, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN.le), div_le_iff₀ hN]
    exact hB
  · refine (sq_dev_le _).trans ?_
    rw [sq_Pr]
    simpa using hB

/-- Apply `A`, then restrict to a small set: the invariant holds with `(mu + lam) δ`. -/
theorem inv_PA (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (lam mu : ℝ)
    (hl0 : 0 ≤ lam) (hmu : 0 ≤ mu)
    (H : ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ u, (∑ v, M u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2)
    (B : Finset V) (hB : (B.card : ℝ) ≤ mu * (Fintype.card V : ℝ))
    (g : V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (h : Inv mu g δ) : Inv mu (Pr B (A M g)) ((mu + lam) * δ) := by
  have hN := card_pos' (V := V)
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Fintype.card V : ℝ) := ⟨_, rfl⟩
  rw [← hNdef] at hN hB
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = mean (A M g) := ⟨_, rfl⟩
  have hcb : |c| ≤ mu * δ := by rw [hc, mean_A M hsym hrow]; exact h.1
  obtain ⟨hh, hhdef⟩ : ∃ hh : V → ℝ, hh = dev (A M g) := ⟨_, rfl⟩
  have hhb : sq hh ≤ lam ^ 2 * (mu * N * δ ^ 2) := by
    rw [hhdef, hNdef]
    exact (sq_A_dev M hsym hrow lam H g).trans (mul_le_mul_of_nonneg_left h.2 (sq_nonneg lam))
  have hsplit : Pr B (A M g) = fun v => Pr B (fun _ => c) v + Pr B hh v := by
    funext v
    unfold Pr
    split_ifs
    · rw [hhdef, hc]; unfold dev; ring
    · ring
  have hBc : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  -- the sum of hh over B
  have hsB : |∑ v ∈ B, hh v| ≤ lam * mu * N * δ := by
    have h1 : (∑ v ∈ B, hh v) ^ 2 ≤ (B.card : ℝ) * ∑ v ∈ B, hh v ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 : ∑ v ∈ B, hh v ^ 2 ≤ sq hh := by rw [← sq_Pr]; exact sq_Pr_le B hh
    have h3 : (∑ v ∈ B, hh v) ^ 2 ≤ (lam * mu * N * δ) ^ 2 := by
      calc (∑ v ∈ B, hh v) ^ 2 ≤ (B.card : ℝ) * ∑ v ∈ B, hh v ^ 2 := h1
        _ ≤ (mu * N) * (lam ^ 2 * (mu * N * δ ^ 2)) :=
            mul_le_mul hB (h2.trans hhb) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (lam * mu * N * δ) ^ 2 := by ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' h3 (by positivity))
  have hsc : ∑ v, Pr B (fun _ => c) v = c * B.card := by rw [sum_Pr]; simp [mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hsplit, mean_add]
    unfold mean
    rw [hsc, sum_Pr, ← hNdef, ← add_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have t1 : |c * (B.card : ℝ)| ≤ (mu * δ) * (mu * N) := by
      rw [abs_mul, abs_of_nonneg hBc]
      exact mul_le_mul hcb hB hBc (by positivity)
    calc |c * (B.card : ℝ) + ∑ v ∈ B, hh v| ≤ |c * (B.card : ℝ)| + |∑ v ∈ B, hh v| := abs_add_le _ _
      _ ≤ (mu * δ) * (mu * N) + lam * mu * N * δ := add_le_add t1 hsB
      _ = mu * ((mu + lam) * δ) * N := by ring
  · rw [hsplit, dev_add]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (mu * N) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
    have hs2 : s ^ 2 = mu * N := by rw [hs]; exact Real.sq_sqrt (by positivity)
    have ha : sq (dev (Pr B fun _ => c)) ≤ (s * (mu * δ)) ^ 2 := by
      refine (sq_dev_le _).trans ?_
      rw [sq_Pr]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_pow, hs2, mul_comm (B.card : ℝ)]
      have hc2 : c ^ 2 ≤ (mu * δ) ^ 2 := by
        rw [← sq_abs c]
        exact pow_le_pow_left₀ (abs_nonneg c) hcb 2
      rw [mul_comm (c ^ 2)]
      exact mul_le_mul hB hc2 (sq_nonneg c) (by positivity)
    have hb : sq (dev (Pr B hh)) ≤ (s * (lam * δ)) ^ 2 := by
      refine (sq_dev_le _).trans ((sq_Pr_le B hh).trans ?_)
      rw [mul_pow, hs2]
      refine hhb.trans (le_of_eq ?_)
      ring
    have := tri (dev (Pr B fun _ => c)) (dev (Pr B hh)) _ _ (by positivity) (by positivity) ha hb
    refine this.trans (le_of_eq ?_)
    rw [← hNdef, ← hs2]
    ring

end SP316

end

/-!
# Expander hitting lemma, part 3: walks
-/

noncomputable section

namespace SP316

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The transition matrix of a step map. -/
def Mst (d : ℕ) (step : V → Fin d → V) (u v : V) : ℝ :=
  (((univ.filter fun e : Fin d => step u e = v).card : ℕ) : ℝ) / (d : ℝ)

theorem A_step (d : ℕ) (step : V → Fin d → V) (f : V → ℝ) (u : V) :
    A (Mst d step) f u = (∑ e : Fin d, f (step u e)) / (d : ℝ) := by
  unfold A Mst
  have h1 : ∀ v : V, (((univ.filter fun e : Fin d => step u e = v).card : ℕ) : ℝ) =
      ∑ e : Fin d, if step u e = v then (1 : ℝ) else 0 := by
    intro v
    rw [Finset.card_filter]
    push_cast
    rfl
  simp only [h1, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

theorem row_one (d : ℕ) (hd : 1 ≤ d) (step : V → Fin d → V) (u : V) : ∑ v, Mst d step u v = 1 := by
  have h := A_step d step (fun _ => (1 : ℝ)) u
  unfold A at h
  simp only [mul_one] at h
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (d : ℝ) ≠ 0 := by positivity
  exact div_self this

/-- The fraction of label sequences of length `r` from `v`, started at time `i`, whose walk is in `B` at every
time of `T`. -/
def Fw (M : V → V → ℝ) (B : Finset V) (T : Finset ℕ) : ℕ → ℕ → V → ℝ
  | i, 0 => fun v => if i ∈ T ∧ v ∉ B then 0 else 1
  | i, r + 1 => fun v => (if i ∈ T ∧ v ∉ B then 0 else 1) * A M (Fw M B T (i + 1) r) v

/-- The weight of a window of times. -/
def wt (c : ℝ) (T : Finset ℕ) (i r : ℕ) : ℝ := ∏ j ∈ range (r + 1), if i + j ∈ T then c else 1

theorem wt_zero (c : ℝ) (T : Finset ℕ) (i : ℕ) : wt c T i 0 = if i ∈ T then c else 1 := by
  simp [wt]

theorem wt_succ (c : ℝ) (T : Finset ℕ) (i r : ℕ) :
    wt c T i (r + 1) = (if i ∈ T then c else 1) * wt c T (i + 1) r := by
  unfold wt
  rw [Finset.prod_range_succ' _ (r + 1), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show i + (j + 1) = i + 1 + j by ring]

theorem ind_in (B : Finset V) (T : Finset ℕ) (i : ℕ) (hi : i ∈ T) (x : V → ℝ) :
    (fun v => (if i ∈ T ∧ v ∉ B then 0 else 1) * x v) = Pr B x := by
  funext v
  unfold Pr
  by_cases hv : v ∈ B <;> simp [hi, hv]

theorem ind_out (B : Finset V) (T : Finset ℕ) (i : ℕ) (hi : i ∉ T) (x : V → ℝ) :
    (fun v => (if i ∈ T ∧ v ∉ B then 0 else 1) * x v) = x := by
  funext v
  simp [hi]

theorem Fw_inv (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (lam mu : ℝ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hmu : 0 ≤ mu)
    (H : ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ u, (∑ v, M u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2)
    (B : Finset V) (hB : (B.card : ℝ) ≤ mu * (Fintype.card V : ℝ)) (T : Finset ℕ) :
    ∀ (r i : ℕ), (Fw M B T i r = (fun _ => 1) ∧ wt (mu + lam) T i r = 1) ∨
      ∃ δ : ℝ, 0 ≤ δ ∧ Inv mu (Fw M B T i r) δ ∧ (mu + lam) * δ ≤ wt (mu + lam) T i r := by
  have hc : 0 ≤ mu + lam := add_nonneg hmu hl0
  have hbase : Inv mu (Pr B fun _ => (1 : ℝ)) 1 := inv_base mu B hB
  intro r
  induction r with
  | zero =>
    intro i
    by_cases hi : i ∈ T
    · right
      refine ⟨1, zero_le_one, ?_, by rw [wt_zero, if_pos hi, mul_one]⟩
      have : Fw M B T i 0 = Pr B fun _ => (1 : ℝ) := by
        have := ind_in B T i hi (fun _ => (1 : ℝ))
        simp only [mul_one] at this
        exact this
      rw [this]; exact hbase
    · left
      refine ⟨?_, by rw [wt_zero, if_neg hi]⟩
      funext v
      simp [Fw, hi]
  | succ r ih =>
    intro i
    have hF : Fw M B T i (r + 1) =
        fun v => (if i ∈ T ∧ v ∉ B then 0 else 1) * A M (Fw M B T (i + 1) r) v := rfl
    rcases ih (i + 1) with ⟨h1, h2⟩ | ⟨δ, hδ, hinv, hle⟩
    · rw [hF, h1, A_one M hrow, wt_succ, h2, mul_one]
      by_cases hi : i ∈ T
      · right
        rw [ind_in B T i hi, if_pos hi]
        exact ⟨1, zero_le_one, hbase, by rw [mul_one]⟩
      · left
        rw [ind_out B T i hi, if_neg hi]
        exact ⟨rfl, rfl⟩
    · right
      rw [hF, wt_succ]
      by_cases hi : i ∈ T
      · rw [ind_in B T i hi, if_pos hi]
        refine ⟨(mu + lam) * δ, mul_nonneg hc hδ, inv_PA M hsym hrow lam mu hl0 hmu H B hB _ δ hδ hinv, ?_⟩
        exact mul_le_mul_of_nonneg_left hle hc
      · rw [ind_out B T i hi, if_neg hi, one_mul]
        exact ⟨δ, hδ, inv_A M hsym hrow lam mu hl1 hl0 H _ δ hinv, hle⟩

/-- The mean of `Fw` is at most the weight of the window. -/
theorem Fw_mean (M : V → V → ℝ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = 1) (lam mu : ℝ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hmu : 0 ≤ mu)
    (H : ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ u, (∑ v, M u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2)
    (B : Finset V) (hB : (B.card : ℝ) ≤ mu * (Fintype.card V : ℝ)) (T : Finset ℕ) (r i : ℕ) :
    mean (Fw M B T i r) ≤ wt (mu + lam) T i r := by
  rcases Fw_inv M hsym hrow lam mu hl0 hl1 hmu H B hB T r i with ⟨h1, h2⟩ | ⟨δ, hδ, hinv, hle⟩
  · rw [h1, h2]
    unfold mean
    simp [(card_pos' (V := V)).ne']
  · have h1 : mean (Fw M B T i r) ≤ mu * δ := (le_abs_self _).trans hinv.1
    have h2 : mu * δ ≤ (mu + lam) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    linarith

/-- A vertex put in front of a walk. -/
def cons (v : V) (w : ℕ → V) : ℕ → V
  | 0 => v
  | j + 1 => w j

/-- The average of `φ` over the walks of `r` steps from `v`. -/
def E (d : ℕ) (step : V → Fin d → V) : ℕ → V → ((ℕ → V) → ℝ) → ℝ
  | 0, v, φ => φ (fun _ => v)
  | r + 1, v, φ => (∑ e : Fin d, E d step r (step v e) (fun w => φ (cons v w))) / (d : ℝ)

theorem E_mul (d : ℕ) (step : V → Fin d → V) (c : ℝ) : ∀ (r : ℕ) (v : V) (φ : (ℕ → V) → ℝ),
    E d step r v (fun w => c * φ w) = c * E d step r v φ := by
  intro r
  induction r with
  | zero => intro v φ; rfl
  | succ r ih =>
    intro v φ
    show (∑ e : Fin d, E d step r (step v e) (fun w => c * φ (cons v w))) / (d : ℝ) =
      c * ((∑ e : Fin d, E d step r (step v e) (fun w => φ (cons v w))) / (d : ℝ))
    simp only [ih, ← Finset.mul_sum, mul_div_assoc]

theorem E_sum {ι : Type} (d : ℕ) (step : V → Fin d → V) (s : Finset ι) :
    ∀ (r : ℕ) (v : V) (φ : ι → (ℕ → V) → ℝ),
    E d step r v (fun w => ∑ x ∈ s, φ x w) = ∑ x ∈ s, E d step r v (φ x) := by
  intro r
  induction r with
  | zero => intro v φ; rfl
  | succ r ih =>
    intro v φ
    show (∑ e : Fin d, E d step r (step v e) (fun w => ∑ x ∈ s, φ x (cons v w))) / (d : ℝ) =
      ∑ x ∈ s, (∑ e : Fin d, E d step r (step v e) (fun w => φ x (cons v w))) / (d : ℝ)
    have h : ∀ e : Fin d, E d step r (step v e) (fun w => ∑ x ∈ s, φ x (cons v w)) =
        ∑ x ∈ s, E d step r (step v e) (fun w => φ x (cons v w)) :=
      fun e => ih (step v e) (fun x w => φ x (cons v w))
    rw [Finset.sum_congr rfl (fun e _ => h e), Finset.sum_comm, Finset.sum_div]

theorem E_exists (d : ℕ) (hd : 1 ≤ d) (step : V → Fin d → V) : ∀ (r : ℕ) (v : V) (φ : (ℕ → V) → ℝ),
    E d step r v φ < 1 → ∃ w : ℕ → V, w 0 = v ∧ (∀ i, i < r → ∃ e : Fin d, step (w i) e = w (i + 1)) ∧
      φ w < 1 := by
  intro r
  induction r with
  | zero =>
    intro v φ h
    exact ⟨fun _ => v, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | succ r ih =>
    intro v φ h
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h' : (∑ e : Fin d, E d step r (step v e) (fun w => φ (cons v w))) / (d : ℝ) < 1 := h
    rw [div_lt_one hd0] at h'
    have : ∃ e : Fin d, E d step r (step v e) (fun w => φ (cons v w)) < 1 := by
      by_contra hne
      push Not at hne
      have : (d : ℝ) ≤ ∑ e : Fin d, E d step r (step v e) (fun w => φ (cons v w)) := by
        calc (d : ℝ) = ∑ _e : Fin d, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun e _ => hne e
      linarith
    obtain ⟨e, he⟩ := this
    obtain ⟨w, hw0, hws, hφ⟩ := ih (step v e) _ he
    refine ⟨cons v w, rfl, ?_, hφ⟩
    intro i hi
    cases i with
    | zero => exact ⟨e, hw0.symm⟩
    | succ j => exact hws j (by omega)

/-- The pattern indicator: the walk is in `B` at every time of `T` within the window. -/
def pat (B : Finset V) (T : Finset ℕ) (i r : ℕ) (w : ℕ → V) : ℝ :=
  ∏ j ∈ range (r + 1), if i + j ∈ T ∧ w j ∉ B then 0 else 1

theorem pat_cons (B : Finset V) (T : Finset ℕ) (i r : ℕ) (v : V) (w : ℕ → V) :
    pat B T i (r + 1) (cons v w) = (if i ∈ T ∧ v ∉ B then 0 else 1) * pat B T (i + 1) r w := by
  unfold pat
  rw [Finset.prod_range_succ' _ (r + 1), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show i + (j + 1) = i + 1 + j by ring]
  rfl

theorem E_pat (d : ℕ) (step : V → Fin d → V) (B : Finset V) (T : Finset ℕ) : ∀ (r i : ℕ) (v : V),
    E d step r v (pat B T i r) = Fw (Mst d step) B T i r v := by
  intro r
  induction r with
  | zero =>
    intro i v
    show pat B T i 0 (fun _ => v) = if i ∈ T ∧ v ∉ B then 0 else 1
    simp [pat]
  | succ r ih =>
    intro i v
    show (∑ e : Fin d, E d step r (step v e) (fun w => pat B T i (r + 1) (cons v w))) / (d : ℝ) =
      (if i ∈ T ∧ v ∉ B then 0 else 1) * A (Mst d step) (Fw (Mst d step) B T (i + 1) r) v
    simp only [pat_cons, E_mul, ih, ← Finset.mul_sum]
    rw [A_step, mul_div_assoc]

end SP316

end

/-!
# The expander hitting lemma (card 2af0e1e110e5)
-/

open SP316 in
theorem X : open Finset in ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (d m k : ℕ) (step : V → Fin d → V) (lam mu : ℝ) (B : Fin m → Finset V), 1 ≤ d → 1 ≤ k → 0 ≤ lam → lam ≤ 1 → 0 ≤ mu → let M : V → V → ℝ := fun u v ↦ (((univ.filter fun e : Fin d ↦ step u e = v).card : ℕ) : ℝ) / (d : ℝ); (∀ u v, M u v = M v u) → (∀ f : V → ℝ, ∑ v, f v = 0 → ∑ u, (∑ v, M u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2) → (∀ j, ((B j).card : ℝ) ≤ mu * (Fintype.card V : ℝ)) → ¬ (1 ≤ (m : ℝ) * (4 * (mu + lam)) ^ k) → ∃ w : ℕ → V, (∀ i, i + 2 ≤ 2 * k → ∃ e : Fin d, step (w i) e = w (i + 1)) ∧ ∀ j, ((range (2 * k)).filter fun i ↦ w i ∈ B j).card + 1 ≤ k := by
  intro V _ _ _ d m k step lam mu B hd hk hl0 hl1 hmu M hsym H hB hneg
  have hM : M = Mst d step := rfl
  rw [hM] at hsym
  have H' : ∀ f : V → ℝ, ∑ v, f v = 0 →
      ∑ u, (∑ v, Mst d step u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2 := H
  have hrow := row_one d hd step
  have hN := card_pos' (V := V)
  have hc : 0 ≤ mu + lam := add_nonneg hmu hl0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r + 1 = 2 * k := ⟨2 * k - 1, by omega⟩
  let Ts : Finset (Finset ℕ) := Finset.powersetCard k (Finset.range (2 * k))
  let Ψ : (ℕ → V) → ℝ := fun w => ∑ j : Fin m, ∑ T ∈ Ts, pat (B j) T 0 r w
  have hpat0 : ∀ (Bj : Finset V) (T : Finset ℕ) (w : ℕ → V), 0 ≤ pat Bj T 0 r w := by
    intro Bj T w
    unfold pat
    refine Finset.prod_nonneg fun j _ => ?_
    split_ifs <;> norm_num
  have hE : ∀ v, E d step r v Ψ = ∑ j : Fin m, ∑ T ∈ Ts, Fw (Mst d step) (B j) T 0 r v := by
    intro v
    show E d step r v (fun w => ∑ j : Fin m, ∑ T ∈ Ts, pat (B j) T 0 r w) = _
    rw [E_sum d step Finset.univ r v (fun j w => ∑ T ∈ Ts, pat (B j) T 0 r w)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [E_sum d step Ts r v (fun T w => pat (B j) T 0 r w)]
    exact Finset.sum_congr rfl fun T _ => E_pat d step (B j) T r 0 v
  have hwt : ∀ T ∈ Ts, wt (mu + lam) T 0 r = (mu + lam) ^ k := by
    intro T hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    unfold wt
    simp only [zero_add]
    rw [hr, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.prod_const, hcard]
  have hTs : (Ts.card : ℝ) ≤ 4 ^ k := by
    have h1 : Ts.card = (2 * k).choose k := by
      show (Finset.powersetCard k (Finset.range (2 * k))).card = _
      rw [Finset.card_powersetCard, Finset.card_range]
    have h2 : (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow _ _
    have h3 : (2 : ℕ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [h1]
    exact_mod_cast h3 ▸ h2
  have hsum : ∑ v, E d step r v Ψ ≤ (Fintype.card V : ℝ) * ((m : ℝ) * (4 * (mu + lam)) ^ k) := by
    simp only [hE]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin m, ∑ v, ∑ T ∈ Ts, Fw (Mst d step) (B j) T 0 r v ≤
        (Fintype.card V : ℝ) * ((Ts.card : ℝ) * (mu + lam) ^ k) := by
      intro j
      rw [Finset.sum_comm]
      have h2 : ∀ T ∈ Ts, ∑ v, Fw (Mst d step) (B j) T 0 r v ≤ (Fintype.card V : ℝ) * (mu + lam) ^ k := by
        intro T hT
        rw [sum_eq_mean, ← hwt T hT]
        exact mul_le_mul_of_nonneg_left
          (Fw_mean (Mst d step) hsym hrow lam mu hl0 hl1 hmu H' (B j) (hB j) T r 0) hN.le
      calc ∑ T ∈ Ts, ∑ v, Fw (Mst d step) (B j) T 0 r v
          ≤ ∑ _T ∈ Ts, (Fintype.card V : ℝ) * (mu + lam) ^ k := Finset.sum_le_sum h2
        _ = (Fintype.card V : ℝ) * ((Ts.card : ℝ) * (mu + lam) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc ∑ j : Fin m, ∑ v, ∑ T ∈ Ts, Fw (Mst d step) (B j) T 0 r v
        ≤ ∑ _j : Fin m, (Fintype.card V : ℝ) * ((Ts.card : ℝ) * (mu + lam) ^ k) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = (Fintype.card V : ℝ) * ((m : ℝ) * ((Ts.card : ℝ) * (mu + lam) ^ k)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card V : ℝ) * ((m : ℝ) * (4 * (mu + lam)) ^ k) := by
          rw [mul_pow]
          have : (Ts.card : ℝ) * (mu + lam) ^ k ≤ 4 ^ k * (mu + lam) ^ k :=
            mul_le_mul_of_nonneg_right hTs (pow_nonneg hc k)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)) hN.le
  have hlt : (m : ℝ) * (4 * (mu + lam)) ^ k < 1 := lt_of_not_ge hneg
  have hex : ∃ v, E d step r v Ψ < 1 := by
    by_contra hne
    push Not at hne
    have h1 : (Fintype.card V : ℝ) ≤ ∑ v, E d step r v Ψ := by
      calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun v _ => hne v
    have h2 : (Fintype.card V : ℝ) * ((m : ℝ) * (4 * (mu + lam)) ^ k) < (Fintype.card V : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlt hN
    linarith
  obtain ⟨v, hv⟩ := hex
  obtain ⟨w, -, hws, hΨ⟩ := E_exists d hd step r v Ψ hv
  refine ⟨w, fun i hi => hws i (by omega), fun j => ?_⟩
  by_contra hbad
  have hk' : k ≤ ((Finset.range (2 * k)).filter fun i => w i ∈ B j).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk'
  have hTmem : T ∈ Ts :=
    Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩
  have hone : pat (B j) T 0 r w = 1 := by
    unfold pat
    refine Finset.prod_eq_one fun i _ => ?_
    rw [zero_add]
    refine if_neg (fun h => h.2 ?_)
    exact (Finset.mem_filter.mp (hTsub h.1)).2
  have h1 : pat (B j) T 0 r w ≤ ∑ T' ∈ Ts, pat (B j) T' 0 r w :=
    Finset.single_le_sum (f := fun T' => pat (B j) T' 0 r w) (fun T' _ => hpat0 (B j) T' w) hTmem
  have h2 : ∑ T' ∈ Ts, pat (B j) T' 0 r w ≤ Ψ w :=
    Finset.single_le_sum (f := fun j' : Fin m => ∑ T' ∈ Ts, pat (B j') T' 0 r w)
      (fun j' _ => Finset.sum_nonneg fun T' _ => hpat0 (B j') T' w) (Finset.mem_univ j)
  linarith
