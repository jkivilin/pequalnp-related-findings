import SP316.Core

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
