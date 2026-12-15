import SP316.Walk

/-!
# The expander hitting lemma (card 2af0e1e110e5)
-/

open SP316 in
theorem SP316.hitting :
    open Finset in ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (d m k : ℕ) (step : V → Fin d → V) (lam mu : ℝ) (B : Fin m → Finset V), 1 ≤ d → 1 ≤ k → 0 ≤ lam → lam ≤ 1 → 0 ≤ mu → let M : V → V → ℝ := fun u v ↦ (((univ.filter fun e : Fin d ↦ step u e = v).card : ℕ) : ℝ) / (d : ℝ); (∀ u v, M u v = M v u) → (∀ f : V → ℝ, ∑ v, f v = 0 → ∑ u, (∑ v, M u v * f v) ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2) → (∀ j, ((B j).card : ℝ) ≤ mu * (Fintype.card V : ℝ)) → ¬ (1 ≤ (m : ℝ) * (4 * (mu + lam)) ^ k) → ∃ w : ℕ → V, (∀ i, i + 2 ≤ 2 * k → ∃ e : Fin d, step (w i) e = w (i + 1)) ∧ ∀ j, ((range (2 * k)).filter fun i ↦ w i ∈ B j).card + 1 ≤ k := by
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

#print axioms SP316.hitting
