import SP316.Step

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
