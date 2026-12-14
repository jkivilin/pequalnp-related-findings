import Mathlib

/-!
# Logarithmic derivatives of real polynomials as power series, with coefficient bounds

`LD ℓ H` says `H ℓ = X ℓ'` in `ℝ⟦X⟧`. It is additive over products (`LD.mul`, `LD.pow`) and determines `H`
when `ℓ ≠ 0` (`LD.unique`). Two families with bounded coefficients:
* a factor of `1 - X^N`: the coefficients of `H` are bounded by those of `X f' g` (`LD_unit`);
* `1 - u X + 2 X²` with `u² < 8`: the coefficients are bounded by `2 √(2^k)` (`LD_quad`).
-/

namespace SP276

open Polynomial

/-- `H` is the logarithmic derivative series of `ℓ`. -/
def LD (ℓ : ℝ[X]) (H : PowerSeries ℝ) : Prop :=
  H * (ℓ : PowerSeries ℝ) = ((X * derivative ℓ : ℝ[X]) : PowerSeries ℝ)

theorem LD.one : LD 1 0 := by simp [LD]

theorem LD.mul {ℓ₁ ℓ₂ : ℝ[X]} {H₁ H₂ : PowerSeries ℝ} (h1 : LD ℓ₁ H₁) (h2 : LD ℓ₂ H₂) :
    LD (ℓ₁ * ℓ₂) (H₁ + H₂) := by
  unfold LD at *
  simp only [derivative_mul, Polynomial.coe_mul, Polynomial.coe_add, mul_add] at *
  linear_combination (ℓ₂ : PowerSeries ℝ) * h1 + (ℓ₁ : PowerSeries ℝ) * h2

theorem LD.pow {ℓ : ℝ[X]} {H : PowerSeries ℝ} (h : LD ℓ H) : ∀ n : ℕ, LD (ℓ ^ n) (n • H)
  | 0 => by simpa using LD.one
  | n + 1 => by
      rw [pow_succ, succ_nsmul]
      exact (LD.pow h n).mul h

theorem LD.unique {ℓ : ℝ[X]} {H H' : PowerSeries ℝ} (hℓ : ℓ ≠ 0) (h : LD ℓ H) (h' : LD ℓ H') :
    H = H' := by
  unfold LD at *
  have h0 : (H - H') * (ℓ : PowerSeries ℝ) = 0 := by rw [sub_mul, h, h', sub_self]
  have hne : (ℓ : PowerSeries ℝ) ≠ 0 := by
    intro hz
    exact hℓ (Polynomial.coe_injective ℝ (by rw [hz, Polynomial.coe_zero]))
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hne

/-! ## Factors of `1 - X^N` -/

theorem LD_unit (f g : ℝ[X]) (N : ℕ) (hN : 1 ≤ N) (hfg : f * g = 1 - X ^ N) (M : ℝ)
    (hM : ∀ k, |(X * derivative f * g).coeff k| ≤ M) :
    ∃ H : PowerSeries ℝ, LD f H ∧ ∀ k, |PowerSeries.coeff k H| ≤ M := by
  have hg : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfg
    have := congrArg (fun p => p.coeff 0) hfg
    simp [coeff_X_pow, show (0 : ℕ) ≠ N by omega] at this
  have hf : f ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hfg
    have := congrArg (fun p => p.coeff 0) hfg
    simp [coeff_X_pow, show (0 : ℕ) ≠ N by omega] at this
  have hdeg : f.natDegree + g.natDegree = N := by
    rw [← natDegree_mul hf hg, hfg]
    have : (1 - X ^ N : ℝ[X]) = -(X ^ N - C 1) := by rw [C_1]; ring
    rw [this, natDegree_neg, natDegree_X_pow_sub_C]
  set R : ℝ[X] := X * derivative f * g with hR
  have hRdeg : ∀ k, N < k → R.coeff k = 0 := by
    intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (natDegree_mul_le) ?_
    have h1 : (X * derivative f).natDegree ≤ f.natDegree := by
      by_cases hd : f.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hd]; simp
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_derivative_lt hd
        rw [natDegree_X]
        omega
    omega
  have hR0 : R.coeff 0 = 0 := by
    rw [hR, mul_assoc, coeff_X_mul_zero]
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X ^ N : PowerSeries ℝ) = ((1 : ℝˣ) : ℝ) := by
    simp [show N ≠ 0 by omega]
  set H : PowerSeries ℝ := (R : PowerSeries ℝ) * PowerSeries.invOfUnit (1 - PowerSeries.X ^ N) 1 with hH
  have hHmul : H * (1 - PowerSeries.X ^ N) = (R : PowerSeries ℝ) := by
    rw [hH, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), PowerSeries.mul_invOfUnit _ _ hconst, mul_one]
  have hfgS : (f : PowerSeries ℝ) * (g : PowerSeries ℝ) = 1 - PowerSeries.X ^ N := by
    rw [← Polynomial.coe_mul, hfg]
    simp
  refine ⟨H, ?_, ?_⟩
  · unfold LD
    have hgS : (g : PowerSeries ℝ) ≠ 0 := fun hz => hg (Polynomial.coe_injective ℝ (by rw [hz, Polynomial.coe_zero]))
    have h0 : (H * (f : PowerSeries ℝ) - ((X * derivative f : ℝ[X]) : PowerSeries ℝ)) * (g : PowerSeries ℝ) = 0 := by
      have e : ((X * derivative f : ℝ[X]) : PowerSeries ℝ) * (g : PowerSeries ℝ) = (R : PowerSeries ℝ) := by
        rw [← Polynomial.coe_mul]
      rw [sub_mul, mul_assoc, hfgS, hHmul, e, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 hgS
  · have hrec : ∀ k, PowerSeries.coeff k H =
        R.coeff k + if N ≤ k then PowerSeries.coeff (k - N) H else 0 := by
      intro k
      have := congrArg (PowerSeries.coeff k) hHmul
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', Polynomial.coeff_coe] at this
      linarith
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [hrec k]
      by_cases hk : N ≤ k
      · rw [if_pos hk]
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · have h0 : PowerSeries.coeff 0 H = 0 := by
            rw [hrec 0, if_neg (by omega), hR0, add_zero]
          rw [Nat.sub_self, h0, add_zero]
          exact hM N
        · rw [hRdeg k hlt, zero_add]
          exact ih (k - N) (by omega)
      · rw [if_neg hk, add_zero]
        exact hM k

/-! ## The quadratic factors -/

/-- `V_k = ω^k + ω̄^k` for the roots of `T² - u T + 2`. -/
noncomputable def Vseq (u : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => u
  | k + 2 => u * Vseq u (k + 1) - 2 * Vseq u k

theorem Vseq_inv (u : ℝ) : ∀ k : ℕ,
    Vseq u (k + 1) ^ 2 - u * Vseq u (k + 1) * Vseq u k + 2 * Vseq u k ^ 2 = 2 ^ k * (8 - u ^ 2)
  | 0 => by simp [Vseq]; ring
  | k + 1 => by
      have ih := Vseq_inv u k
      rw [show Vseq u (k + 1 + 1) = u * Vseq u (k + 1) - 2 * Vseq u k from rfl, pow_succ]
      linear_combination 2 * ih

theorem Vseq_sq_le (u : ℝ) (hu : u ^ 2 < 8) : ∀ k : ℕ, Vseq u k ^ 2 ≤ 4 * 2 ^ k
  | 0 => by simp [Vseq]; norm_num
  | k + 1 => by
      have h := Vseq_inv u k
      have hpos : (0 : ℝ) < 8 - u ^ 2 := by linarith
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have key : (8 - u ^ 2) * Vseq u (k + 1) ^ 2 ≤ (8 - u ^ 2) * (4 * 2 ^ (k + 1)) := by
        have hsq : 0 ≤ (u * Vseq u (k + 1) - 4 * Vseq u k) ^ 2 := sq_nonneg _
        have e1 : (8 - u ^ 2) * Vseq u (k + 1) ^ 2 =
            8 * (2 ^ k * (8 - u ^ 2)) - (u * Vseq u (k + 1) - 4 * Vseq u k) ^ 2 := by
          rw [← h]; ring
        have e2 : (8 - u ^ 2) * (4 * 2 ^ (k + 1)) = 8 * (2 ^ k * (8 - u ^ 2)) := by
          rw [pow_succ]; ring
        linarith
      exact le_of_mul_le_mul_left key hpos

theorem Vseq_abs_le (u : ℝ) (hu : u ^ 2 < 8) (k : ℕ) : |Vseq u k| ≤ 2 * Real.sqrt (2 ^ k) := by
  have h := Vseq_sq_le u hu k
  have h1 : |Vseq u k| ≤ Real.sqrt (4 * 2 ^ k) := Real.abs_le_sqrt h
  have h2 : Real.sqrt (4 * 2 ^ k) = 2 * Real.sqrt (2 ^ k) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [h2] at h1

theorem LD_quad (u : ℝ) (hu : u ^ 2 < 8) :
    ∃ H : PowerSeries ℝ, LD (1 - C u * X + C 2 * X ^ 2) H ∧
      ∀ k, |PowerSeries.coeff k H| ≤ 2 * Real.sqrt (2 ^ k) := by
  refine ⟨PowerSeries.mk (fun k => if k = 0 then 0 else -Vseq u k), ?_, ?_⟩
  · unfold LD
    ext k
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, derivative_add, derivative_sub, derivative_one,
      derivative_mul, derivative_C, derivative_X, derivative_X_pow, zero_mul, zero_add, mul_one, zero_sub,
      Nat.cast_ofNat, pow_one, C_mul, map_neg, map_add, map_sub, map_mul]
    have e1 : (PowerSeries.mk fun k => if k = 0 then 0 else -Vseq u k) *
        (1 - PowerSeries.C u * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2) =
        (PowerSeries.mk fun k => if k = 0 then 0 else -Vseq u k)
        - PowerSeries.C u * ((PowerSeries.mk fun k => if k = 0 then 0 else -Vseq u k) * PowerSeries.X)
        + PowerSeries.C 2 * ((PowerSeries.mk fun k => if k = 0 then 0 else -Vseq u k) * PowerSeries.X ^ 2) := by
      ring
    rw [e1]
    match k with
    | 0 =>
      simp [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_zero_mul_X]
    | 1 =>
      simp [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_succ_mul_X, Vseq, PowerSeries.coeff_X]
    | 2 =>
      simp [PowerSeries.coeff_mul_X_pow', show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_mul_X, Vseq,
        PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      try ring
    | k + 3 =>
      simp [PowerSeries.coeff_mul_X_pow', show k + 3 = (k + 2) + 1 from rfl, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      rw [show Vseq u (k + 2 + 1) = u * Vseq u (k + 2) - 2 * Vseq u (k + 1) from rfl]
      ring
  · intro k
    rw [PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · rw [if_pos hk, abs_zero]; positivity
    · rw [if_neg hk, abs_neg]; exact Vseq_abs_le u hu k

end SP276

#print axioms SP276.LD_unit
#print axioms SP276.LD_quad
#print axioms SP276.LD.unique
