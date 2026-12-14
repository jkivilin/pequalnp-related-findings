import SP276.CertFac

/-!
# From a certified factorisation of the L-polynomial to the bound on the sums

`cert_bound`: if `n a_n = ∑_{m=1}^{n} s_m a_(n-m)` for all `n`, the `a_n` are the entries of `row`, and `row` has
a certificate (`checkRow`), then `s_k² ≤ 400 · 2^k` for all `k`.
-/

namespace SP276

open Polynomial

inductive Fac where
  | U (f g : List ℤ) (N M : ℕ)
  | R (f G : List ℤ) (pts : List (ℤ × ℤ))

def Fac.poly : Fac → List ℤ
  | Fac.U f _ _ _ => f
  | Fac.R f _ _ => f

def Fac.weight : Fac → ℕ
  | Fac.U _ _ _ M => M
  | Fac.R _ G _ => 2 * (G.length - 1)

def checkFac : Fac → Bool
  | Fac.U f g N M => checkU f g N M
  | Fac.R f G pts => checkR f G pts

theorem sqrt_two_pow_ge (k : ℕ) : (1 : ℝ) ≤ Real.sqrt (2 ^ k) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))

theorem fac_sound (fc : Fac) (h : checkFac fc = true) :
    ∃ H : PowerSeries ℝ, LD (ofListR fc.poly) H ∧
      ∀ k, |PowerSeries.coeff k H| ≤ (fc.weight : ℝ) * Real.sqrt (2 ^ k) := by
  cases fc with
  | U f g N M =>
    obtain ⟨H, hH, hb⟩ := U_sound f g N M h
    refine ⟨H, hH, fun k => (hb k).trans ?_⟩
    have := sqrt_two_pow_ge k
    simp only [Fac.weight]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  | R f G pts => exact R_sound f G pts h

/-- The product of the factors with multiplicities. -/
def prodL : List (Fac × ℕ) → List ℤ
  | [] => [1]
  | (fc, m) :: l => lmul (lpow fc.poly m) (prodL l)

def weightL : List (Fac × ℕ) → ℕ
  | [] => 0
  | (fc, m) :: l => m * fc.weight + weightL l

theorem prod_sound : ∀ cert : List (Fac × ℕ), (∀ p ∈ cert, checkFac p.1 = true) →
    ∃ H : PowerSeries ℝ, LD (ofListR (prodL cert)) H ∧
      ∀ k, |PowerSeries.coeff k H| ≤ (weightL cert : ℝ) * Real.sqrt (2 ^ k)
  | [], _ => ⟨0, by
      have : ofListR (prodL []) = 1 := by simp [prodL, ofListR_cons, ofListR_nil]
      rw [this]; exact LD.one, fun k => by simp [weightL]⟩
  | (fc, m) :: l, h => by
      obtain ⟨H1, hH1, hb1⟩ := fac_sound fc (h (fc, m) List.mem_cons_self)
      obtain ⟨H2, hH2, hb2⟩ := prod_sound l (fun p hp => h p (List.mem_cons_of_mem _ hp))
      refine ⟨m • H1 + H2, ?_, fun k => ?_⟩
      · rw [prodL, ofListR_lmul, ofListR_lpow]
        exact (hH1.pow m).mul hH2
      · rw [map_add, map_nsmul]
        refine (abs_add_le _ _).trans ?_
        have h1 := hb1 k
        have h2 := hb2 k
        rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
        simp only [weightL]
        push_cast
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [mul_le_mul_of_nonneg_left h1 hm]

def checkRow (row : List ℤ) (cert : List (Fac × ℕ)) : Bool :=
  cert.all (fun p => checkFac p.1) &&
    (List.range 40).all (fun i => decide ((prodL cert).getD i 0 = row.getD i 0)) &&
    decide ((prodL cert).length ≤ 40) && decide (row.length ≤ 40) && decide (row.getD 0 0 = 1) &&
    decide (weightL cert ≤ 20)

/-- **The bound from a certificate.** -/
theorem cert_bound (a s : ℕ → ℤ) (row : List ℤ) (cert : List (Fac × ℕ))
    (hrow : ∀ n, a n = row.getD n 0)
    (hrel : ∀ n : ℕ, (n : ℤ) * a n = ∑ m ∈ Finset.Icc 1 n, s m * a (n - m))
    (hcheck : checkRow row cert = true) : ∀ k : ℕ, (s k) ^ 2 ≤ 400 * 2 ^ k ∨ k = 0 := by
  unfold checkRow at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hfac, hprod⟩, hl1⟩, hl2⟩, h0⟩, hw⟩ := hcheck
  -- the polynomial
  have hLeq : ofListR (prodL cert) = ofListR row := by
    unfold ofListR
    congr 1
    apply ofList_eq_of_getD
    intro k
    by_cases hk : k < 40
    · exact hprod k (List.mem_range.mpr hk)
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  obtain ⟨H, hH, hb⟩ := prod_sound cert (fun p hp => hfac p hp)
  rw [hLeq] at hH
  have hLcoeff : ∀ n, (ofListR row).coeff n = (a n : ℝ) := by
    intro n; rw [coeff_ofListR, hrow n]
  have hL0 : ofListR row ≠ 0 := by
    intro hz
    have := hLcoeff 0
    rw [hz, hrow 0, h0] at this
    simp at this
  -- the series of the sums
  have hS : LD (ofListR row) (PowerSeries.mk fun k => if k = 0 then 0 else (s k : ℝ)) := by
    unfold LD
    ext n
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (PowerSeries.mk fun k => if k = 0 then 0 else (s k : ℝ)) *
          PowerSeries.coeff j ((ofListR row : ℝ[X]) : PowerSeries ℝ)) n]
    simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, hLcoeff]
    have hrhs : (X * derivative (ofListR row)).coeff n = (n : ℝ) * (a n : ℝ) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_X_mul, coeff_derivative, hLcoeff]
        push_cast
        ring
    rw [hrhs]
    have hrel' := hrel n
    have hcast : ((n : ℤ) * a n : ℤ) = ((n : ℝ) * (a n : ℝ) : ℝ) := by push_cast; ring
    rw [← hcast, hrel']
    push_cast
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [if_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [if_neg this]
  have hEq := LD.unique hL0 hS hH
  intro k
  by_cases hk : k = 0
  · exact Or.inr hk
  · left
    have hsk : (s k : ℝ) = PowerSeries.coeff k H := by
      rw [← hEq, PowerSeries.coeff_mk, if_neg hk]
    have hbk := hb k
    rw [← hsk] at hbk
    have hw' : (weightL cert : ℝ) ≤ 20 := by exact_mod_cast hw
    have hr : (0 : ℝ) ≤ Real.sqrt (2 ^ k) := Real.sqrt_nonneg _
    have hbk2 : |(s k : ℝ)| ≤ 20 * Real.sqrt (2 ^ k) :=
      hbk.trans (mul_le_mul_of_nonneg_right hw' hr)
    have hsq : (s k : ℝ) ^ 2 ≤ (20 * Real.sqrt (2 ^ k)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbk2 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have : ((s k ^ 2 : ℤ) : ℝ) ≤ ((400 * 2 ^ k : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

end SP276

#print axioms SP276.cert_bound
