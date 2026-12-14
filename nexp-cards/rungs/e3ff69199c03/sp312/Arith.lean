import SP312.PlainMain

/-!
# The counting time is `2^(O(eps n))` when the number of clauses is at most `eps n sqrt(log2 n)`

`timeMin_small`: for every `K` and `eps > 0` there is `n0` such that for all `n ≥ n0` and all `m ≥ 2` with
`m ≤ eps * n * sqrt (log2 n)`: `timeMinF K 3 m N ≤ 2^(5 K eps n)`, whatever `N` is.
-/

namespace SP312

theorem lgF_sqrt (x : ℝ) (hx : 0 ≤ x) : lgF (Real.sqrt x) = lgF x / 2 := by
  unfold lgF Real.logb
  rw [Real.log_sqrt hx]
  ring

theorem lgF_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : lgF x ≤ lgF y :=
  Real.logb_le_logb_of_le (by norm_num) hx hxy

theorem lgF_two : lgF 2 = 1 := by unfold lgF; exact Real.logb_self_eq_one (by norm_num)

/-- The core inequality: `3 m / sqrt (log2 m) ≤ 5 eps n`. -/
theorem expM_small (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ m : ℕ, 2 ≤ m →
    (m : ℝ) ≤ eps * n * Real.sqrt (lgF n) → expMF 3 m ≤ 5 * eps * n := by
  refine ⟨max 2 ⌈1 / eps ^ 2⌉₊, fun n hn m hm hle => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnc : 1 / eps ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have he2 : 0 < eps ^ 2 := by positivity
  have h1 : 1 ≤ (n : ℝ) * eps ^ 2 := by rwa [div_le_iff₀ he2] at hnc
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hen : 0 ≤ eps * n := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL1 : 1 ≤ lgF m := by rw [← lgF_two]; exact lgF_mono (by norm_num) hm2
  have hs1 : 1 ≤ Real.sqrt (lgF m) := Real.one_le_sqrt.mpr hL1
  have hspos : 0 < Real.sqrt (lgF m) := by linarith
  unfold expMF
  rw [div_le_iff₀ hspos]
  push_cast
  by_cases hA : (m : ℝ) ≤ eps * n
  · nlinarith
  · have hB : eps * n < m := lt_of_not_ge hA
    -- eps n ≥ sqrt n
    have hsq : Real.sqrt n ≤ eps * n := by
      rw [Real.sqrt_le_iff]
      refine ⟨hen, ?_⟩
      nlinarith
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog : lgF n / 2 ≤ lgF m := by
      rw [← lgF_sqrt _ hn0]
      exact lgF_mono hsn_pos (hsq.trans hB.le)
    have h2L : lgF n ≤ 2 * lgF m := by linarith
    have hsq2 : Real.sqrt (lgF n) ≤ 5 / 3 * Real.sqrt (lgF m) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (5 / 3 * Real.sqrt (lgF m)) ^ 2 = 25 / 9 * lgF m := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      rw [this]
      linarith
    calc (3 : ℝ) * m ≤ 3 * (eps * n * Real.sqrt (lgF n)) := by linarith
      _ ≤ 3 * (eps * n * (5 / 3 * Real.sqrt (lgF m))) := by
          have := mul_le_mul_of_nonneg_left hsq2 hen
          linarith
      _ = 5 * eps * n * Real.sqrt (lgF m) := by ring

/-- **The time bound.** -/
theorem timeMin_small (K : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ m N : ℕ, 2 ≤ m →
    (m : ℝ) ≤ eps * n * Real.sqrt (lgF n) →
    (timeMinF K 3 m N : ℝ) ≤ (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) := by
  obtain ⟨n0, h⟩ := expM_small eps heps
  refine ⟨n0, fun n hn m N hm hle => ?_⟩
  have h1 := h n hn m hm hle
  unfold timeMinF
  refine (Nat.floor_le (by positivity)).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc (K : ℝ) * min (expMF 3 m) (expNF 3 N) ≤ K * expMF 3 m :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hK
    _ ≤ K * (5 * eps * n) := mul_le_mul_of_nonneg_left h1 hK
    _ = 5 * K * eps * n := by ring

end SP312

#print axioms SP312.timeMin_small
