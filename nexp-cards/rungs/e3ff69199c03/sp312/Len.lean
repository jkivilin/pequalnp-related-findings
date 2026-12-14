import SP312.Arith

/-!
# The polynomial term: word length and "polynomial below exponential"
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311 SP271

theorem recs_length (w : ℕ) : ∀ gs : List Gate, (recs w gs).length = gs.length * (4 + 2 * w) := by
  intro gs
  induction gs with
  | nil => simp [recs]
  | cons g gs ih =>
    have h : recs w (g :: gs) = rec1 w g ++ recs w gs := by simp [recs]
    rw [h, List.length_append, ih]
    simp only [rec1, ttBits, List.length_append, bitsW_length, List.length_cons, List.length_nil]
    ring

theorem log2_le (N : ℕ) : Nat.log2 (2 * N) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h : Nat.log2 (2 * N) < N + 1 := by
      rw [Nat.log2_lt (by omega)]
      have := Nat.lt_two_pow_self (n := N)
      rw [pow_succ]; omega
    omega

/-- The circuit word has length at most `2 N^2 + 12 N + 4`, `N = r + C.size`. -/
theorem encC_length (C : Circuit) (r : ℕ) :
    (encC C r).length ≤ 2 * (r + C.size) ^ 2 + 12 * (r + C.size) + 4 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = r + C.size := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = Nat.log2 (2 * N) := ⟨_, rfl⟩
  have hWN : W ≤ N := hW ▸ log2_le N
  have hg : C.gates.length ≤ N := by rw [hN]; show C.gates.length ≤ r + C.gates.length; omega
  unfold encC
  rw [← hN, ← hW, pr_length, pr_length, pr_length, pr_length, recs_length]
  simp only [List.length_replicate, bitsW_length]
  have h1 : C.gates.length * (4 + 2 * W) ≤ N * (4 + 2 * N) := Nat.mul_le_mul hg (by omega)
  have h2 : N * (4 + 2 * N) = 4 * N + 2 * N ^ 2 := by ring
  omega

/-- A polynomial is below a power of `m + 2`. -/
theorem poly_le_pow (p : Polynomial ℕ) : ∃ d : ℕ, ∀ m : ℕ, p.eval m ≤ (m + 2) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d1, h1⟩ := hp
    obtain ⟨d2, h2⟩ := hq
    refine ⟨d1 + d2 + 1, fun m => ?_⟩
    rw [Polynomial.eval_add]
    have b : 2 ≤ m + 2 := by omega
    have e1 : (m + 2) ^ d1 ≤ (m + 2) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (m + 2) ^ d2 ≤ (m + 2) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : (m + 2) ^ (d1 + d2 + 1) = (m + 2) ^ (d1 + d2) * (m + 2) := pow_succ _ _
    have e4 : (m + 2) ^ (d1 + d2) * 2 ≤ (m + 2) ^ (d1 + d2) * (m + 2) := Nat.mul_le_mul_left _ b
    have := h1 m
    have := h2 m
    omega
  | monomial n a =>
    refine ⟨a + n, fun m => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have e1 : a ≤ (m + 2) ^ a := (Nat.lt_pow_self (by omega : 1 < m + 2)).le
    have e2 : m ^ n ≤ (m + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    exact Nat.mul_le_mul e1 e2

/-- A polynomial of a word of length at most `2 N^2 + 12 N + 4` with `N ≤ n^2 + n + 3` is below `2^(eps n)`
for large `n`. -/
theorem poly_small (P : Polynomial ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∀ L N : ℕ, N ≤ n ^ 2 + n + 3 → L ≤ 2 * N ^ 2 + 12 * N + 4 →
    ((P.eval L : ℕ) : ℝ) ≤ (2 : ℝ) ^ (eps * n) := by
  obtain ⟨d, hd⟩ := poly_le_pow P
  have hb : (1 : ℝ) < (2 : ℝ) ^ eps := Real.one_lt_rpow (by norm_num) heps
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (4 * d) hb
  have hpos : (0 : ℝ) < 1 / (100 : ℝ) ^ d := by positivity
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max n1 2, fun n hn L N hN hL => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have h1 := hn1 n ((le_max_left _ _).trans hn)
  have hbn : (0 : ℝ) < ((2 : ℝ) ^ eps) ^ n := by positivity
  rw [div_lt_div_iff₀ hbn (by positivity), one_mul] at h1
  -- L + 2 ≤ 100 n^4
  have hNn : N ≤ 3 * n ^ 2 := by nlinarith
  have hL2 : L + 2 ≤ 100 * n ^ 4 := by
    have a1 : N ^ 2 ≤ 9 * n ^ 4 := by
      calc N ^ 2 ≤ (3 * n ^ 2) ^ 2 := Nat.pow_le_pow_left hNn 2
        _ = 9 * n ^ 4 := by ring
    have a2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : P.eval L ≤ (100 * n ^ 4) ^ d := (hd L).trans (Nat.pow_le_pow_left hL2 d)
  have h3 : ((P.eval L : ℕ) : ℝ) ≤ (100 : ℝ) ^ d * (n : ℝ) ^ (4 * d) := by
    have : (((100 * n ^ 4) ^ d : ℕ) : ℝ) = (100 : ℝ) ^ d * (n : ℝ) ^ (4 * d) := by
      push_cast; rw [mul_pow, ← pow_mul]
    rw [← this]; exact_mod_cast h2
  have h4 : ((2 : ℝ) ^ eps) ^ n = (2 : ℝ) ^ (eps * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [← h4]
  calc ((P.eval L : ℕ) : ℝ) ≤ (100 : ℝ) ^ d * (n : ℝ) ^ (4 * d) := h3
    _ = (n : ℝ) ^ (4 * d) * (100 : ℝ) ^ d := by ring
    _ ≤ ((2 : ℝ) ^ eps) ^ n := h1.le

/-- From the clause bound: `g ≤ n^2` for large `n`. -/
theorem size_small (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ g : ℕ,
    ((4 * g + 13 : ℕ) : ℝ) ≤ eps * n * Real.sqrt (lgF n) → g ≤ n ^ 2 := by
  refine ⟨max 1 ⌈eps ^ 2⌉₊, fun n hn g hle => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hne : eps ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlg : lgF n ≤ n := by
    unfold lgF
    rw [Real.logb_le_iff_le_rpow (by norm_num) hn0, Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hs1 : Real.sqrt (lgF n) ≤ Real.sqrt n := Real.sqrt_le_sqrt hlg
  have hs2 : eps ≤ Real.sqrt n := by
    rw [Real.le_sqrt' heps]; exact hne
  have hsn : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (lgF n) := Real.sqrt_nonneg _
  have hsn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have key : eps * n * Real.sqrt (lgF n) ≤ (n : ℝ) * n := by
    calc eps * n * Real.sqrt (lgF n) ≤ eps * n * Real.sqrt n := by
          exact mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ ≤ Real.sqrt n * n * Real.sqrt n := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (by linarith)) hsn0
      _ = (n : ℝ) * n := by nlinarith
  have hfin : ((4 * g + 13 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by push_cast at hle ⊢; linarith
  have : 4 * g + 13 ≤ n * n := by exact_mod_cast hfin
  nlinarith

end SP312

#print axioms SP312.encC_length
#print axioms SP312.poly_small
#print axioms SP312.size_small
