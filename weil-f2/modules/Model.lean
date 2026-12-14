import SP276.Decomp

/-!
# The bit-level model of `F[X]` and of `F[X]/Q`

A natural number stands for the polynomial whose coefficient of `X^i` is its bit `i` (`toPoly`). XOR is addition,
doubling is multiplication by `X`. `Q = toPoly 1650 = X^10 + X^9 + X^6 + X^5 + X^4 + X`. `xt` multiplies a residue
by `X` modulo `Q`, `mm a b k` multiplies residues (`b < 2^k`), `der` differentiates.
-/

namespace SP276

open Polynomial

variable {F : Type*} [Field F]

/-- The polynomial with the bits of `n` as coefficients. -/
noncomputable def toPoly (F : Type*) [Field F] (n : ℕ) : F[X] :=
  ∑ i ∈ Finset.range (n + 1), if n.testBit i then X ^ i else 0

theorem coeff_toPoly (n j : ℕ) : (toPoly F n).coeff j = if n.testBit j then 1 else 0 := by
  unfold toPoly
  rw [finsetSum_coeff]
  by_cases hj : j < n + 1
  · rw [Finset.sum_eq_single j]
    · by_cases h : n.testBit j <;> simp [h]
    · intro i _ hij
      by_cases h : n.testBit i <;> simp [h, coeff_X_pow, hij.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · have hlt : n < 2 ^ j :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp only [Bool.false_eq_true, if_false]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : j ≠ i := by
      have := Finset.mem_range.mp hi
      omega
    by_cases h : n.testBit i <;> simp [h, coeff_X_pow, hne]

theorem toPoly_injective {a b : ℕ} (h : toPoly F a = toPoly F b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_toPoly] at this
  by_cases ha : a.testBit i <;> by_cases hb : b.testBit i <;> simp_all

theorem degree_toPoly_lt {r k : ℕ} (h : r < 2 ^ k) : (toPoly F r).degree < k := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_toPoly, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hm))]
  simp

theorem toPoly_two_mul (r : ℕ) : toPoly F (2 * r) = X * toPoly F r := by
  ext j
  cases j with
  | zero => simp [coeff_toPoly]
  | succ j =>
    rw [coeff_X_mul, coeff_toPoly, coeff_toPoly, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num)]

theorem toPoly_div2 (b : ℕ) :
    toPoly F b = (if b % 2 = 1 then 1 else 0) + X * toPoly F (b / 2) := by
  ext j
  cases j with
  | zero =>
    rw [coeff_add, coeff_X_mul_zero, add_zero, coeff_toPoly, Nat.testBit_zero]
    by_cases h : b % 2 = 1 <;> simp [h]
  | succ j =>
    rw [coeff_add, coeff_X_mul, coeff_toPoly, coeff_toPoly, Nat.testBit_succ]
    by_cases h : b % 2 = 1 <;> simp [h, coeff_one]

theorem toPoly_zero : toPoly F 0 = 0 := by
  ext j; simp [coeff_toPoly]

variable [CharP F 2]

theorem toPoly_xor (a b : ℕ) : toPoly F (a ^^^ b) = toPoly F a + toPoly F b := by
  ext j
  rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, Nat.testBit_xor]
  have h11 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  by_cases ha : a.testBit j <;> by_cases hb : b.testBit j <;> simp [ha, hb, h11]

/-- The modulus. -/
noncomputable def Qm (F : Type*) [Field F] : F[X] := toPoly F 1650

omit [CharP F 2] in
theorem Qm_natDegree : (Qm F).natDegree = 10 := by
  have h1 : (Qm F).degree < ((11 : ℕ) : WithBot ℕ) := degree_toPoly_lt (k := 11) (by norm_num)
  have h2 : (Qm F).coeff 10 ≠ 0 := by
    unfold Qm; rw [coeff_toPoly, if_pos (by decide)]; exact one_ne_zero
  have h3 : (Qm F).natDegree ≤ 10 := by
    have hne : Qm F ≠ 0 := fun h => h2 (by rw [h]; simp)
    have := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr h1
    omega
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h3 h2

omit [CharP F 2] in
theorem Qm_monic : (Qm F).Monic := by
  unfold Polynomial.Monic Polynomial.leadingCoeff
  rw [Qm_natDegree]
  unfold Qm; rw [coeff_toPoly, if_pos (by decide)]

omit [CharP F 2] in
theorem toPoly_mod_self {r : ℕ} (h : r < 1024) : (toPoly F r) %ₘ Qm F = toPoly F r := by
  rw [Polynomial.modByMonic_eq_self_iff Qm_monic, Polynomial.degree_eq_natDegree Qm_monic.ne_zero,
    Qm_natDegree]
  exact degree_toPoly_lt (k := 10) (by simpa using h)

/-- Multiplication by `X` modulo `Q`. -/
def xt (r : ℕ) : ℕ := if (2 * r).testBit 10 then (2 * r) ^^^ 1650 else 2 * r

theorem xt_lt : ∀ r < 1024, xt r < 1024 := by decide +kernel

theorem xt_small : ∀ r < 1024, (2 * r).testBit 10 = false → 2 * r < 1024 := by decide +kernel

theorem toPoly_xt {r : ℕ} (h : r < 1024) : toPoly F (xt r) = (X * toPoly F r) %ₘ Qm F := by
  rw [← toPoly_two_mul]
  by_cases hb : (2 * r).testBit 10 = true
  · have hx : xt r = (2 * r) ^^^ 1650 := by simp [xt, hb]
    have hlt := xt_lt r h
    rw [hx] at hlt ⊢
    rw [← toPoly_mod_self (F := F) hlt]
    apply Polynomial.modByMonic_eq_of_dvd_sub Qm_monic
    refine ⟨1, ?_⟩
    rw [toPoly_xor, mul_one]
    unfold Qm
    rw [add_sub_cancel_left]
  · have hb' : (2 * r).testBit 10 = false := by simpa using hb
    have hx : xt r = 2 * r := by simp [xt, hb']
    rw [hx, toPoly_mod_self (xt_small r h hb')]

/-- Multiplication of residues: `mm a b k` for `b < 2 ^ k`. -/
def mm (a : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | b, k + 1 => (if b % 2 = 1 then a else 0) ^^^ xt (mm a (b / 2) k)

theorem mm_spec {a : ℕ} (ha : a < 1024) : ∀ (k b : ℕ), b < 2 ^ k →
    mm a b k < 1024 ∧ toPoly F (mm a b k) = (toPoly F a * toPoly F b) %ₘ Qm F
  | 0, b, hb => by
      have : b = 0 := by simpa using hb
      subst this
      simp [mm, toPoly_zero]
  | k + 1, b, hb => by
      obtain ⟨h1, h2⟩ := mm_spec ha k (b / 2) (by rw [pow_succ] at hb; omega)
      have hxt := xt_lt _ h1
      have ha0 : (if b % 2 = 1 then a else 0) < 1024 := by split_ifs <;> omega
      refine ⟨Nat.xor_lt_two_pow (n := 10) ha0 hxt, ?_⟩
      rw [mm, toPoly_xor, toPoly_xt h1, h2]
      conv_rhs => rw [toPoly_div2 b, mul_add, Polynomial.add_modByMonic]
      congr 1
      · by_cases hb2 : b % 2 = 1
        · simp [hb2, toPoly_mod_self ha]
        · simp [hb2, toPoly_zero]
      · apply Polynomial.modByMonic_eq_of_dvd_sub Qm_monic
        have := Polynomial.modByMonic_add_div (toPoly F a * toPoly F (b / 2)) (Qm F)
        refine ⟨-(X * ((toPoly F a * toPoly F (b / 2)) /ₘ Qm F)), ?_⟩
        linear_combination X * this

/-- The derivative, for numbers below `2^12`. -/
def der (r : ℕ) : ℕ := (r >>> 1) &&& 1365

theorem mask_bit : ∀ i < 12, Nat.testBit 1365 i = decide (i % 2 = 0) := by decide

theorem toPoly_der {r : ℕ} (h : r < 4096) : toPoly F (der r) = derivative (toPoly F r) := by
  ext j
  rw [coeff_derivative, coeff_toPoly, coeff_toPoly, der, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hj : j < 11
  · rw [mask_bit j (by omega)]
    have hcast : ((j : F) + 1) = if j % 2 = 0 then 1 else 0 := by
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      obtain ⟨m, hm | hm⟩ : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
      · subst hm; push_cast; simp [h2]
      · subst hm
        have : (2 * m + 1) % 2 ≠ 0 := by omega
        push_cast
        simp only [this, if_false]
        linear_combination ((m : F) + 1) * h2
    rw [hcast, Nat.add_comm 1 j]
    by_cases h1 : r.testBit (j + 1) <;> by_cases h2 : j % 2 = 0 <;> simp [h1, h2]
  · have hlt : r < 2 ^ (1 + j) := lt_of_lt_of_le h (by
      calc 4096 = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ (1 + j) := Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt, Nat.add_comm j 1, Nat.testBit_lt_two_pow hlt]
    simp

end SP276

#print axioms SP276.mm_spec
#print axioms SP276.toPoly_der
#print axioms SP276.toPoly_xt
