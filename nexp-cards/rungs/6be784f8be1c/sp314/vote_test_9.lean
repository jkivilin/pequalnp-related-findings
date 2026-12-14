import Mathlib

/-!
# Hub task 972ad8f4b09a, part 1: trace bits, Fourier inversion over r bits, the masked sums

`trK k z = ∑_{i<k} z^(2^i)` on a field with `2^k` elements, `sg z = ±1`. `fourier_count`: the number of points
of a finite set with prescribed trace bits, times `2^r`, is the signed sum of the masked character sums.
-/

namespace SP282

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

/-- The sign of a trace value. -/
def sg [DecidableEq K] (z : K) : ℤ := if z = 0 then 1 else -1

/-- The absolute trace as a power sum. -/
def trK (k : ℕ) (z : K) : K := ∑ i ∈ Finset.range k, z ^ (2 : ℕ) ^ i

theorem trK_add {k : ℕ} (z w : K) : trK k (z + w) = trK k z + trK k w := by
  unfold trK
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char_pow]

omit [CharP K 2] in
theorem trK_zero (k : ℕ) : trK k (0 : K) = 0 :=
  Finset.sum_eq_zero fun i _ => zero_pow (pow_ne_zero i two_ne_zero)

theorem trK_sq [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (z : K) : trK k (z ^ 2) = trK k z := by
  unfold trK
  have h1 : ∀ i, (z ^ 2) ^ (2 : ℕ) ^ i = z ^ (2 : ℕ) ^ (i + 1) := fun i => by
    rw [← pow_mul, pow_succ, mul_comm]
  simp only [h1]
  have e1 := Finset.sum_range_succ (fun i => z ^ (2 : ℕ) ^ i) k
  have e2 := Finset.sum_range_succ' (fun i => z ^ (2 : ℕ) ^ i) k
  rw [e1] at e2
  have hk : z ^ (2 : ℕ) ^ k = z := by rw [← hK, FiniteField.pow_card]
  simp only [hk, pow_zero, pow_one] at e2
  exact (add_right_cancel e2).symm

theorem trK_art [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (a : K) : trK k (a ^ 2 + a) = 0 := by
  rw [trK_add, trK_sq hK, CharTwo.add_self_eq_zero]

theorem trK_01 [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (z : K) : trK k z = 0 ∨ trK k z = 1 := by
  have h : trK k z ^ 2 = trK k z := by
    conv_rhs => rw [← trK_sq hK]
    unfold trK
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  have : trK k z * (trK k z - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · left; exact h0
  · right; exact sub_eq_zero.mp h1

/-- Some element has trace 1. -/
theorem exists_trK_one [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) : ∃ γ : K, trK k γ = 1 := by
  classical
  by_contra hno
  push_neg at hno
  have hall : ∀ z : K, trK k z = 0 := fun z => (trK_01 hK z).resolve_right (hno z)
  have hp : (∑ i ∈ Finset.range k, (X : K[X]) ^ (2 : ℕ) ^ i) ≠ 0 := by
    intro h0
    have hc : (∑ i ∈ Finset.range k, (X : K[X]) ^ (2 : ℕ) ^ i).coeff (2 ^ (k - 1)) = 1 := by
      rw [finsetSum_coeff, Finset.sum_eq_single (k - 1)]
      · simp
      · intro i _ hik
        rw [coeff_X_pow, if_neg]
        intro heq
        exact hik (Nat.pow_right_injective (le_refl 2) heq).symm
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [h0, coeff_zero] at hc
    exact zero_ne_one hc
  have hd : (∑ i ∈ Finset.range k, (X : K[X]) ^ (2 : ℕ) ^ i).natDegree ≤ 2 ^ (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hi; omega)
  have hsub : (Finset.univ : Finset K).val ⊆ (∑ i ∈ Finset.range k, (X : K[X]) ^ (2 : ℕ) ^ i).roots := by
    intro z _
    rw [mem_roots hp, IsRoot.def]
    have := hall z
    simpa [trK, eval_finsetSum] using this
  have h1 := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_univ, hK] at h1
  have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

variable [DecidableEq K]

/-- The sign is multiplicative on sums of elements that are 0 or 1. -/
theorem sg_sum {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    (∑ i ∈ s, f i = 0 ∨ ∑ i ∈ s, f i = 1) ∧ sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s ha ih =>
    obtain ⟨h01, hs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← hs]
    have h11 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rcases hf a (Finset.mem_insert_self a s) with h | h <;> rcases h01 with h' | h' <;>
      simp [sg, h, h', h11]

theorem sg_add [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (z w : K) :
    sg (trK k (z + w)) = sg (trK k z) * sg (trK k w) := by
  rw [trK_add]
  have h11 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rcases trK_01 hK z with h | h <;> rcases trK_01 hK w with h' | h' <;> simp [sg, h, h', h11]

/-- The character sum of a nonzero linear functional vanishes. -/
theorem lin_sum_zero [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (μ : K) (hμ : μ ≠ 0) :
    ∑ v : K, sg (trK k (μ * v)) = 0 := by
  obtain ⟨γ, hγ⟩ := exists_trK_one hK hk
  have h1 : ∑ v : K, sg (trK k (μ * (v + γ / μ))) = ∑ v : K, sg (trK k (μ * v)) :=
    Fintype.sum_equiv (Equiv.addRight (γ / μ)) _ _ (fun v => rfl)
  have h2 : ∀ v : K, sg (trK k (μ * (v + γ / μ))) = -sg (trK k (μ * v)) := by
    intro v
    rw [mul_add, mul_div_cancel₀ _ hμ, sg_add hK, hγ]
    simp [sg]
  rw [Finset.sum_congr rfl (fun v _ => h2 v), Finset.sum_neg_distrib] at h1
  omega

/-- Fourier inversion over `r` bits, pointwise. -/
theorem fourier_point (r : ℕ) (τ : Fin r → K) (hτ : ∀ i, τ i = 0 ∨ τ i = 1) (b : Fin r → ZMod 2) :
    (∑ c : Fin r → ZMod 2, ∏ i, (if c i = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1) * sg (τ i))) =
      if (∀ i, τ i = if b i = 0 then (0 : K) else 1) then 2 ^ r else 0 := by
  have hprod := (Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (ZMod 2)))
    (fun i (a : ZMod 2) => (if a = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1) * sg (τ i)))).symm
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod]
  have hfac : ∀ i : Fin r, (∑ a : ZMod 2, (if a = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1) * sg (τ i))) =
      if τ i = (if b i = 0 then (0 : K) else 1) then 2 else 0 := by
    intro i
    have hsum : ∀ g : ZMod 2 → ℤ, ∑ a : ZMod 2, g a = g 0 + g 1 := by
      intro g; exact Fin.sum_univ_two g
    rw [hsum]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hK10 : (1 : K) ≠ 0 := one_ne_zero
    simp only [if_true, if_neg h10]
    rcases hτ i with h | h <;> by_cases hb : b i = 0 <;> simp [sg, h, hb, hK10, eq_comm]
  simp only [hfac]
  by_cases hall : ∀ i, τ i = if b i = 0 then (0 : K) else 1
  · rw [if_pos hall]
    rw [Finset.prod_congr rfl (fun i _ => if_pos (hall i))]
    simp
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The sign of the trace of a masked sum is the product of the signs. -/
theorem sg_mask [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (r : ℕ) (y : Fin r → K)
    (c : Fin r → ZMod 2) :
    sg (trK k (∑ i, if c i = 0 then 0 else y i)) = ∏ i, (if c i = 0 then (1 : ℤ) else sg (trK k (y i))) := by
  have hadd : trK k (∑ i, if c i = 0 then 0 else y i) = ∑ i, trK k (if c i = 0 then 0 else y i) := by
    have : ∀ (s : Finset (Fin r)) (f : Fin r → K), trK k (∑ i ∈ s, f i) = ∑ i ∈ s, trK k (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [trK_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, trK_add, ih]
    exact this _ _
  rw [hadd, (sg_sum Finset.univ _ (fun i _ => trK_01 hK _)).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : c i = 0
  · simp [h, trK_zero, sg]
  · simp [h]

/-- The masked character sum over a set `Dset`. -/
def Smask {k : ℕ} {r : ℕ} (Dset : Finset K) (y : Fin r → K → K) (c : Fin r → ZMod 2) : ℤ :=
  ∑ x ∈ Dset, sg (trK k (∑ i, if c i = 0 then 0 else y i x))

/-- **Counting by Fourier inversion.** If every nonzero mask has `|S_c| ≤ Bd`, the number of points with
prescribed trace bits is within `(2^r - 1) Bd` of `|D| / 2^r` (after multiplying by `2^r`). -/
theorem fourier_count [Fintype K] {k : ℕ} (hK : Fintype.card K = 2 ^ k) (r : ℕ) (Dset : Finset K)
    (y : Fin r → K → K) (b : Fin r → ZMod 2) (Bd : ℤ)
    (hB : ∀ c : Fin r → ZMod 2, c ≠ 0 → |Smask (k := k) Dset y c| ≤ Bd) :
    |(2 : ℤ) ^ r * ((Dset.filter fun x => ∀ i, trK k (y i x) = if b i = 0 then (0 : K) else 1).card : ℤ)
      - Dset.card| ≤ (2 ^ r - 1) * Bd := by
  have hfour : (2 : ℤ) ^ r * ((Dset.filter fun x => ∀ i, trK k (y i x) = if b i = 0 then (0 : K) else 1).card : ℤ)
      = ∑ c : Fin r → ZMod 2,
        (∏ i, (if c i = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1))) * Smask (k := k) Dset y c := by
    unfold Smask
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ x ∈ Dset, (∑ c : Fin r → ZMod 2,
        (∏ i, (if c i = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1))) *
          sg (trK k (∑ i, if c i = 0 then 0 else y i x))) =
        if (∀ i : Fin r, trK k (y i x) = if b i = 0 then (0 : K) else 1) then 2 ^ r else 0 := by
      intro x _
      rw [← fourier_point r (fun i => trK k (y i x)) (fun i => trK_01 hK _) b]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sg_mask hK, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : c i = 0 <;> simp [h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp
    ring
  have hS0 : Smask (k := k) Dset y 0 = (Dset.card : ℤ) := by
    unfold Smask
    have : ∀ x ∈ Dset, sg (trK k (∑ i : Fin r, if (0 : Fin r → ZMod 2) i = 0 then 0 else y i x)) = 1 := by
      intro x _
      simp [trK_zero, sg]
    rw [Finset.sum_congr rfl this]; simp
  have hE : ∀ c : Fin r → ZMod 2, |∏ i, (if c i = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1))| = 1 := by
    intro c
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs <;> simp
  rw [hfour, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → ZMod 2)), hS0]
  have h0 : (∏ i : Fin r, (if (0 : Fin r → ZMod 2) i = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1))) = 1 := by
    simp
  rw [h0, one_mul, add_sub_cancel_left]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ c ∈ (Finset.univ : Finset (Fin r → ZMod 2)).erase 0,
      |(∏ i, (if c i = 0 then (1 : ℤ) else (if b i = 0 then 1 else -1))) * Smask (k := k) Dset y c| ≤ Bd := by
    intro c hc
    rw [abs_mul, hE, one_mul]
    exact hB c (Finset.ne_of_mem_erase hc)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [this, nsmul_eq_mul]
  have h2r : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
  push_cast [Nat.cast_sub h2r]
  exact le_refl _

end SP282


/-! ## Part 2: the masked sums `∑ sg(tr(λ₀/x + λ₁/(x+1)))` from the general bound -/

namespace SP282

open Polynomial

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The form of the general character-sum bound over one field `K` that is used below. -/
def WeilAt (K : Type*) [Field K] [Fintype K] [DecidableEq K] (k : ℕ) : Prop :=
  ∀ A B : K[X], B.Separable → IsCoprime A B → A.natDegree < B.natDegree →
    |((∑ x ∈ Finset.univ.filter (fun x : K => B.eval x ≠ 0),
      (if trK k (A.eval x / B.eval x) = 0 then (1 : ℤ) else -1) : ℤ) : ℝ)| ≤
      (2 * (B.natDegree : ℝ) - 2) * Real.sqrt ((Fintype.card K : ℕ) : ℝ) + 1

/-- The points away from the two poles. -/
def Dpts (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1

omit [CharP K 2] in
theorem int_of_real_bound (S : ℤ) (w : ℕ) (c : ℝ) (hc : c ≤ (w : ℝ)) (m : ℕ)
    (h : |(S : ℝ)| ≤ (m : ℝ) * c + 1) : |S| ≤ (m : ℤ) * w + 1 := by
  have h1 : |(S : ℝ)| ≤ (m : ℝ) * w + 1 := by
    have : (m : ℝ) * c ≤ (m : ℝ) * w := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)
    linarith
  have h2 : ((|S| : ℤ) : ℝ) ≤ (((m : ℤ) * w + 1 : ℤ) : ℝ) := by
    rw [Int.cast_abs]; push_cast; exact h1
  exact_mod_cast h2

theorem one_pole (k : ℕ) (hW : WeilAt K k) (lam : K) (hlam : lam ≠ 0) (r : K) :
    |∑ x ∈ Finset.univ.filter (fun x : K => x ≠ r), sg (trK k (lam / (x + r)))| ≤ 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hsep : (X + C r : K[X]).Separable := separable_X_add_C r
  have hcop : IsCoprime (C lam : K[X]) (X + C r) :=
    ⟨C lam⁻¹, 0, by rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hlam, C_1]⟩
  have hdeg : (C lam : K[X]).natDegree < (X + C r : K[X]).natDegree := by
    rw [natDegree_C, natDegree_X_add_C]; norm_num
  have h := hW (C lam) (X + C r) hsep hcop hdeg
  rw [natDegree_X_add_C] at h
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : K => (X + C r : K[X]).eval x ≠ 0),
      (if trK k ((C lam : K[X]).eval x / (X + C r : K[X]).eval x) = 0 then (1 : ℤ) else -1)) =
      ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ r), sg (trK k (lam / (x + r))) := by
    refine Finset.sum_congr ?_ (fun x _ => ?_)
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_add, eval_X, eval_C]
      constructor
      · intro h hx; apply h; rw [hx]; exact CharTwo.add_self_eq_zero r
      · intro h hx; apply h; linear_combination hx - r * h2
    · simp only [eval_add, eval_X, eval_C]; rfl
  rw [hsum] at h
  have h' : |((∑ x ∈ Finset.univ.filter (fun x : K => x ≠ r), sg (trK k (lam / (x + r))) : ℤ) : ℝ)| ≤ 1 := by
    have : (2 * ((1 : ℕ) : ℝ) - 2) * Real.sqrt ((Fintype.card K : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [this] at h; exact h
  have h3 := int_of_real_bound (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ r), sg (trK k (lam / (x + r)))) 0 0
    (by simp) 0 (by rw [show ((0 : ℕ) : ℝ) * 0 + 1 = 1 by norm_num]; exact h')
  simpa using h3

theorem two_poles (k : ℕ) (hW : WeilAt K k) (l0 l1 : K) (h0 : l0 ≠ 0) (h1 : l1 ≠ 0) (w : ℕ)
    (hqw : Fintype.card K ≤ w * w) :
    |∑ x ∈ Dpts K, sg (trK k (l0 / x + l1 / (x + 1)))| ≤ 2 * (w : ℤ) + 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h2X : (X : K[X]) + X = 0 := CharTwo.add_self_eq_zero X
  have hB' : derivative (X * (X + 1) : K[X]) = 1 := by
    rw [derivative_mul, derivative_add, derivative_X, derivative_one]
    linear_combination h2X
  have hsep : (X * (X + 1) : K[X]).Separable := by
    rw [separable_def, hB']; exact isCoprime_one_right
  have hc0 : (C l0⁻¹ * C l0 : K[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ h0, C_1]
  have hc1 : (C l1⁻¹ * C l1 : K[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ h1, C_1]
  have hcopX : IsCoprime (C l0 * (X + 1) + C l1 * X : K[X]) X :=
    ⟨C l0⁻¹, -(C l0⁻¹ * (C l0 + C l1)), by linear_combination hc0⟩
  have hcopX1 : IsCoprime (C l0 * (X + 1) + C l1 * X : K[X]) (X + 1) :=
    ⟨-C l1⁻¹, C l1⁻¹ * (C l0 + C l1), by linear_combination hc1⟩
  have hcop : IsCoprime (C l0 * (X + 1) + C l1 * X : K[X]) (X * (X + 1)) := hcopX.mul_right hcopX1
  have hX1 : (X + 1 : K[X]) ≠ 0 := by
    intro h; have := congrArg (eval 0) h; simp at this
  have hBdeg : (X * (X + 1) : K[X]).natDegree = 2 := by
    rw [natDegree_mul X_ne_zero hX1, natDegree_X, show (X + 1 : K[X]) = X + C 1 by simp, natDegree_X_add_C]
  have hAdeg : (C l0 * (X + 1) + C l1 * X : K[X]).natDegree < (X * (X + 1) : K[X]).natDegree := by
    rw [hBdeg]
    have : (C l0 * (X + 1) + C l1 * X : K[X]).natDegree ≤ 1 := by compute_degree
    omega
  have h := hW _ _ hsep hcop hAdeg
  rw [hBdeg] at h
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : K => (X * (X + 1) : K[X]).eval x ≠ 0),
      (if trK k ((C l0 * (X + 1) + C l1 * X : K[X]).eval x / (X * (X + 1) : K[X]).eval x) = 0
        then (1 : ℤ) else -1)) = ∑ x ∈ Dpts K, sg (trK k (l0 / x + l1 / (x + 1))) := by
    have hne : ∀ x : K, x ≠ 1 ↔ x + 1 ≠ 0 := by
      intro x
      constructor
      · intro h hx; apply h; linear_combination hx - h2
      · intro h hx; apply h; rw [hx]; exact CharTwo.add_self_eq_zero 1
    refine Finset.sum_congr ?_ (fun x hx => ?_)
    · ext x
      simp only [Dpts, Finset.mem_filter, Finset.mem_univ, true_and, eval_mul, eval_add, eval_X, eval_one]
      rw [hne x]
      exact mul_ne_zero_iff
    · have hx' : x ≠ 0 ∧ x + 1 ≠ 0 := by
        simp only [Dpts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨hx.1, (hne x).mp hx.2⟩
      have e : (C l0 * (X + 1) + C l1 * X : K[X]).eval x / (X * (X + 1) : K[X]).eval x =
          l0 / x + l1 / (x + 1) := by
        rw [div_add_div _ _ hx'.1 hx'.2]
        simp only [eval_mul, eval_add, eval_X, eval_one, eval_C]
        congr 1; ring
      rw [e]; rfl
  rw [hsum] at h
  have hsq : Real.sqrt ((Fintype.card K : ℕ) : ℝ) ≤ (w : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg w)]
    have : ((Fintype.card K : ℕ) : ℝ) ≤ ((w * w : ℕ) : ℝ) := by exact_mod_cast hqw
    push_cast at this; nlinarith
  have h' : |((∑ x ∈ Dpts K, sg (trK k (l0 / x + l1 / (x + 1))) : ℤ) : ℝ)| ≤
      ((2 : ℕ) : ℝ) * Real.sqrt ((Fintype.card K : ℕ) : ℝ) + 1 := by
    have : (2 * ((2 : ℕ) : ℝ) - 2) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this] at h; exact h
  have := int_of_real_bound _ w _ hsq 2 h'
  exact_mod_cast this

/-- **The masked sums over the points away from the poles.** -/
theorem masked (k : ℕ) (hW : WeilAt K k) (l0 l1 : K) (hl : l0 ≠ 0 ∨ l1 ≠ 0) (w : ℕ)
    (hqw : Fintype.card K ≤ w * w) :
    |∑ x ∈ Dpts K, sg (trK k (l0 / x + l1 / (x + 1)))| ≤ 2 * (w : ℤ) + 2 := by
  have hsgle : ∀ z : K, |sg z| ≤ 1 := by intro z; unfold sg; split_ifs <;> simp
  by_cases h0 : l0 = 0
  · have h1 : l1 ≠ 0 := hl.resolve_left (fun h => h h0)
    -- only the pole at 1
    have hp := one_pole k hW l1 h1 1
    have hset : Finset.univ.filter (fun x : K => x ≠ 1) = insert 0 (Dpts K) := by
      ext x
      simp only [Dpts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases hx : x = 0
        · left; exact hx
        · right; exact ⟨hx, h⟩
      · rintro (h | h)
        · rw [h]; exact zero_ne_one
        · exact h.2
    have hnot : (0 : K) ∉ Dpts K := by simp [Dpts]
    rw [hset, Finset.sum_insert hnot] at hp
    have hcongr : ∑ x ∈ Dpts K, sg (trK k (l0 / x + l1 / (x + 1))) = ∑ x ∈ Dpts K, sg (trK k (l1 / (x + 1))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [h0, zero_div, zero_add]
    rw [hcongr]
    have hb := hsgle (trK k (l1 / ((0 : K) + 1)))
    have hw0 : (0 : ℤ) ≤ w := Int.natCast_nonneg w
    rw [abs_le] at hp hb ⊢
    constructor <;> linarith [hp.1, hp.2, hb.1, hb.2]
  · by_cases h1 : l1 = 0
    · have hp := one_pole k hW l0 h0 0
      have hset : Finset.univ.filter (fun x : K => x ≠ 0) = insert 1 (Dpts K) := by
        ext x
        simp only [Dpts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hx : x = 1
          · left; exact hx
          · right; exact ⟨h, hx⟩
        · rintro (h | h)
          · rw [h]; exact one_ne_zero
          · exact h.1
      have hnot : (1 : K) ∉ Dpts K := by simp [Dpts]
      rw [hset, Finset.sum_insert hnot] at hp
      have hcongr : ∑ x ∈ Dpts K, sg (trK k (l0 / x + l1 / (x + 1))) = ∑ x ∈ Dpts K, sg (trK k (l0 / (x + 0))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [h1, zero_div, add_zero, add_zero]
      rw [hcongr]
      have hb := hsgle (trK k (l0 / ((1 : K) + 0)))
      have hw0 : (0 : ℤ) ≤ w := Int.natCast_nonneg w
      rw [abs_le] at hp hb ⊢
      constructor <;> linarith [hp.1, hp.2, hb.1, hb.2]
    · have := two_poles k hW l0 l1 h0 h1 w hqw
      rw [abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2]

end SP282


/-! ## Part 3: counts by bit pattern, the test, density and line majority -/

namespace SP282

open Polynomial

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

omit [CharP K 2] in
theorem Dpts_card_le : (Dpts K).card ≤ Fintype.card K := Finset.card_le_univ _

omit [CharP K 2] in
theorem Dpts_card_ge : Fintype.card K ≤ (Dpts K).card + 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (fun x : K => x ≠ 0 ∧ x ≠ 1)
  have hsub : (Finset.univ.filter fun x : K => ¬ (x ≠ 0 ∧ x ≠ 1)) ⊆ {0, 1} := by
    intro x hx
    have := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hno
    push_neg at hno
    exact this hno
  have h2 := Finset.card_le_card hsub
  have h3 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ] at h
  unfold Dpts
  omega

/-- The value of a bit as an element of `K`. -/
def bitv (a : ZMod 2) : K := if a = 0 then 0 else 1

section counts

variable {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hW : WeilAt K k) (w : ℕ) (hqw : Fintype.card K ≤ w * w)
include hK hW hqw

/-- Pairs of bits `tr(1/x), tr(1/(x+1))`. -/
theorem pair_count (b : Fin 2 → ZMod 2) :
    4 * (((Dpts K).filter fun x => ∀ i : Fin 2,
      trK k ((![fun x : K => 1 / x, fun x : K => 1 / (x + 1)] : Fin 2 → K → K) i x) = if b i = 0 then (0 : K) else 1).card : ℤ)
      ≤ (Dpts K).card + 3 * (2 * (w : ℤ) + 2) ∧
    ((Dpts K).card : ℤ) - 3 * (2 * (w : ℤ) + 2) ≤ 4 * (((Dpts K).filter fun x => ∀ i : Fin 2,
      trK k ((![fun x : K => 1 / x, fun x : K => 1 / (x + 1)] : Fin 2 → K → K) i x) = if b i = 0 then (0 : K) else 1).card : ℤ) := by
  have h := fourier_count hK 2 (Dpts K) (![fun x : K => 1 / x, fun x : K => 1 / (x + 1)]) b (2 * (w : ℤ) + 2) (by
    intro c hc
    unfold Smask
    have hrew : ∀ x : K, (∑ i : Fin 2, if c i = 0 then (0 : K) else
        (![fun x : K => 1 / x, fun x : K => 1 / (x + 1)] : Fin 2 → K → K) i x) =
        (if c 0 = 0 then (0 : K) else 1) / x + (if c 1 = 0 then (0 : K) else 1) / (x + 1) := by
      intro x
      rw [Fin.sum_univ_two]
      by_cases h0 : c 0 = 0 <;> by_cases h1 : c 1 = 0 <;> simp [h0, h1]
    simp only [hrew]
    refine masked k hW _ _ ?_ w hqw
    by_contra hno
    push_neg at hno
    apply hc
    funext i
    have hno0 : c 0 = 0 := by by_contra h0; simp [h0] at hno
    have hno1 : c 1 = 0 := by by_contra h1; simp [h1] at hno
    fin_cases i
    · exact hno0
    · exact hno1)
  rw [abs_le] at h
  constructor <;> [linarith [h.2]; linarith [h.1]]

/-- Triples of bits `tr(1/x), tr(c/(x+1)), tr((c+1)/(x+1))` for `c ≠ 0, 1`. -/
theorem triple_count (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (b : Fin 3 → ZMod 2) :
    8 * (((Dpts K).filter fun x => ∀ i : Fin 3,
      trK k ((![fun x : K => 1 / x, fun x : K => c / (x + 1), fun x : K => (c + 1) / (x + 1)] : Fin 3 → K → K) i x)
        = if b i = 0 then (0 : K) else 1).card : ℤ) ≤ (Dpts K).card + 7 * (2 * (w : ℤ) + 2) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hc1' : c + 1 ≠ 0 := by
    intro h; apply hc1; linear_combination h - h2
  have h := fourier_count hK 3 (Dpts K)
    (![fun x : K => 1 / x, fun x : K => c / (x + 1), fun x : K => (c + 1) / (x + 1)]) b (2 * (w : ℤ) + 2) (by
    intro m hm
    unfold Smask
    have hrew : ∀ x : K, (∑ i : Fin 3, if m i = 0 then (0 : K) else
        (![fun x : K => 1 / x, fun x : K => c / (x + 1), fun x : K => (c + 1) / (x + 1)] : Fin 3 → K → K) i x) =
        (if m 0 = 0 then (0 : K) else 1) / x +
          ((if m 1 = 0 then (0 : K) else c) + (if m 2 = 0 then (0 : K) else c + 1)) / (x + 1) := by
      intro x
      rw [Fin.sum_univ_three]
      by_cases h0 : m 0 = 0 <;> by_cases h1 : m 1 = 0 <;> by_cases h2' : m 2 = 0 <;>
        simp [h0, h1, h2'] <;> ring
    simp only [hrew]
    refine masked k hW _ _ ?_ w hqw
    by_contra hno
    push_neg at hno
    obtain ⟨hn0, hn1⟩ := hno
    apply hm
    have hm0 : m 0 = 0 := by by_contra h0; simp [h0] at hn0
    by_cases h1 : m 1 = 0 <;> by_cases h2' : m 2 = 0
    · funext i; fin_cases i <;> simp [hm0, h1, h2']
    · exfalso; simp [h1, h2'] at hn1; exact hc1' hn1
    · exfalso; simp [h1, h2'] at hn1; exact hc0 hn1
    · exfalso
      simp [h1, h2'] at hn1
      have : (1 : K) = 0 := by linear_combination hn1 - c * h2
      exact one_ne_zero this)
  rw [abs_le] at h
  have h8 : ((2 : ℤ) ^ 3) = 8 := by norm_num
  rw [h8] at h
  linarith [h.2]

end counts

/-- Linear trace functionals with independent coefficients are jointly uniform. -/
theorem lin_count {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (r : ℕ) (lam : Fin r → K)
    (hind : ∀ c : Fin r → ZMod 2, c ≠ 0 → (∑ i, if c i = 0 then (0 : K) else lam i) ≠ 0) (b : Fin r → ZMod 2) :
    2 ^ r * ((Finset.univ : Finset K).filter fun v => ∀ i, trK k (lam i * v) = if b i = 0 then (0 : K) else 1).card
      = Fintype.card K := by
  have h := fourier_count hK r (Finset.univ : Finset K) (fun i v => lam i * v) b 0 (by
    intro c hc
    unfold Smask
    have hrew : ∀ v : K, (∑ i : Fin r, if c i = 0 then (0 : K) else lam i * v) =
        (∑ i, if c i = 0 then (0 : K) else lam i) * v := by
      intro v
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    simp only [hrew]
    rw [lin_sum_zero hK hk _ (hind c hc)]
    simp)
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero, Finset.card_univ] at h
  exact_mod_cast h

end SP282

namespace SP282

open Polynomial

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

theorem half_count {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (l : K) (hl : l ≠ 0) :
    2 * ((Finset.univ : Finset K).filter fun v => trK k (l * v) = 0).card = Fintype.card K := by
  have h := lin_count hK hk 1 ![l] (by
    intro c hc
    rw [Fin.sum_univ_one]
    have : c 0 ≠ 0 := by
      intro h0; apply hc; funext i; fin_cases i; exact h0
    simp [this, hl]) 0
  have heq : ((Finset.univ : Finset K).filter fun v => trK k (l * v) = 0) =
      (Finset.univ : Finset K).filter fun v => ∀ i : Fin 1, trK k ((![l] : Fin 1 → K) i * v) =
        if (0 : Fin 1 → ZMod 2) i = 0 then (0 : K) else 1 := by
    ext v; simp
  rw [heq]; simpa using h

theorem quarter_count {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (l1 l2 : K) (h1 : l1 ≠ 0)
    (h2 : l2 ≠ 0) (h12 : l1 ≠ l2) :
    4 * ((Finset.univ : Finset K).filter fun v => trK k (l1 * v) = 0 ∧ trK k (l2 * v) = 0).card =
      Fintype.card K := by
  have h2c : (2 : K) = 0 := CharTwo.two_eq_zero
  have h := lin_count hK hk 2 ![l1, l2] (by
    intro c hc
    rw [Fin.sum_univ_two]
    by_cases c0 : c 0 = 0 <;> by_cases c1 : c 1 = 0
    · exfalso; apply hc; funext i; fin_cases i
      · exact c0
      · exact c1
    · simp [c0, c1, h2]
    · simp [c0, c1, h1]
    · simp only [c0, c1, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h; apply h12; linear_combination h - l2 * h2c) 0
  have heq : ((Finset.univ : Finset K).filter fun v => trK k (l1 * v) = 0 ∧ trK k (l2 * v) = 0) =
      (Finset.univ : Finset K).filter fun v => ∀ i : Fin 2, trK k ((![l1, l2] : Fin 2 → K) i * v) =
        if (0 : Fin 2 → ZMod 2) i = 0 then (0 : K) else 1 := by
    ext v; simp [Fin.forall_fin_two]
  rw [heq]
  have : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [this] at h; exact h

end SP282

/-!
# Card 6be784f8be1c: the vote test with a free ratio, part 1 (definitions, votes, fibres, lines)

`K` has `2^k` elements, `h = 1`, `d = lam`. `test k lam x v` holds when `x ∉ {0, 1}` and at least three of the four
trace votes vanish. This part proves the two invariances, the bound on each fibre, and the lower bound on each line.
-/

namespace SP300

open SP282

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- One vote. -/
def vote (k : ℕ) (s v : K) : ℕ := if trK k (v / s) = 0 then 1 else 0

/-- The test, with `h = 1` and `d = lam`. -/
def test (k : ℕ) (lam x v : K) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ 3 ≤ vote k x v + vote k x (v + lam) + vote k (x + 1) v + vote k (x + 1) (v + lam)

omit [Fintype K] [DecidableEq K] in
theorem add11 (x : K) : x + 1 + 1 = x := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [Fintype K] [DecidableEq K] in
theorem ne1_iff (x : K) : x + 1 ≠ 0 ↔ x ≠ 1 := by
  constructor
  · intro h hx; apply h; rw [hx]; exact CharTwo.add_self_eq_zero 1
  · intro h hx; apply h
    have := congrArg (· + 1) hx
    simp only [add11, zero_add] at this
    exact this

omit [Fintype K] [DecidableEq K] in
theorem ne0_iff (x : K) : x + 1 ≠ 1 ↔ x ≠ 0 := by
  constructor
  · intro h hx; apply h; rw [hx, zero_add]
  · intro h hx; apply h
    have := congrArg (· + 1) hx
    simp only [add11] at this
    rw [this]; exact CharTwo.add_self_eq_zero 1

omit [Fintype K] in
theorem test_shift_x (k : ℕ) (lam x v : K) : test k lam (x + 1) v ↔ test k lam x v := by
  unfold test
  rw [add11]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨(ne0_iff x).mp b, (ne1_iff x).mp a, by omega⟩
  · rintro ⟨a, b, c⟩; exact ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a, by omega⟩

omit [Fintype K] in
theorem test_shift_v (k : ℕ) (lam x v : K) : test k lam x (v + lam) ↔ test k lam x v := by
  have e : v + lam + lam = v := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  unfold test
  rw [e]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by omega⟩

/-- The vote condition in terms of the two bits of `x` and the two bits of `v`. -/
theorem votes_iff {k : ℕ} (hK : Fintype.card K = 2 ^ k) (lam x v : K) :
    3 ≤ vote k x v + vote k x (v + lam) + vote k (x + 1) v + vote k (x + 1) (v + lam) ↔
      (trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 0 ∧ trK k (v / x) = 0 ∧ trK k (v / (x + 1)) = 0) ∨
      (trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 1 ∧ trK k (v / x) = 0) ∨
      (trK k (lam / x) = 1 ∧ trK k (lam / (x + 1)) = 0 ∧ trK k (v / (x + 1)) = 0) := by
  have h11 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  unfold vote
  rw [add_div, add_div, trK_add, trK_add]
  rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
    rcases trK_01 hK (v / x) with c | c <;> rcases trK_01 hK (v / (x + 1)) with d | d <;>
    simp [a, b, c, d, h11, h10]

/-- The three classes of points that carry accepted pairs. -/
def D00 (k : ℕ) (lam : K) : Finset K :=
  (Dpts K).filter fun x => trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 0
def D01 (k : ℕ) (lam : K) : Finset K :=
  (Dpts K).filter fun x => trK k (lam / x) = 0 ∧ trK k (lam / (x + 1)) = 1
def D10 (k : ℕ) (lam : K) : Finset K :=
  (Dpts K).filter fun x => trK k (lam / x) = 1 ∧ trK k (lam / (x + 1)) = 0

omit [CharP K 2] in
theorem mem_Dpts (x : K) : x ∈ Dpts K ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [Dpts]

/-- **Fibres.** For every `x`, four times the number of accepted `v` is at most `q` times the weight of `x`. -/
theorem fibre_le {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam x : K) (Fx : Finset K)
    (hF : ∀ v, v ∈ Fx → test k lam x v) :
    4 * Fx.card ≤ Fintype.card K * ((if x ∈ D00 k lam then 1 else 0) + 2 * (if x ∈ D01 k lam then 1 else 0) +
      2 * (if x ∈ D10 k lam then 1 else 0)) := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  by_cases hx : x ≠ 0 ∧ x ≠ 1
  · obtain ⟨hx0, hx1⟩ := hx
    have hx1' : x + 1 ≠ 0 := (ne1_iff x).mpr hx1
    have hD : x ∈ Dpts K := (mem_Dpts x).mpr ⟨hx0, hx1⟩
    have hl1 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have hl2 : (x + 1)⁻¹ ≠ 0 := inv_ne_zero hx1'
    have hl12 : x⁻¹ ≠ (x + 1)⁻¹ := by
      intro h
      have h' := inv_injective h
      have : (1 : K) = 0 := by
        have := congrArg (fun t => t + x) h'
        simp only [CharTwo.add_self_eq_zero] at this
        have e : x + 1 + x = 1 := by rw [add_comm x 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [e] at this; exact this.symm
      exact h10 this
    have e1 : ∀ v : K, v / x = x⁻¹ * v := fun v => by rw [div_eq_inv_mul]
    have e2 : ∀ v : K, v / (x + 1) = (x + 1)⁻¹ * v := fun v => by rw [div_eq_inv_mul]
    have hq := quarter_count hK hk x⁻¹ (x + 1)⁻¹ hl1 hl2 hl12
    have hh1 := half_count hK hk x⁻¹ hl1
    have hh2 := half_count hK hk (x + 1)⁻¹ hl2
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b
    · -- (0,0)
      have hsub : Fx ⊆ Finset.univ.filter fun v => trK k (x⁻¹ * v) = 0 ∧ trK k ((x + 1)⁻¹ * v) = 0 := by
        intro v hv
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← e1, ← e2]
        rcases ht with ⟨_, _, c, d⟩ | ⟨_, b', _⟩ | ⟨a', _, _⟩
        · exact ⟨c, d⟩
        · exact absurd (b.symm.trans b') (Ne.symm h10)
        · exact absurd (a.symm.trans a') (Ne.symm h10)
      have hc := Finset.card_le_card hsub
      have m00 : x ∈ D00 k lam := Finset.mem_filter.mpr ⟨hD, a, b⟩
      have m01 : x ∉ D01 k lam := fun h => h10 ((Finset.mem_filter.mp h).2.2.symm.trans b)
      have m10 : x ∉ D10 k lam := fun h => h10 ((Finset.mem_filter.mp h).2.1.symm.trans a)
      rw [if_pos m00, if_neg m01, if_neg m10]
      omega
    · -- (0,1)
      have hsub : Fx ⊆ Finset.univ.filter fun v => trK k (x⁻¹ * v) = 0 := by
        intro v hv
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← e1]
        rcases ht with ⟨_, _, c, _⟩ | ⟨_, _, c⟩ | ⟨a', _, _⟩
        · exact c
        · exact c
        · exact absurd (a.symm.trans a') (Ne.symm h10)
      have hc := Finset.card_le_card hsub
      have m00 : x ∉ D00 k lam := fun h => h10 (b.symm.trans (Finset.mem_filter.mp h).2.2)
      have m01 : x ∈ D01 k lam := Finset.mem_filter.mpr ⟨hD, a, b⟩
      have m10 : x ∉ D10 k lam := fun h => h10 ((Finset.mem_filter.mp h).2.1.symm.trans a)
      rw [if_neg m00, if_pos m01, if_neg m10]
      omega
    · -- (1,0)
      have hsub : Fx ⊆ Finset.univ.filter fun v => trK k ((x + 1)⁻¹ * v) = 0 := by
        intro v hv
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← e2]
        rcases ht with ⟨_, _, _, d⟩ | ⟨a', _, _⟩ | ⟨_, _, d⟩
        · exact d
        · exact absurd (a'.symm.trans a) (Ne.symm h10)
        · exact d
      have hc := Finset.card_le_card hsub
      have m00 : x ∉ D00 k lam := fun h => h10 (a.symm.trans (Finset.mem_filter.mp h).2.1)
      have m01 : x ∉ D01 k lam := fun h => h10 (a.symm.trans (Finset.mem_filter.mp h).2.1)
      have m10 : x ∈ D10 k lam := Finset.mem_filter.mpr ⟨hD, a, b⟩
      rw [if_neg m00, if_neg m01, if_pos m10]
      omega
    · -- (1,1)
      have hemp : Fx = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        have ht := (hF v hv).2.2
        rw [votes_iff hK] at ht
        rcases ht with ⟨a', _, _, _⟩ | ⟨a', _, _⟩ | ⟨_, b', _⟩
        · exact h10 (a.symm.trans a')
        · exact h10 (a.symm.trans a')
        · exact h10 (b.symm.trans b')
      rw [hemp]; simp
  · have hemp : Fx = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      exact hx ⟨(hF v hv).1, (hF v hv).2.1⟩
    rw [hemp]; simp

/-- **Density.** -/
theorem dens_le {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (S : Finset (K × K))
    (hS : ∀ z, z ∈ S → test k lam z.1 z.2) :
    4 * S.card ≤ Fintype.card K * ((D00 k lam).card + 2 * (D01 k lam).card + 2 * (D10 k lam).card) := by
  have hcard : S.card = ∑ x : K, (Finset.univ.filter fun v : K => (x, v) ∈ S).card := by
    have h1 : S.card = ∑ z : K × K, (if z ∈ S then 1 else 0) := by simp
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hI : ∀ D : Finset K, ∑ x : K, (if x ∈ D then 1 else 0) = D.card := fun D => by simp
  rw [hcard, Finset.mul_sum]
  calc ∑ x : K, 4 * (Finset.univ.filter fun v : K => (x, v) ∈ S).card
      ≤ ∑ x : K, Fintype.card K * ((if x ∈ D00 k lam then 1 else 0) + 2 * (if x ∈ D01 k lam then 1 else 0) +
          2 * (if x ∈ D10 k lam then 1 else 0)) :=
        Finset.sum_le_sum fun x _ => fibre_le hK hk lam x _ (fun v hv => hS (x, v) (Finset.mem_filter.mp hv).2)
    _ = Fintype.card K * ((D00 k lam).card + 2 * (D01 k lam).card + 2 * (D10 k lam).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hI, hI, hI]

/-- **Lines.** On the line `v = c x` with `tr c = 0`, at least `|D01| + q/4 - 2` points are accepted. -/
theorem line_ge {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (hlam : lam ≠ 0) (c : K)
    (htc : trK k c = 0) (L : Finset K) (hL : ∀ x, test k lam x (c * x) → x ∈ L) :
    Fintype.card K + 4 * (D01 k lam).card ≤ 4 * L.card + 8 := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  -- the solutions of the two linear conditions
  have hG : Fintype.card K ≤
      4 * (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0).card := by
    have hh := half_count hK hk lam hlam
    by_cases hc0 : c = 0
    · have : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0) =
          Finset.univ.filter fun u : K => trK k (lam * u) = 0 := by
        ext u; simp [hc0, trK_zero]
      rw [this]; omega
    · by_cases hcl : c = lam
      · have : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0) =
            Finset.univ.filter fun u : K => trK k (lam * u) = 0 := by
          ext u; simp [hcl]
        rw [this]; omega
      · have := quarter_count hK hk lam c hlam hc0 (Ne.symm hcl)
        omega
  -- the second family of accepted points
  have hB : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0).card ≤
      ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0).card + 2 := by
    have hsub : (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0) \ {0, 1} ⊆
        ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0).image
          (fun x => (x + 1)⁻¹) := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨-, hu3, hu4⟩ := Finset.mem_filter.mp hu1
      have hu0 : u ≠ 0 := fun h => hu2 (by simp [h])
      have hu1' : u ≠ 1 := fun h => hu2 (by simp [h])
      refine Finset.mem_image.mpr ⟨u⁻¹ + 1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨(mem_Dpts _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [ne1_iff]
          intro h; exact hu1' (inv_eq_one.mp h)
        · rw [ne0_iff]
          exact inv_ne_zero hu0
        · rw [add11, div_eq_mul_inv, inv_inv]; exact hu3
        · rw [add11, div_eq_mul_inv, inv_inv]; exact hu4
      · rw [add11, inv_inv]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧
      trK k (c / (x + 1)) = 0) (f := fun x => (x + 1)⁻¹)
    have h3 := Finset.le_card_sdiff ({0, 1} : Finset K)
      (Finset.univ.filter fun u : K => trK k (lam * u) = 0 ∧ trK k (c * u) = 0)
    have h4 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  -- both families lie in L and are disjoint
  have hA : D01 k lam ⊆ L := by
    intro x hx
    obtain ⟨hD, a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hx1⟩ := (mem_Dpts x).mp hD
    refine hL x ⟨hx0, hx1, ?_⟩
    rw [votes_iff hK]
    right; left
    refine ⟨a, b, ?_⟩
    rw [mul_div_cancel_right₀ _ hx0]; exact htc
  have hBL : ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0) ⊆ L := by
    intro x hx
    obtain ⟨hD, b, d⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hx1⟩ := (mem_Dpts x).mp hD
    have hx1' : x + 1 ≠ 0 := (ne1_iff x).mpr hx1
    refine hL x ⟨hx0, hx1, ?_⟩
    rw [votes_iff hK]
    have hα : trK k (c * x / x) = 0 := by rw [mul_div_cancel_right₀ _ hx0]; exact htc
    have hβ : trK k (c * x / (x + 1)) = 0 := by
      have e : c * x / (x + 1) = c + c / (x + 1) := by
        have : c * x = c * (x + 1) + c := by
          rw [mul_add, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [this, add_div, mul_div_cancel_right₀ _ hx1']
      rw [e, trK_add, htc, d, add_zero]
    rcases trK_01 hK (lam / x) with a | a
    · left; exact ⟨a, b, hα, hβ⟩
    · right; right; exact ⟨a, b, hβ⟩
  have hdisj : Disjoint (D01 k lam)
      ((Dpts K).filter fun x => trK k (lam / (x + 1)) = 0 ∧ trK k (c / (x + 1)) = 0) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact h10 ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hU := Finset.card_le_card (Finset.union_subset hA hBL)
  rw [Finset.card_union_of_disjoint hdisj] at hU
  omega

end SP300

/-!
# Card 6be784f8be1c: the vote test with a free ratio, part 2 (counts, moments, a good ratio)

`kap k lam = ∑_{x ∉ {0,1}} sg(tr(lam/x + lam/(x+1)))`. The class sizes are `(q - 2 ∓ kap)/4`, the sum of `kap` over
`lam ≠ 0` is `-(q-2)`, the sum of squares is at least `(q-2)(q+2)`, and with the character-sum bound some `lam` has
`kap ≤ -12`.
-/

namespace SP300

open SP282

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The character sum attached to the ratio `lam`. -/
def kap (k : ℕ) (lam : K) : ℤ := ∑ x ∈ Dpts K, sg (trK k (lam / x + lam / (x + 1)))

omit [CharP K 2] in
theorem univ_eq : (Finset.univ : Finset K) = insert 0 (insert 1 (Dpts K)) := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, mem_Dpts, true_iff]
  by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [h0, h1]

omit [CharP K 2] in
theorem zero_notMem : (0 : K) ∉ insert 1 (Dpts K) := by
  simp [mem_Dpts]

omit [CharP K 2] in
theorem one_notMem : (1 : K) ∉ Dpts K := by
  simp [mem_Dpts]

omit [CharP K 2] in
theorem Dpts_card : (Dpts K).card + 2 = Fintype.card K := by
  rw [← Finset.card_univ, univ_eq, Finset.card_insert_of_notMem zero_notMem,
    Finset.card_insert_of_notMem one_notMem]

omit [Fintype K] [CharP K 2] in
theorem sg_zero : sg (0 : K) = 1 := by simp [sg]

omit [Fintype K] [CharP K 2] in
theorem sg_one : sg (1 : K) = -1 := by simp [sg]

omit [Fintype K] [CharP K 2] in
theorem sg_cases (z : K) : sg z = 1 ∨ sg z = -1 := by
  unfold sg; split_ifs <;> simp

omit [DecidableEq K] [Fintype K] in
theorem ne_add_one (x : K) : x ≠ x + 1 := by
  intro h
  have := congrArg (fun t => t + x) h
  simp only [CharTwo.add_self_eq_zero] at this
  have e : x + 1 + x = 1 := by rw [add_comm x 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [e] at this
  exact one_ne_zero this.symm

theorem sum_s2 (k : ℕ) (lam : K) :
    ∑ x ∈ Dpts K, sg (trK k (lam / (x + 1))) = ∑ x ∈ Dpts K, sg (trK k (lam / x)) := by
  refine Finset.sum_nbij' (fun x => x + 1) (fun x => x + 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
    exact (mem_Dpts _).mpr ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a⟩
  · intro x hx
    obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
    exact (mem_Dpts _).mpr ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a⟩
  · intro x _; exact add11 x
  · intro x _; exact add11 x
  · intro x _; rfl

theorem sum_s1 {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (hlam : lam ≠ 0) :
    ∑ x ∈ Dpts K, sg (trK k (lam / x)) = -1 - sg (trK k lam) := by
  have h1 : ∑ x ∈ Dpts K, sg (trK k (lam / x)) = ∑ y ∈ Dpts K, sg (trK k (lam * y)) := by
    refine Finset.sum_nbij' (fun x => x⁻¹) (fun x => x⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
      exact (mem_Dpts _).mpr ⟨inv_ne_zero a, fun h => b (inv_eq_one.mp h)⟩
    · intro x hx
      obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
      exact (mem_Dpts _).mpr ⟨inv_ne_zero a, fun h => b (inv_eq_one.mp h)⟩
    · intro x _; exact inv_inv x
    · intro x _; exact inv_inv x
    · intro x _; rw [div_eq_mul_inv]
  have h2 := lin_sum_zero hK hk lam hlam
  rw [univ_eq, Finset.sum_insert zero_notMem, Finset.sum_insert one_notMem, mul_zero, trK_zero, mul_one,
    sg_zero] at h2
  rw [h1]; linarith

omit [CharP K 2] [Fintype K] [DecidableEq K] in
theorem sum_expand (s : Finset K) (a b : K → ℤ) (e1 e2 : ℤ) :
    ∑ x ∈ s, (1 + e1 * a x) * (1 + e2 * b x) =
      s.card + e1 * ∑ x ∈ s, a x + e2 * ∑ x ∈ s, b x + e1 * e2 * ∑ x ∈ s, a x * b x := by
  have h : ∀ x, (1 + e1 * a x) * (1 + e2 * b x) = 1 + e1 * a x + e2 * b x + e1 * e2 * (a x * b x) :=
    fun x => by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp

/-- **The class sizes.** -/
theorem counts {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (hlam : lam ≠ 0) :
    4 * ((D01 k lam).card : ℤ) = (Fintype.card K : ℤ) - 2 - kap k lam ∧
    4 * ((D10 k lam).card : ℤ) = (Fintype.card K : ℤ) - 2 - kap k lam ∧
    4 * ((D00 k lam).card : ℤ) ≤ (Fintype.card K : ℤ) - 2 + kap k lam := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hn : ((Dpts K).card : ℤ) = (Fintype.card K : ℤ) - 2 := by
    have := Dpts_card (K := K)
    have h' : (((Dpts K).card + 2 : ℕ) : ℤ) = (Fintype.card K : ℤ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hP : kap k lam = ∑ x ∈ Dpts K, sg (trK k (lam / x)) * sg (trK k (lam / (x + 1))) := by
    unfold kap
    exact Finset.sum_congr rfl fun x _ => sg_add hK _ _
  have hS2 := sum_s2 k lam
  have hS1 := sum_s1 hK hk lam hlam
  have hsg := sg_cases (trK k lam)
  have c01 : 4 * ((D01 k lam).card : ℤ) =
      ∑ x ∈ Dpts K, (1 + 1 * sg (trK k (lam / x))) * (1 + (-1) * sg (trK k (lam / (x + 1)))) := by
    unfold D01
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
      simp [a, b, sg, h10]
  have c10 : 4 * ((D10 k lam).card : ℤ) =
      ∑ x ∈ Dpts K, (1 + (-1) * sg (trK k (lam / x))) * (1 + 1 * sg (trK k (lam / (x + 1)))) := by
    unfold D10
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
      simp [a, b, sg, h10]
  have c00 : 4 * ((D00 k lam).card : ℤ) =
      ∑ x ∈ Dpts K, (1 + 1 * sg (trK k (lam / x))) * (1 + 1 * sg (trK k (lam / (x + 1)))) := by
    unfold D00
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases trK_01 hK (lam / x) with a | a <;> rcases trK_01 hK (lam / (x + 1)) with b | b <;>
      simp [a, b, sg, h10]
  rw [sum_expand] at c01 c10 c00
  rw [← hP, hS2, hS1, hn] at c01 c10 c00
  refine ⟨by linarith, by linarith, ?_⟩
  rcases hsg with h | h <;> rw [h] at c00 <;> linarith

/-- The points with `lam ≠ 0`. -/
def Lam (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K := (Finset.univ : Finset K).erase 0

omit [CharP K 2] in
theorem Lam_card : ((Lam K).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
  unfold Lam
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have : 1 ≤ Fintype.card K := Fintype.card_pos
  push_cast [Nat.cast_sub this]
  ring

theorem nzsum {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (μ : K) (hμ : μ ≠ 0) :
    ∑ lam ∈ Lam K, sg (trK k (lam * μ)) = -1 := by
  have h := lin_sum_zero hK hk μ hμ
  have h2 : ∑ lam ∈ Lam K, sg (trK k (μ * lam)) =
      ∑ lam : K, sg (trK k (μ * lam)) - sg (trK k (μ * 0)) :=
    Finset.sum_erase_eq_sub (Finset.mem_univ 0)
  rw [h, mul_zero, trK_zero, sg_zero] at h2
  rw [← h2.trans (by norm_num : (0 : ℤ) - 1 = -1)]
  exact Finset.sum_congr rfl fun lam _ => by rw [mul_comm]

omit [CharP K 2] in
theorem zsum (k : ℕ) : ∑ lam ∈ Lam K, sg (trK k (lam * 0)) = (Fintype.card K : ℤ) - 1 := by
  simp only [mul_zero, trK_zero, sg_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Lam_card

theorem kap_eq (k : ℕ) (lam : K) :
    kap k lam = ∑ x ∈ Dpts K, sg (trK k (lam * (x⁻¹ + (x + 1)⁻¹))) := by
  unfold kap
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_add]

omit [Fintype K] [DecidableEq K] in
theorem w_ne (x : K) : x⁻¹ + (x + 1)⁻¹ ≠ 0 := by
  intro h
  have h' := inv_injective (CharTwo.add_eq_zero.mp h)
  exact ne_add_one x h'

/-- **First moment.** -/
theorem moment1 {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) :
    ∑ lam ∈ Lam K, kap k lam = -((Dpts K).card : ℤ) := by
  simp_rw [kap_eq]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => nzsum hK hk _ (w_ne x))]
  simp

/-- **Second moment, lower bound.** -/
theorem moment2 {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) :
    ((Dpts K).card : ℤ) * (2 * (Fintype.card K : ℤ) - (Dpts K).card) ≤ ∑ lam ∈ Lam K, kap k lam ^ 2 := by
  have hsq : ∀ lam : K, kap k lam ^ 2 = ∑ x ∈ Dpts K, ∑ x' ∈ Dpts K,
      sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹)))) := by
    intro lam
    rw [kap_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [mul_add lam (x⁻¹ + (x + 1)⁻¹) (x'⁻¹ + (x' + 1)⁻¹), sg_add hK]
  have hswap : ∑ lam ∈ Lam K, kap k lam ^ 2 = ∑ x ∈ Dpts K, ∑ x' ∈ Dpts K, ∑ lam ∈ Lam K,
      sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹)))) := by
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hg : ∀ μ : K, (-1 : ℤ) ≤ ∑ lam ∈ Lam K, sg (trK k (lam * μ)) := by
    intro μ
    by_cases hμ : μ = 0
    · rw [hμ, zsum]
      have : (1 : ℤ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
      linarith
    · rw [nzsum hK hk μ hμ]
  have hrow : ∀ x ∈ Dpts K, 2 * (Fintype.card K : ℤ) - (Dpts K).card ≤ ∑ x' ∈ Dpts K, ∑ lam ∈ Lam K,
      sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹)))) := by
    intro x hx
    obtain ⟨a, b⟩ := (mem_Dpts x).mp hx
    have hx1 : x + 1 ∈ Dpts K := (mem_Dpts _).mpr ⟨(ne1_iff x).mpr b, (ne0_iff x).mpr a⟩
    have hsub : ({x, x + 1} : Finset K) ⊆ Dpts K := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact hx
      · rw [Finset.mem_singleton.mp h]; exact hx1
    have h1 : ∑ x' ∈ ({x, x + 1} : Finset K), ((∑ lam ∈ Lam K,
        sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹))))) + 1) ≤
        ∑ x' ∈ Dpts K, ((∑ lam ∈ Lam K,
        sg (trK k (lam * ((x⁻¹ + (x + 1)⁻¹) + (x'⁻¹ + (x' + 1)⁻¹))))) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => by linarith [hg ((x⁻¹ + (x + 1)⁻¹) + (y⁻¹ + (y + 1)⁻¹))])
    rw [Finset.sum_pair (ne_add_one x)] at h1
    have e1 : (x⁻¹ + (x + 1)⁻¹) + (x⁻¹ + (x + 1)⁻¹) = 0 := CharTwo.add_self_eq_zero _
    have e2 : (x⁻¹ + (x + 1)⁻¹) + ((x + 1)⁻¹ + (x + 1 + 1)⁻¹) = 0 := by
      rw [add11, add_comm (x + 1)⁻¹ x⁻¹]; exact CharTwo.add_self_eq_zero _
    rw [e1, e2, zsum] at h1
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  rw [hswap]
  calc ((Dpts K).card : ℤ) * (2 * (Fintype.card K : ℤ) - (Dpts K).card)
      = ∑ _x ∈ Dpts K, (2 * (Fintype.card K : ℤ) - (Dpts K).card) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hrow

/-- **A good ratio exists.** -/
theorem exists_lam {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (hW : WeilAt K k) (w : ℕ)
    (hqw : Fintype.card K ≤ w * w) (hbig : 20 * w + 21 < Fintype.card K) :
    ∃ lam : K, lam ≠ 0 ∧ kap k lam ≤ -12 := by
  by_contra hno
  push Not at hno
  have hn : ((Dpts K).card : ℤ) = (Fintype.card K : ℤ) - 2 := by
    have := Dpts_card (K := K)
    have h' : (((Dpts K).card + 2 : ℕ) : ℤ) = (Fintype.card K : ℤ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hpt : ∀ lam ∈ Lam K, kap k lam ^ 2 ≤ (2 * (w : ℤ) + 1 - 11) * kap k lam + 11 * (2 * (w : ℤ) + 1) := by
    intro lam hl
    have hl0 : lam ≠ 0 := Finset.ne_of_mem_erase hl
    have h1 : -12 < kap k lam := hno lam hl0
    have h2 : |kap k lam| ≤ 2 * (w : ℤ) + 1 := two_poles k hW lam lam hl0 hl0 w hqw
    have h3 := (abs_le.mp h2).2
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ kap k lam + 11 by linarith) (show (0 : ℤ) ≤ 2 * (w : ℤ) + 1 - kap k lam by linarith)]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, moment1 hK hk, Finset.sum_const, nsmul_eq_mul, Lam_card, hn] at hsum
  have hm2 := moment2 hK hk
  rw [hn] at hm2
  have hq : (20 * (w : ℤ) + 21) < (Fintype.card K : ℤ) := by exact_mod_cast hbig
  have hw0 : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  nlinarith [mul_pos (show (0 : ℤ) < (Fintype.card K : ℤ) by linarith) (show (0 : ℤ) < (Fintype.card K : ℤ) - 20 * w - 21 by linarith)]

end SP300

/-!
# The vote test from one good ratio, and transfer between fields of the same size

`main_of_kap`: for any `k ≥ 1`, a ratio `lam ≠ 0` with `kap ≤ -11` and `0 ≤ q + 30 + 9 kap` gives the density
bound and the line bound. `exists_of_model`: such a ratio in one field with `2^k` elements gives one in every
field with `2^k` elements.
-/

namespace SP314

open SP282 SP300

section gen
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

theorem main_of_kap {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 1 ≤ k) (lam : K) (hl : lam ≠ 0)
    (h1 : kap k lam ≤ -11) (h2 : 0 ≤ (Fintype.card K : ℤ) + 30 + 9 * kap k lam) :
    (∀ S : Finset (K × K), (∀ z, z ∈ S → test k lam z.1 z.2) → 3 * S.card ≤ Fintype.card K ^ 2) ∧
      ∀ (a : K) (L : Finset K), (∀ x, test k lam x ((a ^ 2 + a) * x) → x ∈ L) →
        Fintype.card K < 2 * L.card := by
  obtain ⟨c01, c10, c00⟩ := counts hK hk lam hl
  have hq0 : (0 : ℤ) ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · intro S hS
    have d := dens_le hK hk lam S hS
    have dz : 4 * (S.card : ℤ) ≤ (Fintype.card K : ℤ) *
        ((D00 k lam).card + 2 * (D01 k lam).card + 2 * (D10 k lam).card) := by exact_mod_cast d
    have t1 : (Fintype.card K : ℤ) * (4 * ((D01 k lam).card : ℤ)) =
        (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 2 - kap k lam) := by rw [c01]
    have t2 : (Fintype.card K : ℤ) * (4 * ((D10 k lam).card : ℤ)) =
        (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 2 - kap k lam) := by rw [c10]
    have t0 : (Fintype.card K : ℤ) * (4 * ((D00 k lam).card : ℤ)) ≤
        (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 2 + kap k lam) := mul_le_mul_of_nonneg_left c00 hq0
    have t3 : 0 ≤ (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) + 30 + 9 * kap k lam) :=
      mul_nonneg hq0 h2
    have goal : 3 * (S.card : ℤ) ≤ (Fintype.card K : ℤ) ^ 2 := by nlinarith [dz, t1, t2, t0, t3]
    exact_mod_cast goal
  · intro a L hL
    have l := line_ge hK hk lam hl (a ^ 2 + a) (trK_art hK a) L hL
    have lz : (Fintype.card K : ℤ) + 4 * ((D01 k lam).card : ℤ) ≤ 4 * (L.card : ℤ) + 8 := by exact_mod_cast l
    have goal : (Fintype.card K : ℤ) < 2 * (L.card : ℤ) := by linarith
    exact_mod_cast goal

end gen

section transfer
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem trK_map (e : F ≃+* K) (k : ℕ) (z : F) : trK k (e z) = e (trK k z) := by
  unfold trK
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_pow e z _).symm

theorem sg_map (e : F ≃+* K) (z : F) : sg (e z) = sg z := by
  unfold sg
  by_cases h : z = 0
  · simp [h]
  · have : e z ≠ 0 := fun h' => h ((map_eq_zero_iff e e.injective).mp h')
    simp [h, this]

theorem kap_map (e : F ≃+* K) (k : ℕ) (lam : F) : kap k (e lam) = kap k lam := by
  unfold kap
  symm
  refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Dpts] at hx ⊢
    refine ⟨fun h => hx.1 ((map_eq_zero_iff e e.injective).mp h), fun h => hx.2 ?_⟩
    exact e.injective (by rw [h, map_one])
  · intro x _ y _ h
    exact e.injective h
  · intro y hy
    rw [mem_Dpts] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [mem_Dpts]
    refine ⟨fun h => hy.1 ?_, fun h => hy.2 ?_⟩
    · have := congrArg e h; simpa using this
    · have := congrArg e h; simpa using this
  · intro x _
    rw [← sg_map e, ← trK_map e]
    congr 2
    simp [map_add, map_div₀]

/-- A good ratio in one field with `2^k` elements gives one in every field with `2^k` elements. -/
theorem exists_of_model {k : ℕ} (hF : Fintype.card F = 2 ^ k) (hK : Fintype.card K = 2 ^ k) (c : ℤ)
    (lam : F) (hl : lam ≠ 0) (hc : kap k lam = c) : ∃ lam' : K, lam' ≠ 0 ∧ kap k lam' = c := by
  have e : F ≃+* K := FiniteField.ringEquivOfCardEq (hF.trans hK.symm)
  exact ⟨e lam, fun h => hl ((map_eq_zero_iff e e.injective).mp h), by rw [kap_map, hc]⟩

end transfer

end SP314

/-!
# A model of the field with 512 elements

Elements: `none` (zero) and `some e` for `g^e`, `e : Fin 511`, where `g` is a root of the polynomial over
`F_2` with bit mask 0x211. Multiplication adds exponents; addition uses the table `1 + g^d = g^(Z d)`.
The associativity check is cut into 64 blocks of 8 values of `b`.
-/

namespace SP314.B9

/-- The table packed in base 512; digit 511 means "no value" (`1 + 1 = 0`). -/
def big : ℕ := 6917804757176340094963780891430910254204241286209638836479420366031733655705417142530748067269716486422515406849284146520709564544803441923963176071242937070662184448236063342470508213891334071377815373772248906159871497932295182566814806737052149434683431121114474449672542345253327539876002878041215886015657691564250832073923956723033715292223808573200593797971971623910590228689845361216993083392064900025861428467616738777505620029794638884495832553016416184829422414259005386780632652655170930059833520276565547883280987505395524358608820410249872124702237619468376145394889850957138170395161294130044293867948254216745803258432435191115665622039280841970683209998751358800760406521399259914424006534164704169746915288015504594076903291962346930380165993938265380957411573513088566386033944080369300365032490307007930920486346533856861444905554072026379616147511290364573971094407342595026589622959694798278698433427425770595758075354307203244701192556500518373335646543458572163216434060678576276004151616212795325353910141656292973739852572436708865828064876740332442946492517765894217344125729015026125213181110057096060111637549234149300189493265327376687441471860155301559894400234588583845340644142051038021758596399823649174526155259364234766394737266027950708612230626965143578579935732571467743016633814139502477904029683404368833881251317361862750841371048080852452863

def Z (d : Fin 511) : Option (Fin 511) :=
  if h : big / 512 ^ d.val % 512 < 511 then some ⟨big / 512 ^ d.val % 512, h⟩ else none

abbrev F : Type := Option (Fin 511)

def add : F → F → F
  | none, y => y
  | some i, none => some i
  | some i, some j => (Z (j - i)).map (i + ·)

def mul : F → F → F
  | some i, some j => some (i + j)
  | _, _ => none

def inv : F → F
  | some i => some (-i)
  | none => none

set_option maxRecDepth 100000 in
theorem comm0 : ∀ d : Fin 511, add (some 0) (some d) = add (some d) (some 0) := by decide +kernel

set_option maxRecDepth 100000 in
theorem add_self' : ∀ x : F, add x x = none := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk0 : ∀ b : Fin 511, b.val / 8 = 0 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk1 : ∀ b : Fin 511, b.val / 8 = 1 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk2 : ∀ b : Fin 511, b.val / 8 = 2 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk3 : ∀ b : Fin 511, b.val / 8 = 3 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk4 : ∀ b : Fin 511, b.val / 8 = 4 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk5 : ∀ b : Fin 511, b.val / 8 = 5 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk6 : ∀ b : Fin 511, b.val / 8 = 6 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk7 : ∀ b : Fin 511, b.val / 8 = 7 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk8 : ∀ b : Fin 511, b.val / 8 = 8 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk9 : ∀ b : Fin 511, b.val / 8 = 9 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk10 : ∀ b : Fin 511, b.val / 8 = 10 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk11 : ∀ b : Fin 511, b.val / 8 = 11 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk12 : ∀ b : Fin 511, b.val / 8 = 12 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk13 : ∀ b : Fin 511, b.val / 8 = 13 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk14 : ∀ b : Fin 511, b.val / 8 = 14 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk15 : ∀ b : Fin 511, b.val / 8 = 15 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk16 : ∀ b : Fin 511, b.val / 8 = 16 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk17 : ∀ b : Fin 511, b.val / 8 = 17 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk18 : ∀ b : Fin 511, b.val / 8 = 18 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk19 : ∀ b : Fin 511, b.val / 8 = 19 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk20 : ∀ b : Fin 511, b.val / 8 = 20 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk21 : ∀ b : Fin 511, b.val / 8 = 21 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk22 : ∀ b : Fin 511, b.val / 8 = 22 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk23 : ∀ b : Fin 511, b.val / 8 = 23 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk24 : ∀ b : Fin 511, b.val / 8 = 24 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk25 : ∀ b : Fin 511, b.val / 8 = 25 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk26 : ∀ b : Fin 511, b.val / 8 = 26 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk27 : ∀ b : Fin 511, b.val / 8 = 27 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk28 : ∀ b : Fin 511, b.val / 8 = 28 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk29 : ∀ b : Fin 511, b.val / 8 = 29 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk30 : ∀ b : Fin 511, b.val / 8 = 30 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk31 : ∀ b : Fin 511, b.val / 8 = 31 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk32 : ∀ b : Fin 511, b.val / 8 = 32 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk33 : ∀ b : Fin 511, b.val / 8 = 33 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk34 : ∀ b : Fin 511, b.val / 8 = 34 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk35 : ∀ b : Fin 511, b.val / 8 = 35 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk36 : ∀ b : Fin 511, b.val / 8 = 36 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk37 : ∀ b : Fin 511, b.val / 8 = 37 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk38 : ∀ b : Fin 511, b.val / 8 = 38 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk39 : ∀ b : Fin 511, b.val / 8 = 39 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk40 : ∀ b : Fin 511, b.val / 8 = 40 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk41 : ∀ b : Fin 511, b.val / 8 = 41 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk42 : ∀ b : Fin 511, b.val / 8 = 42 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk43 : ∀ b : Fin 511, b.val / 8 = 43 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk44 : ∀ b : Fin 511, b.val / 8 = 44 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk45 : ∀ b : Fin 511, b.val / 8 = 45 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk46 : ∀ b : Fin 511, b.val / 8 = 46 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk47 : ∀ b : Fin 511, b.val / 8 = 47 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk48 : ∀ b : Fin 511, b.val / 8 = 48 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk49 : ∀ b : Fin 511, b.val / 8 = 49 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk50 : ∀ b : Fin 511, b.val / 8 = 50 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk51 : ∀ b : Fin 511, b.val / 8 = 51 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk52 : ∀ b : Fin 511, b.val / 8 = 52 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk53 : ∀ b : Fin 511, b.val / 8 = 53 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk54 : ∀ b : Fin 511, b.val / 8 = 54 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk55 : ∀ b : Fin 511, b.val / 8 = 55 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk56 : ∀ b : Fin 511, b.val / 8 = 56 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk57 : ∀ b : Fin 511, b.val / 8 = 57 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk58 : ∀ b : Fin 511, b.val / 8 = 58 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk59 : ∀ b : Fin 511, b.val / 8 = 59 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk60 : ∀ b : Fin 511, b.val / 8 = 60 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk61 : ∀ b : Fin 511, b.val / 8 = 61 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk62 : ∀ b : Fin 511, b.val / 8 = 62 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk63 : ∀ b : Fin 511, b.val / 8 = 63 → ∀ c : Fin 511,
    add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by decide +kernel

theorem assoc0 (b c : Fin 511) : add (add (some 0) (some b)) (some c) = add (some 0) (add (some b) (some c)) := by
  have h : b.val / 8 < 64 := by have := b.isLt; omega
  interval_cases hq : b.val / 8
  · exact blk0 b hq c
  · exact blk1 b hq c
  · exact blk2 b hq c
  · exact blk3 b hq c
  · exact blk4 b hq c
  · exact blk5 b hq c
  · exact blk6 b hq c
  · exact blk7 b hq c
  · exact blk8 b hq c
  · exact blk9 b hq c
  · exact blk10 b hq c
  · exact blk11 b hq c
  · exact blk12 b hq c
  · exact blk13 b hq c
  · exact blk14 b hq c
  · exact blk15 b hq c
  · exact blk16 b hq c
  · exact blk17 b hq c
  · exact blk18 b hq c
  · exact blk19 b hq c
  · exact blk20 b hq c
  · exact blk21 b hq c
  · exact blk22 b hq c
  · exact blk23 b hq c
  · exact blk24 b hq c
  · exact blk25 b hq c
  · exact blk26 b hq c
  · exact blk27 b hq c
  · exact blk28 b hq c
  · exact blk29 b hq c
  · exact blk30 b hq c
  · exact blk31 b hq c
  · exact blk32 b hq c
  · exact blk33 b hq c
  · exact blk34 b hq c
  · exact blk35 b hq c
  · exact blk36 b hq c
  · exact blk37 b hq c
  · exact blk38 b hq c
  · exact blk39 b hq c
  · exact blk40 b hq c
  · exact blk41 b hq c
  · exact blk42 b hq c
  · exact blk43 b hq c
  · exact blk44 b hq c
  · exact blk45 b hq c
  · exact blk46 b hq c
  · exact blk47 b hq c
  · exact blk48 b hq c
  · exact blk49 b hq c
  · exact blk50 b hq c
  · exact blk51 b hq c
  · exact blk52 b hq c
  · exact blk53 b hq c
  · exact blk54 b hq c
  · exact blk55 b hq c
  · exact blk56 b hq c
  · exact blk57 b hq c
  · exact blk58 b hq c
  · exact blk59 b hq c
  · exact blk60 b hq c
  · exact blk61 b hq c
  · exact blk62 b hq c
  · exact blk63 b hq c

theorem add_none (x : F) : add x none = x := by cases x <;> rfl

theorem mul_none (x : F) : mul x none = none := by cases x <;> rfl

theorem scale (a : Fin 511) (x y : F) : mul (some a) (add x y) = add (mul (some a) x) (mul (some a) y) := by
  cases x with
  | none => rfl
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      show mul (some a) ((Z (j - i)).map (i + ·)) = (Z ((a + j) - (a + i))).map ((a + i) + ·)
      rw [add_sub_add_left_eq_sub]
      cases Z (j - i) with
      | none => rfl
      | some z => show some (a + (i + z)) = some (a + i + z); rw [add_assoc]

theorem add_comm' (x y : F) : add x y = add y x := by
  cases x with
  | none => exact (add_none y).symm
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      have e1 : add (some i) (some j) = mul (some i) (add (some 0) (some (j - i))) := by
        rw [scale]
        show _ = add (some (i + 0)) (some (i + (j - i)))
        rw [add_zero, add_sub_cancel]
      have e2 : add (some j) (some i) = mul (some i) (add (some (j - i)) (some 0)) := by
        rw [scale]
        show _ = add (some (i + (j - i))) (some (i + 0))
        rw [add_zero, add_sub_cancel]
      rw [e1, e2, comm0]

theorem add_assoc' (x y z : F) : add (add x y) z = add x (add y z) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none => rw [add_none, add_none]
      | some c =>
        have e1 : add (add (some a) (some b)) (some c) =
            mul (some a) (add (add (some 0) (some (b - a))) (some (c - a))) := by
          rw [scale, scale]
          show _ = add (add (some (a + 0)) (some (a + (b - a)))) (some (a + (c - a)))
          rw [add_zero, add_sub_cancel, add_sub_cancel]
        have e2 : add (some a) (add (some b) (some c)) =
            mul (some a) (add (some 0) (add (some (b - a)) (some (c - a)))) := by
          rw [scale, scale]
          show _ = add (some (a + 0)) (add (some (a + (b - a))) (some (a + (c - a))))
          rw [add_zero, add_sub_cancel, add_sub_cancel]
        rw [e1, e2, assoc0]

theorem mul_comm' (x y : F) : mul x y = mul y x := by
  cases x <;> cases y <;> try rfl
  rename_i i j
  show some (i + j) = some (j + i)
  rw [add_comm]

theorem mul_assoc' (x y z : F) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  rename_i i j l
  show some (i + j + l) = some (i + (j + l))
  rw [add_assoc]

theorem left_distrib' (x y z : F) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with
  | none => rfl
  | some a => exact scale a y z

instance : Zero F := ⟨none⟩
instance : Add F := ⟨add⟩
instance : Neg F := ⟨id⟩

instance : Field F where
  add := add
  add_assoc := add_assoc'
  zero := none
  zero_add := fun _ => rfl
  add_zero := add_none
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg := id
  neg_add_cancel := add_self'
  add_comm := add_comm'
  mul := mul
  left_distrib := left_distrib'
  right_distrib := fun x y z => by
    show mul (add x y) z = add (mul x z) (mul y z)
    rw [mul_comm', left_distrib', mul_comm' z x, mul_comm' z y]
  zero_mul := fun _ => rfl
  mul_zero := mul_none
  mul_assoc := mul_assoc'
  one := some 0
  one_mul := fun x => by
    cases x with
    | none => rfl
    | some i => show some (0 + i) = some i; rw [zero_add]
  mul_one := fun x => by
    cases x with
    | none => rfl
    | some i => show some (i + 0) = some i; rw [add_zero]
  mul_comm := mul_comm'
  inv := inv
  exists_pair_ne := ⟨none, some 0, by decide⟩
  mul_inv_cancel := fun x hx => by
    cases x with
    | none => exact absurd rfl hx
    | some i => show some (i + -i) = some 0; rw [add_neg_cancel]
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

theorem card_F : Fintype.card F = 2 ^ 9 := by
  rw [Fintype.card_option, Fintype.card_fin]; norm_num

theorem two_eq_zero : (2 : F) = 0 := by
  rw [← one_add_one_eq_two]
  exact add_self' (some 0)

instance : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two_eq_zero

end SP314.B9

/-!
# The vote test for `k = 9`

The sum `kap` is evaluated term by term against a packed sign table, in 16 blocks of 32 terms.
-/

namespace SP314

open SP282 SP300

/-- The ratio. -/
def lamB : B9.F := some 3

/-- One term of `kap`, at `x = g^i`. -/
def gB (i : Fin 511) : ℤ := sg (trK 9 (lamB / (some i : B9.F) + lamB / ((some i : B9.F) + 1)))

/-- The signs packed into one number: bit `i` is set iff the term at `g^i` is `-1`. -/
def sgnB : ℕ := 2672317217585442702314774388245918673107302372913711260989605275525729257815939187501689330133731503504334123121608809969565100374685561530447147240185856

def GB (i : Fin 511) : ℤ := if sgnB / 2 ^ i.val % 2 = 0 then 1 else -1

set_option maxRecDepth 100000 in
theorem kblk0 : ∀ i : Fin 511, i.val / 32 = 0 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk1 : ∀ i : Fin 511, i.val / 32 = 1 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk2 : ∀ i : Fin 511, i.val / 32 = 2 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk3 : ∀ i : Fin 511, i.val / 32 = 3 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk4 : ∀ i : Fin 511, i.val / 32 = 4 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk5 : ∀ i : Fin 511, i.val / 32 = 5 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk6 : ∀ i : Fin 511, i.val / 32 = 6 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk7 : ∀ i : Fin 511, i.val / 32 = 7 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk8 : ∀ i : Fin 511, i.val / 32 = 8 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk9 : ∀ i : Fin 511, i.val / 32 = 9 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk10 : ∀ i : Fin 511, i.val / 32 = 10 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk11 : ∀ i : Fin 511, i.val / 32 = 11 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk12 : ∀ i : Fin 511, i.val / 32 = 12 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk13 : ∀ i : Fin 511, i.val / 32 = 13 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk14 : ∀ i : Fin 511, i.val / 32 = 14 → gB i = GB i := by decide +kernel

set_option maxRecDepth 100000 in
theorem kblk15 : ∀ i : Fin 511, i.val / 32 = 15 → gB i = GB i := by decide +kernel

theorem gB_eq (i : Fin 511) : gB i = GB i := by
  have h : i.val / 32 < 16 := by have := i.isLt; omega
  interval_cases hq : i.val / 32
  · exact kblk0 i hq
  · exact kblk1 i hq
  · exact kblk2 i hq
  · exact kblk3 i hq
  · exact kblk4 i hq
  · exact kblk5 i hq
  · exact kblk6 i hq
  · exact kblk7 i hq
  · exact kblk8 i hq
  · exact kblk9 i hq
  · exact kblk10 i hq
  · exact kblk11 i hq
  · exact kblk12 i hq
  · exact kblk13 i hq
  · exact kblk14 i hq
  · exact kblk15 i hq

set_option maxRecDepth 100000 in
theorem sumGB : (∑ i : Fin 511, if i = 0 then (0 : ℤ) else GB i) = -34 := by decide +kernel

theorem kapB : kap 9 lamB = -34 := by
  rw [← sumGB]
  unfold kap Dpts
  rw [Finset.sum_filter, Fintype.sum_option]
  have h0 : (if ((none : B9.F) ≠ 0 ∧ (none : B9.F) ≠ 1) then
      sg (trK 9 (lamB / (none : B9.F) + lamB / ((none : B9.F) + 1))) else 0) = 0 :=
    if_neg (fun h => h.1 rfl)
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    exact if_neg (fun h => h.2 rfl)
  · rw [if_neg hi]
    have hc : ((some i : B9.F) ≠ 0 ∧ (some i : B9.F) ≠ 1) :=
      ⟨fun h => Option.some_ne_none i h, fun h => hi (Option.some.inj h)⟩
    rw [if_pos hc]
    exact gB_eq i

end SP314

open SP300 SP282 SP314 in
/-- **Card 6be784f8be1c at `k = 9`.** For every field `K` with `2^9` elements there is a ratio `lam ≠ 0` for
which the plain vote test with `h = 1`, `d = lam` is invariant under `x + h` and `v + d`, accepts at most a third
of all pairs, and accepts more than half of the points of every line `v = (a^2 + a) x`. -/
theorem SP314.vote_test_9 :
    open Finset Classical in
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k → k = 9 →
  ∃ lam : K, lam ≠ 0 ∧
  (let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  let h : K := 1
  let d : K := lam
  let vote := fun (s v : K) => if tr (v/s) = 0 then (1 : ℕ) else 0
  let test := fun (x v : K) => x ≠ 0 ∧ x ≠ h ∧
    3 ≤ vote x v + vote x (v+d) + vote (x+h) v + vote (x+h) (v+d)
  (∀ x v, (test (x+h) v ↔ test x v) ∧ (test x (v+d) ↔ test x v)) ∧
  3 * (univ.filter fun z : K × K => test z.1 z.2).card ≤ q^2 ∧
  ∀ a : K, q < 2 * (univ.filter fun x : K => test x ((a^2+a)*x)).card) := by
  intro K _ _ _ _ k hK hk
  subst hk
  obtain ⟨lam, hl, hκ⟩ := exists_of_model B9.card_F hK (-34) lamB (by decide) kapB
  have hq : (Fintype.card K : ℤ) = 512 := by rw [hK]; norm_num
  obtain ⟨hd, hline⟩ := main_of_kap hK (by norm_num) lam hl (by rw [hκ]; norm_num) (by rw [hκ, hq]; norm_num)
  refine ⟨lam, hl, ?_⟩
  intro q tr h d vote' test'
  refine ⟨fun x v => ⟨test_shift_x 9 lam x v, test_shift_v 9 lam x v⟩, ?_, ?_⟩
  · exact hd _ (fun z hz => (Finset.mem_filter.mp hz).2)
  · intro a
    exact hline a _ (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
