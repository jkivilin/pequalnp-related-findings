import Mathlib

/-
  pathfinding/sp383/lean/CookMertzCore.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_3cb3d6e0.
-/

/-!
# The algebraic core of the Cook-Mertz tree evaluation algorithm

Statements from Cook and Mertz, "Tree Evaluation is in Space O(log n log log n)" (SICOMP version):
Proposition 3.3, Corollary 3.4, Lemma 4.3 and Lemma 4.4, and the clean-computation notions of
Definitions 2.3 and 2.4. Sums over `j = 1, ..., m` in the paper are sums over `Finset.range m`
here, which is the same set of powers because `ω ^ m = 1`.
-/

namespace SP383

open Finset Polynomial

variable {K : Type*} [Field K]

/-- Proposition 3.3: the powers of a primitive `m`-th root of unity, raised to `b` with
`0 < b < m`, sum to zero. -/
theorem sum_pow_mul_eq_zero {ω : K} {m b : ℕ} (hω : IsPrimitiveRoot ω m) (hb0 : 0 < b)
    (hbm : b < m) : ∑ j ∈ range m, ω ^ (j * b) = 0 := by
  have hne : ω ^ b ≠ 1 := hω.pow_ne_one_of_pos_of_lt hb0.ne' hbm
  have h1 : (ω ^ b) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hg := geom_sum_mul (ω ^ b) m
  rw [h1, sub_self] at hg
  have hs : ∑ j ∈ range m, (ω ^ b) ^ j = 0 := by
    rcases mul_eq_zero.mp hg with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hne
  calc ∑ j ∈ range m, ω ^ (j * b) = ∑ j ∈ range m, (ω ^ b) ^ j := by
        refine sum_congr rfl fun j _ => ?_
        rw [← pow_mul, mul_comm]
    _ = 0 := hs

/-- The paper sums over `j = 1, ..., m`; that is the same sum as over `j = 0, ..., m - 1`,
because `ω ^ (m * b) = 1`. -/
theorem sum_shift {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (b : ℕ) :
    ∑ j ∈ range m, ω ^ ((j + 1) * b) = ∑ j ∈ range m, ω ^ (j * b) := by
  have h1 := sum_range_succ (fun j => ω ^ (j * b)) m
  have h2 := sum_range_succ' (fun j => ω ^ (j * b)) m
  have hm : ω ^ (m * b) = 1 := by rw [pow_mul, hω.pow_eq_one, one_pow]
  simp only [zero_mul, pow_zero] at h2
  rw [h1, hm] at h2
  exact (add_right_cancel h2).symm

/-- The same sum for every `b < m`: it is `m` when `b = 0` and `0` otherwise. -/
theorem sum_pow_mul {ω : K} {m b : ℕ} (hω : IsPrimitiveRoot ω m) (hbm : b < m) :
    ∑ j ∈ range m, ω ^ (j * b) = if b = 0 then (m : K) else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp
  · simp only [hb, ite_false]
    exact sum_pow_mul_eq_zero hω (Nat.pos_of_ne_zero hb) hbm

/-- Corollary 3.4: in a finite field with `m = |K| - 1`, the sum is `-1` when `b = 0` and `0`
otherwise. -/
theorem sum_pow_mul_finite [Fintype K] {ω : K} {b : ℕ}
    (hω : IsPrimitiveRoot ω (Fintype.card K - 1)) (hbm : b < Fintype.card K - 1) :
    ∑ j ∈ range (Fintype.card K - 1), ω ^ (j * b) = if b = 0 then (-1 : K) else 0 := by
  rw [sum_pow_mul hω hbm]
  by_cases hb : b = 0
  · subst hb
    simp only [ite_true]
    have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_card_eq_zero]
    simp
  · simp [hb]

/-- The univariate form behind Lemmas 4.3 and 4.4: if `p` has degree below `m`, the values of
`p` at the powers of a primitive `m`-th root of unity sum to `m` times the constant term. -/
theorem sum_eval_pow {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (p : K[X])
    (hp : p.natDegree < m) : ∑ j ∈ range m, p.eval (ω ^ j) = (m : K) * p.eval 0 := by
  have hexp : ∀ j, p.eval (ω ^ j) = ∑ k ∈ range (p.natDegree + 1), p.coeff k * ω ^ (j * k) := by
    intro j
    rw [eval_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [← pow_mul]
  simp_rw [hexp]
  rw [sum_comm]
  have hk : ∀ k ∈ range (p.natDegree + 1),
      ∑ j ∈ range m, p.coeff k * ω ^ (j * k) = if k = 0 then (m : K) * p.coeff 0 else 0 := by
    intro k hk
    have hkm : k < m := lt_of_lt_of_le (mem_range.mp hk) hp
    rw [← mul_sum, sum_pow_mul hω hkm]
    by_cases h0 : k = 0
    · subst h0
      simp [mul_comm]
    · simp [h0]
  rw [sum_congr rfl hk, sum_ite_eq' (range (p.natDegree + 1)) 0]
  simp [coeff_zero_eq_eval_zero]

/-- Lemma 4.4, univariate, in a finite field with `m = |K| - 1`: minus the sum of the values
equals the value at zero. -/
theorem neg_sum_eval_pow_finite [Fintype K] {ω : K}
    (hω : IsPrimitiveRoot ω (Fintype.card K - 1)) (p : K[X])
    (hp : p.natDegree < Fintype.card K - 1) :
    -∑ j ∈ range (Fintype.card K - 1), p.eval (ω ^ j) = p.eval 0 := by
  rw [sum_eval_pow hω p hp]
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Nat.cast_sub hpos, Nat.cast_card_eq_zero]
  simp

/-- Lemma 4.4: for a polynomial `q` in `n` variables of total degree below `m = |K| - 1`,
`- ∑ j, q (ω ^ j • τ + x) = q x`. -/
theorem lemma_4_4 [Fintype K] {n : ℕ} {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card K - 1))
    (q : MvPolynomial (Fin n) K) (hq : q.totalDegree < Fintype.card K - 1) (τ x : Fin n → K) :
    -∑ j ∈ range (Fintype.card K - 1), MvPolynomial.eval (fun i => ω ^ j * τ i + x i) q
      = MvPolynomial.eval x q := by
  let f : Fin n → K[X] := fun i => C (τ i) * X + C (x i)
  let p : K[X] := MvPolynomial.aeval f q
  have hdeg : p.natDegree < Fintype.card K - 1 := by
    have h := MvPolynomial.aeval_natDegree_le q (le_refl _) f (n := 1) (fun i => by
      simp only [f]
      exact natDegree_linear_le)
    rw [mul_one] at h
    exact lt_of_le_of_lt h hq
  have hev : ∀ c : K, p.eval c = MvPolynomial.eval (fun i => c * τ i + x i) q := by
    intro c
    have : (Polynomial.evalRingHom c).comp (MvPolynomial.aeval f).toRingHom
        = MvPolynomial.eval (fun i => c * τ i + x i) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.eval_C, coe_evalRingHom,
          Polynomial.algebraMap_eq, eval_C]
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.eval_X, coe_evalRingHom, f,
          eval_add, eval_mul, eval_C, eval_X]
        ring
    have h2 := congrArg (fun g : MvPolynomial (Fin n) K →+* K => g q) this
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_evalRingHom] at h2
    exact h2
  have := neg_sum_eval_pow_finite hω p hdeg
  simp_rw [hev] at this
  simpa using this

/-- Lemma 4.3: for `d < m = |K| - 1`, `∑ j ∏ i, (ω ^ j * τ i + x i) = - ∏ i, x i`. -/
theorem lemma_4_3 [Fintype K] {d : ℕ} {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card K - 1))
    (hd : d < Fintype.card K - 1) (τ x : Fin d → K) :
    ∑ j ∈ range (Fintype.card K - 1), ∏ i, (ω ^ j * τ i + x i) = -∏ i, x i := by
  let p : K[X] := ∏ i : Fin d, (C (τ i) * X + C (x i))
  have hdeg : p.natDegree < Fintype.card K - 1 := by
    have h : p.natDegree ≤ ∑ i : Fin d, (C (τ i) * X + C (x i)).natDegree :=
      natDegree_prod_le _ _
    have h1 : ∀ i : Fin d, (C (τ i) * X + C (x i)).natDegree ≤ 1 := fun i =>
      natDegree_linear_le
    have h2 : ∑ i : Fin d, (C (τ i) * X + C (x i)).natDegree ≤ d := by
      have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun i => (C (τ i) * X + C (x i)).natDegree) (g := fun _ => 1)
        (fun i _ => h1 i)
      simpa using h3
    exact lt_of_le_of_lt (h.trans h2) hd
  have hev : ∀ c : K, p.eval c = ∏ i, (c * τ i + x i) := by
    intro c
    simp only [p, eval_prod, eval_add, eval_mul, eval_C, eval_X]
    refine prod_congr rfl fun i _ => ?_
    ring
  have h := neg_sum_eval_pow_finite hω p hdeg
  simp_rw [hev] at h
  have h0 : ∏ i, ((0 : K) * τ i + x i) = ∏ i, x i := by
    refine prod_congr rfl fun i _ => ?_
    ring
  rw [h0] at h
  rw [← h, neg_neg]

/-! ## Clean computation (Definitions 2.3 and 2.4) -/

/-- A register program on `s` registers over a ring `R`, as a map of register contents. -/
abbrev Prog (R : Type*) (s : ℕ) := (Fin s → R) → (Fin s → R)

/-- `P` cleanly computes the value `v` into register `o`: started on any contents `τ` it adds
`v` to register `o` and leaves every other register as it was. This is the view for ONE fixed
input: `v` is the value `f x` at that input, and the condition determines `P` as a map, so it
is bookkeeping only; there is no quantifier over inputs, no program text, no space bound. -/
def CleanlyComputes {R : Type*} [Ring R] {s : ℕ} (P : Prog R s) (v : R) (o : Fin s) : Prop :=
  ∀ τ : Fin s → R, P τ = Function.update τ o (τ o + v)

/-- Negate register `o`. -/
def negReg {R : Type*} [Ring R] {s : ℕ} (o : Fin s) : Prog R s :=
  fun τ => Function.update τ o (-τ o)

/-- Definition 2.4's construction: negate, run `P`, negate again cleanly computes `-v`. -/
theorem cleanlyComputes_inverse {R : Type*} [Ring R] {s : ℕ} {P : Prog R s} {v : R} {o : Fin s}
    (h : CleanlyComputes P v o) : CleanlyComputes (negReg o ∘ P ∘ negReg o) (-v) o := by
  intro τ
  simp only [Function.comp, negReg, h (Function.update τ o (-τ o))]
  ext i
  by_cases hi : i = o
  · subst hi
    simp
    abel
  · simp [Function.update_of_ne hi]

/-- Running a clean program and then its inverse leaves every register unchanged. -/
theorem clean_then_inverse {R : Type*} [Ring R] {s : ℕ} {P Q : Prog R s} {v : R} {o : Fin s}
    (hP : CleanlyComputes P v o) (hQ : CleanlyComputes Q (-v) o) (τ : Fin s → R) :
    Q (P τ) = τ := by
  rw [hP τ, hQ]
  ext i
  by_cases hi : i = o
  · subst hi
    simp
  · simp [Function.update_of_ne hi]

/-- The other order: the inverse first, then the program. -/
theorem inverse_then_clean {R : Type*} [Ring R] {s : ℕ} {P Q : Prog R s} {v : R} {o : Fin s}
    (hP : CleanlyComputes P v o) (hQ : CleanlyComputes Q (-v) o) (τ : Fin s → R) :
    P (Q τ) = τ := by
  rw [hQ τ, hP]
  ext i
  by_cases hi : i = o
  · subst hi
    simp
  · simp [Function.update_of_ne hi]

end SP383

#print axioms SP383.sum_pow_mul_finite
#print axioms SP383.lemma_4_4
#print axioms SP383.lemma_4_3
#print axioms SP383.cleanlyComputes_inverse
#print axioms SP383.clean_then_inverse
#print axioms SP383.inverse_then_clean
#print axioms SP383.sum_shift

-- End of pathfinding/sp383/lean/CookMertzCore.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_3cb3d6e0
