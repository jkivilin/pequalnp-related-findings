import SP302.Top

/-
  weil-f2/sp302/Six.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_9e47a79d.
-/

/-!
# Hub task 972ad8f4b09a: the six-bit count from the general character-sum bound

For a nonzero mask the function `a0/x + a1/(x+1) + C(s)/P`, `s = x^2 + x`, `P = s^4 + s + 1`, is `A/B` with `B`
separable of degree at most 10, `A` coprime to `B` and of smaller degree. So every masked sum over the points with
`x ≠ 0, 1`, `P ≠ 0` is at most `18 w + 11` when `q ≤ w^2`, and `fourier_count` gives the count.
-/

namespace SP282

open Polynomial

/-! ### Every nonzero `C` of degree at most 3 over the prime field is coprime to `T^4 + T + 1` -/

theorem cop_1 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1) (T ^ 4 + T + 1) :=
  ⟨1, 0, by linear_combination (0) * h2⟩

theorem cop_2 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (T) (T ^ 4 + T + 1) :=
  ⟨1 + T ^ 3, 1, by linear_combination (T + T ^ 4) * h2⟩

theorem cop_3 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1 + T) (T ^ 4 + T + 1) :=
  ⟨T + T ^ 2 + T ^ 3, 1, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4) * h2⟩

theorem cop_4 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (T ^ 2) (T ^ 4 + T + 1) :=
  ⟨1 + T ^ 2 + T ^ 3, 1 + T, by linear_combination (T + T ^ 2 + T ^ 4 + T ^ 5) * h2⟩

theorem cop_5 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1 + T ^ 2) (T ^ 4 + T + 1) :=
  ⟨1 + T + T ^ 3, T, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 5) * h2⟩

theorem cop_6 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (T + T ^ 2) (T ^ 4 + T + 1) :=
  ⟨1 + T + T ^ 2, 1, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4) * h2⟩

theorem cop_7 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1 + T + T ^ 2) (T ^ 4 + T + 1) :=
  ⟨T + T ^ 2, 1, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4) * h2⟩

theorem cop_8 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (T ^ 3) (T ^ 4 + T + 1) :=
  ⟨1 + T + T ^ 2 + T ^ 3, 1 + T + T ^ 2, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4 + T ^ 5 + T ^ 6) * h2⟩

theorem cop_9 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1 + T ^ 3) (T ^ 4 + T + 1) :=
  ⟨T, 1, by linear_combination (T + T ^ 4) * h2⟩

theorem cop_10 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (T + T ^ 3) (T ^ 4 + T + 1) :=
  ⟨T ^ 2 + T ^ 3, 1 + T + T ^ 2, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4 + T ^ 5 + T ^ 6) * h2⟩

theorem cop_11 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1 + T + T ^ 3) (T ^ 4 + T + 1) :=
  ⟨1 + T ^ 2, T, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 5) * h2⟩

theorem cop_12 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (T ^ 2 + T ^ 3) (T ^ 4 + T + 1) :=
  ⟨T + T ^ 3, 1 + T + T ^ 2, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4 + T ^ 5 + T ^ 6) * h2⟩

theorem cop_13 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1 + T ^ 2 + T ^ 3) (T ^ 4 + T + 1) :=
  ⟨T ^ 2, 1 + T, by linear_combination (T + T ^ 2 + T ^ 4 + T ^ 5) * h2⟩

theorem cop_14 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (T + T ^ 2 + T ^ 3) (T ^ 4 + T + 1) :=
  ⟨1 + T, 1, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4) * h2⟩

theorem cop_15 {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) :
    IsCoprime (1 + T + T ^ 2 + T ^ 3) (T ^ 4 + T + 1) :=
  ⟨T ^ 3, 1 + T + T ^ 2, by linear_combination (T + T ^ 2 + T ^ 3 + T ^ 4 + T ^ 5 + T ^ 6) * h2⟩

theorem cop_all {R : Type*} [CommRing R] (T : R) (h2 : (2 : R) = 0) (e : Fin 4 → ZMod 2) (he : ¬ ∀ i, e i = 0) :
    IsCoprime (∑ i : Fin 4, if e i = 0 then 0 else T ^ (i : ℕ)) (T ^ 4 + T + 1) := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [Fin.sum_univ_four]
  rcases h01 (e 0) with ha | ha <;> rcases h01 (e 1) with hb | hb <;> rcases h01 (e 2) with hc | hc <;>
    rcases h01 (e 3) with hd | hd
  · exact absurd (fun i => by fin_cases i <;> assumption) he
  · simpa [ha, hb, hc, hd, h10] using cop_8 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_4 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_12 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_2 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_10 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_6 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_14 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_1 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_9 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_5 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_13 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_3 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_11 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_7 T h2
  · simpa [ha, hb, hc, hd, h10] using cop_15 T h2

/-! ### Fractions with a separable denominator -/

variable {K : Type*} [Field K]

/-- A fraction to which the general bound applies, or the zero fraction `0/1`. -/
def Gd (A B : K[X]) : Prop :=
  B.Separable ∧ IsCoprime A B ∧ B ≠ 0 ∧ ((A = 0 ∧ B = 1) ∨ A.natDegree < B.natDegree)

theorem Gd.zero_one : Gd (0 : K[X]) 1 :=
  ⟨separable_one, isCoprime_one_right, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩

theorem Gd.comb {A1 B1 A2 B2 : K[X]} (h1 : Gd A1 B1) (h2 : Gd A2 B2) (hc : IsCoprime B1 B2) :
    Gd (A1 * B2 + A2 * B1) (B1 * B2) := by
  obtain ⟨s1, c1, n1, d1⟩ := h1
  obtain ⟨s2, c2, n2, d2⟩ := h2
  refine ⟨s1.mul s2 hc, ?_, mul_ne_zero n1 n2, ?_⟩
  · apply IsCoprime.mul_right
    · obtain ⟨u, v, h⟩ := c1.mul_left hc.symm
      exact ⟨u, v - u * A2, by linear_combination h⟩
    · obtain ⟨u, v, h⟩ := c2.mul_left hc
      exact ⟨u, v - u * A1, by linear_combination h⟩
  · rcases d1 with ⟨rfl, rfl⟩ | d1
    · rcases d2 with ⟨rfl, rfl⟩ | d2
      · left; simp
      · right; simpa using d2
    · rcases d2 with ⟨rfl, rfl⟩ | d2
      · right; simpa using d1
      · right
        rw [natDegree_mul n1 n2]
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt natDegree_mul_le (by omega)
        · exact lt_of_le_of_lt natDegree_mul_le (by omega)

theorem comb_eval (A1 B1 A2 B2 : K[X]) (x : K) (h1 : B1.eval x ≠ 0) (h2 : B2.eval x ≠ 0) :
    (A1 * B2 + A2 * B1).eval x / (B1 * B2).eval x = A1.eval x / B1.eval x + A2.eval x / B2.eval x := by
  simp only [eval_add, eval_mul]
  field_simp

/-! ### The polynomials `s` and `P` -/

variable [CharP K 2]

/-- `s = X^2 + X`. -/
noncomputable def Sp (K : Type*) [Field K] : K[X] := X ^ 2 + X

/-- `P = s^4 + s + 1`. -/
noncomputable def Pp (K : Type*) [Field K] : K[X] := Sp K ^ 4 + Sp K + 1

omit [CharP K 2] in
theorem Sp_eval (x : K) : (Sp K).eval x = x ^ 2 + x := by simp [Sp]

omit [CharP K 2] in
theorem Pp_eval (x : K) : (Pp K).eval x = (x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1 := by simp [Pp, Sp]

omit [CharP K 2] in
theorem Sp_natDegree : (Sp K).natDegree = 2 := by
  unfold Sp
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; norm_num), natDegree_X_pow]

omit [CharP K 2] in
theorem Pp_natDegree : (Pp K).natDegree = 8 := by
  have h4 : (Sp K ^ 4).natDegree = 8 := by rw [natDegree_pow, Sp_natDegree]
  have hl : (Sp K + 1).natDegree < (Sp K ^ 4).natDegree := by
    rw [h4]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (by rw [Sp_natDegree, natDegree_one]; norm_num)
  unfold Pp
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hl, h4]

omit [CharP K 2] in
theorem Pp_ne_zero : Pp K ≠ 0 := by
  intro h
  have := Pp_natDegree (K := K)
  rw [h, natDegree_zero] at this
  omega

theorem two_poly : (2 : K[X]) = 0 := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [← C_ofNat, this, C_0]

theorem Pp_sep : (Pp K).Separable := by
  have h2 := two_poly (K := K)
  have hC2 : (C (2 : K) : K[X]) = 0 := by rw [CharTwo.two_eq_zero, C_0]
  have h4 : ((4 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 2 4).mpr (by norm_num)
  have hS : derivative (Sp K) = 1 := by
    unfold Sp
    rw [derivative_add, derivative_X_sq, derivative_X, hC2, zero_mul, zero_add]
  have hd : derivative (Pp K) = 1 := by
    unfold Pp
    rw [derivative_add, derivative_add, derivative_one, derivative_pow, hS, h4, C_0]
    simp
  rw [separable_def, hd]
  exact isCoprime_one_right

theorem cop_X_X1 : IsCoprime (X : K[X]) (X + 1) :=
  ⟨1, 1, by linear_combination X * two_poly (K := K)⟩

theorem cop_X_P : IsCoprime (X : K[X]) (Pp K) :=
  ⟨(X + 1) * ((X ^ 2 + X) ^ 3 + 1), 1, by
    unfold Pp Sp
    linear_combination ((X ^ 2 + X) ^ 4 + (X ^ 2 + X)) * two_poly (K := K)⟩

theorem cop_X1_P : IsCoprime (X + 1 : K[X]) (Pp K) :=
  ⟨X * ((X ^ 2 + X) ^ 3 + 1), 1, by
    unfold Pp Sp
    linear_combination ((X ^ 2 + X) ^ 4 + (X ^ 2 + X)) * two_poly (K := K)⟩

/-- The numerator over `P` for four mask bits. -/
noncomputable def Cc (K : Type*) [Field K] (e : Fin 4 → ZMod 2) : K[X] :=
  ∑ i : Fin 4, if e i = 0 then 0 else Sp K ^ (i : ℕ)

omit [CharP K 2] in
theorem Cc_natDegree (e : Fin 4 → ZMod 2) : (Cc K e).natDegree ≤ 6 := by
  unfold Cc
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  split_ifs
  · simp
  · refine natDegree_pow_le.trans ?_
    rw [Sp_natDegree]
    have := i.isLt
    omega

/-! ### The fraction of a mask -/

/-- The three partial fractions of a mask. -/
noncomputable def pr0 (K : Type*) [Field K] (c : Fin 6 → ZMod 2) : K[X] × K[X] := if c 0 = 0 then (0, 1) else (1, X)
noncomputable def pr1 (K : Type*) [Field K] (c : Fin 6 → ZMod 2) : K[X] × K[X] :=
  if c 1 = 0 then (0, 1) else (1, X + 1)
noncomputable def pr2 (K : Type*) [Field K] (c : Fin 6 → ZMod 2) : K[X] × K[X] :=
  if (∀ i : Fin 4, c (Fin.natAdd 2 i) = 0) then (0, 1) else (Cc K (fun i => c (Fin.natAdd 2 i)), Pp K)

omit [CharP K 2] in
theorem Gd_pr0 (c : Fin 6 → ZMod 2) : Gd (pr0 K c).1 (pr0 K c).2 := by
  unfold pr0
  split_ifs
  · exact Gd.zero_one
  · exact ⟨separable_X, isCoprime_one_left, X_ne_zero, Or.inr (by rw [natDegree_one, natDegree_X]; norm_num)⟩

omit [CharP K 2] in
theorem Gd_pr1 (c : Fin 6 → ZMod 2) : Gd (pr1 K c).1 (pr1 K c).2 := by
  unfold pr1
  split_ifs
  · exact Gd.zero_one
  · have hs : (X + 1 : K[X]).Separable := by simpa using separable_X_add_C (1 : K)
    have hn : (X + 1 : K[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : K)
    refine ⟨hs, isCoprime_one_left, ?_, Or.inr (by rw [natDegree_one, hn]; norm_num)⟩
    intro h
    have h' : (X + 1 : K[X]) = 0 := h
    rw [h', natDegree_zero] at hn
    omega

-- github.com/jkivilin/pequalnp-related-findings · weil-f2/sp302/Six.lean · wm__gh_jkivilin_9e47a79d_1
private theorem wm__gh_jkivilin_9e47a79d_1 : True := trivial

theorem Gd_pr2 (c : Fin 6 → ZMod 2) : Gd (pr2 K c).1 (pr2 K c).2 := by
  unfold pr2
  split_ifs with h
  · exact Gd.zero_one
  · exact ⟨Pp_sep, cop_all (Sp K) two_poly _ h, Pp_ne_zero,
      Or.inr (lt_of_le_of_lt (Cc_natDegree _) (by rw [Pp_natDegree]; norm_num))⟩

theorem cop_01 (c : Fin 6 → ZMod 2) : IsCoprime (pr0 K c).2 (pr1 K c).2 := by
  unfold pr0 pr1
  split_ifs
  · exact isCoprime_one_left
  · exact isCoprime_one_left
  · exact isCoprime_one_right
  · exact cop_X_X1

theorem cop_012 (c : Fin 6 → ZMod 2) : IsCoprime ((pr0 K c).2 * (pr1 K c).2) (pr2 K c).2 := by
  apply IsCoprime.mul_left
  · unfold pr0 pr2
    split_ifs
    · exact isCoprime_one_left
    · exact isCoprime_one_left
    · exact isCoprime_one_right
    · exact cop_X_P
  · unfold pr1 pr2
    split_ifs
    · exact isCoprime_one_left
    · exact isCoprime_one_left
    · exact isCoprime_one_right
    · exact cop_X1_P

/-- Numerator and denominator of a mask. -/
noncomputable def Am (K : Type*) [Field K] (c : Fin 6 → ZMod 2) : K[X] :=
  ((pr0 K c).1 * (pr1 K c).2 + (pr1 K c).1 * (pr0 K c).2) * (pr2 K c).2 + (pr2 K c).1 * ((pr0 K c).2 * (pr1 K c).2)
noncomputable def Bm (K : Type*) [Field K] (c : Fin 6 → ZMod 2) : K[X] := (pr0 K c).2 * (pr1 K c).2 * (pr2 K c).2

theorem Gd_mask (c : Fin 6 → ZMod 2) : Gd (Am K c) (Bm K c) :=
  ((Gd_pr0 c).comb (Gd_pr1 c) (cop_01 c)).comb (Gd_pr2 c) (cop_012 c)

omit [CharP K 2] in
theorem Bm_natDegree (c : Fin 6 → ZMod 2) :
    (Bm K c).natDegree = (pr0 K c).2.natDegree + (pr1 K c).2.natDegree + (pr2 K c).2.natDegree := by
  have n0 : (pr0 K c).2 ≠ 0 := (Gd_pr0 c).2.2.1
  have n1 : (pr1 K c).2 ≠ 0 := (Gd_pr1 c).2.2.1
  have n2 : (pr2 K c).2 ≠ 0 := by
    unfold pr2
    split_ifs
    · exact one_ne_zero
    · exact Pp_ne_zero
  unfold Bm
  rw [natDegree_mul (mul_ne_zero n0 n1) n2, natDegree_mul n0 n1]

omit [CharP K 2] in
theorem nd0 (c : Fin 6 → ZMod 2) : (pr0 K c).2.natDegree = if c 0 = 0 then 0 else 1 := by
  unfold pr0; split_ifs <;> simp

omit [CharP K 2] in
theorem nd1 (c : Fin 6 → ZMod 2) : (pr1 K c).2.natDegree = if c 1 = 0 then 0 else 1 := by
  unfold pr1
  split_ifs
  · simp
  · simpa using natDegree_X_add_C (1 : K)

omit [CharP K 2] in
theorem nd2 (c : Fin 6 → ZMod 2) :
    (pr2 K c).2.natDegree = if (∀ i : Fin 4, c (Fin.natAdd 2 i) = 0) then 0 else 8 := by
  unfold pr2
  split_ifs
  · simp
  · exact Pp_natDegree

theorem Bm_bounds (c : Fin 6 → ZMod 2) (hc : c ≠ 0) :
    (Am K c).natDegree < (Bm K c).natDegree ∧ (Bm K c).natDegree ≤ 10 := by
  have hB := Bm_natDegree (K := K) c
  rw [nd0, nd1, nd2] at hB
  have hpos : 0 < (Bm K c).natDegree := by
    by_contra hz
    apply hc
    have h0 : c 0 = 0 := by by_contra h; rw [if_neg h] at hB; omega
    have h1 : c 1 = 0 := by by_contra h; rw [if_neg h] at hB; omega
    have h2 : ∀ i : Fin 4, c (Fin.natAdd 2 i) = 0 := by by_contra h; rw [if_neg h] at hB; omega
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2 0
    · exact h2 1
    · exact h2 2
    · exact h2 3
  refine ⟨?_, ?_⟩
  · rcases (Gd_mask (K := K) c).2.2.2 with ⟨_, hb⟩ | h
    · rw [hb, natDegree_one] at hpos; omega
    · exact h
  · rw [hB]
    split_ifs <;> omega

/-! ### The six functions and the domain -/

variable [Fintype K] [DecidableEq K]

/-- `1/x`, `1/(x+1)`, `s^i/P` for `i < 4`. -/
def y6 (i : Fin 6) (x : K) : K :=
  if i.val = 0 then 1 / x else if i.val = 1 then 1 / (x + 1)
  else (x ^ 2 + x) ^ (i.val - 2) / ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1)

/-- The points away from the poles. -/
def D6 (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1 ∧ (x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1 ≠ 0

omit [CharP K 2] in
theorem D6_compl : (Finset.univ \ D6 K).card ≤ 10 := by
  have hsub : Finset.univ \ D6 K ⊆ ({0, 1} : Finset K) ∪ (Pp K).roots.toFinset := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hx2 : ¬(x ≠ 0 ∧ x ≠ 1 ∧ (x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1 ≠ 0) := by
      intro h; exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset,
      mem_roots Pp_ne_zero, IsRoot, Pp_eval]
    tauto
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
  have h2 : (Pp K).roots.toFinset.card ≤ 8 := by
    refine (Multiset.toFinset_card_le _).trans ?_
    rw [← Pp_natDegree (K := K)]
    exact card_roots' _
  omega

theorem mask_eval (c : Fin 6 → ZMod 2) (x : K) (hx : x ∈ D6 K) :
    (Bm K c).eval x ≠ 0 ∧
    (∑ i : Fin 6, if c i = 0 then 0 else y6 i x) = (Am K c).eval x / (Bm K c).eval x := by
  obtain ⟨hx0, hx1, hxP⟩ := (Finset.mem_filter.mp hx).2
  have hx1' : x + 1 ≠ 0 := by
    intro h; apply hx1
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination h - h2
  have b0 : (pr0 K c).2.eval x ≠ 0 := by unfold pr0; split_ifs <;> simpa
  have b1 : (pr1 K c).2.eval x ≠ 0 := by unfold pr1; split_ifs <;> simpa
  have b2 : (pr2 K c).2.eval x ≠ 0 := by
    unfold pr2
    split_ifs
    · simp
    · rw [Pp_eval]; exact hxP
  have e0 : (pr0 K c).1.eval x / (pr0 K c).2.eval x = if c 0 = 0 then 0 else 1 / x := by
    unfold pr0; split_ifs <;> simp
  have e1 : (pr1 K c).1.eval x / (pr1 K c).2.eval x = if c 1 = 0 then 0 else 1 / (x + 1) := by
    unfold pr1; split_ifs <;> simp
  have e2 : (pr2 K c).1.eval x / (pr2 K c).2.eval x = ∑ i : Fin 4, if c (Fin.natAdd 2 i) = 0 then 0 else
      (x ^ 2 + x) ^ (i : ℕ) / ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) + 1) := by
    unfold pr2
    split_ifs with h
    · simp [h]
    · simp only [Cc, eval_finsetSum, Pp_eval, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [Sp_eval]
  refine ⟨by unfold Bm; rw [eval_mul, eval_mul]; exact mul_ne_zero (mul_ne_zero b0 b1) b2, ?_⟩
  have b01 : ((pr0 K c).2 * (pr1 K c).2).eval x ≠ 0 := by rw [eval_mul]; exact mul_ne_zero b0 b1
  unfold Am Bm
  rw [comb_eval _ _ _ _ x b01 b2, comb_eval _ _ _ _ x b0 b1, e0, e1, e2, Fin.sum_univ_six, Fin.sum_univ_four]
  have r0 : Fin.natAdd 2 (0 : Fin 4) = (2 : Fin 6) := rfl
  have r1 : Fin.natAdd 2 (1 : Fin 4) = (3 : Fin 6) := rfl
  have r2 : Fin.natAdd 2 (2 : Fin 4) = (4 : Fin 6) := rfl
  have r3 : Fin.natAdd 2 (3 : Fin 4) = (5 : Fin 6) := rfl
  rw [r0, r1, r2, r3]
  simp [y6]
  ring

/-- **Every nonzero masked sum is small.** -/
theorem six_mask (k : ℕ) (hW : WeilAt K k) (w : ℕ) (hqw : Fintype.card K ≤ w * w) (c : Fin 6 → ZMod 2)
    (hc : c ≠ 0) : |Smask (k := k) (D6 K) y6 c| ≤ 18 * (w : ℤ) + 11 := by
  obtain ⟨hsep, hcop, -, -⟩ := Gd_mask (K := K) c
  obtain ⟨hdeg, h10⟩ := Bm_bounds (K := K) c hc
  have h := hW (Am K c) (Bm K c) hsep hcop hdeg
  have hsqrt : Real.sqrt ((Fintype.card K : ℕ) : ℝ) ≤ (w : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg w)]
    have : ((Fintype.card K : ℕ) : ℝ) ≤ ((w * w : ℕ) : ℝ) := by exact_mod_cast hqw
    rw [sq]; push_cast at this; exact this
  have hd1 : (1 : ℝ) ≤ ((Bm K c).natDegree : ℝ) := by exact_mod_cast (by omega : 1 ≤ (Bm K c).natDegree)
  have hd10 : ((Bm K c).natDegree : ℝ) ≤ 10 := by exact_mod_cast h10
  have hreal : (2 * ((Bm K c).natDegree : ℝ) - 2) * Real.sqrt ((Fintype.card K : ℕ) : ℝ) + 1 ≤ 18 * (w : ℝ) + 1 := by
    have hs0 := Real.sqrt_nonneg ((Fintype.card K : ℕ) : ℝ)
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    nlinarith [mul_le_mul (by linarith : 2 * ((Bm K c).natDegree : ℝ) - 2 ≤ 18) hsqrt hs0 (by norm_num)]
  have hint : |∑ x ∈ Finset.univ.filter (fun x : K => (Bm K c).eval x ≠ 0),
      (if trK k ((Am K c).eval x / (Bm K c).eval x) = 0 then (1 : ℤ) else -1)| ≤ 18 * (w : ℤ) + 1 := by
    have := h.trans hreal
    exact_mod_cast this
  have hsub : D6 K ⊆ Finset.univ.filter (fun x : K => (Bm K c).eval x ≠ 0) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mask_eval c x hx).1⟩
  have hsplit := Finset.sum_sdiff (f := fun x : K =>
    (if trK k ((Am K c).eval x / (Bm K c).eval x) = 0 then (1 : ℤ) else -1)) hsub
  have hrest : |∑ x ∈ Finset.univ.filter (fun x : K => (Bm K c).eval x ≠ 0) \ D6 K,
      (if trK k ((Am K c).eval x / (Bm K c).eval x) = 0 then (1 : ℤ) else -1)| ≤ 10 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ x ∈ Finset.univ.filter (fun x : K => (Bm K c).eval x ≠ 0) \ D6 K,
        |(if trK k ((Am K c).eval x / (Bm K c).eval x) = 0 then (1 : ℤ) else -1)| ≤ 1 := by
      intro x _; split_ifs <;> simp
    refine (Finset.sum_le_sum h1).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter (fun x : K => (Bm K c).eval x ≠ 0) \ D6 K).card ≤ 10 :=
      (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (le_refl _))).trans D6_compl
    exact_mod_cast this
  have hmain : Smask (k := k) (D6 K) y6 c = ∑ x ∈ D6 K,
      (if trK k ((Am K c).eval x / (Bm K c).eval x) = 0 then (1 : ℤ) else -1) := by
    unfold Smask
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(mask_eval c x hx).2]
    rfl
  rw [hmain]
  have habs := abs_sub_abs_le_abs_sub (∑ x ∈ D6 K,
      (if trK k ((Am K c).eval x / (Bm K c).eval x) = 0 then (1 : ℤ) else -1))
    (-(∑ x ∈ Finset.univ.filter (fun x : K => (Bm K c).eval x ≠ 0) \ D6 K,
      (if trK k ((Am K c).eval x / (Bm K c).eval x) = 0 then (1 : ℤ) else -1)))
  rw [abs_neg, sub_neg_eq_add, add_comm, hsplit] at habs
  linarith

end SP282

open SP282 in
/-- **The six-bit count** (the statement of hub task 221dc7d391b6) from the general character-sum bound. -/
theorem six972 (hWeil : open Finset Classical Polynomial in
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k →
  let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  ∀ A B : K[X], B.Separable → IsCoprime A B → A.natDegree < B.natDegree →
    |((∑ x ∈ univ.filter (fun x : K => B.eval x ≠ 0), (if tr (A.eval x / B.eval x) = 0 then (1 : ℤ) else -1) : ℤ) : ℝ)| ≤ (2 * (B.natDegree : ℝ) - 2) * Real.sqrt (q : ℝ) + 1) :
    open Finset Classical in
∀ D : ℕ, 0 < D → ∃ k₀ : ℕ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k → k₀ ≤ k →
  let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  let s := fun x : K => x^2+x
  let P := fun x : K => (s x)^4+s x+1
  ∀ b : Fin 6 → ZMod 2,
  let value := fun i : Fin 6 => if b i = 0 then (0 : K) else 1
  let N := (univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1 ∧ P x ≠ 0 ∧
    tr (1/x) = value 0 ∧ tr (1/(x+1)) = value 1 ∧
    ∀ i : Fin 4, tr ((s x)^i.val / P x) = value (Fin.natAdd 2 i)).card
  D*q ≤ 64*D*N + q ∧ 64*D*N ≤ D*q + q := by
  intro D hD
  refine ⟨2 * D + 24, ?_⟩
  intro K _ _ _ _ k hK hk q tr s P b value N
  have hW : WeilAt K k := hWeil K k hK
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 2 ^ ((k + 1) / 2) := ⟨_, rfl⟩
  have hqw : Fintype.card K ≤ w * w := by
    rw [hK, hw, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwq : w * w ≤ 2 * Fintype.card K := by
    rw [hK, hw, ← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
-- github.com/jkivilin/pequalnp-related-findings · weil-f2/sp302/Six.lean · wm__gh_jkivilin_9e47a79d_2
  have hwD : 4096 * D ≤ w := by
    have h1 : 2 ^ (D + 12) ≤ 2 ^ ((k + 1) / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : D < 2 ^ D := Nat.lt_two_pow_self
    rw [pow_add] at h1
    rw [hw]; omega
  have hf := fourier_count hK 6 (D6 K) y6 b (18 * (w : ℤ) + 11) (fun c hc => six_mask k hW w hqw c hc)
  have hN : N = ((D6 K).filter fun x => ∀ i, trK k (y6 i x) = if b i = 0 then (0 : K) else 1).card := by
    show (Finset.univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1 ∧ P x ≠ 0 ∧
      tr (1/x) = value 0 ∧ tr (1/(x+1)) = value 1 ∧
      ∀ i : Fin 4, tr ((s x)^i.val / P x) = value (Fin.natAdd 2 i)).card = _
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D6]
    constructor
    · rintro ⟨h0, h1, hP, t0, t1, t⟩
      refine ⟨⟨h0, h1, hP⟩, ?_⟩
      intro i
      fin_cases i
      · exact t0
      · exact t1
      · exact t 0
      · exact t 1
      · exact t 2
      · exact t 3
    · rintro ⟨⟨h0, h1, hP⟩, t⟩
      exact ⟨h0, h1, hP, t 0, t 1, fun i => by
        fin_cases i
        · exact t 2
        · exact t 3
        · exact t 4
        · exact t 5⟩
  have hc1 : (D6 K).card ≤ Fintype.card K := Finset.card_le_univ _
  have hc2 : Fintype.card K ≤ (D6 K).card + 10 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D6 K))
    rw [Finset.card_univ] at this
    have := D6_compl (K := K)
    omega
  rw [← hN, abs_le] at hf
  have hq : D * (1134 * w + 703) ≤ Fintype.card K := by
    have h1 : 4096 * D * w ≤ w * w := Nat.mul_le_mul_right w hwD
    have h2 : 1 ≤ w := by omega
    nlinarith
  show D * Fintype.card K ≤ 64 * D * N + Fintype.card K ∧ 64 * D * N ≤ D * Fintype.card K + Fintype.card K
  have hD' : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have e1 : (D : ℤ) * ((Fintype.card K : ℤ) - 64 * N) ≤ D * (1134 * w + 703) :=
    mul_le_mul_of_nonneg_left (by push_cast at hf ⊢; linarith [hf.1, hf.2]) hD'
  have e2 : (D : ℤ) * (64 * N - (Fintype.card K : ℤ)) ≤ D * (1134 * w + 703) :=
    mul_le_mul_of_nonneg_left (by push_cast at hf ⊢; linarith [hf.1, hf.2]) hD'
  have hq' : (D : ℤ) * (1134 * w + 703) ≤ Fintype.card K := by exact_mod_cast hq
  constructor
  · zify; linarith
  · zify; linarith

#print axioms six972

-- End of weil-f2/sp302/Six.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_9e47a79d
