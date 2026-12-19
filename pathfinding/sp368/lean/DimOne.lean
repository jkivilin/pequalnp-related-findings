import Mathlib

/-
  pathfinding/sp368/lean/DimOne.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c9b54ec8.
-/

/-!
# SP368: a local evaluation on a one-dimensional space is a satisfying assignment

Lines between the two marker lines are lines 27-96 of side-project363_workdir/lean/Prop32.lean
verbatim (362's definitions: `Clause`, `fC`, `wordOp`, `polyOp`, `canonOrd`, `LocalEval`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

-- ===== BEGIN VERBATIM COPY (Prop32.lean 27-96) =====
namespace SP362

-- ===== BEGIN VERBATIM COPY: side-project362_workdir/lean/Lemma42.lean, lines 577–640 =====
/-! ## Definition 3.1: local evaluations of a CNF -/

section Def31

/-- A clause: a finite set of literals `(x, true) = x`, `(x, false) = ¬x`. -/
abbrev Clause (Var : Type) := Finset (Var × Bool)

variable (K : Type) [Field K] {Var : Type}

/-- The violation polynomial: `∏ (1 - x)` over positive literals times `∏ x` over negative ones. -/
def fC (C : Clause Var) : MvPolynomial Var K :=
  ∏ l ∈ C, (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1)

variable {K} {V : Type} [AddCommGroup V] [Module K V]

/-- `T_{i_1} ⋯ T_{i_s}` for the word `[i_1, …, i_s]` (the last letter acts first). -/
def wordOp (T : Var → Module.End K V) (w : List Var) : Module.End K V := (w.map T).prod

/-- A polynomial evaluated at `T`, with the factors of each monomial in the order `ord`. -/
def polyOp (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) (f : MvPolynomial Var K) :
    Module.End K V :=
  ∑ m ∈ f.support, f.coeff m • wordOp T (ord m)

/-- One fixed order for the factors of each monomial. -/
def canonOrd (m : Var →₀ ℕ) : List Var := m.toMultiset.toList

/-- **Definition 3.1.** A local evaluation through degree `D` of the CNF `F` on `V`: maps `T i`,
a subspace `U`; (1) for `u ∈ U`, `T_{i_s} ⋯ T_{i_1} u` with `s ≤ D` depends only on the set
`{i_1, …, i_s}`; (2) every clause has `deg f_C ≤ D` and `f_C(T) u = 0` on `U`. -/
structure LocalEval (K V : Type) [Field K] [AddCommGroup V] [Module K V] {Var : Type}
    [DecidableEq Var] (F : Set (Clause Var)) (D : ℕ) where
  T : Var → Module.End K V
  U : Submodule K V
  setDep : ∀ u ∈ U, ∀ w w' : List Var, w.length ≤ D → w'.length ≤ D →
    w.toFinset = w'.toFinset → wordOp T w u = wordOp T w' u
  deg : ∀ C ∈ F, (fC K C).totalDegree ≤ D
  kill : ∀ C ∈ F, ∀ u ∈ U, polyOp canonOrd T (fC K C) u = 0

theorem length_canonOrd (m : Var →₀ ℕ) : (canonOrd m).length = m.sum (fun _ e => e) := by
  unfold canonOrd
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

/-- The remark after Definition 3.1: on `U`, every order of the factors gives the same value
through degree `D`. -/
theorem polyOp_order_indep [DecidableEq Var] {F : Set (Clause Var)} {D : ℕ}
    (E : LocalEval K V F D) (ord : (Var →₀ ℕ) → List Var)
    (hord : ∀ m, ((ord m : List Var) : Multiset Var) = m.toMultiset)
    {f : MvPolynomial Var K} (hf : f.totalDegree ≤ D) {u : V} (hu : u ∈ E.U) :
    polyOp ord E.T f u = polyOp canonOrd E.T f u := by
  unfold polyOp
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  apply sum_congr rfl
  intro m hm
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  have hdeg := MvPolynomial.le_totalDegree hm
  apply E.setDep u hu
  · rw [← Multiset.coe_card, hord, Finsupp.card_toMultiset]; exact hdeg.trans hf
  · rw [length_canonOrd]; exact hdeg.trans hf
  · unfold canonOrd
    rw [List.toFinset, List.toFinset, hord, Multiset.coe_toList]

end Def31
-- ===== END VERBATIM COPY: side-project362_workdir/lean/Lemma42.lean, lines 577–640 =====

end SP362
-- ===== END VERBATIM COPY. Everything below is SP368. =====

namespace SP368

open SP362 Module

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Var : Type}
  [DecidableEq Var]

/-- If every `T i` multiplies `u` by `t i`, a word multiplies `u` by the product of its letters'
scalars. -/
theorem wordOp_scalar (T : Var → Module.End K V) (t : Var → K) (u : V)
    (hT : ∀ i, T i u = t i • u) (w : List Var) : wordOp T w u = (w.map t).prod • u := by
  induction w with
  | nil => simp [wordOp]
  | cons i w ih =>
    have h1 : wordOp T (i :: w) = T i * wordOp T w := by simp [wordOp]
    rw [h1, Module.End.mul_apply, ih, map_smul, hT i, smul_smul, List.map_cons, List.prod_cons,
      mul_comm]

/-- The product of the scalars along the canonical word of a monomial is the monomial's value. -/
theorem prod_canonOrd (t : Var → K) (m : Var →₀ ℕ) :
    ((canonOrd m).map t).prod = m.prod (fun i e => t i ^ e) := by
  unfold canonOrd
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
    Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]

/-- A polynomial operator multiplies `u` by the value of the polynomial at `t`. -/
theorem polyOp_scalar (T : Var → Module.End K V) (t : Var → K) (u : V)
    (hT : ∀ i, T i u = t i • u) (f : MvPolynomial Var K) :
    polyOp canonOrd T f u = MvPolynomial.eval t f • u := by
  unfold polyOp
  rw [LinearMap.sum_apply, MvPolynomial.eval_eq, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro m _
  rw [LinearMap.smul_apply, wordOp_scalar T t u hT, prod_canonOrd, smul_smul]
  rfl

/-- **One-dimensional local evaluations are satisfying assignments.** If a CNF `F` has a local
evaluation through degree `D ≥ 2` on a one-dimensional space with `U ≠ 0`, then `F` is
satisfiable. So an unsatisfiable CNF has no local evaluation on a one-dimensional space. -/
theorem sat_of_dim_one {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D)
    (hV : finrank K V = 1) (hU : E.U ≠ ⊥) (hD : 2 ≤ D) :
    ∃ σ : Var → Bool, ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2 := by
  classical
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hspan : ∀ w : V, ∃ c : K, c • u = w := (finrank_eq_one_iff_of_nonzero' u hu0).1 hV
  choose t ht using fun i => hspan (E.T i u)
  have hT : ∀ i, E.T i u = t i • u := fun i => (ht i).symm
  have hidem : ∀ i, t i * t i = t i := by
    intro i
    have h := E.setDep u huU [i, i] [i] (by simpa using hD) (by simp; omega) (by simp)
    rw [wordOp_scalar E.T t u hT, wordOp_scalar E.T t u hT] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have h2 : (t i * t i - t i) • u = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 hu0
  have h01 : ∀ i, t i = 0 ∨ t i = 1 := by
    intro i
    have h := hidem i
    have : t i * (t i - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  refine ⟨fun i => decide (t i = 1), fun C hC => ?_⟩
  have hk := E.kill C hC u huU
  rw [polyOp_scalar E.T t u hT] at hk
  have hev : MvPolynomial.eval t (fC K C) = 0 := by
    rcases smul_eq_zero.1 hk with h | h
    · exact h
    · exact absurd h hu0
  unfold fC at hev
  rw [map_prod, Finset.prod_eq_zero_iff] at hev
  obtain ⟨l, hl, hl0⟩ := hev
  refine ⟨l, hl, ?_⟩
  rcases hb : l.2 with _ | _
  · rw [hb] at hl0
    simp only [Bool.false_eq_true, if_false, MvPolynomial.eval_X] at hl0
    simp [hl0]
  · rw [hb] at hl0
    simp only [if_true, map_sub, map_one, MvPolynomial.eval_X] at hl0
    have : t l.1 = 1 := (sub_eq_zero.1 hl0).symm
    simp [this]

/-- Contrapositive: an unsatisfiable CNF has no local evaluation through degree `≥ 2` on a
one-dimensional space with `U ≠ 0`. -/
theorem no_dim_one {F : Set (Clause Var)} {D : ℕ}
    (hF : ¬ ∃ σ : Var → Bool, ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2) (E : LocalEval K V F D)
    (hU : E.U ≠ ⊥) (hD : 2 ≤ D) : finrank K V ≠ 1 :=
  fun hV => hF (sat_of_dim_one E hV hU hD)

/-! ## Common eigenvectors

The same argument at a single vector: if some nonzero `u ∈ U` is a common eigenvector of the
`T i` for all variables `i` of a sub-CNF `F'`, then `F'` is satisfiable. -/

theorem wordOp_scalar_on (T : Var → Module.End K V) (t : Var → K) (u : V) (I : Set Var)
    (hT : ∀ i ∈ I, T i u = t i • u) (w : List Var) (hw : ∀ i ∈ w, i ∈ I) :
    wordOp T w u = (w.map t).prod • u := by
  induction w with
  | nil => simp [wordOp]
  | cons i w ih =>
    have h1 : wordOp T (i :: w) = T i * wordOp T w := by simp [wordOp]
    rw [h1, Module.End.mul_apply, ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)), map_smul,
      hT i (hw i List.mem_cons_self), smul_smul, List.map_cons, List.prod_cons, mul_comm]

theorem polyOp_scalar_on (T : Var → Module.End K V) (t : Var → K) (u : V) (I : Set Var)
    (hT : ∀ i ∈ I, T i u = t i • u) (f : MvPolynomial Var K) (hf : ∀ i ∈ f.vars, i ∈ I) :
    polyOp canonOrd T f u = MvPolynomial.eval t f • u := by
  unfold polyOp
  rw [LinearMap.sum_apply, MvPolynomial.eval_eq, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro m hm
  have hw : ∀ i ∈ canonOrd m, i ∈ I := by
    intro i hi
    apply hf
    rw [MvPolynomial.mem_vars_iff_mem_support]
    refine ⟨m, hm, ?_⟩
    unfold canonOrd at hi
    rw [Multiset.mem_toList, Finsupp.mem_toMultiset] at hi
    exact hi
  rw [LinearMap.smul_apply, wordOp_scalar_on T t u I hT _ hw, prod_canonOrd, smul_smul]
  rfl

theorem vars_fC (C : Clause Var) : ∀ i ∈ (fC K C).vars, ∃ l ∈ C, l.1 = i := by
  intro i hi
  unfold fC at hi
  have h := MvPolynomial.vars_prod (fun l : Var × Bool =>
    (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1 : MvPolynomial Var K)) (s := C) hi
  rw [Finset.mem_biUnion] at h
  obtain ⟨l, hl, hil⟩ := h
  refine ⟨l, hl, ?_⟩
  split_ifs at hil
  · have h2 := MvPolynomial.vars_sub_subset (p := (1 : MvPolynomial Var K))
      (q := MvPolynomial.X l.1) hil
    rw [MvPolynomial.vars_one, MvPolynomial.vars_X, Finset.empty_union,
      Finset.mem_singleton] at h2
    exact h2.symm
  · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hil
    exact hil.symm

/-- **Common eigenvector.** Let `F' ⊆ F` and let a nonzero `u ∈ U` satisfy `T i u = t i • u` for
every variable `i` of `F'`. Then `F'` is satisfiable (`D ≥ 2`). -/
theorem sat_of_common_eigen {F F' : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D)
    (hF' : F' ⊆ F) {u : V} (huU : u ∈ E.U) (hu0 : u ≠ 0) (t : Var → K)
    (hT : ∀ C ∈ F', ∀ l ∈ C, E.T l.1 u = t l.1 • u) (hD : 2 ≤ D) :
    ∃ σ : Var → Bool, ∀ C ∈ F', ∃ l ∈ C, σ l.1 = l.2 := by
  classical
  set I : Set Var := {i | ∃ C ∈ F', ∃ l ∈ C, l.1 = i} with hI
  have hTI : ∀ i ∈ I, E.T i u = t i • u := by
    rintro i ⟨C, hC, l, hl, rfl⟩
    exact hT C hC l hl
  have hidem : ∀ i ∈ I, t i = 0 ∨ t i = 1 := by
    intro i hi
    have h := E.setDep u huU [i, i] [i] (by simpa using hD) (by simp; omega) (by simp)
    rw [wordOp_scalar_on E.T t u I hTI _ (by simpa using hi),
      wordOp_scalar_on E.T t u I hTI _ (by simpa using hi)] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have h2 : (t i * t i - t i) • u = 0 := by rw [sub_smul, h, sub_self]
    have h3 : t i * t i = t i := by
      rcases smul_eq_zero.1 h2 with h3 | h3
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp368/lean/DimOne.lean · wm__gh_jkivilin_c9b54ec8_1
      · exact sub_eq_zero.1 h3
      · exact absurd h3 hu0
    have : t i * (t i - 1) = 0 := by rw [mul_sub, h3, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  refine ⟨fun i => decide (t i = 1), fun C hC => ?_⟩
  have hk := E.kill C (hF' hC) u huU
  rw [polyOp_scalar_on E.T t u I hTI _ (fun i hi => by
    obtain ⟨l, hl, rfl⟩ := vars_fC (K := K) C i hi
    exact ⟨C, hC, l, hl, rfl⟩)] at hk
  have hev : MvPolynomial.eval t (fC K C) = 0 := by
    rcases smul_eq_zero.1 hk with h | h
    · exact h
    · exact absurd h hu0
  unfold fC at hev
  rw [map_prod, Finset.prod_eq_zero_iff] at hev
  obtain ⟨l, hl, hl0⟩ := hev
  refine ⟨l, hl, ?_⟩
  rcases hb : l.2 with _ | _
  · rw [hb] at hl0
    simp only [Bool.false_eq_true, if_false, MvPolynomial.eval_X] at hl0
    simp [hl0]
  · rw [hb] at hl0
    simp only [if_true, map_sub, map_one, MvPolynomial.eval_X] at hl0
    have : t l.1 = 1 := (sub_eq_zero.1 hl0).symm
    simp [this]

/-! ## Eigen-functionals

The dual form, with no condition on `U` beyond one vector that the functional does not kill:
if a linear functional `φ` satisfies `φ ∘ T i = t i • φ` for every variable `i` of a sub-CNF
`F'`, and `φ u ≠ 0` for some `u ∈ U`, then `F'` is satisfiable. For operators that are diagonal
in a basis, the coordinate functionals are such `φ`, and some coordinate of any nonzero `u` is
nonzero. -/

theorem phi_wordOp (T : Var → Module.End K V) (t : Var → K) (φ : V →ₗ[K] K) (I : Set Var)
    (hφ : ∀ i ∈ I, ∀ v, φ (T i v) = t i * φ v) (w : List Var) (hw : ∀ i ∈ w, i ∈ I) (v : V) :
    φ (wordOp T w v) = (w.map t).prod * φ v := by
  induction w generalizing v with
  | nil => simp [wordOp]
  | cons i w ih =>
    have h1 : wordOp T (i :: w) = T i * wordOp T w := by simp [wordOp]
    rw [h1, Module.End.mul_apply, hφ i (hw i List.mem_cons_self),
      ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)), List.map_cons, List.prod_cons, mul_assoc]

private theorem wm__gh_jkivilin_c9b54ec8_1 : True := trivial

theorem phi_polyOp (T : Var → Module.End K V) (t : Var → K) (φ : V →ₗ[K] K) (I : Set Var)
    (hφ : ∀ i ∈ I, ∀ v, φ (T i v) = t i * φ v) (f : MvPolynomial Var K)
    (hf : ∀ i ∈ f.vars, i ∈ I) (v : V) :
    φ (polyOp canonOrd T f v) = MvPolynomial.eval t f * φ v := by
  unfold polyOp
  rw [LinearMap.sum_apply, map_sum, MvPolynomial.eval_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hw : ∀ i ∈ canonOrd m, i ∈ I := by
    intro i hi
    apply hf
    rw [MvPolynomial.mem_vars_iff_mem_support]
    refine ⟨m, hm, ?_⟩
    unfold canonOrd at hi
    rw [Multiset.mem_toList, Finsupp.mem_toMultiset] at hi
    exact hi
  rw [LinearMap.smul_apply, map_smul, phi_wordOp T t φ I hφ _ hw, prod_canonOrd, smul_eq_mul,
    mul_assoc]
  rfl

/-- **Eigen-functional.** Let `F' ⊆ F`, let `φ` be a linear functional with
`φ (T i v) = t i * φ v` for every variable `i` of `F'` and every `v`, and let `φ u ≠ 0` for some
`u ∈ U`. Then `F'` is satisfiable (`D ≥ 2`). -/
theorem sat_of_eigen_functional {F F' : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D)
    (hF' : F' ⊆ F) (φ : V →ₗ[K] K) (t : Var → K)
    (hφ : ∀ C ∈ F', ∀ l ∈ C, ∀ v, φ (E.T l.1 v) = t l.1 * φ v)
    {u : V} (huU : u ∈ E.U) (hu : φ u ≠ 0) (hD : 2 ≤ D) :
    ∃ σ : Var → Bool, ∀ C ∈ F', ∃ l ∈ C, σ l.1 = l.2 := by
  classical
  set I : Set Var := {i | ∃ C ∈ F', ∃ l ∈ C, l.1 = i} with hI
  have hφI : ∀ i ∈ I, ∀ v, φ (E.T i v) = t i * φ v := by
    rintro i ⟨C, hC, l, hl, rfl⟩
    exact hφ C hC l hl
  have hidem : ∀ i ∈ I, t i = 0 ∨ t i = 1 := by
    intro i hi
    have h := congrArg φ
      (E.setDep u huU [i, i] [i] (by simpa using hD) (by simp; omega) (by simp))
    rw [phi_wordOp E.T t φ I hφI _ (by simpa using hi),
      phi_wordOp E.T t φ I hφI _ (by simpa using hi)] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have h3 : t i * t i = t i := mul_right_cancel₀ hu h
    have : t i * (t i - 1) = 0 := by rw [mul_sub, h3, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  refine ⟨fun i => decide (t i = 1), fun C hC => ?_⟩
  have hk := congrArg φ (E.kill C (hF' hC) u huU)
  rw [phi_polyOp E.T t φ I hφI _ (fun i hi => by
    obtain ⟨l, hl, rfl⟩ := vars_fC (K := K) C i hi
    exact ⟨C, hC, l, hl, rfl⟩), map_zero] at hk
  have hev : MvPolynomial.eval t (fC K C) = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact h
    · exact absurd h hu
  unfold fC at hev
  rw [map_prod, Finset.prod_eq_zero_iff] at hev
  obtain ⟨l, hl, hl0⟩ := hev
  refine ⟨l, hl, ?_⟩
  rcases hb : l.2 with _ | _
  · rw [hb] at hl0
    simp only [Bool.false_eq_true, ite_false, MvPolynomial.eval_X] at hl0
    simp [hl0]
  · rw [hb] at hl0
    simp only [ite_true, map_sub, map_one, MvPolynomial.eval_X] at hl0
    have : t l.1 = 1 := (sub_eq_zero.1 hl0).symm
    simp [this]

end SP368

end

#print axioms SP368.sat_of_dim_one
#print axioms SP368.no_dim_one
#print axioms SP368.sat_of_common_eigen
#print axioms SP368.sat_of_eigen_functional

-- End of pathfinding/sp368/lean/DimOne.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c9b54ec8
