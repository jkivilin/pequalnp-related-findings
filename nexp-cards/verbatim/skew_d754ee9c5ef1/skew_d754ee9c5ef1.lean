import Mathlib
/-
  nexp-cards/verbatim/skew_d754ee9c5ef1/skew_d754ee9c5ef1.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_dfda54c9.
-/

open Finset

/-! Card d754ee9c5ef1: the skew two-families bound on rational labels, the author's statement verbatim
(`theorem X`). Proof by the polynomial method: to `B i` attach the function
`g_i(c) = ∏_{y ∈ B i} (c_0 + c_1 y + … + c_a y^a)` of a coefficient vector `c`; it lies in the span of the
monomials of degree `b` in `a + 1` variables, a space of dimension at most `C(a+b, b)`. At the coefficient vector
of `∏_{z ∈ A j} (x - z)` it takes the value `∏_{y ∈ B i} ∏_{z ∈ A j} (y - z)`, which is nonzero for `j = i` and
zero for `i < j`. So the `g_i` are linearly independent. -/

namespace SP270S

/-- The monomial function of a multiset of `d` indices. -/
noncomputable def mono (a d : ℕ) (s : Sym (Fin (a+1)) d) : (Fin (a+1) → ℚ) → ℚ :=
  fun c => ((s : Multiset (Fin (a+1))).map c).prod

/-- The span of the monomial functions of degree `d`. -/
noncomputable def Wd (a d : ℕ) : Submodule ℚ ((Fin (a+1) → ℚ) → ℚ) :=
  Submodule.span ℚ (Set.range (mono a d))

theorem mul_coord {a d : ℕ} (k : Fin (a+1)) {f : (Fin (a+1) → ℚ) → ℚ} (hf : f ∈ Wd a d) :
    (fun c => c k * f c) ∈ Wd a (d+1) := by
  unfold Wd at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    have e : (fun c : Fin (a+1) → ℚ => c k * mono a d s c) = mono a (d+1) (k ::ₛ s) := by
      funext c
      unfold mono
      rw [Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [e]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero =>
    have e : (fun c : Fin (a+1) → ℚ => c k * (0 : (Fin (a+1) → ℚ) → ℚ) c) = 0 := by
      funext c; simp
    rw [e]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    have e : (fun c : Fin (a+1) → ℚ => c k * (x + y) c) = (fun c => c k * x c) + (fun c => c k * y c) := by
      funext c; simp [mul_add]
    rw [e]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih =>
    have e : (fun c : Fin (a+1) → ℚ => c k * (r • x) c) = r • (fun c => c k * x c) := by
      funext c; simp; ring
    rw [e]; exact Submodule.smul_mem _ r ih

theorem mul_lin {a d : ℕ} (y : ℚ) {f : (Fin (a+1) → ℚ) → ℚ} (hf : f ∈ Wd a d) :
    (fun c => (∑ k : Fin (a+1), c k * y ^ (k:ℕ)) * f c) ∈ Wd a (d+1) := by
  have e : (fun c : Fin (a+1) → ℚ => (∑ k : Fin (a+1), c k * y ^ (k:ℕ)) * f c)
      = ∑ k : Fin (a+1), y ^ (k:ℕ) • (fun c => c k * f c) := by
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (mul_coord k hf))

theorem prod_mem (a : ℕ) (S : Finset ℚ) :
    (fun c : Fin (a+1) → ℚ => ∏ y ∈ S, ∑ k : Fin (a+1), c k * y ^ (k:ℕ)) ∈ Wd a S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have e : (fun c : Fin (a+1) → ℚ => ∏ y ∈ (∅ : Finset ℚ), ∑ k : Fin (a+1), c k * y ^ (k:ℕ))
        = mono a 0 Sym.nil := by
      funext c
      simp [mono]
    rw [e]
    exact Submodule.subset_span ⟨_, rfl⟩
  | insert y S hy ih =>
    rw [Finset.card_insert_of_notMem hy]
    have e : (fun c : Fin (a+1) → ℚ => ∏ y' ∈ insert y S, ∑ k : Fin (a+1), c k * y' ^ (k:ℕ))
        = fun c => (∑ k : Fin (a+1), c k * y ^ (k:ℕ)) * ∏ y' ∈ S, ∑ k : Fin (a+1), c k * y' ^ (k:ℕ) := by
      funext c
      rw [Finset.prod_insert hy]
    rw [e]
    exact mul_lin y ih

/-- The coefficients of `∏_{z ∈ A} (x - z)`. -/
noncomputable def cvec (a : ℕ) (A : Finset ℚ) : Fin (a+1) → ℚ :=
  fun k => (∏ z ∈ A, (Polynomial.X - Polynomial.C z)).coeff k

theorem eval_cvec {a : ℕ} (A : Finset ℚ) (hA : A.card ≤ a) (y : ℚ) :
    ∑ k : Fin (a+1), cvec a A k * y ^ (k:ℕ) = ∏ z ∈ A, (y - z) := by
  have hdeg : (∏ z ∈ A, (Polynomial.X - Polynomial.C z)).natDegree < a + 1 := by
    have h0 : (∏ z ∈ A, (Polynomial.X - Polynomial.C z)).natDegree = A.card := by
      rw [Finset.prod_eq_multiset_prod]
      exact Polynomial.natDegree_multiset_prod_X_sub_C_eq_card A.val
    omega
  have h1 := Polynomial.eval_eq_sum_range' hdeg y
  have h2 := Fin.sum_univ_eq_sum_range
    (fun i => (∏ z ∈ A, (Polynomial.X - Polynomial.C z)).coeff i * y ^ i) (a + 1)
  unfold cvec
  rw [h2, ← h1, Polynomial.eval_prod]
  simp

end SP270S

open SP270S in
theorem X : ∀ (a b m : ℕ) (A B : Fin m → Finset ℚ),
    (∀ i, (A i).card ≤ a) → (∀ i, (B i).card = b) →
    (∀ i, Disjoint (A i) (B i)) →
    (∀ i j, i < j → ∃ z ∈ A j, z ∈ B i) →
    m ≤ (a + b).choose b := by
  intro a b m A B hA hB hdisj hpass
  have hg : ∀ i, (fun c : Fin (a+1) → ℚ => ∏ y ∈ B i, ∑ k : Fin (a+1), c k * y ^ (k:ℕ)) ∈ Wd a b := by
    intro i
    have := prod_mem a (B i)
    rwa [hB i] at this
  have hval : ∀ i j, (∏ y ∈ B i, ∑ k : Fin (a+1), cvec a (A j) k * y ^ (k:ℕ))
      = ∏ y ∈ B i, ∏ z ∈ A j, (y - z) :=
    fun i j => Finset.prod_congr rfl (fun y _ => eval_cvec (A j) (hA j) y)
  have hdiag : ∀ i, (∏ y ∈ B i, ∑ k : Fin (a+1), cvec a (A i) k * y ^ (k:ℕ)) ≠ 0 := by
    intro i
    rw [hval]
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    rw [sub_ne_zero]
    intro hyz
    rw [hyz] at hy
    exact Finset.disjoint_left.mp (hdisj i) hz hy
  have hoff : ∀ i j, i < j → (∏ y ∈ B i, ∑ k : Fin (a+1), cvec a (A j) k * y ^ (k:ℕ)) = 0 := by
    intro i j hij
    rw [hval]
    obtain ⟨z, hzA, hzB⟩ := hpass i j hij
    exact Finset.prod_eq_zero hzB (Finset.prod_eq_zero hzA (sub_self z))
  have hli : LinearIndependent ℚ
      (fun i : Fin m => (fun c : Fin (a+1) → ℚ => ∏ y ∈ B i, ∑ k : Fin (a+1), c k * y ^ (k:ℕ))) := by
    rw [linearIndependent_iff']
    intro s lam hsum
    by_contra hne
    simp only [not_forall] at hne
    obtain ⟨i0, hi0s, hi0⟩ := hne
    have hT : (s.filter (fun i => lam i ≠ 0)).Nonempty := ⟨i0, mem_filter.mpr ⟨hi0s, hi0⟩⟩
    obtain ⟨hjs, hjne⟩ := mem_filter.mp (Finset.max'_mem _ hT)
    have hev := congrFun hsum (cvec a (A ((s.filter (fun i => lam i ≠ 0)).max' hT)))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single ((s.filter (fun i => lam i ≠ 0)).max' hT)] at hev
    · rcases mul_eq_zero.mp hev with h | h
      · exact hjne h
      · exact hdiag _ h
    · intro i his hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [hoff i _ h, mul_zero]
      · have hl : lam i = 0 := by
          by_contra hl
          exact absurd (Finset.le_max' _ i (mem_filter.mpr ⟨his, hl⟩)) (not_le.mpr h)
        rw [hl, zero_mul]
    · intro h
      exact absurd hjs h
  have hfin : FiniteDimensional ℚ (Wd a b) := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hli' : LinearIndependent ℚ (fun i : Fin m =>
      (⟨fun c : Fin (a+1) → ℚ => ∏ y ∈ B i, ∑ k : Fin (a+1), c k * y ^ (k:ℕ), hg i⟩ : Wd a b)) :=
    LinearIndependent.of_comp (Wd a b).subtype hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 : Module.finrank ℚ (Wd a b) ≤ Fintype.card (Sym (Fin (a+1)) b) := finrank_range_le_card (mono a b)
  rw [Sym.card_sym_eq_choose, Fintype.card_fin] at h2
  rw [Fintype.card_fin] at h1
  have e : a + 1 + b - 1 = a + b := by omega
  rw [e] at h2
  omega

/-- **Padding.** The same bound when each tape has at most `b` labels: add fresh labels above all labels in use. -/
theorem skew_le (a b m : ℕ) (A B : Fin m → Finset ℚ)
    (hA : ∀ i, (A i).card ≤ a) (hB : ∀ i, (B i).card ≤ b)
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hpass : ∀ i j, i < j → ∃ z ∈ A j, z ∈ B i) :
    m ≤ (a + b).choose b := by
  classical
  obtain ⟨M, hM⟩ := (Finset.univ.biUnion A ∪ Finset.univ.biUnion B).bddAbove
  have hMA : ∀ i, ∀ z ∈ A i, z ≤ M := fun i z hz =>
    hM (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)))
  have hMB : ∀ i, ∀ z ∈ B i, z ≤ M := fun i z hz =>
    hM (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)))
  have hinj : Function.Injective (fun k : ℕ => M + 1 + (k : ℚ)) := by
    intro k l h
    have h' : M + 1 + (k : ℚ) = M + 1 + (l : ℚ) := h
    exact_mod_cast add_left_cancel h'
  have hfresh : ∀ (i : Fin m) (n : ℕ), ∀ z ∈ (Finset.range n).image (fun k : ℕ => M + 1 + (k : ℚ)), M < z := by
    intro i n z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    linarith
  refine X a b m A (fun i => B i ∪ (Finset.range (b - (B i).card)).image (fun k : ℕ => M + 1 + (k : ℚ)))
    hA ?_ ?_ ?_
  · intro i
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj, Finset.card_range]
    · have := hB i
      omega
    · rw [Finset.disjoint_left]
      intro z hz hz'
      have h1 := hMB i z hz
      have h2 := hfresh i _ z hz'
      linarith
  · intro i
    rw [Finset.disjoint_union_right]
    refine ⟨hdisj i, ?_⟩
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := hMA i z hz
    have h2 := hfresh i _ z hz'
    linarith
  · intro i j hij
    obtain ⟨z, hzA, hzB⟩ := hpass i j hij
    exact ⟨z, hzA, Finset.mem_union_left _ hzB⟩

/-- **The tag consequence.** If `a + b ≤ n - 2` and `n ≥ 2`, a history has fewer than `2^(n-1)` rounds. -/
theorem tag_bound (a b m n : ℕ) (hn : 2 ≤ n) (hab : a + b ≤ n - 2) (A B : Fin m → Finset ℚ)
    (hA : ∀ i, (A i).card ≤ a) (hB : ∀ i, (B i).card ≤ b)
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hpass : ∀ i j, i < j → ∃ z ∈ A j, z ∈ B i) :
    m < 2 ^ (n - 1) := by
  have h1 := skew_le a b m A B hA hB hdisj hpass
  have h2 : (a + b).choose b ≤ 2 ^ (a + b) := Nat.choose_le_two_pow _ _
  have h3 : 2 ^ (a + b) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) hab
  have h4 : 2 ^ (n - 2) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

-- End of nexp-cards/verbatim/skew_d754ee9c5ef1/skew_d754ee9c5ef1.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_dfda54c9
