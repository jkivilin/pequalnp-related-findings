import Mathlib

/-
  nexp-cards/rungs/dcec5487588d/sp326/lean/Sp326Check.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_76604eaf.
-/

/-!
# Independent check of the reply of 2026-12-15 09:12Z by anItalianGeek on hub card dcec5487588d

The construction is from that reply: `F_i(x, y) = x_i * Q(y)` with `Q(y) = ∑_{j < n/2} y_{2j} y_{2j+1}`
over F₂ (0-indexed form of the reply's `∑_{j=1}^{m} y_{2j-1} y_{2j}`). This file checks its claims:
every coordinate is cubic, the graph indicator has F₂-degree at most `n + 2`, and for every nonzero
output parity `a` the normalized Walsh absolute sum of `(-1)^(a·F)` is exactly `1 + 2^m - 2^-m`,
`m = n / 2`. Consequently the card's question has answer NO (`card_answer_no`).
-/

open Finset MvPolynomial

namespace Sp326

/-! ## Definitions -/

/-- `Q y = ∑_{j < n/2} y_{2j} y_{2j+1}` over F₂. -/
def Q (n : ℕ) (y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ j : Fin (n / 2), y ⟨2 * j, by have := j.isLt; omega⟩ * y ⟨2 * j + 1, by have := j.isLt; omega⟩

/-- The family of the reply: `F_i(x, y) = x_i * Q(y)`. -/
def F (n : ℕ) (x y : Fin n → ZMod 2) : Fin n → ZMod 2 := fun i => x i * Q n y

/-- Inner product over F₂. -/
def dot {n : ℕ} (u v : Fin n → ZMod 2) : ZMod 2 := ∑ i, u i * v i

/-- `chi c = (-1)^c`. -/
def chi (c : ZMod 2) : ℝ := if c = 0 then 1 else -1

/-- Sum over all `(α, β)` of the absolute normalized Walsh coefficients of the sign of `a·G`. -/
noncomputable def walshL1 {n : ℕ} (G : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (a : Fin n → ZMod 2) : ℝ :=
  ∑ α : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
    |(4 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
      chi (dot a (G x y) + dot α x + dot β y)|

/-- Every coordinate of `G` is given by a multilinear F₂ polynomial of total degree at most `d`. -/
def CoordDegLe {n : ℕ} (G : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (d : ℕ) :
    Prop :=
  ∀ i : Fin n, ∃ p : MvPolynomial (Fin n ⊕ Fin n) (ZMod 2),
    (∀ v, p.degreeOf v ≤ 1) ∧ p.totalDegree ≤ d ∧ ∀ x y, eval (Sum.elim x y) p = G x y i

/-- The graph indicator `[z = G x y]` is given by a multilinear F₂ polynomial of total degree at
most `d`. -/
def GraphDegLe {n : ℕ} (G : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (d : ℕ) :
    Prop :=
  ∃ p : MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2),
    (∀ v, p.degreeOf v ≤ 1) ∧ p.totalDegree ≤ d ∧
    ∀ x y z, eval (Sum.elim x (Sum.elim y z)) p = if z = G x y then 1 else 0

/-- The YES answer to the card's question, with the hypotheses "cubic coordinates" and
"graph indicator degree at most `n + floor(log₂ n)`" (two vectors over F₂ are independent iff both
are nonzero and distinct). -/
def CardYes : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    ∀ G : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2),
      CoordDegLe G 3 → GraphDegLe G (n + Nat.log 2 n) →
      ∃ a b : Fin n → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        walshL1 G a ≤ (n : ℝ) ^ C ∧ walshL1 G b ≤ (n : ℝ) ^ C ∧ walshL1 G (a + b) ≤ (n : ℝ) ^ C

/-! ## F₂ helpers -/

theorem zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

theorem one_add_one_z2 : (1 : ZMod 2) + 1 = 0 := by decide

theorem sum_zmod2 (f : ZMod 2 → ℝ) : ∑ u : ZMod 2, f u = f 0 + f 1 := Fin.sum_univ_two f

theorem one_add_eq_ite (c : ZMod 2) : 1 + c = if c = 0 then 1 else 0 := by
  rcases zmod2_cases c with rfl | rfl <;> simp [one_add_one_z2]

theorem one_add_add_eq_ite (c d : ZMod 2) : 1 + c + d = if c = d then 1 else 0 := by
  rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
    simp [one_add_one_z2]

theorem neg_self_fun {n : ℕ} (w : Fin n → ZMod 2) : -w = w :=
  funext fun i => ZMod.neg_eq_self_mod_two (w i)

theorem add_eq_zero_iff_eq' {n : ℕ} (u w : Fin n → ZMod 2) : u + w = 0 ↔ u = w := by
  rw [add_eq_zero_iff_eq_neg, neg_self_fun]

/-! ## T0 / T1: polynomial representations -/

section Poly

variable {σ : Type*}

/-- Polynomial form of `Q` in the variables `yv`. -/
noncomputable def Qpoly (n : ℕ) (yv : Fin n → σ) : MvPolynomial σ (ZMod 2) :=
  ∑ j : Fin (n / 2), X (yv ⟨2 * j, by have := j.isLt; omega⟩) *
    X (yv ⟨2 * j + 1, by have := j.isLt; omega⟩)

theorem eval_Qpoly (n : ℕ) (yv : Fin n → σ) (f : σ → ZMod 2) :
    eval f (Qpoly n yv) = Q n (f ∘ yv) := by
  simp [Qpoly, Q]

theorem totalDegree_Qpoly (n : ℕ) (yv : Fin n → σ) : (Qpoly n yv).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem degreeOf_sum_le' {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2)) (v : σ)
    (k : ℕ) (h : ∀ i ∈ s, degreeOf v (f i) ≤ k) : degreeOf v (∑ i ∈ s, f i) ≤ k := by
  induction s using Finset.cons_induction with
  | empty => simp [degreeOf_zero]
  | cons a s has ih =>
    rw [sum_cons]
    exact (degreeOf_add_le _ _ _).trans
      (max_le (h a (mem_cons_self a s)) (ih fun i hi => h i (mem_cons_of_mem hi)))

variable [DecidableEq σ]

theorem degreeOf_Qpoly_le (n : ℕ) (yv : Fin n → σ) (hyv : Function.Injective yv) (v : σ) :
    degreeOf v (Qpoly n yv) ≤ 1 := by
  apply degreeOf_sum_le'
  intro j _
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_X, degreeOf_X]
  by_cases h1 : v = yv ⟨2 * j, by have := j.isLt; omega⟩
  · have h2 : v ≠ yv ⟨2 * j + 1, by have := j.isLt; omega⟩ := by
      rw [h1]; intro h; have := Fin.ext_iff.mp (hyv h); simp at this
    rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1]
    split_ifs <;> simp

theorem degreeOf_Qpoly_eq_zero (n : ℕ) (yv : Fin n → σ) (v : σ) (hv : ∀ j, yv j ≠ v) :
    degreeOf v (Qpoly n yv) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_sum_le'
  intro j _
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_X, degreeOf_X, ite_eq_right (Ne.symm (hv _)), ite_eq_right (Ne.symm (hv _))]

end Poly

/-- T0: every coordinate of `F` is a multilinear cubic. -/
theorem coord_cubic (n : ℕ) : CoordDegLe (F n) 3 := by
  intro i
  refine ⟨X (Sum.inl i) * Qpoly n (fun j => Sum.inr j), ?_, ?_, ?_⟩
  · intro v
    refine (degreeOf_mul_le _ _ _).trans ?_
    rcases v with k | k
    · rw [degreeOf_Qpoly_eq_zero n _ _ (fun j => Sum.inr_ne_inl), degreeOf_X]
      split_ifs <;> simp
    · rw [degreeOf_X, ite_eq_right Sum.inr_ne_inl]
      simpa using degreeOf_Qpoly_le n _ Sum.inr_injective (Sum.inr k)
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_Qpoly n (fun j : Fin n => (Sum.inr j : Fin n ⊕ Fin n))
    simp only [totalDegree_X]
    omega
  · intro x y
    rw [map_mul, eval_X, eval_Qpoly]
    rfl

section Graph

variable (n : ℕ)

/-- `∏ (1 + Z_i)`, the indicator of `z = 0`. -/
noncomputable def polyA : MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2) :=
  ∏ i : Fin n, (1 + X (Sum.inr (Sum.inr i)))

/-- `∏ (1 + Z_i + X_i)`, the indicator of `z = x`. -/
noncomputable def polyB : MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2) :=
  ∏ i : Fin n, (1 + X (Sum.inr (Sum.inr i)) + X (Sum.inl i))

/-- The graph-indicator polynomial `A + Q (B - A)`. -/
noncomputable def graphPoly : MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2) :=
  polyA n + Qpoly n (fun j => Sum.inr (Sum.inl j)) * (polyB n - polyA n)

theorem totalDegree_polyA : (polyA n).totalDegree ≤ n := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin n, (1 + X (Sum.inr (Sum.inr i)) :
        MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2)).totalDegree
      ≤ ∑ _i : Fin n, 1 := by
        apply sum_le_sum; intro i _
        refine (totalDegree_add _ _).trans ?_
        simp
    _ = n := by simp

theorem totalDegree_polyB : (polyB n).totalDegree ≤ n := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin n, (1 + X (Sum.inr (Sum.inr i)) + X (Sum.inl i) :
        MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2)).totalDegree
      ≤ ∑ _i : Fin n, 1 := by
        apply sum_le_sum; intro i _
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_add _ _).trans ?_
          simp
        · simp
    _ = n := by simp

theorem totalDegree_graphPoly : (graphPoly n).totalDegree ≤ n + 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_polyA n).trans (by omega)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_Qpoly n (fun j : Fin n =>
      (Sum.inr (Sum.inl j) : Fin n ⊕ Fin n ⊕ Fin n))
    have h2 : (polyB n - polyA n).totalDegree ≤ n :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_polyB n) (totalDegree_polyA n))
    omega

/-- Degree of a single variable `v` in `polyA`: at most 1, and 0 unless `v` is a `z` variable. -/
theorem degreeOf_polyA (v : Fin n ⊕ Fin n ⊕ Fin n) :
    degreeOf v (polyA n) ≤ (match v with | Sum.inr (Sum.inr _) => 1 | _ => 0) := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  have hterm : ∀ i : Fin n, degreeOf v (1 + X (Sum.inr (Sum.inr i)) :
      MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2)) ≤
      if v = Sum.inr (Sum.inr i) then 1 else 0 := by
    intro i
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · simp [degreeOf_one]
    · rw [degreeOf_X]
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rcases v with k | k | k <;> simp [Finset.sum_ite_eq]

theorem degreeOf_polyB (v : Fin n ⊕ Fin n ⊕ Fin n) :
    degreeOf v (polyB n) ≤ (match v with | Sum.inr (Sum.inl _) => 0 | _ => 1) := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  have hterm : ∀ i : Fin n, degreeOf v (1 + X (Sum.inr (Sum.inr i)) + X (Sum.inl i) :
      MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2)) ≤
      (if v = Sum.inr (Sum.inr i) then 1 else 0) + (if v = Sum.inl i then 1 else 0) := by
    intro i
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · simp [degreeOf_one]
      · rw [degreeOf_X]; omega
    · rw [degreeOf_X]; omega
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rcases v with k | k | k <;> simp [Finset.sum_ite_eq]

theorem degreeOf_graphPoly (v : Fin n ⊕ Fin n ⊕ Fin n) : degreeOf v (graphPoly n) ≤ 1 := by
  have hA := degreeOf_polyA n v
  have hB := degreeOf_polyB n v
  have hBA : degreeOf v (polyB n - polyA n) ≤ max (degreeOf v (polyB n)) (degreeOf v (polyA n)) :=
    degreeOf_sub_le _ _ _
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · rcases v with k | k | k <;> simp at hA <;> omega
  · refine (degreeOf_mul_le _ _ _).trans ?_
    rcases v with k | k | k
    · rw [degreeOf_Qpoly_eq_zero n _ _ (fun j => Sum.inr_ne_inl)]
      simp at hA hB; omega
    · have hQ := degreeOf_Qpoly_le n (fun j : Fin n => (Sum.inr (Sum.inl j) : Fin n ⊕ Fin n ⊕ Fin n))
        (Sum.inr_injective.comp Sum.inl_injective) (Sum.inr (Sum.inl k))
      simp at hA hB; omega
    · rw [degreeOf_Qpoly_eq_zero n _ _ (fun j => by simp)]
      simp at hA hB; omega
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/dcec5487588d/sp326/lean/Sp326Check.lean · wm__gh_jkivilin_76604eaf_1

theorem prod_one_add (z : Fin n → ZMod 2) : ∏ i, (1 + z i) = if z = 0 then 1 else 0 := by
  simp_rw [one_add_eq_ite]
  rw [Fintype.prod_boole]
  simp [funext_iff]

theorem prod_one_add_add (z x : Fin n → ZMod 2) :
    ∏ i, (1 + z i + x i) = if z = x then 1 else 0 := by
  simp_rw [one_add_add_eq_ite]
  rw [Fintype.prod_boole]
  simp [funext_iff]

theorem eval_graphPoly (x y z : Fin n → ZMod 2) :
    eval (Sum.elim x (Sum.elim y z)) (graphPoly n) = if z = F n x y then 1 else 0 := by
  have hQ : eval (Sum.elim x (Sum.elim y z)) (Qpoly n (fun j => Sum.inr (Sum.inl j))) = Q n y := by
    rw [eval_Qpoly]; rfl
  have hA : eval (Sum.elim x (Sum.elim y z)) (polyA n) = if z = 0 then 1 else 0 := by
    rw [← prod_one_add]; simp [polyA]
  have hB : eval (Sum.elim x (Sum.elim y z)) (polyB n) = if z = x then 1 else 0 := by
    rw [← prod_one_add_add]; simp [polyB]
  rw [graphPoly, map_add, map_mul, map_sub, hQ, hA, hB]
  rcases zmod2_cases (Q n y) with h | h
  · have hF : F n x y = 0 := by funext i; simp [F, h]
    rw [h, hF]; ring
  · have hF : F n x y = x := by funext i; simp [F, h]
    rw [h, hF]; ring

end Graph

/-- T1: the graph indicator of `F` has a multilinear F₂ polynomial of degree at most `n + 2`. -/
theorem graph_degree (n : ℕ) : GraphDegLe (F n) (n + 2) :=
  ⟨graphPoly n, degreeOf_graphPoly n, totalDegree_graphPoly n, eval_graphPoly n⟩

/-! ## T2: the Walsh spectrum -/

theorem chi_zero : chi 0 = 1 := by simp [chi]

theorem chi_one : chi 1 = -1 := by simp [chi]

theorem chi_add (c d : ZMod 2) : chi (c + d) = chi c * chi d := by
  rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
    simp [chi, one_add_one_z2]

theorem abs_chi (c : ZMod 2) : |chi c| = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp [chi]

theorem chi_mul_split (s q : ZMod 2) :
    chi (s * q) = (1 + chi s) / 2 + (1 - chi s) / 2 * chi q := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl <;>
    simp [chi]

theorem dot_add_left {n : ℕ} (u w x : Fin n → ZMod 2) : dot (u + w) x = dot u x + dot w x := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_add_right {n : ℕ} (u x w : Fin n → ZMod 2) : dot u (x + w) = dot u x + dot u w := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_single {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n) : dot u (Pi.single i 1) = u i := by
  simp [dot, Pi.single_apply]

theorem dot_F {n : ℕ} (a x y : Fin n → ZMod 2) : dot a (F n x y) = dot a x * Q n y := by
  simp [dot, F, sum_mul, mul_assoc]

theorem dot_cons {n : ℕ} (b c : ZMod 2) (u v : Fin n → ZMod 2) :
    dot (Fin.cons b u : Fin (n + 1) → ZMod 2) (Fin.cons c v) = b * c + dot u v := by
  simp [dot, Fin.sum_univ_succ]

/-- Character orthogonality: `∑_x (-1)^(γ·x) = 2^n [γ = 0]`. -/
theorem sum_chi_dot {n : ℕ} (γ : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, chi (dot γ x) = if γ = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [dot, chi]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have h1 : γ i = 1 := (zmod2_cases _).resolve_left hi
    have hS : ∑ x : Fin n → ZMod 2, chi (dot γ x) = -∑ x : Fin n → ZMod 2, chi (dot γ x) := by
      calc ∑ x : Fin n → ZMod 2, chi (dot γ x)
          = ∑ x : Fin n → ZMod 2, chi (dot γ (x + Pi.single i 1)) :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1))
              (fun x => chi (dot γ (x + Pi.single i 1))) (fun x => chi (dot γ x))
              (fun _ => rfl)).symm
        _ = ∑ x : Fin n → ZMod 2, -chi (dot γ x) := by
            apply sum_congr rfl; intro x _
            rw [dot_add_right, dot_single, h1, chi_add, chi_one]; ring
        _ = -∑ x : Fin n → ZMod 2, chi (dot γ x) := sum_neg_distrib _
    linarith

theorem sum_cons' {n : ℕ} (f : (Fin (n + 1) → ZMod 2) → ℝ) :
    ∑ y, f y = ∑ u : ZMod 2, ∑ y : Fin n → ZMod 2, f (Fin.cons u y) := by
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply]

theorem cons_cons_apply {n : ℕ} (u v : ZMod 2) (y : Fin n → ZMod 2) (m : ℕ) (hm : m < n + 2)
    (k : ℕ) (hk : k < n) (h : m = k + 2) :
    (Fin.cons u (Fin.cons v y : Fin (n + 1) → ZMod 2) : Fin (n + 2) → ZMod 2) ⟨m, hm⟩ =
      y ⟨k, hk⟩ := by
  subst h; rfl

theorem Q_cons {n : ℕ} (u v : ZMod 2) (y : Fin n → ZMod 2) :
    Q (n + 2) (Fin.cons u (Fin.cons v y : Fin (n + 1) → ZMod 2)) = u * v + Q n y := by
  have hk : n / 2 + 1 = (n + 2) / 2 := by omega
  unfold Q
  rw [← Fin.sum_congr' _ hk, Fin.sum_univ_succ]
  congr 1

/-- Unnormalized Walsh transform of `(-1)^Q`. -/
def W (n : ℕ) (β : Fin n → ZMod 2) : ℝ := ∑ y : Fin n → ZMod 2, chi (Q n y + dot β y)

theorem P_val (b0 b1 : ZMod 2) :
    ∑ u : ZMod 2, ∑ v : ZMod 2, chi (u * v + b0 * u + b1 * v) = 2 * chi (b0 * b1) := by
  rcases zmod2_cases b0 with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl <;>
    simp [sum_zmod2, chi, one_add_one_z2] <;> norm_num

theorem W_cons {n : ℕ} (b0 b1 : ZMod 2) (β : Fin n → ZMod 2) :
    W (n + 2) (Fin.cons b0 (Fin.cons b1 β : Fin (n + 1) → ZMod 2)) =
      2 * chi (b0 * b1) * W n β := by
  unfold W
  rw [sum_cons']
  simp_rw [sum_cons' (n := n), Q_cons, dot_cons]
  have : ∀ u v : ZMod 2, ∀ y : Fin n → ZMod 2,
      chi (u * v + Q n y + (b0 * u + (b1 * v + dot β y))) =
        chi (u * v + b0 * u + b1 * v) * chi (Q n y + dot β y) := by
    intro u v y
    rw [← chi_add]; congr 1; ring
  simp_rw [this, ← mul_sum, ← sum_mul]
  rw [P_val]

theorem W_L1 : ∀ n : ℕ, ∑ β : Fin n → ZMod 2, |W n β| = (2 : ℝ) ^ (n + n / 2)
  | 0 => by simp [W, Q, dot, chi]
  | 1 => by
    have h : ∀ β : Fin 1 → ZMod 2, W 1 β = if β = 0 then (2 : ℝ) ^ 1 else 0 := by
      intro β
      rw [← sum_chi_dot]
      simp [W, Q]
    simp_rw [h, apply_ite (abs : ℝ → ℝ), abs_zero]
    simp
  | n + 2 => by
    rw [sum_cons']
    simp_rw [sum_cons' (n := n), W_cons, abs_mul, abs_chi, ← mul_sum, W_L1 n]
    simp
    rw [show n + 2 + (n / 2 + 1) = (n + n / 2) + 3 by omega]
    ring

theorem cons_zero_zero' {n : ℕ} :
    (Fin.cons (0 : ZMod 2) (Fin.cons (0 : ZMod 2) (0 : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2) :
      Fin (n + 2) → ZMod 2) = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.cases ?_ (fun k => ?_) j <;> simp

theorem W_zero : ∀ n : ℕ, W n 0 = (2 : ℝ) ^ (n - n / 2)
  | 0 => by simp [W, Q, dot, chi]
  | 1 => by simp [W, Q, dot, chi]
  | n + 2 => by
    rw [← cons_zero_zero', W_cons, W_zero n]
    have hk : n + 2 - (n + 2) / 2 = (n - n / 2) + 1 := by omega
    rw [hk, pow_succ]
    simp [chi_zero]
    ring

/-- Splitting the Walsh sum into the two `x`-classes `α` and `α + a`. -/
theorem inner_sum {n : ℕ} (a α β : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, chi (dot a (F n x y) + dot α x + dot β y) =
      (∑ x : Fin n → ZMod 2, chi (dot α x) + ∑ x : Fin n → ZMod 2, chi (dot (α + a) x)) / 2 *
          ∑ y : Fin n → ZMod 2, chi (dot β y) +
        (∑ x : Fin n → ZMod 2, chi (dot α x) - ∑ x : Fin n → ZMod 2, chi (dot (α + a) x)) / 2 *
          W n β := by
  calc ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, chi (dot a (F n x y) + dot α x + dot β y)
      = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          ((chi (dot α x) + chi (dot (α + a) x)) / 2 * chi (dot β y) +
            (chi (dot α x) - chi (dot (α + a) x)) / 2 * chi (Q n y + dot β y)) := by
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
        rw [dot_F, chi_add, chi_add, chi_mul_split, dot_add_left, chi_add, chi_add]
        ring
    _ = ∑ x : Fin n → ZMod 2,
          ((chi (dot α x) + chi (dot (α + a) x)) / 2 * ∑ y : Fin n → ZMod 2, chi (dot β y) +
            (chi (dot α x) - chi (dot (α + a) x)) / 2 * W n β) := by
        apply sum_congr rfl; intro x _
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        rfl
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_div, ← sum_div, sum_add_distrib,
          sum_sub_distrib]

theorem four_pow (n : ℕ) : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num

/-- T2 (exact form): for every nonzero `a`, the Walsh absolute sum is `1 + 2^m - 2^-m`. -/
theorem walshL1_eq (n : ℕ) (a : Fin n → ZMod 2) (ha : a ≠ 0) :
    walshL1 (F n) a = 1 + 2 ^ (n / 2) - ((2 : ℝ) ^ (n / 2))⁻¹ := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hm : n / 2 ≤ n := Nat.div_le_self n 2
  -- normalized transform of (-1)^Q
  set h : (Fin n → ZMod 2) → ℝ := fun β => ((2 : ℝ) ^ n)⁻¹ * W n β with hdef
  have hL1 : ∑ β, |h β| = 2 ^ (n / 2) := by
    simp only [hdef, abs_mul, ← mul_sum, W_L1, abs_inv, abs_pow, abs_two]
    rw [pow_add]; field_simp
  have h0 : h 0 = ((2 : ℝ) ^ (n / 2))⁻¹ := by
    simp only [hdef, W_zero]
    rw [show (2 : ℝ) ^ n = 2 ^ (n - n / 2) * 2 ^ (n / 2) by rw [← pow_add, Nat.sub_add_cancel hm]]
    field_simp
  have h0le : h 0 ≤ 1 := by rw [h0]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h0pos : 0 < h 0 := by rw [h0]; positivity
  -- the Walsh coefficient at α
  have hcoef : ∀ α β : Fin n → ZMod 2,
      (4 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          chi (dot a (F n x y) + dot α x + dot β y) =
        (if α = 0 then ((if β = 0 then 1 else 0) + h β) / 2 else 0) +
        (if α = a then ((if β = 0 then 1 else 0) - h β) / 2 else 0) := by
    intro α β
    rw [inner_sum, sum_chi_dot, sum_chi_dot, sum_chi_dot, four_pow]
    have hαa : α + a = 0 ↔ α = a := add_eq_zero_iff_eq' α a
    by_cases hα0 : α = 0
    · subst hα0
      simp only [zero_add, ite_eq_right ha, ite_eq_right (Ne.symm ha), ite_true, hdef]
      by_cases hβ : β = 0
      · simp only [ite_eq_left hβ]; field_simp; ring
      · simp only [ite_eq_right hβ]; field_simp; ring
    · by_cases hαa2 : α = a
      · subst hαa2
        have haa : α + α = 0 := (add_eq_zero_iff_eq' α α).mpr rfl
        simp only [ite_eq_right hα0, ite_eq_left haa, ite_true, hdef]
        by_cases hβ : β = 0
        · simp only [ite_eq_left hβ]; field_simp; ring
        · simp only [ite_eq_right hβ]; field_simp; ring
      · have : ¬ α + a = 0 := fun e => hαa2 (hαa.mp e)
        simp only [ite_eq_right hα0, ite_eq_right this, ite_eq_right hαa2]
        ring
  unfold walshL1
  simp_rw [hcoef]
  rw [Fintype.sum_eq_add 0 a (Ne.symm ha) (fun α hα => by simp [hα.1, hα.2])]
  simp only [ite_true, ite_eq_right (Ne.symm ha), ite_eq_right ha, add_zero, zero_add]
  rw [← sum_add_distrib]
  have hpt : ∀ β : Fin n → ZMod 2,
      |((if β = 0 then 1 else 0) + h β) / 2| + |((if β = 0 then 1 else 0) - h β) / 2| =
        |h β| + (if β = 0 then 1 - h 0 else 0) := by
    intro β
    by_cases hβ : β = 0
    · subst hβ
      simp only [ite_true]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_pos h0pos]
      ring
    · simp only [ite_eq_right hβ, zero_add, zero_sub, abs_div, abs_neg, add_zero]
      norm_num
  simp_rw [hpt]
  rw [sum_add_distrib, hL1, Fintype.sum_ite_eq' (0 : Fin n → ZMod 2), h0]
  ring

/-- T2 (lower bound form). -/
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/dcec5487588d/sp326/lean/Sp326Check.lean · wm__gh_jkivilin_76604eaf_2
theorem walshL1_ge (n : ℕ) (a : Fin n → ZMod 2) (ha : a ≠ 0) :
    (2 : ℝ) ^ (n / 2) ≤ walshL1 (F n) a := by
  rw [walshL1_eq n a ha]
  have : ((2 : ℝ) ^ (n / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  linarith

/-! ## T3: the card's hypothesis holds for `n ≥ 4`, and the bound `n^C` fails for large `n` -/

theorem two_le_log (n : ℕ) (hn : 4 ≤ n) : 2 ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)

/-- T3a: the card's degree hypothesis holds for `n ≥ 4`. -/
theorem hyp_degree (n : ℕ) (hn : 4 ≤ n) : GraphDegLe (F n) (n + Nat.log 2 n) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := graph_degree n
  exact ⟨p, hp1, hp2.trans (by have := two_le_log n hn; omega), hp3⟩

theorem eventually_pow_lt (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ K < 2 ^ (n / 2) := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ K)⁻¹ := by positivity
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds h3))
  refine ⟨2 * K0 + 2, fun n hn => ?_⟩
  have hk1 : 1 ≤ n / 2 := by omega
  have hkK : K0 ≤ n / 2 := by omega
  have hnk : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
  have hb := hK0 (n / 2) hkK
  have h2k : (0 : ℝ) < 2 ^ (n / 2) := by positivity
  rw [div_lt_iff₀ h2k] at hb
  calc (n : ℝ) ^ K ≤ (3 * ((n / 2 : ℕ) : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) hnk K
    _ = 3 ^ K * ((n / 2 : ℕ) : ℝ) ^ K := mul_pow _ _ _
    _ < 3 ^ K * (((3 : ℝ) ^ K)⁻¹ * 2 ^ (n / 2)) := by
        apply mul_lt_mul_of_pos_left hb; positivity
    _ = 2 ^ (n / 2) := by field_simp

/-- T3b: for every `C`, all large `n`, and every nonzero `a`, the Walsh absolute sum exceeds `n^C`. -/
theorem beats_every_C (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : Fin n → ZMod 2, a ≠ 0 → (n : ℝ) ^ C < walshL1 (F n) a := by
  obtain ⟨N0, hN0⟩ := eventually_pow_lt ⌈C⌉₊
  refine ⟨max N0 1, fun n hn a ha => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
  calc (n : ℝ) ^ C ≤ (n : ℝ) ^ (⌈C⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil C)
    _ = (n : ℝ) ^ ⌈C⌉₊ := Real.rpow_natCast _ _
    _ < 2 ^ (n / 2) := hN0 n (le_of_max_le_left hn)
    _ ≤ walshL1 (F n) a := walshL1_ge n a ha

/-- T3c: the card's question has answer NO, witnessed by the reply's family. -/
theorem card_answer_no : ¬ CardYes := by
  rintro ⟨C, N, h⟩
  obtain ⟨N1, hN1⟩ := beats_every_C C
  have hn : max (max N N1) 4 ≥ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : max (max N N1) 4 ≥ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn4 : 4 ≤ max (max N N1) 4 := le_max_right _ _
  obtain ⟨a, b, ha, -, -, hle, -, -⟩ :=
    h _ hn (F _) (coord_cubic _) (hyp_degree _ hn4)
  exact absurd hle (not_le.mpr (hN1 _ hn1 a ha))

end Sp326

#print axioms Sp326.coord_cubic
#print axioms Sp326.graph_degree
#print axioms Sp326.walshL1_eq
#print axioms Sp326.walshL1_ge
#print axioms Sp326.hyp_degree
#print axioms Sp326.beats_every_C
#print axioms Sp326.card_answer_no

-- End of nexp-cards/rungs/dcec5487588d/sp326/lean/Sp326Check.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_76604eaf
