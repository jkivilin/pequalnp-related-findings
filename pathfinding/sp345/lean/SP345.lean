import PEqualNP.Defs.ProofComplexityLin
import PEqualNP.Defs.ProofComplexityPC
import PEqualNP.Defs.ProofComplexityGeneral
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Exp

/-
  pathfinding/sp345/lean/SP345.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_e484c4f7.
-/

/-!
# Side project 345: Braun's generic criterion on the hub definitions

`BraunGenericCriterion` is the statement (no proof) of Theorem 9.1 of Braun,
arXiv 2609.23015 (unrefereed), for a set `I` of linear clauses with a covering family `A`.
The merged hub result L-pcx-041 is the special case where `I` comes from a CNF and the
covering family is its own clauses (`linClausePoly_linOfClause` below links the two
clause-polynomial conventions).

Proved here, Mathlib and `PEqualNP.Defs` only:
* `linClausePoly_linOfClause`: on ordinary clauses the linear clause polynomial is the hub's
  `clausePoly`;
* `eval_linClausePoly_eq_zero_iff`: at a Boolean point the linear clause polynomial vanishes
  exactly when the point satisfies the linear clause;
* `complementary_pair_refutes`: Braun's Remark 9.4, complementary-pair case;
* `separated_eq_bot_of_refutable`: once `1` is derivable in degree `B`, the only space of
  polynomials of degree at most `B` separated at degree `B` is zero.
-/

namespace SP345

open MvPolynomial PEqualNP.ProofComplexity

/-- The clause polynomial of a linear clause over the two-element field: the product, over
its equations `(f, b)`, of `∑ v ∈ f, X v + b`. At a Boolean point a factor is `0` exactly when
its equation holds, so the product is `1` exactly when the linear clause is false. -/
noncomputable def linClausePoly {V : Type} (A : LinClause V) : MvPolynomial V (ZMod 2) :=
  ∏ q ∈ A, ((∑ v ∈ q.1, X v) + if q.2 = true then 1 else 0)

/-- Braun, arXiv 2609.23015, Theorem 9.1 (generic criterion), stated on the hub's Res(⊕)
derivations (resolution on a linear form plus semantic weakening, the first rule convention
of Braun's Section 1) and the hub's degree-bounded polynomial calculus `PCDerivable`.
`I`: the initial linear clauses; `A`: a covering family of width at most `w`; `F`: any base
containing the Boolean axioms and the clause polynomials of the `A j`; `U`: a space of
polynomials of degree at most `k` meeting the degree-`B` consequences of `F` only in zero,
`B = k (max (2h + w) (4h + 1) + 1)`. -/
def BraunGenericCriterion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Set (LinClause V)) (J : Type) [Fintype J]
    (A : J → LinClause V) (F : Set (MvPolynomial V (ZMod 2))) (w h k : ℕ)
    (U : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))) (π : List (LinClause V)),
    (∀ j, (A j).card ≤ w) →
    (∀ C ∈ I, ∃ j, ∀ a : V → Bool, LinClauseSat a (A j) → LinClauseSat a C) →
    (∀ v : V, X v * X v + X v ∈ F) →
    (∀ j, linClausePoly (A j) ∈ F) →
    1 ≤ h → 1 ≤ k → h * (k + 1) + 1 ≤ Fintype.card V →
    (∀ f ∈ U, f.totalDegree ≤ k) →
    (∀ f ∈ U, f ≠ 0 → ¬ PCDerivable F (k * (max (2 * h + w) (4 * h + 1) + 1)) f) →
    IsLinDerivation I π → (∅ : LinClause V) ∈ π →
    Module.finrank (ZMod 2) U ≤
      (3 * π.length + Fintype.card J) * (Fintype.card V - h * (k + 1) - 1 + k).choose k

theorem linClausePoly_linOfClause {V : Type} [DecidableEq V] (C : Clause V) :
    linClausePoly (linOfClause C) = clausePoly C := by
  unfold linClausePoly linOfClause clausePoly
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    rintro ⟨v, b⟩ _
    cases b <;> simp [add_comm]
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq, Finset.singleton_inj] at hxy
    exact Prod.ext hxy.1 hxy.2

/-- The Boolean point of an assignment. -/
def boolPt {V : Type} (a : V → Bool) : V → ZMod 2 := fun v => if a v = true then 1 else 0

theorem eval_linClausePoly_eq_zero_iff {V : Type} (A : LinClause V) (a : V → Bool) :
    eval (boolPt a) (linClausePoly A) = 0 ↔ LinClauseSat a A := by
  unfold linClausePoly LinClauseSat
  rw [map_prod, Finset.prod_eq_zero_iff]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  rcases q with ⟨f, b⟩
  have hsum : eval (boolPt a) (∑ v ∈ f, X v) =
      ((f.filter (fun v => a v = true)).card : ZMod 2) := by
    rw [map_sum]
    simp only [eval_X, boolPt]
    rw [Finset.sum_boole]
  unfold LinEqSat
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hsum, add_zero, iff_false]
    rw [ZMod.natCast_eq_zero_iff_even, Nat.not_odd_iff_even]
  · simp only [↓reduceIte, map_add, hsum, map_one, iff_true]
    rw [← ZMod.natCast_eq_one_iff_odd]
    constructor
    · intro h
      have h2 := congrArg (· + 1) h
      simp only [add_assoc] at h2
      rw [show (1 : ZMod 2) + 1 = 0 from rfl, add_zero, zero_add] at h2
      exact h2
    · intro h
      rw [h]
      rfl

theorem complementary_pair_refutes {σ : Type} (F : Set (MvPolynomial σ (ZMod 2)))
    (L : MvPolynomial σ (ZMod 2)) (hL : L ∈ F) (hL1 : L + 1 ∈ F) (hdeg : L.totalDegree ≤ 1) :
    PCRefutable F 1 := by
  have h1 : (L + 1).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le hdeg (by simp))
  have hd := PCDerivable.add (PCDerivable.ax hL hdeg) (PCDerivable.ax hL1 h1)
  have e : L + (L + 1) = (1 : MvPolynomial σ (ZMod 2)) := by
    rw [← add_assoc, ← two_smul (ZMod 2) L, show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
  unfold PCRefutable
  rwa [e] at hd

/-- Over the two-element field a scalar multiple of a derived line is derived. -/
theorem pcDerivable_smul {σ : Type} {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (c : ZMod 2) {p : MvPolynomial σ (ZMod 2)} (hp : PCDerivable F B p) :
    PCDerivable F B (c • p) := by
  have hc : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with rfl | rfl
  · rw [zero_smul]
    exact PCDerivable.zero
  · rw [one_smul]
    exact hp

/-- `X i * monomial s 1` is the monomial with exponent `s + single i 1`. -/
theorem X_mul_monomial_one {σ : Type} (i : σ) (s : σ →₀ ℕ) :
    (X i * monomial s (1 : ZMod 2)) = monomial (s + Finsupp.single i 1) 1 := by
  rw [X, monomial_mul_monomial, one_mul, add_comm]

/-- From a derivation of `1` in degree `B`, every monomial of degree at most `B` is derived:
multiply by one variable at a time; every intermediate line has degree at most `B`. -/
theorem pcDerivable_monomial_of_refutable {σ : Type} {F : Set (MvPolynomial σ (ZMod 2))}
    {B : ℕ} (h1 : PCRefutable F B) :
    ∀ (n : ℕ) (s : σ →₀ ℕ), (s.sum fun _ e => e) = n → n ≤ B →
      PCDerivable F B (monomial s (1 : ZMod 2)) := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    have hs0 : s = 0 := by
      ext i
      by_contra hne
      have hle : s i ≤ s.sum fun _ e => e := by
        have hi : i ∈ s.support := Finsupp.mem_support_iff.mpr hne
        exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
      rw [hs] at hle
      exact hne (Nat.le_zero.mp hle)
    subst hs0
    unfold PCRefutable at h1
    rwa [monomial_zero', C_1]
  | succ n ih =>
    intro s hs hn
    have hne : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    set s' := s - Finsupp.single i 1 with hs'
    have hsplit : s' + Finsupp.single i 1 = s := tsub_add_cancel_of_le hle
    have hsum : (s'.sum fun _ e => e) = n := by
      have := hs
      rw [← hsplit, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at this
      omega
    have hd := ih s' hsum (by omega)
    have hdeg : (X i * monomial s' (1 : ZMod 2)).totalDegree ≤ B := by
      rw [X_mul_monomial_one, hsplit, totalDegree_monomial _ one_ne_zero, hs]
      exact hn
    have := PCDerivable.mulX i hd hdeg
    rwa [X_mul_monomial_one, hsplit] at this

/-- Braun's "step from a derivation of one" (Remark 9.4): if `1` is derivable in degree `B`,
then every polynomial of degree at most `B` is derivable in degree `B`, so a space of such
polynomials separated at degree `B` is zero. -/
theorem separated_eq_bot_of_refutable {σ : Type} {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (h1 : PCRefutable F B) (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (hdeg : ∀ f ∈ U, f.totalDegree ≤ B) (hsep : ∀ f ∈ U, f ≠ 0 → ¬ PCDerivable F B f) :
    U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hne
  apply hsep f hf hne
  rw [f.as_sum]
  apply Finset.sum_induction _ (fun p => PCDerivable F B p)
  · intro a b ha hb
    exact PCDerivable.add ha hb
  · exact PCDerivable.zero
  · intro s hs
    have hm := pcDerivable_monomial_of_refutable h1 _ s rfl
      ((le_totalDegree hs).trans (hdeg f hf))
    have := pcDerivable_smul (f.coeff s) hm
    rwa [smul_monomial, smul_eq_mul, mul_one] at this

theorem choose_sub_le_exp (v r k : ℕ) (hr : r ≤ v) :
    (((v - r + k).choose k : ℕ) : ℝ) ≤
      Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) * (((v + k).choose k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha := Nat.add_one_mul_choose_eq (v - r + k) k
    have hb := Nat.add_one_mul_choose_eq (v + k) k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : ((v - r : ℕ) : ℝ) = (v : ℝ) - r := Nat.cast_sub hr
    set N : ℝ := (v : ℝ) + k + 1 with hN
    have hNpos : 0 < N := by positivity
    have ha' : (((v - r + (k + 1)).choose (k + 1) : ℕ) : ℝ) =
        ((v - r + k).choose k : ℝ) * (N - r) / ((k : ℝ) + 1) := by
      rw [eq_div_iff hk.ne', hN]
      have := congrArg (fun n : ℕ => (n : ℝ)) ha
      push_cast at this
      rw [show v - r + (k + 1) = v - r + k + 1 by omega, hcast] at *
      rw [hcast] at this
      linarith
    have hb' : (((v + (k + 1)).choose (k + 1) : ℕ) : ℝ) =
        ((v + k).choose k : ℝ) * N / ((k : ℝ) + 1) := by
      rw [eq_div_iff hk.ne', hN]
      have := congrArg (fun n : ℕ => (n : ℝ)) hb
      push_cast at this
      rw [show v + (k + 1) = v + k + 1 by omega]
      linarith
    rw [ha', hb']
    have hrv : (r : ℝ) ≤ v := by exact_mod_cast hr
    have hNr : 0 ≤ N - r := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [hN]; linarith
    have hstep : N - r ≤ N * Real.exp (-((r : ℝ) / N)) := by
      have := Real.add_one_le_exp (-((r : ℝ) / N))
      have h2 : N - r = N * (-((r : ℝ) / N) + 1) := by field_simp; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left this hNpos.le
    have hmono : Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) ≤ Real.exp (-((r : ℝ) * k / N)) := by
      apply Real.exp_le_exp.mpr
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hpos
        have hvk : (0 : ℝ) < (v : ℝ) + k := by positivity
        apply neg_le_neg
        apply div_le_div_of_nonneg_left (by positivity) hvk (by rw [hN]; linarith)
    have hexp : Real.exp (-((r : ℝ) * k / N)) * Real.exp (-((r : ℝ) / N)) =
        Real.exp (-((r : ℝ) * ((k + 1 : ℕ) : ℝ) / ((v : ℝ) + ((k + 1 : ℕ) : ℝ)))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      rw [hN]
      field_simp
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp345/lean/SP345.lean · wm__gh_jkivilin_e484c4f7_1
      ring
    rw [← hexp]
    have hB : (0 : ℝ) ≤ ((v + k).choose k : ℝ) := by positivity
    calc ((v - r + k).choose k : ℝ) * (N - r) / ((k : ℝ) + 1)
        ≤ (Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) * ((v + k).choose k : ℝ)) * (N - r)
            / ((k : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right _ hk.le
          exact mul_le_mul_of_nonneg_right ih hNr
      _ ≤ (Real.exp (-((r : ℝ) * k / N)) * ((v + k).choose k : ℝ)) *
            (N * Real.exp (-((r : ℝ) / N))) / ((k : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right _ hk.le
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmono hB) hstep hNr
          positivity
      _ = Real.exp (-((r : ℝ) * k / N)) * Real.exp (-((r : ℝ) / N)) *
            (((v + k).choose k : ℝ) * N / ((k : ℝ) + 1)) := by ring

/-- The step from (9.1) to the density form of Braun's Corollary 9.2. -/
theorem density_of_bound (d M v h k : ℕ) (hv : h * (k + 1) + 1 ≤ v)
    (hd : d ≤ M * (v - h * (k + 1) - 1 + k).choose k) :
    (d : ℝ) / ((v + k).choose k : ℝ) * Real.exp ((h : ℝ) * k ^ 2 / ((v : ℝ) + k)) ≤ M := by
  set r := h * (k + 1) + 1 with hr
  have hsub : v - h * (k + 1) - 1 = v - r := by omega
  rw [hsub] at hd
  have hc := choose_sub_le_exp v r k hv
  have hpos : (0 : ℝ) < ((v + k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hvk : (0 : ℝ) < (v : ℝ) + k := by
    have : (1 : ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hd' : (d : ℝ) ≤ (M : ℝ) * Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) *
      ((v + k).choose k : ℝ) := by
    have : (d : ℝ) ≤ (M : ℝ) * ((v - r + k).choose k : ℝ) := by exact_mod_cast hd
    calc (d : ℝ) ≤ (M : ℝ) * ((v - r + k).choose k : ℝ) := this
      _ ≤ (M : ℝ) * (Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) * ((v + k).choose k : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)
      _ = _ := by ring
  have hq : (d : ℝ) / ((v + k).choose k : ℝ) ≤
      (M : ℝ) * Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) := by
    rw [div_le_iff₀ hpos]; exact hd'
  have hrk : (h : ℝ) * k ^ 2 ≤ (r : ℝ) * k := by
    rw [hr]; push_cast
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hexp : Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) *
      Real.exp ((h : ℝ) * k ^ 2 / ((v : ℝ) + k)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have := div_le_div_of_nonneg_right hrk hvk.le
    linarith
  calc (d : ℝ) / ((v + k).choose k : ℝ) * Real.exp ((h : ℝ) * k ^ 2 / ((v : ℝ) + k))
      ≤ (M : ℝ) * Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) *
          Real.exp ((h : ℝ) * k ^ 2 / ((v : ℝ) + k)) :=
        mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
    _ = (M : ℝ) * (Real.exp (-((r : ℝ) * k / ((v : ℝ) + k))) *
          Real.exp ((h : ℝ) * k ^ 2 / ((v : ℝ) + k))) := by ring
    _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg M)
    _ = M := mul_one _

/-- Braun's Corollary 9.2 (density form) from the generic criterion. -/
theorem corollary_9_2_of_criterion (hcrit : BraunGenericCriterion)
    (V : Type) [Fintype V] [DecidableEq V] (I : Set (LinClause V)) (J : Type) [Fintype J]
    (A : J → LinClause V) (F : Set (MvPolynomial V (ZMod 2))) (w h k : ℕ)
    (U : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))) (π : List (LinClause V))
    (hw : ∀ j, (A j).card ≤ w)
    (hcov : ∀ C ∈ I, ∃ j, ∀ a : V → Bool, LinClauseSat a (A j) → LinClauseSat a C)
    (hbool : ∀ v : V, X v * X v + X v ∈ F) (hA : ∀ j, linClausePoly (A j) ∈ F)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hv : h * (k + 1) + 1 ≤ Fintype.card V)
    (hdeg : ∀ f ∈ U, f.totalDegree ≤ k)
    (hsep : ∀ f ∈ U, f ≠ 0 → ¬ PCDerivable F (k * (max (2 * h + w) (4 * h + 1) + 1)) f)
    (hπ : IsLinDerivation I π) (hempty : (∅ : LinClause V) ∈ π) :
    (Module.finrank (ZMod 2) U : ℝ) / ((Fintype.card V + k).choose k : ℝ) *
        Real.exp ((h : ℝ) * k ^ 2 / ((Fintype.card V : ℝ) + k)) ≤
      ((3 * π.length + Fintype.card J : ℕ) : ℝ) :=
  density_of_bound _ _ _ _ _ hv
    (hcrit V I J A F w h k U π hw hcov hbool hA hh hk hv hdeg hsep hπ hempty)

end SP345

-- End of pathfinding/sp345/lean/SP345.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_e484c4f7
