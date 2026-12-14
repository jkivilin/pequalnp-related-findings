import Mathlib

/-
  cggm-self-reduction/SelfReduction.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8a131a14.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Assignment polynomials of Boolean functions and the verification of branching programs

Chukhin–Gajulapalli–Golovnev–Mihajlin, arXiv 2611.07972, §6.2: the polynomial `P_R^(d)`, the
recurrence along a branching program, and the soundness of Lemma 6.3.  No running times.
-/

namespace SP98

open MvPolynomial
open scoped Classical

theorem ifp {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem ifn {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]

variable {n d : ℕ} (blk : Fin n → Fin d) (A : Type) [CommRing A]

/-- The variables `x_{j,τ}`: a block `j` and a local assignment `τ` to the inputs of block `j`.
Input `i` lies in block `blk i`. -/
abbrev Var := (j : Fin d) × ({i : Fin n // blk i = j} → Bool)

/-- The restriction of an assignment to block `j`. -/
def loc (μ : Fin n → Bool) (j : Fin d) : {i : Fin n // blk i = j} → Bool := fun i => μ i.1

/-- The monomial of an assignment: one variable from every block. -/
noncomputable def mon (μ : Fin n → Bool) : MvPolynomial (Var blk) A := ∏ j : Fin d, X ⟨j, loc blk μ j⟩

/-- **The assignment polynomial `P_R^(d)`** (paper, §6.1): the sum of the monomials of the satisfying
assignments. (The paper's *partition polynomial* is a different object, `Z_S`.) -/
noncomputable def P (R : (Fin n → Bool) → Bool) : MvPolynomial (Var blk) A :=
  ∑ μ : Fin n → Bool, if R μ = true then mon blk A μ else 0

/-- The variables kept by `χ_{i,s}`: all except those of the block of `i` that give input `i` the
value `¬s`. -/
def keep (i : Fin n) (s : Bool) (v : Var blk) : Prop := ∀ h : blk i = v.1, v.2 ⟨i, h⟩ = s

/-- The substitution `x ↦ χ_{i,s} ⊙ x`. -/
noncomputable def sub (i : Fin n) (s : Bool) : MvPolynomial (Var blk) A →ₐ[A] MvPolynomial (Var blk) A :=
  aeval (fun v => if keep blk i s v then X v else 0)

theorem sub_mon (i : Fin n) (s : Bool) (μ : Fin n → Bool) :
    sub blk A i s (mon blk A μ) = if μ i = s then mon blk A μ else 0 := by
  unfold mon sub
  rw [map_prod]
  simp only [aeval_X]
  by_cases h : μ i = s
  · rw [ifp h]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ifp]
    intro hj
    exact h
  · rw [ifn h]
    apply Finset.prod_eq_zero (Finset.mem_univ (blk i))
    rw [ifn]
    intro hk
    exact h (hk rfl)

theorem sub_P (i : Fin n) (s : Bool) (R : (Fin n → Bool) → Bool) :
    sub blk A i s (P blk A R) = ∑ μ : Fin n → Bool, if (R μ = true ∧ μ i = s) then mon blk A μ else 0 := by
  unfold P
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hR : R μ = true
  · rw [ifp hR, sub_mon]
    by_cases hs : μ i = s
    · rw [ifp hs, ifp ⟨hR, hs⟩]
    · rw [ifn hs, ifn (fun h => hs h.2)]
  · rw [ifn hR, map_zero, ifn (fun h => hR h.1)]

/-- **The recurrence of §6.2.** If `R` equals `R0` where input `i` is 0 and `R1` where it is 1,
then `P_R(x) = P_R0(χ_{i,0} ⊙ x) + P_R1(χ_{i,1} ⊙ x)`. -/
theorem recurrence (i : Fin n) (R R0 R1 : (Fin n → Bool) → Bool)
    (h : ∀ μ, R μ = if μ i = true then R1 μ else R0 μ) :
    P blk A R = sub blk A i false (P blk A R0) + sub blk A i true (P blk A R1) := by
  rw [sub_P, sub_P, ← Finset.sum_add_distrib]
  unfold P
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [h μ]
  cases hi : μ i <;> cases h0 : R0 μ <;> cases h1 : R1 μ <;> simp

/-- Assignments correspond to families of local assignments. -/
def famEquiv : (Fin n → Bool) ≃ ((j : Fin d) → {i : Fin n // blk i = j} → Bool) where
  toFun := loc blk
  invFun := fun p i => p (blk i) ⟨i, rfl⟩
  left_inv := fun _ => rfl
  right_inv := fun p => by
    funext j ⟨i, h⟩
    subst h
    rfl

/-- **`P_accept`**: the polynomial of the constant-one function is the product of the block sums. -/
theorem P_true : P blk A (fun _ => true) =
    ∏ j : Fin d, ∑ τ : {i : Fin n // blk i = j} → Bool, (X ⟨j, τ⟩ : MvPolynomial (Var blk) A) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  unfold P mon
  simp only [ite_true]
  exact Fintype.sum_equiv (famEquiv blk) _ _ (fun μ => rfl)

/-- **`P_reject`**. -/
theorem P_false : P blk A (fun _ => false) = 0 := by
  unfold P
  simp

/-- The Boolean point `e(ν)` that encodes the assignment `ν`. -/
noncomputable def pt (ν : Fin n → Bool) : Var blk → A := fun v => if v.2 = loc blk ν v.1 then 1 else 0

theorem eval_mon (μ ν : Fin n → Bool) : eval (pt blk A ν) (mon blk A μ) = if μ = ν then 1 else 0 := by
  unfold mon
  rw [map_prod]
  simp only [eval_X, pt]
  by_cases h : μ = ν
  · subst h
    simp
  · rw [ifn h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ (blk i))
    rw [ifn]
    intro hh
    exact hi (congrFun hh ⟨i, rfl⟩)

/-- **`P_R(e(ν)) = R(ν)`** (used in the proof of Lemma 6.6). -/
theorem eval_P (R : (Fin n → Bool) → Bool) (ν : Fin n → Bool) :
    eval (pt blk A ν) (P blk A R) = if R ν = true then 1 else 0 := by
  unfold P
  rw [map_sum, Finset.sum_eq_single ν]
  · by_cases h : R ν = true
    · rw [ifp h, ifp h, eval_mon, ifp rfl]
    · rw [ifn h, ifn h, map_zero]
  · intro μ _ hne
    by_cases h : R μ = true
    · rw [ifp h, eval_mon, ifn hne]
    · rw [ifn h, map_zero]
  · intro h
    exact absurd (Finset.mem_univ ν) h

/-- **`P_R ≡ 0` iff `R` is unsatisfiable.** -/
theorem P_eq_zero_iff [Nontrivial A] (R : (Fin n → Bool) → Bool) : P blk A R = 0 ↔ ∀ μ, R μ = false := by
  constructor
  · intro h μ
    have := eval_P blk A R μ
    rw [h, map_zero] at this
    by_contra hne
    rw [ifp (by simpa using hne)] at this
    exact zero_ne_one this
  · intro h
    have : R = fun _ => false := funext h
    rw [this, P_false]

/-! ## Branching programs -/

/-- A node is a sink or queries an input and has two successors. -/
inductive Kind (N : Type) (n : ℕ) where
  | accept : Kind N n
  | reject : Kind N n
  | query (i : Fin n) (a0 a1 : N) : Kind N n

/-- A branching program on the node type `N`; `rank` witnesses acyclicity. -/
structure BP (N : Type) (n : ℕ) where
  kind : N → Kind N n
  rank : N → ℕ
  rank0 : ∀ α i a0 a1, kind α = Kind.query i a0 a1 → rank a0 < rank α
  rank1 : ∀ α i a0 a1, kind α = Kind.query i a0 a1 → rank a1 < rank α

variable {N : Type}

set_option linter.unusedVariables false in
/-- `R_α`: does the computation started at `α` reach an accepting sink? -/
def BP.val (G : BP N n) (α : N) (μ : Fin n → Bool) : Bool :=
  match h : G.kind α with
  | Kind.accept => true
  | Kind.reject => false
  | Kind.query i a0 a1 => if μ i = true then G.val a1 μ else G.val a0 μ
termination_by G.rank α
decreasing_by
  · exact G.rank1 _ _ _ _ h
  · exact G.rank0 _ _ _ _ h

theorem BP.val_accept (G : BP N n) (α : N) (h : G.kind α = Kind.accept) (μ : Fin n → Bool) : G.val α μ = true := by
  rw [BP.val]; split <;> simp_all

theorem BP.val_reject (G : BP N n) (α : N) (h : G.kind α = Kind.reject) (μ : Fin n → Bool) : G.val α μ = false := by
  rw [BP.val]; split <;> simp_all

theorem BP.val_query (G : BP N n) (α : N) (i : Fin n) (a0 a1 : N) (h : G.kind α = Kind.query i a0 a1)
    (μ : Fin n → Bool) : G.val α μ = if μ i = true then G.val a1 μ else G.val a0 μ := by
  rw [BP.val]
  split
  · simp_all
  · simp_all
  · rename_i i' b0 b1 h'
    rw [h] at h'
    injection h' with e1 e2 e3
    subst e1; subst e2; subst e3
    rfl

/-- The recurrence at a query node: `P_α(x) = P_α0(χ_{i,0} ⊙ x) + P_α1(χ_{i,1} ⊙ x)`. -/
theorem BP.recurrence (G : BP N n) (α : N) (i : Fin n) (a0 a1 : N) (h : G.kind α = Kind.query i a0 a1) :
    P blk A (G.val α) = sub blk A i false (P blk A (G.val a0)) + sub blk A i true (P blk A (G.val a1)) :=
  SP98.recurrence blk A i _ _ _ (G.val_query α i a0 a1 h)

/-- A linear map that keeps the monomials of assignments fixes every `P_R`. -/
theorem pi_P (π : MvPolynomial (Var blk) A →ₗ[A] MvPolynomial (Var blk) A)
    (hπ1 : ∀ μ, π (mon blk A μ) = mon blk A μ) (R : (Fin n → Bool) → Bool) : π (P blk A R) = P blk A R := by
  unfold P
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : R μ = true
  · rw [ifp h, hπ1]
  · rw [ifn h, map_zero]

/-- **Lemma 6.3, soundness.** `π` is linear, keeps the monomials of assignments, and commutes
with the substitutions.  `C α` is the polynomial of the guessed circuit at node `α`; at the sinks
it is the fixed one.  If the test `π (C_α(x) − C_α0(χ_{i,0} ⊙ x) − C_α1(χ_{i,1} ⊙ x)) = 0` passes
at every query node, then `π (C_α) = P_α` at every node. -/
theorem lemma63 (G : BP N n) (π : MvPolynomial (Var blk) A →ₗ[A] MvPolynomial (Var blk) A)
    (hπ1 : ∀ μ, π (mon blk A μ) = mon blk A μ)
    (hπ2 : ∀ i s f, π (sub blk A i s f) = sub blk A i s (π f))
    (C : N → MvPolynomial (Var blk) A)
    (hacc : ∀ α, G.kind α = Kind.accept →
      C α = ∏ j : Fin d, ∑ τ : {i : Fin n // blk i = j} → Bool, (X ⟨j, τ⟩ : MvPolynomial (Var blk) A))
    (hrej : ∀ α, G.kind α = Kind.reject → C α = 0)
    (htest : ∀ α i a0 a1, G.kind α = Kind.query i a0 a1 →
      π (C α - sub blk A i false (C a0) - sub blk A i true (C a1)) = 0) :
    ∀ α, π (C α) = P blk A (G.val α) := by
  have key : ∀ r α, G.rank α = r → π (C α) = P blk A (G.val α) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro α hr
      cases hk : G.kind α with
      | accept =>
        have hv : G.val α = fun _ => true := funext (G.val_accept α hk)
        rw [hacc α hk, hv, ← P_true, pi_P blk A π hπ1]
      | reject =>
        have hv : G.val α = fun _ => false := funext (G.val_reject α hk)
        rw [hrej α hk, hv, P_false, map_zero]
      | query i a0 a1 =>
        have h0 := ih _ (hr ▸ G.rank0 α i a0 a1 hk) a0 rfl
        have h1 := ih _ (hr ▸ G.rank1 α i a0 a1 hk) a1 rfl
        have ht := htest α i a0 a1 hk
        rw [map_sub, map_sub, hπ2, hπ2, h0, h1] at ht
        rw [G.recurrence blk A α i a0 a1 hk]
        linear_combination ht
  exact fun α => key _ α rfl

-- github.com/jkivilin/pequalnp-related-findings · cggm-self-reduction/SelfReduction.lean · wm__gh_jkivilin_8a131a14_1
/-- **Lemma 6.3, the conclusion used by the algorithm.** If all tests pass and the guessed
polynomial at the start node also passes the test `π (C_start) = 0`, the program is unsatisfiable. -/
theorem lemma63_unsat [Nontrivial A] (G : BP N n) (π : MvPolynomial (Var blk) A →ₗ[A] MvPolynomial (Var blk) A)
    (hπ1 : ∀ μ, π (mon blk A μ) = mon blk A μ)
    (hπ2 : ∀ i s f, π (sub blk A i s f) = sub blk A i s (π f))
    (C : N → MvPolynomial (Var blk) A)
    (hacc : ∀ α, G.kind α = Kind.accept →
      C α = ∏ j : Fin d, ∑ τ : {i : Fin n // blk i = j} → Bool, (X ⟨j, τ⟩ : MvPolynomial (Var blk) A))
    (hrej : ∀ α, G.kind α = Kind.reject → C α = 0)
    (htest : ∀ α i a0 a1, G.kind α = Kind.query i a0 a1 →
      π (C α - sub blk A i false (C a0) - sub blk A i true (C a1)) = 0)
    (start : N) (hstart : π (C start) = 0) : ∀ μ, G.val start μ = false := by
  have h := lemma63 blk A G π hπ1 hπ2 C hacc hrej htest start
  rw [hstart] at h
  exact (P_eq_zero_iff blk A _).mp h.symm

/-- **Lemma 6.3, completeness.** The true polynomials `P_α` pass every test, and for an
unsatisfiable program also the start test. -/
theorem lemma63_complete (G : BP N n) (π : MvPolynomial (Var blk) A →ₗ[A] MvPolynomial (Var blk) A) :
    (∀ α, G.kind α = Kind.accept → P blk A (G.val α) =
        ∏ j : Fin d, ∑ τ : {i : Fin n // blk i = j} → Bool, (X ⟨j, τ⟩ : MvPolynomial (Var blk) A)) ∧
    (∀ α, G.kind α = Kind.reject → P blk A (G.val α) = 0) ∧
    (∀ α i a0 a1, G.kind α = Kind.query i a0 a1 →
      π (P blk A (G.val α) - sub blk A i false (P blk A (G.val a0)) - sub blk A i true (P blk A (G.val a1))) = 0) ∧
    (∀ start, (∀ μ, G.val start μ = false) → π (P blk A (G.val start)) = 0) := by
  refine ⟨fun α hk => ?_, fun α hk => ?_, fun α i a0 a1 hk => ?_, fun start hs => ?_⟩
  · rw [← P_true]; exact congrArg _ (funext (G.val_accept α hk))
  · rw [← P_false blk A]; exact congrArg _ (funext (G.val_reject α hk))
  · rw [G.recurrence blk A α i a0 a1 hk, add_sub_cancel_left, sub_self, map_zero]
  · have : G.val start = fun _ => false := funext hs
    rw [this, P_false, map_zero]

/-! ## The paper's projection `π_{≤ d}`: truncation to degree at most `d` -/

theorem sub_monomial (i : Fin n) (s : Bool) (e : Var blk →₀ ℕ) (c : A) :
    sub blk A i s (monomial e c) = if (∀ v ∈ e.support, keep blk i s v) then monomial e c else 0 := by
  have hm : (monomial e c : MvPolynomial (Var blk) A) = C c * ∏ v ∈ e.support, X v ^ e v := monomial_eq
  by_cases h : ∀ v ∈ e.support, keep blk i s v
  · rw [ifp h, hm]
    unfold sub
    rw [map_mul, aeval_C, map_prod, algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [map_pow, aeval_X, ifp (h v hv)]
  · rw [ifn h, hm]
    push Not at h
    obtain ⟨v, hv, hk⟩ := h
    unfold sub
    rw [map_mul, map_prod, Finset.prod_eq_zero hv, mul_zero]
    rw [map_pow, aeval_X, ifn hk]
    exact zero_pow (Finsupp.mem_support_iff.mp hv)

/-- Taking a homogeneous component commutes with the substitutions. -/
theorem hc_sub (k : ℕ) (i : Fin n) (s : Bool) (f : MvPolynomial (Var blk) A) :
    homogeneousComponent k (sub blk A i s f) = sub blk A i s (homogeneousComponent k f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    have hm : (monomial e c : MvPolynomial (Var blk) A) ∈ homogeneousSubmodule (Var blk) A e.degree :=
      isHomogeneous_monomial c rfl
    rw [sub_monomial, homogeneousComponent_of_mem hm]
    by_cases h1 : ∀ v ∈ e.support, keep blk i s v
    · rw [ifp h1, homogeneousComponent_of_mem hm]
      by_cases h2 : k = e.degree
      · rw [ifp h2, sub_monomial, ifp h1]
      · rw [ifn h2, map_zero]
    · rw [ifn h1, map_zero]
      by_cases h2 : k = e.degree
      · rw [ifp h2, sub_monomial, ifn h1]
      · rw [ifn h2, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- `π_{≤ D}`: delete the monomials of degree larger than `D`. -/
noncomputable def trunc (D : ℕ) : MvPolynomial (Var blk) A →ₗ[A] MvPolynomial (Var blk) A :=
  ∑ k ∈ Finset.range (D + 1), homogeneousComponent k

private theorem wm__gh_jkivilin_8a131a14_1 : True := trivial

theorem trunc_sub (D : ℕ) (i : Fin n) (s : Bool) (f : MvPolynomial (Var blk) A) :
    trunc blk A D (sub blk A i s f) = sub blk A i s (trunc blk A D f) := by
  unfold trunc
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => hc_sub blk A k i s f

theorem mon_homogeneous (μ : Fin n → Bool) : (mon blk A μ).IsHomogeneous d := by
  have h := IsHomogeneous.prod (R := A) Finset.univ (fun j : Fin d => (X ⟨j, loc blk μ j⟩ : MvPolynomial (Var blk) A))
    (fun _ => 1) (fun j _ => isHomogeneous_X A _)
  unfold mon
  simpa using h

theorem trunc_mon (μ : Fin n → Bool) : trunc blk A d (mon blk A μ) = mon blk A μ := by
  unfold trunc
  rw [LinearMap.sum_apply]
  have h : ∀ k ∈ Finset.range (d + 1), homogeneousComponent k (mon blk A μ) = if k = d then mon blk A μ else 0 :=
    fun k _ => homogeneousComponent_of_mem (mon_homogeneous blk A μ)
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' (Finset.range (d + 1)) d, ifp (Finset.self_mem_range_succ d)]

/-- **Lemma 6.3 with the truncation `π_{≤ d}`** (the form used in Lemma 6.4): if the truncated
recurrence tests pass at every query node and the truncation of the guessed start polynomial is
zero, then the branching program is unsatisfiable. -/
theorem lemma63_trunc [Nontrivial A] (G : BP N n) (C : N → MvPolynomial (Var blk) A)
    (hacc : ∀ α, G.kind α = Kind.accept →
      C α = ∏ j : Fin d, ∑ τ : {i : Fin n // blk i = j} → Bool, (X ⟨j, τ⟩ : MvPolynomial (Var blk) A))
    (hrej : ∀ α, G.kind α = Kind.reject → C α = 0)
    (htest : ∀ α i a0 a1, G.kind α = Kind.query i a0 a1 →
      trunc blk A d (C α - sub blk A i false (C a0) - sub blk A i true (C a1)) = 0)
    (start : N) (hstart : trunc blk A d (C start) = 0) : ∀ μ, G.val start μ = false :=
  lemma63_unsat blk A G (trunc blk A d) (trunc_mon blk A) (trunc_sub blk A d) C hacc hrej htest start hstart

end SP98

#print axioms SP98.lemma63_unsat
#print axioms SP98.lemma63_complete
#print axioms SP98.lemma63_trunc

-- End of cggm-self-reduction/SelfReduction.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8a131a14
