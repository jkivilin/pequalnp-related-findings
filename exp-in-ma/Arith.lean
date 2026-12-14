import Mathlib

/-
  exp-in-ma/Arith.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_34c427bf.
-/

/-!
# Arithmetization, the multilinear extension, and Shamir's operators

Mathlib only. A CNF formula here is a list of clauses, a clause a list of literals
`(variable, polarity)`: the same shape as the house `PEqualNP.Search.CNF`.

* `aCNF`: the polynomial of a formula; `aCNF_eval`: it agrees with the formula on Boolean
  points; `aCNF_degree`: its total degree is at most the number of literals.
* `mle`: the multilinear extension of a function on the cube; `mle_eval`, `mle_deg`,
  `mle_unique`.
* `opE`, `opA`, `opL`: Shamir's operators for ∃, ∀ and linearization, with their values.
-/

namespace SP83

open MvPolynomial

variable {F : Type} [Field F]

/-- A truth value as a field element. -/
def b2f (b : Bool) : F := if b then 1 else 0

theorem b2f_true : (b2f true : F) = 1 := rfl
theorem b2f_false : (b2f false : F) = 0 := rfl

/-- A Boolean assignment as a point. -/
def bpt {ι : Type} (σ : ι → Bool) : ι → F := fun i => b2f (σ i)

/-! ## Formulas -/

def litEval (σ : ℕ → Bool) (l : ℕ × Bool) : Bool := σ l.1 == l.2
def clauseEval (σ : ℕ → Bool) (c : List (ℕ × Bool)) : Bool := c.any (litEval σ)
def cnfEval (σ : ℕ → Bool) (φ : List (List (ℕ × Bool))) : Bool := φ.all (clauseEval σ)

noncomputable def aLit (l : ℕ × Bool) : MvPolynomial ℕ F := if l.2 then X l.1 else 1 - X l.1

noncomputable def aClause (c : List (ℕ × Bool)) : MvPolynomial ℕ F :=
  1 - (c.map (fun l => 1 - aLit l)).prod

noncomputable def aCNF (φ : List (List (ℕ × Bool))) : MvPolynomial ℕ F :=
  (φ.map aClause).prod

theorem aLit_eval (σ : ℕ → Bool) (l : ℕ × Bool) :
    eval (bpt σ) (aLit l : MvPolynomial ℕ F) = b2f (litEval σ l) := by
  obtain ⟨i, p⟩ := l
  unfold aLit litEval bpt
  cases p <;> cases h : σ i <;> simp [b2f, h]

theorem aClause_eval (σ : ℕ → Bool) (c : List (ℕ × Bool)) :
    eval (bpt σ) (aClause c : MvPolynomial ℕ F) = b2f (clauseEval σ c) := by
  have h : eval (bpt σ) ((c.map (fun l => 1 - (aLit l : MvPolynomial ℕ F))).prod)
      = b2f (!clauseEval σ c) := by
    unfold clauseEval
    induction c with
    | nil => simp [b2f]
    | cons l c ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, map_sub, map_one, aLit_eval, List.any_cons]
      cases litEval σ l <;> cases c.any (litEval σ) <;> simp [b2f]
  unfold aClause
  rw [map_sub, map_one, h]
  cases clauseEval σ c <;> simp [b2f]

/-- The polynomial of a formula agrees with the formula on Boolean points. -/
theorem aCNF_eval (σ : ℕ → Bool) (φ : List (List (ℕ × Bool))) :
    eval (bpt σ) (aCNF φ : MvPolynomial ℕ F) = b2f (cnfEval σ φ) := by
  unfold aCNF cnfEval
  induction φ with
  | nil => simp [b2f]
  | cons c φ ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, aClause_eval, List.all_cons]
    cases clauseEval σ c <;> cases φ.all (clauseEval σ) <;> simp [b2f]

theorem aLit_degree (l : ℕ × Bool) : (aLit l : MvPolynomial ℕ F).totalDegree ≤ 1 := by
  unfold aLit
  split
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X _).le)
    rw [totalDegree_one]; exact Nat.zero_le _

theorem aClause_degree (c : List (ℕ × Bool)) :
    (aClause c : MvPolynomial ℕ F).totalDegree ≤ c.length := by
  have h : ((c.map (fun l => 1 - (aLit l : MvPolynomial ℕ F))).prod).totalDegree ≤ c.length := by
    induction c with
    | nil => simp
    | cons l c ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (1 - (aLit l : MvPolynomial ℕ F)).totalDegree ≤ 1 := by
        refine (totalDegree_sub _ _).trans (max_le ?_ (aLit_degree l))
        rw [totalDegree_one]; exact Nat.zero_le _
      omega
  unfold aClause
  refine (totalDegree_sub _ _).trans (max_le ?_ h)
  rw [totalDegree_one]; exact Nat.zero_le _

/-- The total degree is at most the number of literals of the formula. -/
theorem aCNF_degree (φ : List (List (ℕ × Bool))) :
    (aCNF φ : MvPolynomial ℕ F).totalDegree ≤ (φ.map List.length).sum := by
  unfold aCNF
  induction φ with
  | nil => simp
  | cons c φ ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (aClause_degree c) ih)

/-! ## The multilinear extension -/

/-- The multilinear extension of a function on the cube. -/
noncomputable def mle {n : ℕ} (f : (Fin n → Bool) → F) : MvPolynomial (Fin n) F :=
  ∑ b : Fin n → Bool, C (f b) * ∏ i : Fin n, (if b i then X i else 1 - X i)

theorem mle_eval {n : ℕ} (f : (Fin n → Bool) → F) (b : Fin n → Bool) :
    eval (bpt b) (mle f) = f b := by
  unfold mle
  rw [map_sum, Finset.sum_eq_single b]
  · rw [map_mul, eval_C, map_prod]
    have : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        eval (bpt b) (if b i then (X i : MvPolynomial (Fin n) F) else 1 - X i) = 1 := by
      intro i _
      unfold bpt
      cases h : b i <;> simp [b2f, h]
    rw [Finset.prod_congr rfl this]
    simp
  · intro b' _ hne
    rw [map_mul, map_prod]
    obtain ⟨i, hi⟩ : ∃ i, b' i ≠ b i := by
      by_contra hc
      exact hne (funext (fun i => by_contra (fun h => hc ⟨i, h⟩)))
    have : eval (bpt b) (if b' i then (X i : MvPolynomial (Fin n) F) else 1 - X i) = 0 := by
      unfold bpt
      cases h : b i <;> cases h' : b' i <;> simp_all [b2f]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem mle_deg {n : ℕ} (f : (Fin n → Bool) → F) (i : Fin n) : (mle f).degreeOf i ≤ 1 := by
  unfold mle
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le (fun b _ => ?_))
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  have : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if b j then (X j : MvPolynomial (Fin n) F) else 1 - X j).degreeOf i
        ≤ if j = i then 1 else 0 := by
    intro j _
    have hX : (X j : MvPolynomial (Fin n) F).degreeOf i ≤ if j = i then 1 else 0 := by
      rw [degreeOf_X]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    split
    · exact hX
    · refine (degreeOf_sub_le i _ _).trans (max_le ?_ hX)
      rw [degreeOf_one]; exact Nat.zero_le _
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- A polynomial of degree at most one in each variable is determined by its values on the
cube: it is the multilinear extension of those values. -/
theorem mle_unique {n : ℕ} (f : (Fin n → Bool) → F) (p : MvPolynomial (Fin n) F)
    (hdeg : ∀ i, p.degreeOf i ≤ 1) (hval : ∀ b : Fin n → Bool, eval (bpt b) p = f b) :
    p = mle f := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset (p - mle f) (fun _ => ({0, 1} : Finset F))
  · intro i
    have h2 : ({0, 1} : Finset F).card = 2 := Finset.card_pair zero_ne_one
    rw [h2]
    exact lt_of_le_of_lt ((degreeOf_sub_le i _ _).trans (max_le (hdeg i) (mle_deg f i)))
      (by norm_num)
  · intro x hx
    have hb : x = bpt (fun i => decide (x i = 1)) := by
      funext i
      unfold bpt b2f
      have := hx i
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> simp [h]
    rw [hb, map_sub, hval, mle_eval, sub_self]

/-! ## Shamir's operators -/

/-- Substitute the constant `c` for the variable `i`. -/
noncomputable def sub1 (i : ℕ) (c : F) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  eval₂ C (fun j => if j = i then C c else X j) g

theorem sub1_eval (i : ℕ) (c : F) (g : MvPolynomial ℕ F) (x : ℕ → F) :
    eval x (sub1 i c g) = eval (Function.update x i c) g := by
  unfold sub1
  rw [eval₂_comp_left (eval x)]
  have h1 : (eval x).comp C = RingHom.id F := by
    ext a; simp
  have h2 : (eval x) ∘ (fun j => if j = i then (C c : MvPolynomial ℕ F) else X j)
      = Function.update x i c := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [h1, h2]
  rfl

theorem sub1_deg (i : ℕ) (c : F) (g : MvPolynomial ℕ F) : (sub1 i c g).degreeOf i = 0 := by
  unfold sub1
  rw [eval₂_eq]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le (fun s _ => ?_))
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  apply Nat.le_of_eq
  apply Finset.sum_eq_zero
  intro j _
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_pow_le i _ _).trans ?_
  by_cases h : j = i
  · simp [h, degreeOf_C]
  · have : (X j : MvPolynomial ℕ F).degreeOf i = 0 := by
      rw [degreeOf_X]; simp [Ne.symm h]
    simp [h, this]

/-- The operator for ∃ over the variable `i`. -/
noncomputable def opE (i : ℕ) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  1 - (1 - sub1 i 0 g) * (1 - sub1 i 1 g)

/-- The operator for ∀ over the variable `i`. -/
noncomputable def opA (i : ℕ) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  sub1 i 0 g * sub1 i 1 g

/-- Linearization in the variable `i`. -/
noncomputable def opL (i : ℕ) (g : MvPolynomial ℕ F) : MvPolynomial ℕ F :=
  X i * sub1 i 1 g + (1 - X i) * sub1 i 0 g

/-- ∃: if `g` has Boolean values `a`, `b` at `x_i = 0`, `x_i = 1`, the result has `a || b`. -/
theorem opE_eval (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (a b : Bool)
    (h0 : eval (Function.update x i 0) g = b2f a) (h1 : eval (Function.update x i 1) g = b2f b) :
    eval x (opE i g) = b2f (a || b) := by
  unfold opE
  rw [map_sub, map_mul, map_sub, map_sub, map_one, sub1_eval, sub1_eval, h0, h1]
  cases a <;> cases b <;> simp [b2f]

/-- ∀: if `g` has Boolean values `a`, `b` at `x_i = 0`, `x_i = 1`, the result has `a && b`. -/
theorem opA_eval (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (a b : Bool)
    (h0 : eval (Function.update x i 0) g = b2f a) (h1 : eval (Function.update x i 1) g = b2f b) :
    eval x (opA i g) = b2f (a && b) := by
  unfold opA
  rw [map_mul, sub1_eval, sub1_eval, h0, h1]
  cases a <;> cases b <;> simp [b2f]

/-- Linearization does not change the value where `x_i` is Boolean. -/
theorem opL_eval (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (hx : x i = 0 ∨ x i = 1) :
    eval x (opL i g) = eval x g := by
  unfold opL
  rw [map_add, map_mul, map_mul, map_sub, map_one, eval_X, sub1_eval, sub1_eval]
-- github.com/jkivilin/pequalnp-related-findings · exp-in-ma/Arith.lean · wm__gh_jkivilin_34c427bf_1
  rcases hx with h | h
  · rw [h, zero_mul, zero_add, sub_zero, one_mul, ← h, Function.update_eq_self]
  · rw [h, one_mul, sub_self, zero_mul, add_zero, ← h, Function.update_eq_self]

/-- After linearization the degree in the variable is at most one. -/
theorem opL_deg (i : ℕ) (g : MvPolynomial ℕ F) : (opL i g).degreeOf i ≤ 1 := by
  unfold opL
  have hX : (X i : MvPolynomial ℕ F).degreeOf i ≤ 1 := by rw [degreeOf_X]; simp
  have h1X : (1 - X i : MvPolynomial ℕ F).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ hX)
    rw [degreeOf_one]; exact Nat.zero_le _
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le i _ _).trans ?_
    rw [sub1_deg]; exact hX
  · refine (degreeOf_mul_le i _ _).trans ?_
    rw [sub1_deg]; exact h1X

/-- The results of ∃ and ∀ do not depend on the bound variable. -/
theorem opE_indep (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (c : F) :
    eval (Function.update x i c) (opE i g) = eval x (opE i g) := by
  unfold opE
  simp only [map_sub, map_mul, map_one, sub1_eval, Function.update_idem]

private theorem wm__gh_jkivilin_34c427bf_1 : True := trivial

theorem opA_indep (i : ℕ) (g : MvPolynomial ℕ F) (x : ℕ → F) (c : F) :
    eval (Function.update x i c) (opA i g) = eval x (opA i g) := by
  unfold opA
  simp only [map_mul, sub1_eval, Function.update_idem]

end SP83

#print axioms SP83.aCNF_eval
#print axioms SP83.mle_unique
#print axioms SP83.opL_deg

-- End of exp-in-ma/Arith.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_34c427bf
