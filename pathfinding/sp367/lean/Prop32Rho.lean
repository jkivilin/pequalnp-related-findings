import Mathlib

/-
  pathfinding/sp367/lean/Prop32Rho.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7ac4e514.
-/

/-!
# SP363: Xiao's Proposition 3.2 (arXiv 2612.22450 v1) in Lean

Standalone file (Mathlib only). The proof system is our reading of Section 2.2 of an unrefereed
paper, written without access to the calculus it cites (Pang, Definition 8.1); NOTES.md quotes the
text next to every definition.

Layout:
* the 362 block below (verbatim copy of `side-project362_workdir/lean/Lemma42.lean`, lines 577–640:
  `Clause`, `fC`, `wordOp`, `polyOp`, `canonOrd`, `LocalEval`, `polyOp_order_indep`), wrapped in
  `namespace SP362`;
* namespace `SP363`: S1 proof system and sanity theorems, S2 Boolean evaluation, S3 Lemma 3.3,
  S4 Lemma 3.4, S5 the polynomials of Section 3.3 and the common vector, S6 Lemma 3.5,
  S7 Proposition 3.2 (`prop32`) and the width-`w` variant (`prop32_width`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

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

-- ===== END OF 362 MATERIAL. Everything below is SP363. =====

namespace SP363

open SP362

/-! ## S1. The proof system of Section 2.2 (our reading; NOTES.md §1 quotes the text) -/

/-- Formulas of Section 2.2: variable leaves, negations, disjunctions and modular tests
`MOD_{p,j}` with `j ∈ F_p`. Children are listed; the set reading of disjunctions, the multiset
reading of modular gates and the identification of a singleton disjunction with its child are
imposed by `Fm.Eqv`, which every rule applies to its premises and conclusion. -/
inductive Fm (p : ℕ) (α : Type) : Type
  | var : α → Fm p α
  | neg : Fm p α → Fm p α
  | disj : List (Fm p α) → Fm p α
  | mod : ZMod p → List (Fm p α) → Fm p α

namespace Fm

variable {p : ℕ} {α : Type}

/-- Tree node count, leaves included. -/
def size : Fm p α → ℕ
  | var _ => 1
  | neg X => 1 + size X
  | disj l => 1 + (l.map size).sum
  | mod _ l => 1 + (l.map size).sum

/-- Disjunctions and modular tests on a root-to-leaf path, maximized; negations add no depth. -/
def depth : Fm p α → ℕ
  | var _ => 0
  | neg X => depth X
  | disj l => 1 + (l.map depth).foldr max 0
  | mod _ l => 1 + (l.map depth).foldr max 0

/-- `⊥ = ⋁ ∅`. -/
def bot : Fm p α := disj []

/-- De Morgan conjunction `A ∧ B = ¬(¬A ∨ ¬B)`. -/
def and2 (A B : Fm p α) : Fm p α := neg (disj [neg A, neg B])

/-- `P ↔ Q` abbreviates `(¬P ∨ Q) ∧ (P ∨ ¬Q)`. -/
def iff (P Q : Fm p α) : Fm p α := and2 (disj [neg P, Q]) (disj [P, neg Q])

/-- The recurrence axiom (2.1) `Y ↔ ((X ∧ ¬B) ∨ (Z ∧ B))` with `X = MOD_{p,j}(𝒜)`,
`Y = MOD_{p,j}(𝒜, B)`, `Z = MOD_{p,j-1}(𝒜)`; the multiset `𝒜` is listed as `l`. -/
def recAx (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) : Fm p α :=
  iff (mod j (l ++ [B])) (disj [and2 (mod j l) (neg B), and2 (mod (j - 1) l) B])

/-- The identifications of Section 2.2, as a congruence: disjunctions with the same set of
children (up to `Eqv`), modular gates with the same multiset of children (up to `Eqv`), and
`⋁{A} = A`. -/
inductive Eqv : Fm p α → Fm p α → Prop
  | refl (X : Fm p α) : Eqv X X
  | symm {X Y : Fm p α} : Eqv X Y → Eqv Y X
  | trans {X Y Z : Fm p α} : Eqv X Y → Eqv Y Z → Eqv X Z
  | negc {X Y : Fm p α} : Eqv X Y → Eqv (neg X) (neg Y)
  | disjc (l l' : List (Fm p α)) (f : Fin l.length → Fin l'.length)
      (g : Fin l'.length → Fin l.length)
      (hf : ∀ i, Eqv l[i] l'[f i]) (hg : ∀ i, Eqv l[g i] l'[i]) : Eqv (disj l) (disj l')
  | modc (j : ZMod p) (l l' : List (Fm p α)) (e : Fin l.length ≃ Fin l'.length)
      (h : ∀ i, Eqv l[i] l'[e i]) : Eqv (mod j l) (mod j l')
  | single (X : Fm p α) : Eqv (disj [X]) X

/-- Truth value under an assignment; a modular test is true when the number of true inputs is
`j` modulo `p`. -/
def eval (σ : α → Bool) : Fm p α → Bool
  | var a => σ a
  | neg X => !eval σ X
  | disj l => (l.map (eval σ)).any id
  | mod j l => decide ((((l.map (eval σ)).count true : ℕ) : ZMod p) = j)

theorem eval_disj (σ : α → Bool) (l : List (Fm p α)) :
    eval σ (disj l) = true ↔ ∃ x ∈ l, eval σ x = true := by
  simp [eval]

theorem eval_mod (σ : α → Bool) (j : ZMod p) (l : List (Fm p α)) :
    eval σ (mod j l) = true ↔ ((((l.map (eval σ)).count true : ℕ) : ZMod p) = j) := by
  simp [eval]

theorem eval_neg (σ : α → Bool) (X : Fm p α) : eval σ (neg X) = !eval σ X := by
  simp [eval]

theorem Eqv.disj_of {l l' : List (Fm p α)} (h1 : ∀ x ∈ l, ∃ y ∈ l', Eqv x y)
    (h2 : ∀ y ∈ l', ∃ x ∈ l, Eqv x y) : Eqv (Fm.disj l) (Fm.disj l') := by
  have hf : ∀ i : Fin l.length, ∃ j : Fin l'.length, Eqv l[i] l'[j] := by
    intro i
    obtain ⟨y, hy, he⟩ := h1 _ (List.getElem_mem i.2)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨⟨j, hj⟩, he⟩
  have hg : ∀ j : Fin l'.length, ∃ i : Fin l.length, Eqv l[i] l'[j] := by
    intro j
    obtain ⟨x, hx, he⟩ := h2 _ (List.getElem_mem j.2)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, hi⟩, he⟩
  choose f hf using hf
  choose g hg using hg
  exact Eqv.disjc l l' f g hf hg

theorem Eqv.disj_perm {l l' : List (Fm p α)} (h : l.Perm l') : Eqv (Fm.disj l) (Fm.disj l') :=
  Eqv.disj_of (fun x hx => ⟨x, h.subset hx, Eqv.refl x⟩)
    (fun y hy => ⟨y, h.symm.subset hy, Eqv.refl y⟩)

theorem Eqv.disj_inv {l l' : List (Fm p α)} (f : Fin l.length → Fin l'.length)
    (g : Fin l'.length → Fin l.length) (hf : ∀ i, Eqv l[i] l'[f i])
    (hg : ∀ i, Eqv l[g i] l'[i]) :
    (∀ x ∈ l, ∃ y ∈ l', Eqv x y) ∧ (∀ y ∈ l', ∃ x ∈ l, Eqv x y) := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, List.getElem_mem _, hf ⟨i, hi⟩⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨_, List.getElem_mem _, hg ⟨i, hi⟩⟩

/-- Sums over two lists matched by a bijection of positions agree. -/
theorem sum_map_of_equiv {β M : Type} [AddCommMonoid M] {l l' : List β}
    (e : Fin l.length ≃ Fin l'.length) (φ : β → M) (h : ∀ i, φ l[i] = φ l'[e i]) :
    (l.map φ).sum = (l'.map φ).sum := by
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem,
    ← e.sum_comp (fun i => φ l'[(i : ℕ)])]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem count_true_eq_sum (bl : List Bool) :
    bl.count true = (bl.map (fun b => if b then 1 else 0)).sum := by
  induction bl with
  | nil => simp
  | cons b bl ih => cases b <;> simp [ih]; ring

theorem count_map_of_equiv {β : Type} {l l' : List β} (e : Fin l.length ≃ Fin l'.length)
    (φ : β → Bool) (h : ∀ i, φ l[i] = φ l'[e i]) :
    (l.map φ).count true = (l'.map φ).count true := by
  rw [count_true_eq_sum, count_true_eq_sum, List.map_map, List.map_map]
  refine sum_map_of_equiv e _ (fun i => ?_)
  have := h i
  simp only [Function.comp, this]

theorem eval_eqv (σ : α → Bool) {X Y : Fm p α} (h : Eqv X Y) : eval σ X = eval σ Y := by
  induction h with
  | refl X => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | negc _ ih => simp [eval_neg, ih]
  | disjc l l' f g hf hg ihf ihg =>
    rw [Bool.eq_iff_iff, eval_disj, eval_disj]
    constructor
    · rintro ⟨x, hx, hv⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩) ▸ hv⟩
    · rintro ⟨y, hy, hv⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ⟨_, List.getElem_mem _, (ihg ⟨i, hi⟩).symm ▸ hv⟩
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_1
  | modc j l l' e h ih =>
    rw [Bool.eq_iff_iff, eval_mod, eval_mod, count_map_of_equiv e (eval σ) ih]
  | single X => simp [eval]

end Fm

open Fm

section System

variable {p : ℕ} {Var Fr : Type}

/-- A literal as a formula: `(x, true) ↦ x`, `(x, false) ↦ ¬x`. -/
def litFm : Var × Bool → Fm p (Var ⊕ Fr)
  | (x, true) => var (Sum.inl x)
  | (x, false) => neg (var (Sum.inl x))

/-- An initial clause written as a line: the disjunction of its literals. -/
def clauseFm (C : Clause Var) : Fm p (Var ⊕ Fr) := disj (C.toList.map litFm)

/-- One inference of Section 2.2. `prev` lists the earlier lines; every premise is an earlier
line (cited any number of times), and premises and conclusion match their schemes up to `Eqv`.
Atoms are `Var ⊕ Fr`: `Sum.inl` for the variables of the CNF, `Sum.inr` for fresh variables. -/
inductive Step (F : Set (Clause Var)) (prev : List (Fm p (Var ⊕ Fr))) :
    Fm p (Var ⊕ Fr) → Prop
  /-- An initial clause. -/
  | init {Y} (C : Clause Var) (hC : C ∈ F) (h : Eqv Y (clauseFm C)) : Step F prev Y
  /-- Excluded middle `A ∨ ¬A`. -/
  | em {Y} (A : Fm p (Var ⊕ Fr)) (h : Eqv Y (disj [A, neg A])) : Step F prev Y
  /-- Weakening `A / A ∨ B`. -/
  | weak1 {Y} (X B : Fm p (Var ⊕ Fr)) (hX : X ∈ prev) (h : Eqv Y (disj [X, B])) : Step F prev Y
  /-- Weakening `⋁Γ / ⋁(Γ ∪ Δ)`. -/
  | weak2 {Y} (X : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (hX : X ∈ prev)
      (hX' : Eqv X (disj Γ)) (h : Eqv Y (disj (Γ ++ Δ))) : Step F prev Y
  /-- Cut `⋁(Γ ∪ {A}), ⋁(Δ ∪ {¬A}) / ⋁(Γ ∪ Δ)`. -/
  | cut {Y} (X₁ X₂ A : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (h₁ : X₁ ∈ prev)
      (h₂ : X₂ ∈ prev) (e₁ : Eqv X₁ (disj (Γ ++ [A]))) (e₂ : Eqv X₂ (disj (Δ ++ [neg A])))
      (h : Eqv Y (disj (Γ ++ Δ))) : Step F prev Y
  /-- Merging `⋁({⋁Γ} ∪ Δ) / ⋁(Γ ∪ Δ)` (a whole-line rule). -/
  | merge {Y} (X : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (hX : X ∈ prev)
      (e : Eqv X (disj (disj Γ :: Δ))) (h : Eqv Y (disj (Γ ++ Δ))) : Step F prev Y
  /-- Unmerging `⋁(Γ ∪ Δ) / ⋁({⋁Γ} ∪ Δ)` (a whole-line rule). -/
  | unmerge {Y} (X : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (hX : X ∈ prev)
      (e : Eqv X (disj (Γ ++ Δ))) (h : Eqv Y (disj (disj Γ :: Δ))) : Step F prev Y
  /-- The empty test `MOD_{p,0}()`. -/
  | mod0 {Y} (h : Eqv Y (mod 0 [])) : Step F prev Y
  /-- The empty test `¬MOD_{p,j}()` for `j ≠ 0`. -/
  | modj {Y} (j : ZMod p) (hj : j ≠ 0) (h : Eqv Y (neg (mod j []))) : Step F prev Y
  /-- The recurrence axiom (2.1). -/
  | recur {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (recAx j l B)) : Step F prev Y
  /-- (2.2): `B ∨ X ∨ ¬Y`. -/
  | cl1 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [B, mod j l, neg (mod j (l ++ [B]))])) : Step F prev Y
  /-- (2.2): `B ∨ ¬X ∨ Y`. -/
  | cl2 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [B, neg (mod j l), mod j (l ++ [B])])) : Step F prev Y
  /-- (2.2): `¬B ∨ ¬Y ∨ Z`. -/
  | cl3 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [neg B, neg (mod j (l ++ [B])), mod (j - 1) l])) : Step F prev Y
  /-- (2.2): `¬B ∨ Y ∨ ¬Z`. -/
  | cl4 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [neg B, mod j (l ++ [B]), neg (mod (j - 1) l)])) : Step F prev Y

/-- A list of lines, each obtained by a `Step` from the lines before it. -/
inductive Valid (F : Set (Clause Var)) : List (Fm p (Var ⊕ Fr)) → Prop
  | nil : Valid F []
  | snoc {L : List (Fm p (Var ⊕ Fr))} {Y : Fm p (Var ⊕ Fr)} :
      Valid F L → Step F L Y → Valid F (L ++ [Y])

/-- A refutation of `F` in the system of Section 2.2: a valid list of lines ending in `⊥`. -/
structure Refutation (p : ℕ) (F : Set (Clause Var)) (Fr : Type) where
  lines : List (Fm p (Var ⊕ Fr))
  valid : Valid F lines
  last : ∃ Y, lines.getLast? = some Y ∧ Eqv Y bot

/-- Size: the sum of the tree node counts of all written lines. -/
def Refutation.size {F : Set (Clause Var)} (R : Refutation p F Fr) : ℕ :=
  (R.lines.map Fm.size).sum

/-- Depth: the maximum depth of a line. -/
def Refutation.depth {F : Set (Clause Var)} (R : Refutation p F Fr) : ℕ :=
  (R.lines.map Fm.depth).foldr max 0

/-! ### S1(a): soundness -/

/-- `σ` satisfies every clause of `F` (on the variables of `F`; fresh variables are free). -/
def Sat (F : Set (Clause Var)) (σ : Var ⊕ Fr → Bool) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, σ (Sum.inl l.1) = l.2

private theorem wm__gh_jkivilin_7ac4e514_1 : True := trivial

theorem eval_litFm (σ : Var ⊕ Fr → Bool) (l : Var × Bool) :
    eval σ (litFm (p := p) l) = true ↔ σ (Sum.inl l.1) = l.2 := by
  obtain ⟨x, b⟩ := l
  cases b <;> simp [litFm, eval]

theorem eval_recAx (σ : α → Bool) (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) :
    eval σ (recAx j l B) = true := by
  simp only [recAx, iff, and2, eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    List.map_append, List.count_append, id]
  cases hB : eval σ B <;> simp [eq_sub_iff_add_eq]

theorem step_sound {F : Set (Clause Var)} {σ : Var ⊕ Fr → Bool} (hF : Sat F σ)
    {prev : List (Fm p (Var ⊕ Fr))} (hprev : ∀ X ∈ prev, eval σ X = true)
    {Y : Fm p (Var ⊕ Fr)} (h : Step F prev Y) : eval σ Y = true := by
  cases h with
  | init C hC h =>
    rw [eval_eqv σ h, clauseFm, eval_disj]
    obtain ⟨l, hl, hv⟩ := hF C hC
    exact ⟨litFm l, List.mem_map.2 ⟨l, Finset.mem_toList.2 hl, rfl⟩, (eval_litFm σ l).2 hv⟩
  | em A h =>
    rw [eval_eqv σ h]; cases hA : eval σ A <;> simp [eval, hA]
  | weak1 X B hX h =>
    rw [eval_eqv σ h, eval_disj]; exact ⟨X, by simp, hprev X hX⟩
  | weak2 X Γ Δ hX hX' h =>
    rw [eval_eqv σ h, eval_disj]
    have := hprev X hX
    rw [eval_eqv σ hX', eval_disj] at this
    obtain ⟨x, hx, hv⟩ := this
    exact ⟨x, List.mem_append_left _ hx, hv⟩
  | cut X₁ X₂ A Γ Δ h₁ h₂ e₁ e₂ h =>
    rw [eval_eqv σ h, eval_disj]
    have v1 := hprev X₁ h₁
    have v2 := hprev X₂ h₂
    rw [eval_eqv σ e₁, eval_disj] at v1
    rw [eval_eqv σ e₂, eval_disj] at v2
    obtain ⟨x, hx, hv⟩ := v1
    obtain ⟨y, hy, hw⟩ := v2
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨x, List.mem_append_left _ hx, hv⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨y, List.mem_append_right _ hy, hw⟩
    simp only [List.mem_singleton] at hx hy
    subst hx hy
    simp [eval_neg, hv] at hw
  | merge X Γ Δ hX e h =>
    rw [eval_eqv σ h, eval_disj]
    have v := hprev X hX
    rw [eval_eqv σ e, eval_disj] at v
    obtain ⟨x, hx, hv⟩ := v
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [eval_disj] at hv
      obtain ⟨y, hy, hw⟩ := hv
      exact ⟨y, List.mem_append_left _ hy, hw⟩
    · exact ⟨x, List.mem_append_right _ hx, hv⟩
  | unmerge X Γ Δ hX e h =>
    rw [eval_eqv σ h, eval_disj]
    have v := hprev X hX
    rw [eval_eqv σ e, eval_disj] at v
    obtain ⟨x, hx, hv⟩ := v
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨disj Γ, List.mem_cons_self .., (eval_disj σ Γ).2 ⟨x, hx, hv⟩⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, hv⟩
  | mod0 h => rw [eval_eqv σ h]; simp [eval]
  | modj j hj h => rw [eval_eqv σ h]; simp [eval, Ne.symm hj]
  | recur j l B h => rw [eval_eqv σ h]; exact eval_recAx σ j l B
  | cl1 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append]
  | cl2 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append]
  | cl3 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append, eq_sub_iff_add_eq]
  | cl4 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append, eq_sub_iff_add_eq]

theorem valid_sound {F : Set (Clause Var)} {σ : Var ⊕ Fr → Bool} (hF : Sat F σ)
    {L : List (Fm p (Var ⊕ Fr))} (h : Valid F L) : ∀ X ∈ L, eval σ X = true := by
  induction h with
  | nil => simp
  | snoc _ hs ih =>
    intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · exact ih X hX
    · rw [List.mem_singleton.1 hX]; exact step_sound hF ih hs

/-- **S1(a) Soundness.** Every line of a valid derivation is true under any assignment that
satisfies the CNF; hence a CNF with a satisfying assignment has no refutation, whatever fresh
variables the refutation uses. -/
theorem no_refutation_of_sat {F : Set (Clause Var)} (σ₀ : Var → Bool)
    (hF : ∀ C ∈ F, ∃ l ∈ C, σ₀ l.1 = l.2) (R : Refutation p F Fr) : False := by
  have hS : Sat F (Sum.elim σ₀ (fun _ => false) : Var ⊕ Fr → Bool) := hF
  obtain ⟨Y, hY, he⟩ := R.last
  have := valid_sound hS R.valid Y (List.mem_of_getLast? hY)
  rw [eval_eqv _ he] at this
  simp [bot, eval] at this

end System

end SP363
namespace SP363

open SP362 Fm

/-! ### S1(b): explicit refutations -/

section Examples

variable {p : ℕ}

/-- The unsatisfiable CNF `{x}, {¬x}` on one variable. -/
def Fx : Set (Clause Unit) := {{((), true)}, {((), false)}}

/-- The variable `x` as a formula (no fresh variables: `Fr = Empty`). -/
abbrev xv : Fm p (Unit ⊕ Empty) := var (Sum.inl ())

theorem clauseFm_single (l : Unit × Bool) :
    clauseFm (p := p) (Fr := Empty) ({l} : Clause Unit) = disj [litFm l] := by
  simp [clauseFm]

theorem init_x : Step (p := p) Fx [] xv :=
  Step.init {((), true)} (by simp [Fx]) (by rw [clauseFm_single]; exact Eqv.symm (Eqv.single _))

theorem init_nx (L : List (Fm p (Unit ⊕ Empty))) : Step Fx L (neg xv) :=
  Step.init {((), false)} (by simp [Fx]) (by rw [clauseFm_single]; exact Eqv.symm (Eqv.single _))

/-- **S1(b), first refutation:** `x`, `¬x`, `⊥` (one cut). -/
def refX : Refutation p Fx Empty where
  lines := [xv, neg xv, bot]
  valid := by
    have h1 : Valid Fx [(xv : Fm p (Unit ⊕ Empty))] := Valid.snoc (L := []) Valid.nil init_x
    have h2 : Valid Fx [(xv : Fm p (Unit ⊕ Empty)), neg xv] :=
      Valid.snoc (L := [xv]) h1 (init_nx _)
    exact Valid.snoc (L := [xv, neg xv]) h2
      (Step.cut xv (neg xv) xv [] [] (by simp) (by simp) (Eqv.symm (Eqv.single _))
        (Eqv.symm (Eqv.single _)) (Eqv.refl _))
  last := ⟨bot, rfl, Eqv.refl _⟩

theorem refX_size : (refX (p := p)).size = 4 := by
  simp [Refutation.size, refX, Fm.size, bot]

theorem refX_depth : (refX (p := p)).depth = 1 := by
  simp [Refutation.depth, refX, Fm.depth, bot]

/-- **S1(b), second refutation of `{x}, {¬x}`, through MOD gates:** it uses the empty tests and
the clauses (2.2) `¬B ∨ Y ∨ ¬Z` and `B ∨ X ∨ ¬Y` with `𝒜 = ∅`, `j = 1`, `B = x`. -/
def refMod [Fact p.Prime] : Refutation p Fx Empty where
  lines := [mod 0 [], disj [neg xv, mod 1 [xv], neg (mod 0 [])], disj [neg xv, mod 1 [xv]], xv,
    mod 1 [xv], neg (mod 1 []), disj [xv, mod 1 [], neg (mod 1 [xv])], disj [xv, mod 1 []], xv,
    neg xv, bot]
  valid := by
    have h1 : Valid Fx [(mod 0 [] : Fm p (Unit ⊕ Empty))] :=
      Valid.snoc (L := []) Valid.nil (Step.mod0 (Eqv.refl _))
    have h2 := Valid.snoc h1 (Y := disj [neg xv, mod 1 [xv], neg (mod 0 [])])
      (Step.cl4 1 [] xv (by rw [sub_self]; exact Eqv.refl _))
    have h3 := Valid.snoc h2 (Y := disj [neg xv, mod 1 [xv]])
      (Step.cut (mod 0 []) (disj [neg xv, mod 1 [xv], neg (mod 0 [])]) (mod 0 [])
        [] [neg xv, mod 1 [xv]] (by simp) (by simp) (Eqv.symm (Eqv.single _)) (Eqv.refl _)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_2
        (Eqv.refl _))
    have h4 := Valid.snoc h3 (Y := xv) (Step.init {((), true)} (by simp [Fx])
      (by rw [clauseFm_single]; exact Eqv.symm (Eqv.single _)))
    have h5 := Valid.snoc h4 (Y := mod 1 [xv])
      (Step.cut xv (disj [neg xv, mod 1 [xv]]) xv [] [mod 1 [xv]] (by simp) (by simp)
        (Eqv.symm (Eqv.single _)) (Eqv.disj_perm (List.Perm.swap _ _ _))
        (Eqv.symm (Eqv.single _)))
    have h6 := Valid.snoc h5 (Y := neg (mod 1 [])) (Step.modj 1 one_ne_zero (Eqv.refl _))
    have h7 := Valid.snoc h6 (Y := disj [xv, mod 1 [], neg (mod 1 [xv])])
      (Step.cl1 1 [] xv (Eqv.refl _))
    have h8 := Valid.snoc h7 (Y := disj [xv, mod 1 []])
      (Step.cut (mod 1 [xv]) (disj [xv, mod 1 [], neg (mod 1 [xv])]) (mod 1 [xv]) []
        [xv, mod 1 []] (by simp) (by simp) (Eqv.symm (Eqv.single _)) (Eqv.refl _) (Eqv.refl _))
    have h9 := Valid.snoc h8 (Y := xv)
      (Step.cut (disj [xv, mod 1 []]) (neg (mod 1 [])) (mod 1 []) [xv] [] (by simp) (by simp)
        (Eqv.refl _) (Eqv.symm (Eqv.single _)) (Eqv.symm (Eqv.single _)))
    have h10 := Valid.snoc h9 (Y := neg xv) (init_nx _)
    exact Valid.snoc h10 (Y := bot)
      (Step.cut xv (neg xv) xv [] [] (by simp) (by simp) (Eqv.symm (Eqv.single _))
        (Eqv.symm (Eqv.single _)) (Eqv.refl _))
  last := ⟨bot, rfl, Eqv.refl _⟩

private theorem wm__gh_jkivilin_7ac4e514_2 : True := trivial

theorem refMod_size [Fact p.Prime] : (refMod (p := p)).size = 31 := by
  simp [Refutation.size, refMod, Fm.size, bot]

theorem refMod_depth [Fact p.Prime] : (refMod (p := p)).depth = 2 := by
  simp [Refutation.depth, refMod, Fm.depth, bot]

/-- **The recurrence axiom (2.1) is usable:** from `Y ↔ Q` the system derives its first conjunct
`¬Y ∨ Q` in four more lines (excluded middle, weakening, unmerging, cut), for any CNF. -/
theorem recAx_first_conjunct {Var Fr : Type} (F : Set (Clause Var)) (j : ZMod p)
    (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr)) :
    let Y := mod j (l ++ [B])
    let Q := disj [and2 (mod j l) (neg B), and2 (mod (j - 1) l) B]
    let E₁ := disj [neg Y, Q]
    let E₂ := disj [Y, neg Q]
    Valid F [recAx j l B, disj [E₁, neg E₁], disj [E₁, neg E₁, neg E₂],
      disj [disj [neg E₁, neg E₂], E₁], E₁] := by
  intro Y Q E₁ E₂
  have h1 : Valid F [recAx j l B] := Valid.snoc (L := []) Valid.nil (Step.recur j l B (Eqv.refl _))
  have h2 := Valid.snoc h1 (Y := disj [E₁, neg E₁]) (Step.em E₁ (Eqv.refl _))
  have h3 := Valid.snoc h2 (Y := disj [E₁, neg E₁, neg E₂])
    (Step.weak2 (disj [E₁, neg E₁]) [E₁, neg E₁] [neg E₂] (by simp) (Eqv.refl _) (Eqv.refl _))
  have h4 := Valid.snoc h3 (Y := disj [disj [neg E₁, neg E₂], E₁])
    (Step.unmerge (disj [E₁, neg E₁, neg E₂]) [neg E₁, neg E₂] [E₁] (by simp)
      (Eqv.disj_perm (List.perm_append_comm (l₁ := [E₁]) (l₂ := [neg E₁, neg E₂])))
      (Eqv.refl _))
  exact Valid.snoc h4 (Y := E₁)
    (Step.cut (disj [disj [neg E₁, neg E₂], E₁]) (recAx j l B) (disj [neg E₁, neg E₂]) [E₁] []
      (by simp) (by simp) (Eqv.disj_perm (List.Perm.swap _ _ _)) (Eqv.symm (Eqv.single _))
      (Eqv.symm (Eqv.single _)))

end Examples

end SP363
namespace SP363

open SP362

/-! ## S2. Boolean evaluation (the paragraph after Definition 3.1) -/

section S2

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Var : Type}
  [DecidableEq Var]

/-- Set-dependence through degree `n` at `u`: words of length `≤ n` with the same set of
letters agree on `u` (property 1 of Definition 3.1 at a single vector). -/
def SetDepAt (T : Var → Module.End K V) (n : ℕ) (u : V) : Prop :=
  ∀ w w' : List Var, w.length ≤ n → w'.length ≤ n → w.toFinset = w'.toFinset →
    wordOp T w u = wordOp T w' u

/-- A vector `u` is Boolean-valued `x ↦ x ∈ {0,1}` coordinatewise. -/
def IsCube (x : Var → K) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- `f` and `g` agree on the Boolean cube. -/
def CubeEq (f g : MvPolynomial Var K) : Prop :=
  ∀ x : Var → K, IsCube x → MvPolynomial.eval x f = MvPolynomial.eval x g

theorem SetDepAt.mono {T : Var → Module.End K V} {n m : ℕ} {u : V} (h : SetDepAt T n u)
    (hmn : m ≤ n) : SetDepAt T m u :=
  fun w w' hw hw' he => h w w' (hw.trans hmn) (hw'.trans hmn) he

theorem SetDepAt.smul {T : Var → Module.End K V} {n : ℕ} {u : V} (h : SetDepAt T n u) (c : K) :
    SetDepAt T n (c • u) := by
  intro w w' hw hw' he
  rw [map_smul, map_smul, h w w' hw hw' he]

theorem SetDepAt.add {T : Var → Module.End K V} {n : ℕ} {u v : V} (hu : SetDepAt T n u)
    (hv : SetDepAt T n v) : SetDepAt T n (u + v) := by
  intro w w' hw hw' he
  rw [map_add, map_add, hu w w' hw hw' he, hv w w' hw hw' he]

theorem SetDepAt.zero {T : Var → Module.End K V} {n : ℕ} : SetDepAt T n (0 : V) := by
  intro w w' _ _ _; simp

theorem wordOp_append (T : Var → Module.End K V) (w w' : List Var) :
    wordOp T (w ++ w') = wordOp T w * wordOp T w' := by
  simp [wordOp, List.map_append, List.prod_append]

theorem wordOp_nil (T : Var → Module.End K V) : wordOp T [] = 1 := by simp [wordOp]

/-- Appending a word of length `k` on the right costs `k` degrees. -/
theorem SetDepAt.word {T : Var → Module.End K V} {n : ℕ} {u : V} (m : List Var)
    (h : SetDepAt T (n + m.length) u) : SetDepAt T n (wordOp T m u) := by
  intro w w' hw hw' he
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← wordOp_append, ← wordOp_append]
  apply h
  · simp; omega
  · simp; omega
  · simp [List.toFinset_append, he]

/-! ### Linearity of `polyOp` in the polynomial -/

theorem polyOp_eq_sum_of_subset (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f : MvPolynomial Var K) (s : Finset (Var →₀ ℕ)) (hs : f.support ⊆ s) :
    polyOp ord T f = ∑ m ∈ s, f.coeff m • wordOp T (ord m) := by
  unfold polyOp
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

theorem polyOp_add (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f g : MvPolynomial Var K) : polyOp ord T (f + g) = polyOp ord T f + polyOp ord T g := by
  classical
  have h1 : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [polyOp_eq_sum_of_subset ord T _ _ h1,
    polyOp_eq_sum_of_subset ord T f (f.support ∪ g.support) Finset.subset_union_left,
    polyOp_eq_sum_of_subset ord T g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_smul]

theorem polyOp_smul (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) (c : K)
    (f : MvPolynomial Var K) : polyOp ord T (c • f) = c • polyOp ord T f := by
  classical
  have h1 : (c • f).support ⊆ f.support := MvPolynomial.support_smul
  rw [polyOp_eq_sum_of_subset ord T _ _ h1, polyOp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

theorem polyOp_zero (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) :
    polyOp ord T (0 : MvPolynomial Var K) = 0 := by
  simp [polyOp]

theorem polyOp_neg (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f : MvPolynomial Var K) : polyOp ord T (-f) = -polyOp ord T f := by
  have := polyOp_smul ord T (-1) f
  rw [neg_one_smul, neg_one_smul] at this
  exact this

theorem polyOp_sub (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f g : MvPolynomial Var K) : polyOp ord T (f - g) = polyOp ord T f - polyOp ord T g := by
  rw [sub_eq_add_neg, polyOp_add, polyOp_neg, ← sub_eq_add_neg]

theorem polyOp_sum (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial Var K) :
    polyOp ord T (∑ i ∈ s, f i) = ∑ i ∈ s, polyOp ord T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyOp_add, ih]

theorem polyOp_monomial (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (j : Var →₀ ℕ) (c : K) : polyOp ord T (MvPolynomial.monomial j c) = c • wordOp T (ord j) := by
  classical
  rw [polyOp_eq_sum_of_subset ord T _ {j} MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem polyOp_C (T : Var → Module.End K V) (c : K) :
    polyOp canonOrd T (MvPolynomial.C c : MvPolynomial Var K) = c • 1 := by
  rw [← MvPolynomial.monomial_zero', polyOp_monomial]
  simp [canonOrd, wordOp]

theorem polyOp_one (T : Var → Module.End K V) :
    polyOp canonOrd T (1 : MvPolynomial Var K) = 1 := by
  rw [← MvPolynomial.C_1, polyOp_C, one_smul]

theorem polyOp_X (T : Var → Module.End K V) (i : Var) :
    polyOp canonOrd T (MvPolynomial.X i : MvPolynomial Var K) = T i := by
  rw [MvPolynomial.X, polyOp_monomial, one_smul]
  simp [canonOrd, wordOp]

/-! ### Words of a monomial -/

theorem toFinset_canonOrd (m : Var →₀ ℕ) : (canonOrd m).toFinset = m.support := by
  unfold canonOrd
  rw [List.toFinset, Multiset.coe_toList, Finsupp.toFinset_toMultiset]

theorem card_support_le_deg (m : Var →₀ ℕ) : m.support.card ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem deg_add (m k : Var →₀ ℕ) :
    (m + k).sum (fun _ e => e) = m.sum (fun _ e => e) + k.sum (fun _ e => e) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- The word of a monomial on `u` depends only on its support (degree `≤ n`). -/
theorem word_canon_eq {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    (m : Var →₀ ℕ) (hm : m.sum (fun _ e => e) ≤ n) :
    wordOp T (canonOrd m) u = wordOp T m.support.toList u := by
  apply hu
  · rw [length_canonOrd]; exact hm
  · rw [Finset.length_toList]; exact (card_support_le_deg m).trans hm
  · rw [toFinset_canonOrd, Finset.toList_toFinset]

/-! ### Uniqueness of multilinear interpolation, at the level of operators -/

theorem eval_indicator (S : Finset Var) (f : MvPolynomial Var K) :
    MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0) f =
      ∑ m ∈ f.support.filter (fun m => m.support ⊆ S), f.coeff m := by
  rw [MvPolynomial.eval_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  have : ∏ i ∈ m.support, (if i ∈ S then (1 : K) else 0) ^ m i =
      ∏ i ∈ m.support, (if i ∈ S then (1 : K) else 0) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : m i ≠ 0 := Finsupp.mem_support_iff.1 hi
    split_ifs <;> simp [hne]
  rw [this, Finset.prod_boole]
  by_cases h : m.support ⊆ S
  · rw [if_pos (fun i hi => h hi), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (fun i hi => h' i hi)), if_neg h, mul_zero]

/-- If `f` vanishes on the Boolean cube then, for every set `S`, the sum of the coefficients of
the monomials with support exactly `S` is zero. -/
theorem fiber_sum_zero {f : MvPolynomial Var K}
    (hcube : ∀ x : Var → K, IsCube x → MvPolynomial.eval x f = 0) :
    ∀ S : Finset Var, ∑ m ∈ f.support.filter (fun m => m.support = S), f.coeff m = 0 := by
  intro S
  induction hS : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    have hx : IsCube (fun i => if i ∈ S then (1 : K) else 0) := by
      intro i; by_cases h : i ∈ S <;> simp [h]
    have h0 := hcube _ hx
    rw [eval_indicator] at h0
    have hsplit : ∑ m ∈ f.support.filter (fun m => m.support ⊆ S), f.coeff m =
        ∑ S' ∈ S.powerset, ∑ m ∈ f.support.filter (fun m => m.support = S'), f.coeff m := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := f.support.filter (fun m => m.support ⊆ S))
        (t := S.powerset) (g := fun m => m.support) (f := fun m => f.coeff m)]
      · apply Finset.sum_congr rfl
        intro S' hS'
        rw [Finset.filter_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        apply Finset.filter_congr
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_3
        intro m _
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ Finset.mem_powerset.1 hS', h⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_powerset.2 hm.2
    rw [hsplit, ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self S)] at h0
    have hrest : ∑ S' ∈ S.powerset.erase S,
        ∑ m ∈ f.support.filter (fun m => m.support = S'), f.coeff m = 0 := by
      apply Finset.sum_eq_zero
      intro S' hS'
      rw [Finset.mem_erase, Finset.mem_powerset] at hS'
      exact ih S'.card (hS ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hS'.2, hS'.1⟩)) S' rfl
    rw [hrest, zero_add] at h0
    exact h0

/-- **Boolean evaluation (S2).** A polynomial of degree `≤ n` that vanishes on the Boolean cube
gives the zero vector at any `u` with set-dependence through degree `n`. -/
theorem polyOp_eq_zero_of_cube {T : Var → Module.End K V} {n : ℕ} {u : V}
    (hu : SetDepAt T n u) {f : MvPolynomial Var K} (hf : f.totalDegree ≤ n)
    (hcube : ∀ x : Var → K, IsCube x → MvPolynomial.eval x f = 0) :
    polyOp canonOrd T f u = 0 := by
  unfold polyOp
  rw [LinearMap.sum_apply]
  have hW : ∀ m ∈ f.support, (f.coeff m • wordOp T (canonOrd m)) u =
      f.coeff m • wordOp T m.support.toList u := by
    intro m hm
    rw [LinearMap.smul_apply, word_canon_eq hu m ((MvPolynomial.le_totalDegree hm).trans hf)]
  rw [Finset.sum_congr rfl hW]
  rw [← Finset.sum_fiberwise_of_maps_to (s := f.support) (t := f.support.image Finsupp.support)
    (g := Finsupp.support) (fun m hm => Finset.mem_image_of_mem _ hm)]
  apply Finset.sum_eq_zero
  intro S _
  have : ∑ m ∈ f.support with m.support = S, f.coeff m • wordOp T m.support.toList u =
      (∑ m ∈ f.support with m.support = S, f.coeff m) • wordOp T S.toList u := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [(Finset.mem_filter.1 hm).2]
  rw [this, fiber_sum_zero hcube S, zero_smul]

/-- **Boolean evaluation (S2).** Two polynomials of degree `≤ n` that agree on the Boolean cube
give the same vector at `u` (set-dependence through degree `n` at `u`). -/
theorem polyOp_cube_eq {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    {f g : MvPolynomial Var K} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (hfg : CubeEq f g) : polyOp canonOrd T f u = polyOp canonOrd T g u := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← polyOp_sub]
  apply polyOp_eq_zero_of_cube hu ((MvPolynomial.totalDegree_sub f g).trans (max_le hf hg))
  intro x hx
  rw [map_sub, hfg x hx, sub_self]

/-- **Products (S2).** At `u` with set-dependence through degree `n`, the product of the
operators of `f` and `g` is the operator of `f * g` when `deg f + deg g ≤ n`. -/
theorem polyOp_mul_apply {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    {f g : MvPolynomial Var K} (hfg : f.totalDegree + g.totalDegree ≤ n) :
    polyOp canonOrd T f (polyOp canonOrd T g u) = polyOp canonOrd T (f * g) u := by
  have hfgsum : f * g = ∑ m ∈ f.support, ∑ k ∈ g.support,
      MvPolynomial.monomial (m + k) (f.coeff m * g.coeff k) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro k _
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hfgsum, polyOp_sum, LinearMap.sum_apply]
  conv_lhs => rw [polyOp, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro m hm
  rw [polyOp_sum, LinearMap.sum_apply, LinearMap.smul_apply, polyOp, LinearMap.sum_apply,
    map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hdm := MvPolynomial.le_totalDegree hm
  have hdk := MvPolynomial.le_totalDegree hk
  rw [polyOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul,
    ← Module.End.mul_apply, ← wordOp_append]
  congr 1
  apply hu
  · rw [List.length_append, length_canonOrd, length_canonOrd]; omega
  · rw [length_canonOrd, deg_add]; omega
  · rw [List.toFinset_append, toFinset_canonOrd, toFinset_canonOrd, toFinset_canonOrd,
      Finsupp.support_add_eq_union]

/-- The set-dependence of a local evaluation, at each vector of `U`. -/
theorem le_setDepAt {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D) {u : V}
    (hu : u ∈ E.U) : SetDepAt E.T D u :=
  fun w w' hw hw' he => E.setDep u hu w w' hw hw' he

/-- **The paragraph after Definition 3.1, in Lean.** Two polynomials of degree at most `D` that
agree on the Boolean cube give the same operator on `U`. -/
theorem boolEval_U {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D)
    {f g : MvPolynomial Var K} (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (hfg : CubeEq f g) : ∀ u ∈ E.U, polyOp canonOrd E.T f u = polyOp canonOrd E.T g u :=
  fun _ hu => polyOp_cube_eq (le_setDepAt E hu) hf hg hfg

/-- **Ordered products, in Lean.** On `U`, the product of the operators of `f` and `g` is the
operator of `f g` when `deg f + deg g ≤ D` (iterate for longer products). -/
theorem boolEval_U_mul {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D)
    {f g : MvPolynomial Var K} (hfg : f.totalDegree + g.totalDegree ≤ D) :
    ∀ u ∈ E.U, polyOp canonOrd E.T f (polyOp canonOrd E.T g u) = polyOp canonOrd E.T (f * g) u :=
  fun _ hu => polyOp_mul_apply (le_setDepAt E hu) hfg

end S2

end SP363
namespace SP363

open SP362 Module

/-! ## S3. Section 3.1 and Lemma 3.3 (rank comparison) -/

section S3

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Var : Type}
  [DecidableEq Var]

/-- Rank-nullity for a restriction: `dim F(Y) + dim (Y ∩ ker F) = dim Y`. -/
theorem finrank_map_add_inf_ker {X X' : Type} [AddCommGroup X] [Module K X] [AddCommGroup X']
    [Module K X'] (F : X →ₗ[K] X') (Y : Submodule K X) [FiniteDimensional K Y] :
    finrank K (Y.map F) + finrank K (Y ⊓ LinearMap.ker F : Submodule K X) = finrank K Y := by
  have h := LinearMap.finrank_range_add_finrank_ker (F.domRestrict Y)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : ((LinearMap.ker F).comap Y.subtype) = (Y ⊓ LinearMap.ker F).comap Y.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [e, (Submodule.comapSubtypeEquivOfLe (inf_le_left : Y ⊓ LinearMap.ker F ≤ Y)).finrank_eq]
    at h
  exact h

/-- `𝓜Y`: the span of the images of `Y` under the words of length at most `a` in the `T_i`,
the empty word (the identity) included. -/
def wspan (T : Var → Module.End K V) (a : ℕ) (Y : Submodule K V) : Submodule K V :=
  Submodule.span K {v | ∃ w : List Var, w.length ≤ a ∧ ∃ y ∈ Y, wordOp T w y = v}

private theorem wm__gh_jkivilin_7ac4e514_3 : True := trivial

theorem le_wspan (T : Var → Module.End K V) (a : ℕ) (Y : Submodule K V) : Y ≤ wspan T a Y := by
  intro y hy
  exact Submodule.subset_span ⟨[], by simp, y, hy, by simp [wordOp]⟩

theorem wspan_mono (T : Var → Module.End K V) (a : ℕ) {Y Y' : Submodule K V} (h : Y ≤ Y') :
    wspan T a Y ≤ wspan T a Y' := by
  apply Submodule.span_mono
  rintro v ⟨w, hw, y, hy, rfl⟩
  exact ⟨w, hw, y, h hy, rfl⟩

theorem word_mem_wspan (T : Var → Module.End K V) {a : ℕ} {Y : Submodule K V} {y : V}
    (hy : y ∈ Y) {w : List Var} (hw : w.length ≤ a) : wordOp T w y ∈ wspan T a Y :=
  Submodule.subset_span ⟨w, hw, y, hy, rfl⟩

/-- A polynomial of degree `≤ a` maps `Y` into `𝓜Y`. -/
theorem polyOp_mem_wspan (T : Var → Module.End K V) {a : ℕ} {Y : Submodule K V} {y : V}
    (hy : y ∈ Y) {f : MvPolynomial Var K} (hf : f.totalDegree ≤ a) :
    polyOp canonOrd T f y ∈ wspan T a Y := by
  unfold polyOp
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro m hm
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  apply word_mem_wspan T hy
  rw [length_canonOrd]
  exact (MvPolynomial.le_totalDegree hm).trans hf

/-- The monomial of a word. -/
def wordMono (w : List Var) : MvPolynomial Var K :=
  MvPolynomial.monomial (Multiset.toFinsupp (w : Multiset Var)) 1

theorem deg_toFinsupp (w : List Var) :
    (Multiset.toFinsupp (w : Multiset Var)).sum (fun _ e => e) = w.length := by
  rw [← length_canonOrd]
  unfold canonOrd
  rw [Multiset.toFinsupp_toMultiset, Multiset.length_toList, Multiset.coe_card]

theorem totalDegree_wordMono (w : List Var) :
    (wordMono (K := K) w).totalDegree = w.length := by
  rw [wordMono, MvPolynomial.totalDegree_monomial _ one_ne_zero, deg_toFinsupp]

/-- On a vector with set-dependence, a word acts as the operator of its monomial. -/
theorem wordOp_eq_polyOp {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    (w : List Var) (hw : w.length ≤ n) :
    wordOp T w u = polyOp canonOrd T (wordMono w) u := by
  rw [wordMono, polyOp_monomial, one_smul]
  have hperm : (canonOrd (Multiset.toFinsupp (w : Multiset Var))).Perm w := by
    unfold canonOrd
    rw [Multiset.toFinsupp_toMultiset]
    exact Multiset.coe_eq_coe.1 (Multiset.coe_toList _)
  apply hu
  · exact hw
  · rw [hperm.length_eq]; exact hw
  · exact (List.toFinset_eq_of_perm _ _ hperm).symm

/-- **Section 3.1.** A nonzero `W ≤ U` minimizing `dim 𝓜W / dim W` (the minimum-growth argument
of Petridis), stated with cross-multiplication. -/
structure MinGrowth (T : Var → Module.End K V) (U : Submodule K V) (a : ℕ) where
  W : Submodule K V
  le : W ≤ U
  ne : W ≠ ⊥
  min : ∀ Y : Submodule K V, Y ≤ U → Y ≠ ⊥ →
    finrank K (wspan T a W) * finrank K Y ≤ finrank K (wspan T a Y) * finrank K W

variable [FiniteDimensional K V]

theorem exists_minGrowth (T : Var → Module.End K V) {U : Submodule K V} (a : ℕ) (hU : U ≠ ⊥) :
    Nonempty (MinGrowth T U a) := by
  classical
  set N := finrank K V
  let A : Set ℚ := {x | ∃ Y : Submodule K V, Y ≤ U ∧ Y ≠ ⊥ ∧
    x = (finrank K (wspan T a Y) : ℚ) / finrank K Y}
  have hfin : A.Finite := by
    apply Set.Finite.subset (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).image
      (fun mn : ℕ × ℕ => (mn.1 : ℚ) / mn.2)).finite_toSet
    rintro x ⟨Y, _, _, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(finrank K (wspan T a Y), finrank K Y),
      ⟨Nat.lt_succ_of_le (Submodule.finrank_le _), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩,
      rfl⟩
  obtain ⟨x, ⟨W, hWU, hW0, rfl⟩, hmin⟩ :=
    Set.exists_min_image A id hfin ⟨_, U, le_rfl, hU, rfl⟩
  refine ⟨⟨W, hWU, hW0, fun Y hYU hY0 => ?_⟩⟩
  have h := hmin _ ⟨Y, hYU, hY0, rfl⟩
  simp only [id] at h
  have hW : (0 : ℚ) < finrank K W := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => hW0 (Submodule.finrank_eq_zero.1 h0))
  have hY : (0 : ℚ) < finrank K Y := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => hY0 (Submodule.finrank_eq_zero.1 h0))
  rw [div_le_div_iff₀ hW hY] at h
  exact_mod_cast h

section MG

variable {T : Var → Module.End K V} {U : Submodule K V} {a : ℕ} (mg : MinGrowth T U a)

/-- `Z = 𝓜W`. -/
abbrev MinGrowth.Z : Submodule K V := wspan T a mg.W

theorem MinGrowth.W_le_Z : mg.W ≤ mg.Z := le_wspan T a mg.W

theorem finrank_pos_of_ne_bot {Y : Submodule K V} (h : Y ≠ ⊥) : 0 < finrank K Y :=
  Nat.pos_of_ne_zero (fun h0 => h (Submodule.finrank_eq_zero.1 h0))

theorem MinGrowth.finrank_W_pos : 0 < finrank K mg.W := finrank_pos_of_ne_bot mg.ne

/-- "Testing `U` shows that `1 ≤ r ≤ 2`" (upper half): `dim Z ≤ 2 dim W`. -/
theorem MinGrowth.finrank_Z_le (hU : finrank K V ≤ 2 * finrank K U) :
    finrank K mg.Z ≤ 2 * finrank K mg.W := by
  have hU0 : U ≠ ⊥ := fun h => by
    have := mg.le.trans h.le
    exact mg.ne (le_bot_iff.1 this)
  have h := mg.min U le_rfl hU0
  have h1 : finrank K (wspan T a U) ≤ finrank K V := Submodule.finrank_le _
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_4
  have hUpos : 0 < finrank K U := Nat.pos_of_ne_zero (fun h0 => hU0 (Submodule.finrank_eq_zero.1 h0))
  have : finrank K mg.Z * finrank K U ≤ 2 * finrank K mg.W * finrank K U := by
    calc finrank K mg.Z * finrank K U ≤ finrank K (wspan T a U) * finrank K mg.W := h
      _ ≤ finrank K V * finrank K mg.W := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * finrank K U * finrank K mg.W := Nat.mul_le_mul_right _ hU
      _ = 2 * finrank K mg.W * finrank K U := by ring
  exact Nat.le_of_mul_le_mul_right this hUpos

/-- "Testing `U` shows that `1 ≤ r ≤ 2`" (lower half): `dim W ≤ dim Z`. -/
theorem MinGrowth.finrank_W_le : finrank K mg.W ≤ finrank K mg.Z :=
  Submodule.finrank_mono mg.W_le_Z

/-- "Boolean evaluation holds on `Z` through degree `D − a`." -/
theorem MinGrowth.setDep_Z {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) :
    ∀ z ∈ mg.Z, SetDepAt T (D - a) z := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, y, hy, rfl⟩ := hv
    exact SetDepAt.word w ((hU y (mg.le hy)).mono (by omega))
  | zero => exact SetDepAt.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

/-- **Lemma 3.3 (rank comparison).** For `F : V → V^s` with components polynomial operators of
degree at most `D − a`: `dim W · rank(F|Z) ≤ dim Z · rank(F|W)`, i.e. `rank(F|Z) ≤ r rank(F|W)`
with `r = dim Z / dim W`. -/
theorem lemma33 {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) {ι : Type} [Fintype ι]
    (f : ι → MvPolynomial Var K) (hf : ∀ i, (f i).totalDegree ≤ D - a) :
    finrank K mg.W * finrank K (mg.Z.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) ≤
      finrank K mg.Z * finrank K (mg.W.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) := by
  set Fl := LinearMap.pi (fun i => polyOp canonOrd T (f i)) with hFl
  set Y := mg.W ⊓ LinearMap.ker Fl
  -- `𝓜Y ⊆ ker(F|Z)`: move each word to the left.
  have hMY : wspan T a Y ≤ mg.Z ⊓ LinearMap.ker Fl := by
    apply Submodule.span_le.2
    rintro v ⟨w, hw, y, hy, rfl⟩
    have hyW : y ∈ mg.W := hy.1
    have hy0 : Fl y = 0 := hy.2
    have hyU := hU y (mg.le hyW)
    refine ⟨word_mem_wspan T hyW hw, ?_⟩
    show Fl (wordOp T w y) = 0
    funext i
    have hFi : polyOp canonOrd T (f i) y = 0 := congrFun hy0 i
    show polyOp canonOrd T (f i) (wordOp T w y) = 0
    have hdw := totalDegree_wordMono (K := K) w
    rw [wordOp_eq_polyOp hyU w (by omega), polyOp_mul_apply hyU (by have := hf i; omega),
      mul_comm, ← polyOp_mul_apply hyU (by have := hf i; omega), hFi, map_zero]
  have hmin : finrank K mg.Z * finrank K Y ≤
      finrank K (mg.Z ⊓ LinearMap.ker Fl : Submodule K V) * finrank K mg.W := by
    by_cases hY0 : Y = ⊥
    · rw [hY0, finrank_bot, mul_zero]; exact Nat.zero_le _
    · calc finrank K mg.Z * finrank K Y ≤ finrank K (wspan T a Y) * finrank K mg.W :=
            mg.min Y (inf_le_left.trans mg.le) hY0
        _ ≤ finrank K (mg.Z ⊓ LinearMap.ker Fl : Submodule K V) * finrank K mg.W :=
            Nat.mul_le_mul_right _ (Submodule.finrank_mono hMY)
  have rnZ := finrank_map_add_inf_ker Fl mg.Z
  have rnW := finrank_map_add_inf_ker Fl mg.W
  nlinarith

/-- **Lemma 3.3**, in the paper's form with `r = dim Z / dim W` (real numbers). -/
theorem lemma33_real {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) {ι : Type}
    [Fintype ι] (f : ι → MvPolynomial Var K) (hf : ∀ i, (f i).totalDegree ≤ D - a) :
    (finrank K (mg.Z.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) : ℝ) ≤
      ((finrank K mg.Z : ℝ) / finrank K mg.W) *
        finrank K (mg.W.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) := by
  have h := lemma33 mg hU haD f hf
  have hW : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hW]
  have h' : ((finrank K mg.W * finrank K (mg.Z.map (LinearMap.pi (fun i => polyOp canonOrd T (f i))))
    : ℕ) : ℝ) ≤ ((finrank K mg.Z * finrank K (mg.W.map (LinearMap.pi
      (fun i => polyOp canonOrd T (f i)))) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

end MG

end S3

end SP363
namespace SP363

open SP362 Module

/-! ## S4. Lemma 3.4 (rank reduction) -/

section Claim

variable {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- The inductive step of the claim in the proof of Lemma 3.4, for the indices in `J` and any
`Y' ≤ Y`: some `0/1` combination `M` of the `G_i`, `i ∈ J`, has
`dim Y' ≤ 2 rank(M|Y') + dim(Y' ∩ ⋂_{i∈J} ker G_i)`. -/
theorem claim_gen {ι : Type} [DecidableEq ι] (G : ι → Module.End K X) (Y : Submodule K X)
    (hcomm : ∀ i j, ∀ y ∈ Y, G i (G j y) = G j (G i y))
    (hidem : ∀ i, ∀ y ∈ Y, G i (G i y) = G i y) (J : Finset ι) :
    ∀ Y' ≤ Y, ∃ c : ι → K, (∀ i, c i = 0 ∨ c i = 1) ∧
      finrank K Y' ≤ 2 * finrank K (Y'.map (∑ i ∈ J, c i • G i)) +
        finrank K (Y' ⊓ ⨅ i ∈ J, LinearMap.ker (G i) : Submodule K X) := by
  induction J using Finset.induction_on with
  | empty =>
    intro Y' _
    refine ⟨0, fun i => Or.inl rfl, ?_⟩
    have h1 : (Y' ⊓ ⨅ i ∈ (∅ : Finset ι), LinearMap.ker (G i) : Submodule K X) = Y' := by
      rw [inf_eq_left]; intro x _; simp
    rw [h1]
    exact Nat.le_add_left _ _
  | insert j J hj ih =>
    intro Y' hY'
    set Y'' : Submodule K X := Y' ⊓ LinearMap.ker (G j) with hY''
    have hY''Y : Y'' ≤ Y := inf_le_left.trans hY'
    obtain ⟨c, hc01, hc⟩ := ih Y'' hY''Y
    set M0 : Module.End K X := ∑ i ∈ J, c i • G i with hM0
    have hend : (Y'' ⊓ ⨅ i ∈ J, LinearMap.ker (G i) : Submodule K X) =
        Y' ⊓ ⨅ i ∈ insert j J, LinearMap.ker (G i) := by
      ext x
      simp only [hY'', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun i hi => hi.elim (fun h => h ▸ h2) (h3 i)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 j (Or.inl rfl)⟩, fun i hi => h2 i (Or.inr hi)⟩
    have hM0ker : ∀ y ∈ Y'', G j (M0 y) = 0 := by
      intro y hy
      have hyY : y ∈ Y := hY''Y hy
      have hy0 : G j y = 0 := (Submodule.mem_inf.1 hy).2
      rw [hM0, LinearMap.sum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [LinearMap.smul_apply, map_smul, hcomm j i y hyY, hy0, map_zero, smul_zero]
    have ha : ∀ M : Module.End K X, (∀ y ∈ Y'', M y = M0 y) →
        finrank K (Y''.map M0) + finrank K ((Y'.map M).map (G j)) ≤ finrank K (Y'.map M) := by
      intro M hM
      have rn := finrank_map_add_inf_ker (G j) (Y'.map M)
      have hle : Y''.map M0 ≤ (Y'.map M ⊓ LinearMap.ker (G j) : Submodule K X) := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨y, (Submodule.mem_inf.1 hy).1, hM y hy⟩, hM0ker y hy⟩
      have := Submodule.finrank_mono hle
      omega
    have hb : finrank K (Y'.map (G j)) ≤ finrank K ((Y'.map M0).map (G j)) +
        finrank K ((Y'.map (M0 + G j)).map (G j)) := by
      have hle : Y'.map (G j) ≤ (Y'.map M0).map (G j) ⊔ (Y'.map (M0 + G j)).map (G j) := by
        rintro _ ⟨y, hy, rfl⟩
        have hyY : y ∈ Y := hY' hy
        have e : G j y = G j ((M0 + G j) y) - G j (M0 y) := by
          rw [LinearMap.add_apply, map_add, hidem j y hyY]; abel
        rw [e]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
          (Submodule.mem_sup_left ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      have h1 := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq ((Y'.map M0).map (G j))
        ((Y'.map (M0 + G j)).map (G j))
      omega
    have rnj := finrank_map_add_inf_ker (G j) Y'
    have hsum0 : ∑ i ∈ insert j J, Function.update c j 0 i • G i = M0 := by
      rw [Finset.sum_insert hj, Function.update_self, zero_smul, zero_add, hM0]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    have hsum1 : ∑ i ∈ insert j J, Function.update c j 1 i • G i = M0 + G j := by
      rw [Finset.sum_insert hj, Function.update_self, one_smul, add_comm, hM0]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    have h0 := ha M0 (fun _ _ => rfl)
    have h1 := ha (M0 + G j) (fun y hy => by
      rw [LinearMap.add_apply, (Submodule.mem_inf.1 hy).2, add_zero])
    rw [← hend] at *
    have hupd : ∀ v : K, (v = 0 ∨ v = 1) → ∀ i, Function.update c j v i = 0 ∨
        Function.update c j v i = 1 := by
      intro v hv i
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne hij]; exact hc01 i
    by_cases hcase : finrank K Y' ≤ 2 * finrank K (Y'.map M0) +
        finrank K (Y'' ⊓ ⨅ i ∈ J, LinearMap.ker (G i) : Submodule K X)
    · refine ⟨Function.update c j 0, hupd 0 (Or.inl rfl), ?_⟩
      rw [hsum0, ← hend]; exact hcase
    · refine ⟨Function.update c j 1, hupd 1 (Or.inr rfl), ?_⟩
      rw [hsum1, ← hend]
      rw [inf_comm (a := Y')] at rnj
      have : Y'' = LinearMap.ker (G j) ⊓ Y' := by rw [hY'', inf_comm]
      rw [← this] at rnj
      omega

/-- **The claim in the proof of Lemma 3.4.** If the `G_i` commute pairwise and are idempotent on
`Y` (applied to vectors of `Y`) and have no common kernel in `Y`, some `0/1` combination
`M = Σ c_i G_i` has rank at least `dim Y / 2` on `Y`. -/
theorem half_rank_claim {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Module.End K X)
    (Y : Submodule K X) (hcomm : ∀ i j, ∀ y ∈ Y, G i (G j y) = G j (G i y))
    (hidem : ∀ i, ∀ y ∈ Y, G i (G i y) = G i y) (hker : ∀ y ∈ Y, (∀ i, G i y = 0) → y = 0) :
    ∃ c : ι → K, (∀ i, c i = 0 ∨ c i = 1) ∧
      finrank K Y ≤ 2 * finrank K (Y.map (∑ i, c i • G i)) := by
  obtain ⟨c, hc01, hc⟩ := claim_gen G Y hcomm hidem Finset.univ Y le_rfl
  refine ⟨c, hc01, ?_⟩
  have hbot : (Y ⊓ ⨅ i ∈ (Finset.univ : Finset ι), LinearMap.ker (G i) : Submodule K X) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hy
    rw [Submodule.mem_bot]
    exact hker y hy.1 (fun i => hy.2 i (Finset.mem_univ i))
  rw [hbot, finrank_bot, add_zero] at hc
  exact hc

end Claim

section S4

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

/-- `g` is Boolean-valued on the Boolean cube. -/
def IsBool (g : MvPolynomial Var K) : Prop :=
  ∀ x : Var → K, IsCube x → MvPolynomial.eval x g = 0 ∨ MvPolynomial.eval x g = 1

/-- The error map `F_P u = (P(T) G_i u)_i`, written with the products `P g_i`; on `Z` this is
the paper's map (`FP_apply_Z`). -/
def FP (T : Var → Module.End K V) {ι : Type} (g : ι → MvPolynomial Var K)
    (P : MvPolynomial Var K) : V →ₗ[K] (ι → V) :=
  LinearMap.pi (fun i => polyOp canonOrd T (P * g i))

/-- `R(P) = rank(F_P|Z)`. -/
def RR (T : Var → Module.End K V) (Z : Submodule K V) {ι : Type} (g : ι → MvPolynomial Var K)
    (P : MvPolynomial Var K) : ℕ :=
  finrank K (Z.map (FP T g P))

/-- On a vector with set-dependence through `deg P + deg g_i`, `F_P` is the paper's
`u ↦ (P(T) G_i u)_i`. -/
theorem FP_apply_Z {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u) {ι : Type}
    (g : ι → MvPolynomial Var K) (P : MvPolynomial Var K)
    (hd : ∀ i, P.totalDegree + (g i).totalDegree ≤ n) (i : ι) :
    FP T g P u i = polyOp canonOrd T P (polyOp canonOrd T (g i) u) :=
  (polyOp_mul_apply hu (hd i)).symm

private theorem wm__gh_jkivilin_7ac4e514_4 : True := trivial

theorem natCast_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) : ((n : K)) ^ p = n := by
  have h := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card (n : ZMod p))
  rw [map_pow, map_natCast] at h
  exact h

theorem eval_sum_smul_natCast {ι : Type} [Fintype ι] (c : ι → K) (hc : ∀ i, c i = 0 ∨ c i = 1)
    (g : ι → MvPolynomial Var K) (hg : ∀ i, IsBool (g i)) (x : Var → K) (hx : IsCube x) :
    ∃ n : ℕ, MvPolynomial.eval x (∑ i, c i • g i) = n := by
  have hterm : ∀ i, ∃ n : ℕ, c i * MvPolynomial.eval x (g i) = n := by
    intro i
    rcases hc i with h | h <;> rcases hg i x hx with h' | h' <;>
      [exact ⟨0, by simp [h]⟩; exact ⟨0, by simp [h]⟩; exact ⟨0, by simp [h, h']⟩;
       exact ⟨1, by simp [h, h']⟩]
  choose n hn using hterm
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_5
  refine ⟨∑ i, n i, ?_⟩
  rw [map_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.smul_eval, hn i]

private theorem wm__gh_jkivilin_7ac4e514_5 : True := trivial

theorem totalDegree_sum_smul_le {ι : Type} [Fintype ι] (c : ι → K)
    (g : ι → MvPolynomial Var K) {a : ℕ} (hg : ∀ i, (g i).totalDegree ≤ a) :
    (∑ i, c i • g i).totalDegree ≤ a :=
  MvPolynomial.totalDegree_finsetSum_le (fun i _ =>
    (MvPolynomial.totalDegree_smul_le _ _).trans (hg i))

theorem totalDegree_one_sub_pow_le (Q : MvPolynomial Var K) (k : ℕ) :
    (1 - Q ^ k).totalDegree ≤ k * Q.totalDegree := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le _
  · exact MvPolynomial.totalDegree_pow _ _

variable {T : Var → Module.End K V} {U : Submodule K V} {a D : ℕ}

/-- **Lemma 3.4 (rank reduction).** Let `g_1, …, g_s` be Boolean-valued on the cube with degree
at most `a`, and `deg P ≤ h`. If `h + (p + 1) a ≤ D` (the paper assumes `h + (p + 3) a ≤ D`),
some `Q = Σ c_i g_i` with `c_i ∈ {0,1}` satisfies
`R(P (1 − Q^{p−1})) ≤ (1 − 1/(2r)) R(P)`, with `r = dim Z / dim W`. -/
theorem lemma34 (p : ℕ) [Fact p.Prime] [CharP K p] (mg : MinGrowth T U a)
    (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial Var K) (hgB : ∀ i, IsBool (g i)) (hgd : ∀ i, (g i).totalDegree ≤ a)
    (P : MvPolynomial Var K) (h : ℕ) (hP : P.totalDegree ≤ h) (hD : h + (p + 1) * a ≤ D) :
    ∃ c : ι → K, (∀ i, c i = 0 ∨ c i = 1) ∧
      (RR T mg.Z g (P * (1 - (∑ i, c i • g i) ^ (p - 1))) : ℝ) ≤
        (1 - 1 / (2 * ((finrank K mg.Z : ℝ) / finrank K mg.W))) * RR T mg.Z g P := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpa : 3 * a ≤ (p + 1) * a := Nat.mul_le_mul_right _ (by omega)
  have hWU : ∀ w ∈ mg.W, SetDepAt T D w := fun w hw => hU w (mg.le hw)
  have hZ := mg.setDep_Z hU haD
  have hdPg : ∀ k, (P * g k).totalDegree ≤ h + a := fun k =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP (hgd k))
  -- the componentwise operators `G_i` on `V^s`
  let Gop : ι → Module.End K (ι → V) := fun i =>
    LinearMap.pi (fun k => (polyOp canonOrd T (g i)).comp (LinearMap.proj k))
  have hGop : ∀ i (y : ι → V) k, Gop i y k = polyOp canonOrd T (g i) (y k) := fun _ _ _ => rfl
  set Y : Submodule K (ι → V) := mg.W.map (FP T g P) with hY
  have hFPk : ∀ w k, FP T g P w k = polyOp canonOrd T (P * g k) w := fun _ _ => rfl
  -- two `G`'s on `F_P w`
  have hGG : ∀ i j k, ∀ w ∈ mg.W, polyOp canonOrd T (g i)
      (polyOp canonOrd T (g j) (polyOp canonOrd T (P * g k) w)) =
        polyOp canonOrd T (g i * (g j * (P * g k))) w := by
    intro i j k w hw
    rw [polyOp_mul_apply (hWU w hw) (by have := hgd j; have := hdPg k; omega),
      polyOp_mul_apply (hWU w hw)]
    have := hgd i
    have := (MvPolynomial.totalDegree_mul (g j) (P * g k)).trans
      (Nat.add_le_add (hgd j) (hdPg k))
    omega
  have hcomm : ∀ i j, ∀ y ∈ Y, Gop i (Gop j y) = Gop j (Gop i y) := by
    rintro i j _ ⟨w, hw, rfl⟩
    funext k
    simp only [hGop, hFPk]
    rw [hGG i j k w hw, hGG j i k w hw,
      show g i * (g j * (P * g k)) = g j * (g i * (P * g k)) by ring]
  have hsq : ∀ i (f : MvPolynomial Var K), CubeEq (g i * (g i * f)) (g i * f) := by
    intro i f x hx
    simp only [map_mul]
    rcases hgB i x hx with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  have hidem : ∀ i, ∀ y ∈ Y, Gop i (Gop i y) = Gop i y := by
    rintro i _ ⟨w, hw, rfl⟩
    funext k
    simp only [hGop, hFPk]
    rw [hGG i i k w hw, polyOp_mul_apply (hWU w hw)]
    · apply polyOp_cube_eq (hWU w hw) _ _ (hsq i _)
      · have := (MvPolynomial.totalDegree_mul (g i) (g i * (P * g k))).trans
          (Nat.add_le_add (hgd i) ((MvPolynomial.totalDegree_mul (g i) (P * g k)).trans
            (Nat.add_le_add (hgd i) (hdPg k))))
        omega
      · have := (MvPolynomial.totalDegree_mul (g i) (P * g k)).trans
          (Nat.add_le_add (hgd i) (hdPg k))
        omega
    · have := hgd i; have := hdPg k; omega
  have hker : ∀ y ∈ Y, (∀ i, Gop i y = 0) → y = 0 := by
    rintro _ ⟨w, hw, rfl⟩ h0
    funext k
    have e : FP T g P w k = Gop k (FP T g P w) k := by
      rw [hGop, hFPk, polyOp_mul_apply (hWU w hw) (by have := hgd k; have := hdPg k; omega)]
      symm
      apply polyOp_cube_eq (hWU w hw) _ (by have := hdPg k; omega)
      · intro x hx
        have := hsq k P x hx
        simp only [map_mul] at this ⊢
        linear_combination this
      · have := (MvPolynomial.totalDegree_mul (g k) (P * g k)).trans
          (Nat.add_le_add (hgd k) (hdPg k))
        omega
    rw [e, h0 k]
  obtain ⟨c, hc01, hc⟩ := half_rank_claim Gop Y hcomm hidem hker
  refine ⟨c, hc01, ?_⟩
  set Q : MvPolynomial Var K := ∑ i, c i • g i with hQ
  have hQd : Q.totalDegree ≤ a := totalDegree_sum_smul_le c g hgd
  set Mc : Module.End K (ι → V) := ∑ i, c i • Gop i with hMc
  set QW : Submodule K V := mg.W.map (polyOp canonOrd T Q) with hQW
  have hQWZ : QW ≤ mg.Z := by
    rintro _ ⟨w, hw, rfl⟩
    exact polyOp_mem_wspan T hw hQd
  -- `F_P Q(T) W = M Y`
  have hFQ : ∀ w ∈ mg.W, FP T g P (polyOp canonOrd T Q w) = Mc (FP T g P w) := by
    intro w hw
    funext k
    rw [hFPk, polyOp_mul_apply (hWU w hw) (by have := hdPg k; omega), hMc, LinearMap.sum_apply,
      Finset.sum_apply]
    have : ∀ i, (c i • Gop i) (FP T g P w) k = polyOp canonOrd T (c i • (g i * (P * g k))) w := by
      intro i
      rw [LinearMap.smul_apply, Pi.smul_apply, hGop, hFPk, polyOp_smul, LinearMap.smul_apply,
        polyOp_mul_apply (hWU w hw) (by have := hgd i; have := hdPg k; omega)]
    simp_rw [this]
    rw [← LinearMap.sum_apply, ← polyOp_sum, hQ]
    congr 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm, mul_comm]
  have hmapeq : QW.map (FP T g P) = Y.map Mc := by
    ext v
    simp only [Submodule.mem_map, hQW, hY]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, (hFQ w hw).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, hFQ w hw⟩
  -- Lemma 3.3 for `F_P`
  have h33 := lemma33 mg hU haD (fun k => P * g k) (fun k => by have := hdPg k; omega)
  -- the kernel grows
  set P' : MvPolynomial Var K := P * (1 - Q ^ (p - 1)) with hP'
  have hd1 : (1 - Q ^ (p - 1)).totalDegree ≤ (p - 1) * a :=
    (totalDegree_one_sub_pow_le Q (p - 1)).trans (Nat.mul_le_mul_left _ hQd)
  have hpa' : (p - 1) * a + a = p * a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hpa'' : p * a + a = (p + 1) * a := by ring
  have hker1 : (mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) ≤ LinearMap.ker (FP T g P') := by
    intro z hzk
    obtain ⟨hz, hz0⟩ := Submodule.mem_inf.1 hzk
    rw [LinearMap.mem_ker] at hz0 ⊢
    funext k
    have e : P' * g k = (1 - Q ^ (p - 1)) * (P * g k) := by rw [hP']; ring
    show polyOp canonOrd T (P' * g k) z = 0
    rw [e, ← polyOp_mul_apply (hZ z hz) (by have := hdPg k; omega)]
    have : polyOp canonOrd T (P * g k) z = 0 := congrFun hz0 k
    rw [this, map_zero]
  have hker2 : QW ≤ LinearMap.ker (FP T g P') := by
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker]
    funext k
    show polyOp canonOrd T (P' * g k) (polyOp canonOrd T Q w) = 0
    have hdP' : P'.totalDegree ≤ h + (p - 1) * a :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP hd1)
    have hdP'g : (P' * g k).totalDegree ≤ h + (p - 1) * a + a :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdP' (hgd k))
    rw [polyOp_mul_apply (hWU w hw) (by omega)]
    apply polyOp_eq_zero_of_cube (hWU w hw)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · intro x hx
      obtain ⟨n, hn⟩ := eval_sum_smul_natCast c hc01 g hgB x hx
      have hn' : MvPolynomial.eval x Q = n := by rw [hQ]; exact hn
      rw [hP', map_mul, map_mul, map_mul, map_sub, map_one, map_pow, hn']
      have hferm : ((n : K)) ^ (p - 1) * n = n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), natCast_pow_char p n]
      linear_combination (-(MvPolynomial.eval x P * MvPolynomial.eval x (g k))) * hferm
  have hle : ((mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) ⊔ QW) ≤
      (mg.Z ⊓ LinearMap.ker (FP T g P') : Submodule K V) :=
    sup_le (le_inf inf_le_left hker1) (le_inf hQWZ hker2)
  have hd_le := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) QW
  have hinf : ((mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) ⊓ QW) =
      (QW ⊓ LinearMap.ker (FP T g P) : Submodule K V) := by
    rw [inf_comm, ← inf_assoc, inf_eq_left.2 hQWZ]
  rw [hinf] at hsup
  have rnQ := finrank_map_add_inf_ker (FP T g P) QW
  have rnZ := finrank_map_add_inf_ker (FP T g P) mg.Z
  have rnZ' := finrank_map_add_inf_ker (FP T g P') mg.Z
  rw [hmapeq] at rnQ
  -- `R(P') + dim F_P Q(T) W ≤ R(P)`
  have hstep : RR T mg.Z g P' + finrank K (Y.map Mc) ≤ RR T mg.Z g P := by
    unfold RR; omega
  have hW0 : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
  have hZ0 : (0 : ℝ) < finrank K mg.Z := by
    exact_mod_cast lt_of_lt_of_le mg.finrank_W_pos mg.finrank_W_le
  have hstepR : (RR T mg.Z g P' : ℝ) + finrank K (Y.map Mc) ≤ RR T mg.Z g P := by
    exact_mod_cast hstep
  have hcR : (finrank K Y : ℝ) ≤ 2 * finrank K (Y.map Mc) := by exact_mod_cast hc
  have h33R : (finrank K mg.W : ℝ) * RR T mg.Z g P ≤ finrank K mg.Z * finrank K Y := by
    have := h33
    unfold RR
    exact_mod_cast this
  have key : (1 - 1 / (2 * ((finrank K mg.Z : ℝ) / finrank K mg.W))) * RR T mg.Z g P =
      RR T mg.Z g P - (finrank K mg.W : ℝ) * RR T mg.Z g P / (2 * finrank K mg.Z) := by
    field_simp
  rw [key]
  have : (finrank K mg.W : ℝ) * RR T mg.Z g P / (2 * finrank K mg.Z) ≤ finrank K (Y.map Mc) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end S4

end SP363
namespace SP363

open SP362 Fm

/-! ## S5 (part 1). Subformulas, and the polynomial `B_A` of a formula for a given disjunction
rule `Φ` -/

namespace Fm

variable {p : ℕ} {α : Type}

/-- Induction over formulas, with the hypothesis for every child of a gate. -/
theorem induct {P : Fm p α → Prop} (hvar : ∀ a, P (var a)) (hneg : ∀ A, P A → P (neg A))
    (hdisj : ∀ l, (∀ x ∈ l, P x) → P (disj l)) (hmod : ∀ j l, (∀ x ∈ l, P x) → P (mod j l)) :
    ∀ X, P X
  | var a => hvar a
  | neg A => hneg A (induct hvar hneg hdisj hmod A)
  | disj l => hdisj l (fun x _ => induct hvar hneg hdisj hmod x)
  | mod j l => hmod j l (fun x _ => induct hvar hneg hdisj hmod x)

/-- All subformula occurrences, the formula itself included. -/
def subs : Fm p α → List (Fm p α)
  | var a => [var a]
  | neg A => neg A :: subs A
  | disj l => disj l :: (l.map subs).flatten
  | mod j l => mod j l :: (l.map subs).flatten

/-- The children lists of all disjunction nodes. -/
def dkids : Fm p α → List (List (Fm p α))
  | var _ => []
  | neg A => dkids A
  | disj l => l :: (l.map dkids).flatten
  | mod _ l => (l.map dkids).flatten

theorem mem_subs_self (X : Fm p α) : X ∈ subs X := by
  cases X <;> simp [subs]

theorem subs_neg (A : Fm p α) : subs (neg A) = neg A :: subs A := by simp [subs]
theorem subs_disj (l : List (Fm p α)) : subs (disj l) = disj l :: (l.map subs).flatten := by
  simp [subs]
theorem subs_mod (j : ZMod p) (l : List (Fm p α)) :
    subs (mod j l) = mod j l :: (l.map subs).flatten := by simp [subs]
theorem dkids_neg (A : Fm p α) : dkids (neg A) = dkids A := by simp [dkids]
theorem dkids_disj (l : List (Fm p α)) : dkids (disj l) = l :: (l.map dkids).flatten := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_6
  simp [dkids]
theorem dkids_mod (j : ZMod p) (l : List (Fm p α)) :
    dkids (mod j l) = (l.map dkids).flatten := by simp [dkids]
theorem dkids_var (a : α) : dkids (var a : Fm p α) = [] := by simp [dkids]
theorem size_neg (A : Fm p α) : size (neg A) = 1 + size A := by simp [size]
theorem size_disj (l : List (Fm p α)) : size (disj l) = 1 + (l.map size).sum := by simp [size]
theorem size_mod (j : ZMod p) (l : List (Fm p α)) : size (mod j l) = 1 + (l.map size).sum := by
  simp [size]
theorem depth_neg (A : Fm p α) : depth (neg A) = depth A := by simp [depth]
theorem depth_disj (l : List (Fm p α)) : depth (disj l) = 1 + (l.map depth).foldr max 0 := by
  simp [depth]
theorem depth_mod (j : ZMod p) (l : List (Fm p α)) :
    depth (mod j l) = 1 + (l.map depth).foldr max 0 := by simp [depth]

private theorem wm__gh_jkivilin_7ac4e514_6 : True := trivial

theorem le_foldr_max {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons m l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {n : ℕ} (h : ∀ m ∈ l, m ≤ n) : l.foldr max 0 ≤ n := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons]
    exact max_le (h m (by simp)) (ih (fun k hk => h k (by simp [hk])))

theorem depth_child_disj {l : List (Fm p α)} {x : Fm p α} (hx : x ∈ l) :
    depth x + 1 ≤ depth (disj l) := by
  rw [depth_disj]
  have := le_foldr_max (List.mem_map_of_mem (f := depth) hx)
  omega

theorem depth_child_mod {j : ZMod p} {l : List (Fm p α)} {x : Fm p α} (hx : x ∈ l) :
    depth x + 1 ≤ depth (mod j l) := by
  rw [depth_mod]
  have := le_foldr_max (List.mem_map_of_mem (f := depth) hx)
  omega

/-- Every subformula is at most as deep as the formula. -/
theorem depth_subs : ∀ X : Fm p α, ∀ Y ∈ subs X, depth Y ≤ depth X := by
  intro X
  induction X using Fm.induct with
  | hvar a => intro Y hY; simp [subs] at hY; subst hY; rfl
  | hneg A ih =>
    intro Y hY
    rw [subs_neg, List.mem_cons] at hY
    rcases hY with rfl | hY
    · rfl
    · rw [depth_neg]; exact ih Y hY
  | hdisj l ih =>
    intro Y hY
    rw [subs_disj, List.mem_cons] at hY
    rcases hY with rfl | hY
    · rfl
    · simp only [List.mem_flatten, List.mem_map] at hY
      obtain ⟨_, ⟨x, hx, rfl⟩, hY⟩ := hY
      have := depth_child_disj hx
      have := ih x hx Y hY
      omega
  | hmod j l ih =>
    intro Y hY
    rw [subs_mod, List.mem_cons] at hY
    rcases hY with rfl | hY
    · rfl
    · simp only [List.mem_flatten, List.mem_map] at hY
      obtain ⟨_, ⟨x, hx, rfl⟩, hY⟩ := hY
      have := depth_child_mod (j := j) hx
      have := ih x hx Y hY
      omega

/-- Each child of a disjunction node is shallower than the formula. -/
theorem depth_dkids : ∀ X : Fm p α, ∀ l ∈ dkids X, ∀ x ∈ l, depth x + 1 ≤ depth X := by
  intro X
  induction X using Fm.induct with
  | hvar a => intro l hl; simp [dkids] at hl
  | hneg A ih => intro l hl x hx; rw [dkids_neg] at hl; rw [depth_neg]; exact ih l hl x hx
  | hdisj l' ih =>
    intro l hl x hx
    rw [dkids_disj, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact depth_child_disj hx
    · simp only [List.mem_flatten, List.mem_map] at hl
      obtain ⟨_, ⟨y, hy, rfl⟩, hl⟩ := hl
      have := depth_child_disj hy
      have := ih y hy l hl x hx
      omega
  | hmod j l' ih =>
    intro l hl x hx
    rw [dkids_mod] at hl
    simp only [List.mem_flatten, List.mem_map] at hl
    obtain ⟨_, ⟨y, hy, rfl⟩, hl⟩ := hl
    have := depth_child_mod (j := j) hy
    have := ih y hy l hl x hx
    omega

theorem sum_le_sum_map {β : Type} {l : List β} {f g : β → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h b (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- There are at most as many disjunction nodes as nodes. -/
theorem length_dkids_le : ∀ X : Fm p α, (dkids X).length ≤ size X := by
  intro X
  induction X using Fm.induct with
  | hvar a => simp [dkids]
  | hneg A ih => rw [dkids_neg, size_neg]; omega
  | hdisj l ih =>
    rw [dkids_disj, size_disj, List.length_cons, List.length_flatten, List.map_map]
    have := sum_le_sum_map (f := List.length ∘ dkids) (g := size) (fun x hx => ih x hx)
    omega
  | hmod j l ih =>
    rw [dkids_mod, size_mod, List.length_flatten, List.map_map]
    have := sum_le_sum_map (f := List.length ∘ dkids) (g := size) (fun x hx => ih x hx)
    omega

end Fm

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S5 (part 2). The polynomial `B_A` of each formula (Section 3.3), for a disjunction rule `Φ`

`Φ G` is the polynomial of a disjunction whose children have the set of polynomials `G`. A
fresh variable gets `0`, an input variable `x_i`. -/

section Bpoly

open Classical

variable {K : Type} [Field K] {Var Fr : Type} {p : ℕ} [CharP K p]

/-- `B_A`: `B_{x_i} = x_i`, `B_{fresh} = 0`, `B_{¬A} = 1 − B_A`,
`B_{MOD_{p,j}(A_1,…,A_s)} = 1 − (Σ B_{A_i} − j)^{p−1}`, `B_{⋁ A_i} = Φ {B_{A_i}}`. -/
def Bpoly (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) :
    Fm p (Var ⊕ Fr) → MvPolynomial Var K
  | Fm.var (Sum.inl i) => MvPolynomial.X i
  | Fm.var (Sum.inr _) => 0
  | Fm.neg A => 1 - Bpoly Φ A
  | Fm.disj l => Φ (l.map (Bpoly Φ)).toFinset
  | Fm.mod j l => 1 - ((l.map (Bpoly Φ)).sum -
      MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)) ^ (p - 1)

variable (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K)

/-- The set of polynomials of the children. -/
def Bset (l : List (Fm p (Var ⊕ Fr))) : Finset (MvPolynomial Var K) := (l.map (Bpoly Φ)).toFinset

theorem B_inl (i : Var) : Bpoly Φ (var (Sum.inl i) : Fm p (Var ⊕ Fr)) = MvPolynomial.X i := by
  simp [Bpoly]
theorem B_inr (f : Fr) : Bpoly Φ (var (Sum.inr f) : Fm p (Var ⊕ Fr)) = 0 := by simp [Bpoly]
theorem B_neg (A : Fm p (Var ⊕ Fr)) : Bpoly Φ (neg A) = 1 - Bpoly Φ A := by simp [Bpoly]
theorem B_disj (l : List (Fm p (Var ⊕ Fr))) : Bpoly Φ (disj l) = Φ (Bset Φ l) := by
  simp [Bpoly, Bset]
theorem B_mod (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) :
    Bpoly Φ (mod j l) = 1 - ((l.map (Bpoly Φ)).sum -
      MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)) ^ (p - 1) := by simp [Bpoly]

theorem mem_Bset {l : List (Fm p (Var ⊕ Fr))} {g : MvPolynomial Var K} :
    g ∈ Bset Φ l ↔ ∃ x ∈ l, Bpoly Φ x = g := by
  simp [Bset]

theorem Bset_single (X : Fm p (Var ⊕ Fr)) : Bset Φ [X] = {Bpoly Φ X} := by
  simp [Bset]

variable {Φ}

/-- `B` respects the identifications of Section 2.2 when `Φ {g} = g`. -/
theorem Bpoly_eqv (hΦ : ∀ g, Φ {g} = g) {X Y : Fm p (Var ⊕ Fr)} (h : Eqv X Y) :
    Bpoly Φ X = Bpoly Φ Y := by
  induction h with
  | refl X => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | negc _ ih => rw [B_neg, B_neg, ih]
  | disjc l l' f g hf hg ihf ihg =>
    rw [B_disj, B_disj]
    congr 1
    ext b
    rw [mem_Bset, mem_Bset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ⟨_, List.getElem_mem _, ihg ⟨i, hi⟩⟩
  | modc j l l' e h ih =>
    rw [B_mod, B_mod, sum_map_of_equiv e (Bpoly Φ) ih]
  | single X => rw [B_disj, Bset_single, hΦ]

/-- The polynomials of all subformulas. -/
def bsub (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) (X : Fm p (Var ⊕ Fr)) :
    Set (MvPolynomial Var K) :=
  {g | ∃ Y ∈ subs X, Bpoly Φ Y = g}

/-- The children-polynomial sets of the disjunction nodes with at least two distinct
children polynomials. -/
def nsub (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) (X : Fm p (Var ⊕ Fr)) :
    Set (Finset (MvPolynomial Var K)) :=
  {G | ∃ l ∈ dkids X, Bset Φ l = G ∧ 2 ≤ G.card}

theorem mem_bsub_neg {A : Fm p (Var ⊕ Fr)} {g : MvPolynomial Var K} :
    g ∈ bsub Φ (neg A) ↔ g = Bpoly Φ (neg A) ∨ g ∈ bsub Φ A := by
  simp only [bsub, Set.mem_setOf_eq, subs_neg, List.mem_cons]
  constructor
  · rintro ⟨Y, rfl | hY, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Y, hY, rfl⟩
  · rintro (rfl | ⟨Y, hY, rfl⟩)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨Y, Or.inr hY, rfl⟩

theorem mem_bsub_gate {Z : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (hZ : subs Z = Z :: (l.map subs).flatten) {g : MvPolynomial Var K} :
    g ∈ bsub Φ Z ↔ g = Bpoly Φ Z ∨ ∃ x ∈ l, g ∈ bsub Φ x := by
  simp only [bsub, Set.mem_setOf_eq, hZ, List.mem_cons, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨Y, rfl | ⟨_, ⟨x, hx, rfl⟩, hY⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, Y, hY, rfl⟩
  · rintro (rfl | ⟨x, hx, Y, hY, rfl⟩)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨Y, Or.inr ⟨_, ⟨x, hx, rfl⟩, hY⟩, rfl⟩

theorem mem_nsub_neg {A : Fm p (Var ⊕ Fr)} {G : Finset (MvPolynomial Var K)} :
    G ∈ nsub Φ (neg A) ↔ G ∈ nsub Φ A := by
  simp only [nsub, Set.mem_setOf_eq, dkids_neg]

theorem mem_nsub_disj {l : List (Fm p (Var ⊕ Fr))} {G : Finset (MvPolynomial Var K)} :
    G ∈ nsub Φ (disj l) ↔ (Bset Φ l = G ∧ 2 ≤ G.card) ∨ ∃ x ∈ l, G ∈ nsub Φ x := by
  simp only [nsub, Set.mem_setOf_eq, dkids_disj, List.mem_cons, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l', rfl | ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨x, hx, l', hl', h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨x, hx, l', hl', h1, h2⟩)
    · exact ⟨l, Or.inl rfl, h1, h2⟩
    · exact ⟨l', Or.inr ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩

theorem mem_nsub_mod {j : ZMod p} {l : List (Fm p (Var ⊕ Fr))} {G : Finset (MvPolynomial Var K)} :
    G ∈ nsub Φ (mod j l) ↔ ∃ x ∈ l, G ∈ nsub Φ x := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_7
  simp only [nsub, Set.mem_setOf_eq, dkids_mod, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l', ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩
    exact ⟨x, hx, l', hl', h1, h2⟩
  · rintro ⟨x, hx, l', hl', h1, h2⟩
    exact ⟨l', ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩

private theorem wm__gh_jkivilin_7ac4e514_7 : True := trivial

theorem B_mem_bsub (X : Fm p (Var ⊕ Fr)) : Bpoly Φ X ∈ bsub Φ X :=
  ⟨X, mem_subs_self X, rfl⟩

theorem bsub_child_disj {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) :
    bsub Φ x ⊆ bsub Φ (disj l) :=
  fun _ hg => (mem_bsub_gate (subs_disj l)).2 (Or.inr ⟨x, hx, hg⟩)

theorem bsub_child_mod {j : ZMod p} {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)}
    (hx : x ∈ l) : bsub Φ x ⊆ bsub Φ (mod j l) :=
  fun _ hg => (mem_bsub_gate (subs_mod j l)).2 (Or.inr ⟨x, hx, hg⟩)

theorem bsub_child_neg (A : Fm p (Var ⊕ Fr)) : bsub Φ A ⊆ bsub Φ (neg A) :=
  fun _ hg => mem_bsub_neg.2 (Or.inr hg)

theorem nsub_child_disj {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) :
    nsub Φ x ⊆ nsub Φ (disj l) :=
  fun _ hG => mem_nsub_disj.2 (Or.inr ⟨x, hx, hG⟩)

theorem nsub_child_mod {j : ZMod p} {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)}
    (hx : x ∈ l) : nsub Φ x ⊆ nsub Φ (mod j l) :=
  fun _ hG => mem_nsub_mod.2 ⟨x, hx, hG⟩

/-- The sets `bsub` and `nsub` respect the identifications of Section 2.2. -/
theorem sub_eqv (hΦ : ∀ g, Φ {g} = g) {X Y : Fm p (Var ⊕ Fr)} (h : Eqv X Y) :
    bsub Φ X = bsub Φ Y ∧ nsub Φ X = nsub Φ Y := by
  induction h with
  | refl X => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  | @negc X Y hXY ih =>
    refine ⟨?_, ?_⟩
    · ext g
      rw [mem_bsub_neg, mem_bsub_neg, ih.1, B_neg, B_neg, Bpoly_eqv hΦ hXY]
    · ext G
      rw [mem_nsub_neg, mem_nsub_neg, ih.2]
  | disjc l l' f g hf hg ihf ihg =>
    have hB : Bpoly Φ (disj l) = Bpoly Φ (disj l') := Bpoly_eqv hΦ (Eqv.disjc l l' f g hf hg)
    have hBs : Bset Φ l = Bset Φ l' := by
      ext b
      rw [mem_Bset, mem_Bset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (Bpoly_eqv hΦ (hf ⟨i, hi⟩)).symm⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, List.getElem_mem _, Bpoly_eqv hΦ (hg ⟨i, hi⟩)⟩
    refine ⟨?_, ?_⟩
    · ext b
      rw [mem_bsub_gate (subs_disj l), mem_bsub_gate (subs_disj l'), hB]
      apply or_congr_right
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩).1 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, List.getElem_mem _, (ihg ⟨i, hi⟩).1.symm ▸ hb⟩
    · ext G
      rw [mem_nsub_disj, mem_nsub_disj, hBs]
      apply or_congr_right
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩).2 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, List.getElem_mem _, (ihg ⟨i, hi⟩).2.symm ▸ hb⟩
  | modc j l l' e h ih =>
    have hB : Bpoly Φ (mod j l) = Bpoly Φ (mod j l') := Bpoly_eqv hΦ (Eqv.modc j l l' e h)
    refine ⟨?_, ?_⟩
    · ext b
      rw [mem_bsub_gate (subs_mod j l), mem_bsub_gate (subs_mod j l'), hB]
      apply or_congr_right
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ih ⟨i, hi⟩).1 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i', rfl⟩ := List.mem_iff_get.1 hy
        obtain ⟨k, rfl⟩ := e.surjective i'
        refine ⟨l[k], List.getElem_mem _, ?_⟩
        rw [(ih k).1]; simpa using hb
    · ext G
      rw [mem_nsub_mod, mem_nsub_mod]
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ih ⟨i, hi⟩).2 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i', rfl⟩ := List.mem_iff_get.1 hy
        obtain ⟨k, rfl⟩ := e.surjective i'
        refine ⟨l[k], List.getElem_mem _, ?_⟩
        rw [(ih k).2]; simpa using hb
  | single X =>
    refine ⟨?_, ?_⟩
    · ext b
      rw [mem_bsub_gate (subs_disj [X])]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · rintro (rfl | hb)
        · rw [B_disj, Bset_single, hΦ]; exact B_mem_bsub X
        · exact hb
      · exact fun hb => Or.inr hb
    · ext G
      rw [mem_nsub_disj, Bset_single]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · rintro (⟨rfl, h⟩ | h)
        · simp at h
        · exact h
      · exact fun h => Or.inr h

/-- A view of a formula as a disjunction: its children's polynomials are polynomials of its
subformulas, and a non-trivial children set is a children set of one of its own nodes. -/
theorem view_sub (hΦ : ∀ g, Φ {g} = g) {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : Eqv X (disj l)) :
    (∀ x ∈ l, bsub Φ x ⊆ bsub Φ X ∧ nsub Φ x ⊆ nsub Φ X) ∧
      (2 ≤ (Bset Φ l).card → Bset Φ l ∈ nsub Φ X) := by
  obtain ⟨hb, hn⟩ := sub_eqv hΦ h
  refine ⟨fun x hx => ⟨hb ▸ bsub_child_disj hx, hn ▸ nsub_child_disj hx⟩, fun h2 => ?_⟩
  rw [hn]
  exact mem_nsub_disj.2 (Or.inl ⟨rfl, h2⟩)

end Bpoly

end SP363
namespace SP363

open SP362 Module

/-! ## S5 (part 3). The disjunction rule `Φ` of (3.3), the parameters (3.2), and `ξ` -/

section Phi

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

theorem castHom_pow_pred (p : ℕ) [Fact p.Prime] [CharP K p] (w : ZMod p) :
    (ZMod.castHom (dvd_refl p) K w) ^ (p - 1) = 0 ∨
      (ZMod.castHom (dvd_refl p) K w) ^ (p - 1) = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [← map_pow]
  by_cases hw : w = 0
  · left; rw [hw, zero_pow (by omega), map_zero]
  · right; rw [ZMod.pow_card_sub_one_eq_one hw, map_one]

theorem natCast_pow_pred (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    (n : K) ^ (p - 1) = 0 ∨ (n : K) ^ (p - 1) = 1 := by
  have := castHom_pow_pred (K := K) p (n : ZMod p)
  rwa [map_natCast] at this

theorem IsBool.one_sub {f : MvPolynomial Var K} (h : IsBool f) : IsBool (1 - f) := by
  intro x hx; rcases h x hx with h | h <;> simp [h]

theorem IsBool.mul {f g : MvPolynomial Var K} (hf : IsBool f) (hg : IsBool g) :
    IsBool (f * g) := by
  intro x hx; rcases hf x hx with h | h <;> rcases hg x hx with h' | h' <;> simp [h, h']

theorem isBool_X (i : Var) : IsBool (MvPolynomial.X i : MvPolynomial Var K) :=
  fun x hx => by simpa using hx i

theorem isBool_zero : IsBool (0 : MvPolynomial Var K) := fun x _ => by simp

theorem isBool_one : IsBool (1 : MvPolynomial Var K) := fun x _ => by simp

/-- `1 − Q^{p−1}` is Boolean when `Q = Σ c_i g_i` with `0/1` coefficients and Boolean `g_i`. -/
theorem isBool_one_sub_pow (p : ℕ) [Fact p.Prime] [CharP K p] {ι : Type} [Fintype ι]
    (c : ι → K) (hc : ∀ i, c i = 0 ∨ c i = 1) (g : ι → MvPolynomial Var K)
    (hg : ∀ i, IsBool (g i)) : IsBool (1 - (∑ i, c i • g i) ^ (p - 1)) := by
  intro x hx
  obtain ⟨n, hn⟩ := eval_sum_smul_natCast c hc g hg x hx
  rw [map_sub, map_one, map_pow, hn]
  rcases natCast_pow_pred (K := K) p n with h | h <;> simp [h]

variable (p : ℕ) {T : Var → Module.End K V} {U : Submodule K V} {a : ℕ} (mg : MinGrowth T U a)

/-- The contraction factor `1 − 1/(2r)` of (3.1), `r = dim Z / dim W`. -/
def rfac : ℝ := 1 - 1 / (2 * ((finrank K mg.Z : ℝ) / finrank K mg.W))

/-- Coefficients as provided by Lemma 3.4 for the polynomials of `G` and the current `P`. -/
def goodC (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) (c : G → K) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1) ∧
    (RR T mg.Z (fun i : G => (i : MvPolynomial Var K))
        (P * (1 - (∑ i, c i • (i : MvPolynomial Var K)) ^ (p - 1))) : ℝ) ≤
      rfac mg * RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) P

open Classical in
/-- A choice of the coefficients of Lemma 3.4 (all zero if none exist). -/
def chooseC (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) : G → K :=
  if h : ∃ c, goodC p mg G P c then Classical.choose h else 0

/-- `Q = Σ c_i g_i`. -/
def Qk (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) : MvPolynomial Var K :=
  ∑ i : G, chooseC p mg G P i • (i : MvPolynomial Var K)

/-- `P_0 = 1`, `P_{k+1} = P_k (1 − Q_{k+1}^{p−1})` as in (3.3). -/
def Pseq (G : Finset (MvPolynomial Var K)) : ℕ → MvPolynomial Var K
  | 0 => 1
  | k + 1 => Pseq G k * (1 - Qk p mg G (Pseq G k) ^ (p - 1))

/-- The polynomial of a disjunction whose children have the polynomials `G`: `1 − P_A` of
(3.3) after `t` rounds; a single child's own polynomial, `0` for no child. -/
def Phi (t : ℕ) (G : Finset (MvPolynomial Var K)) : MvPolynomial Var K :=
  if G.card ≤ 1 then ∑ g ∈ G, g else 1 - Pseq p mg G t

/-- The multipliers `V_i` of (3.4). -/
def Vc (t : ℕ) (G : Finset (MvPolynomial Var K)) (i : G) : MvPolynomial Var K :=
  if G.card ≤ 1 then 1 else
    ∑ k ∈ Finset.range t, chooseC p mg G (Pseq p mg G k) i •
      (Pseq p mg G k * Qk p mg G (Pseq p mg G k) ^ (p - 2))

theorem chooseC_01 (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) (i : G) :
    chooseC p mg G P i = 0 ∨ chooseC p mg G P i = 1 := by
  classical
  unfold chooseC
  split_ifs with h
  · exact (Classical.choose_spec h).1 i
  · simp

theorem chooseC_good {G : Finset (MvPolynomial Var K)} {P : MvPolynomial Var K}
    (h : ∃ c, goodC p mg G P c) : goodC p mg G P (chooseC p mg G P) := by
  classical
  unfold chooseC
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem Phi_single (t : ℕ) (g : MvPolynomial Var K) : Phi p mg t {g} = g := by
  simp [Phi]

theorem one_sub_Phi {t : ℕ} {G : Finset (MvPolynomial Var K)} (h : 2 ≤ G.card) :
    1 - Phi p mg t G = Pseq p mg G t := by
  have : ¬ G.card ≤ 1 := by omega
  simp [Phi, this]

/-- The telescoping identity behind (3.4): `1 − P_t = Σ_i V_i g_i`. -/
theorem one_sub_Pseq (hp : 2 ≤ p) (G : Finset (MvPolynomial Var K)) (t : ℕ) :
    1 - Pseq p mg G t = ∑ i : G, (∑ k ∈ Finset.range t, chooseC p mg G (Pseq p mg G k) i •
      (Pseq p mg G k * Qk p mg G (Pseq p mg G k) ^ (p - 2))) * (i : MvPolynomial Var K) := by
  induction t with
  | zero => simp [Pseq]
  | succ t ih =>
    have hQ : Qk p mg G (Pseq p mg G t) ^ (p - 1) =
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_8
        Qk p mg G (Pseq p mg G t) ^ (p - 2) * Qk p mg G (Pseq p mg G t) := by
      rw [← pow_succ]; congr 1; omega
    have hsplit : 1 - Pseq p mg G (t + 1) = (1 - Pseq p mg G t) +
        Pseq p mg G t * Qk p mg G (Pseq p mg G t) ^ (p - 1) := by
      simp only [Pseq]; ring
    have hA : ∀ A : MvPolynomial Var K, A * Qk p mg G (Pseq p mg G t) =
        ∑ i : G, chooseC p mg G (Pseq p mg G t) i • A * (i : MvPolynomial Var K) := by
      intro A
      rw [Qk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hsplit, ih, hQ, ← mul_assoc, hA]
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]

/-- (3.4), second part: `B_A = Σ_i V_i B_{A_i}` as polynomials. -/
theorem Phi_eq_sum (hp : 2 ≤ p) (t : ℕ) (G : Finset (MvPolynomial Var K)) :
    Phi p mg t G = ∑ i : G, Vc p mg t G i * (i : MvPolynomial Var K) := by
  unfold Phi Vc
  split_ifs with h
  · simp only [one_mul]
    exact (Finset.sum_coe_sort G id).symm
  · rw [one_sub_Pseq p mg hp]

private theorem wm__gh_jkivilin_7ac4e514_8 : True := trivial

theorem deg_Qk {G : Finset (MvPolynomial Var K)} {m : ℕ} (hm : ∀ g ∈ G, g.totalDegree ≤ m)
    (P : MvPolynomial Var K) : (Qk p mg G P).totalDegree ≤ m :=
  totalDegree_sum_smul_le _ _ (fun i => hm i.1 i.2)

theorem deg_Pseq {G : Finset (MvPolynomial Var K)} {m : ℕ} (hm : ∀ g ∈ G, g.totalDegree ≤ m)
    (k : ℕ) : (Pseq p mg G k).totalDegree ≤ k * ((p - 1) * m) := by
  induction k with
  | zero => simp [Pseq]
  | succ k ih =>
    simp only [Pseq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := (totalDegree_one_sub_pow_le (Qk p mg G (Pseq p mg G k)) (p - 1)).trans
      (Nat.mul_le_mul_left (p - 1) (deg_Qk p mg hm (Pseq p mg G k)))
    rw [Nat.succ_mul]
    omega

theorem deg_Vc (hp : 2 ≤ p) {t : ℕ} {G : Finset (MvPolynomial Var K)} {m : ℕ}
    (hm : ∀ g ∈ G, g.totalDegree ≤ m) (i : G) : (Vc p mg t G i).totalDegree ≤ t * ((p - 1) * m) := by
  unfold Vc
  split_ifs
  · simp
  · refine MvPolynomial.totalDegree_finsetSum_le (fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := deg_Pseq p mg hm k
    have h2 := (MvPolynomial.totalDegree_pow (Qk p mg G (Pseq p mg G k)) (p - 2)).trans
      (Nat.mul_le_mul_left (p - 2) (deg_Qk p mg hm (Pseq p mg G k)))
    have h3 : (p - 2) * m ≤ (p - 1) * m := Nat.mul_le_mul_right _ (by omega)
    have h4 : (k + 1) * ((p - 1) * m) ≤ t * ((p - 1) * m) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at h4
    omega

theorem deg_Phi (hp : 2 ≤ p) {t : ℕ} (ht : 1 ≤ t) {G : Finset (MvPolynomial Var K)} {m : ℕ}
    (hm : ∀ g ∈ G, g.totalDegree ≤ m) : (Phi p mg t G).totalDegree ≤ t * ((p - 1) * m) := by
  unfold Phi
  split_ifs
  · refine (MvPolynomial.totalDegree_finsetSum_le (fun g hg => hm g hg)).trans ?_
    have : 1 ≤ t * (p - 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    calc m = 1 * m := (one_mul m).symm
      _ ≤ t * (p - 1) * m := Nat.mul_le_mul_right _ this
      _ = t * ((p - 1) * m) := by ring
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (deg_Pseq p mg hm t))
    simp

theorem isBool_Pseq [Fact p.Prime] [CharP K p] {G : Finset (MvPolynomial Var K)}
    (hB : ∀ g ∈ G, IsBool g) (k : ℕ) : IsBool (Pseq p mg G k) := by
  induction k with
  | zero => exact isBool_one
  | succ k ih =>
    exact ih.mul (isBool_one_sub_pow p _ (chooseC_01 p mg G _) (fun i : G => (i : MvPolynomial Var K))
      (fun i => hB i.1 i.2))

theorem isBool_Phi [Fact p.Prime] [CharP K p] (t : ℕ) {G : Finset (MvPolynomial Var K)}
    (hB : ∀ g ∈ G, IsBool g) : IsBool (Phi p mg t G) := by
  unfold Phi
  split_ifs with h
  · rcases Finset.card_le_one_iff_subset_singleton.1 h with ⟨g, hg⟩
    rcases Finset.subset_singleton_iff.1 hg with rfl | rfl
    · simpa using (isBool_zero : IsBool (0 : MvPolynomial Var K))
    · simpa using hB g (Finset.mem_singleton_self g)
  · exact (isBool_Pseq p mg hB t).one_sub

/-- `1/2 ≤ 1 − 1/(2r) ≤ 3/4` when `1 ≤ r ≤ 2`. -/
theorem rfac_bounds (hZ : finrank K mg.Z ≤ 2 * finrank K mg.W) :
    0 ≤ rfac mg ∧ rfac mg ≤ 3 / 4 := by
  have hW : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
  have hWZ : (finrank K mg.W : ℝ) ≤ finrank K mg.Z := by exact_mod_cast mg.finrank_W_le
  have hZ' : (finrank K mg.Z : ℝ) ≤ 2 * finrank K mg.W := by exact_mod_cast hZ
  have hZpos : (0 : ℝ) < finrank K mg.Z := lt_of_lt_of_le hW hWZ
  unfold rfac
  set r := (finrank K mg.Z : ℝ) / finrank K mg.W with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hW]; linarith
  have hr2 : r ≤ 2 := by rw [hr, div_le_iff₀ hW]; linarith
  have h1 : 1 / (2 * r) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : 1 / 4 ≤ 1 / (2 * r) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  constructor <;> linarith

/-- **(3.1) iterated `t` times** (the rank part of Section 3.3): `R(P_t) ≤ (1 − 1/(2r))^t dim Z`
for the polynomials of the children of a disjunction. -/
theorem RR_Pseq [Fact p.Prime] [CharP K p] {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D)
    (hZ : finrank K mg.Z ≤ 2 * finrank K mg.W) {G : Finset (MvPolynomial Var K)}
    (hB : ∀ g ∈ G, IsBool g) {m : ℕ} (hm : ∀ g ∈ G, g.totalDegree ≤ m) (hma : m ≤ a) {t : ℕ}
    (hD : t * ((p - 1) * m) + (p + 1) * a ≤ D) :
    (RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G t) : ℝ) ≤
      rfac mg ^ t * finrank K mg.Z := by
  classical
  have hr := rfac_bounds mg hZ
  have key : ∀ k ≤ t, (RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G k) : ℝ) ≤
      rfac mg ^ k * finrank K mg.Z := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      exact_mod_cast Submodule.finrank_map_le _ _
    | succ k ih =>
      intro hk
      have hkD : k * ((p - 1) * m) + (p + 1) * a ≤ D :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) hD
      obtain ⟨c, hc01, hc⟩ := lemma34 p mg hU haD (fun i : G => (i : MvPolynomial Var K))
        (fun i => hB i.1 i.2) (fun i => (hm i.1 i.2).trans hma) (Pseq p mg G k)
        (k * ((p - 1) * m)) (deg_Pseq p mg hm k) hkD
      have hgood := chooseC_good p mg ⟨c, hc01, hc⟩
      calc (RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G (k + 1)) : ℝ)
          ≤ rfac mg * RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G k) :=
            hgood.2
        _ ≤ rfac mg * (rfac mg ^ k * finrank K mg.Z) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hr.1
        _ = rfac mg ^ (k + 1) * finrank K mg.Z := by ring
  exact key t le_rfl

end Phi

/-! ### The parameters (3.2) and the count `2 S (3/4)^t < 1` -/

/-- `t = ⌈4 log(4S + 4)⌉` (natural logarithm). -/
def tPar (S : ℕ) : ℕ := ⌈4 * Real.log (4 * S + 4)⌉₊

/-- `a = ((p − 1) t)^d`. -/
def aPar (p S d : ℕ) : ℕ := ((p - 1) * tPar S) ^ d

theorem tPar_pos (S : ℕ) : 1 ≤ tPar S := by
  unfold tPar
  rw [Nat.one_le_ceil_iff]
  have : (1 : ℝ) < 4 * S + 4 := by have := (Nat.cast_nonneg S : (0 : ℝ) ≤ S); linarith
  have := Real.log_pos this
  linarith

theorem three_quarters_le_exp : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
  have := Real.add_one_le_exp (-1 / 4 : ℝ)
  linarith

/-- `(3/4)^t ≤ 1/(4S+4)`. -/
theorem pow_tPar_le (S : ℕ) : (3 / 4 : ℝ) ^ tPar S ≤ 1 / (4 * S + 4) := by
  have hS : (0 : ℝ) < 4 * S + 4 := by positivity
  have ht : 4 * Real.log (4 * S + 4) ≤ (tPar S : ℝ) := Nat.le_ceil _
  calc (3 / 4 : ℝ) ^ tPar S ≤ Real.exp (-1 / 4) ^ tPar S :=
        pow_le_pow_left₀ (by norm_num) three_quarters_le_exp _
    _ = Real.exp (-(tPar S : ℝ) / 4) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-Real.log (4 * S + 4)) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / (4 * S + 4) := by rw [Real.exp_neg, Real.exp_log hS, one_div]

/-- The count of Section 3.3: `2 S (3/4)^t < 1`. -/
theorem count_lt_one (S : ℕ) : 2 * (S : ℝ) * (3 / 4 : ℝ) ^ tPar S < 1 := by
  have hS : (0 : ℝ) < 4 * S + 4 := by positivity
  have h := pow_tPar_le S
  have h0 : (0 : ℝ) ≤ 2 * S := by positivity
  calc 2 * (S : ℝ) * (3 / 4 : ℝ) ^ tPar S ≤ 2 * S * (1 / (4 * S + 4)) :=
        mul_le_mul_of_nonneg_left h h0
    _ < 1 := by rw [mul_one_div, div_lt_one hS]; linarith

/-! ### One common vector -/

section Common

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Kernels of finitely many maps on `W`: `dim W ≤ dim (W ∩ ⋂ ker f_i) + Σ rank(f_i|W)`. -/
theorem finrank_le_inf_iInf_ker {ι : Type} [DecidableEq ι] {X : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] (f : ∀ i, V →ₗ[K] X i)
    (W : Submodule K V) (s : Finset ι) :
    finrank K W ≤ finrank K (W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) : Submodule K V) +
      ∑ i ∈ s, finrank K (W.map (f i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    apply Submodule.finrank_mono
    intro v hv
    simp only [Submodule.mem_inf, Submodule.mem_iInf]
    exact ⟨hv, fun i hi => by simp at hi⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    set A : Submodule K V := W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) with hA
    have e : (W ⊓ ⨅ i ∈ insert j s, LinearMap.ker (f i) : Submodule K V) =
        A ⊓ LinearMap.ker (f j) := by
      rw [hA]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      constructor
      · rintro ⟨hw, h⟩
        exact ⟨⟨hw, fun i hi => h i (Or.inr hi)⟩, h j (Or.inl rfl)⟩
      · rintro ⟨⟨hw, h⟩, hjv⟩
        refine ⟨hw, fun i hi => ?_⟩
        rcases hi with rfl | hi
        · exact hjv
        · exact h i hi
    rw [e]
    have h1 := finrank_map_add_inf_ker (f j) A
    have h2 : finrank K (A.map (f j)) ≤ finrank K (W.map (f j)) :=
      Submodule.finrank_mono (Submodule.map_mono inf_le_left)
    omega

/-- A nonzero vector of `W` in the kernels of finitely many maps whose ranks on `W` sum to less
than `dim W`. -/
theorem exists_common_ker {ι : Type} [DecidableEq ι] {X : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] (f : ∀ i, V →ₗ[K] X i)
    (W : Submodule K V) (s : Finset ι) (h : ∑ i ∈ s, finrank K (W.map (f i)) < finrank K W) :
    ∃ ξ ∈ W, ξ ≠ 0 ∧ ∀ i ∈ s, f i ξ = 0 := by
  have h1 := finrank_le_inf_iInf_ker f W s
  have hpos : 0 < finrank K (W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) : Submodule K V) := by omega
  have hne : (W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) : Submodule K V) ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hpos; omega
  obtain ⟨ξ, hξ, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hξ
  exact ⟨ξ, hξ.1, hξ0, hξ.2⟩

end Common

section Xi

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

/-- **The common vector of Section 3.3.** Let `𝒢` be at most `S` sets of children polynomials,
each Boolean of degree at most `m` with `t (p−1) m ≤ a`, and `D ≥ (p+2) a`. With
`t = ⌈4 log(4S+4)⌉` there is a nonzero `ξ ∈ W` with `(1 − B_A) B_{A_i} ξ = 0` for each of them,
i.e. `P_t(G) g ξ = 0` for all `G ∈ 𝒢`, `g ∈ G`. -/
theorem exists_xi (p : ℕ) [Fact p.Prime] [CharP K p] {T : Var → Module.End K V}
    {U : Submodule K V} {a D : ℕ} (mg : MinGrowth T U a) (hU : ∀ u ∈ U, SetDepAt T D u)
    (haD : a ≤ D) (hZ : finrank K mg.Z ≤ 2 * finrank K mg.W) (S : ℕ)
    (𝒢 : Finset (Finset (MvPolynomial Var K))) (hcard : 𝒢.card ≤ S) {m : ℕ}
    (hB : ∀ G ∈ 𝒢, ∀ g ∈ G, IsBool g) (hm : ∀ G ∈ 𝒢, ∀ g ∈ G, g.totalDegree ≤ m)
    (hma : m ≤ a) (hD : tPar S * ((p - 1) * m) + (p + 1) * a ≤ D) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_9
    ∃ ξ ∈ mg.W, ξ ≠ 0 ∧ ∀ G ∈ 𝒢, ∀ g ∈ G,
      polyOp canonOrd T (Pseq p mg G (tPar S) * g) ξ = 0 := by
  classical
  set t := tPar S
  have hr := rfac_bounds mg hZ
  let f : ∀ G : Finset (MvPolynomial Var K), V →ₗ[K] (G → V) :=
    fun G => FP T (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G t)
  have hW : ∀ G ∈ 𝒢, (finrank K (mg.W.map (f G)) : ℝ) ≤ (3 / 4 : ℝ) ^ t * finrank K mg.Z := by
    intro G hG
    have h1 : finrank K (mg.W.map (f G)) ≤ RR T mg.Z (fun i : G => (i : MvPolynomial Var K))
        (Pseq p mg G t) := Submodule.finrank_mono (Submodule.map_mono mg.W_le_Z)
    have h2 := RR_Pseq p mg hU haD hZ (hB G hG) (hm G hG) hma hD
    have h3 : rfac mg ^ t ≤ (3 / 4 : ℝ) ^ t := pow_le_pow_left₀ hr.1 hr.2 t
    calc (finrank K (mg.W.map (f G)) : ℝ) ≤ RR T mg.Z (fun i : G => (i : MvPolynomial Var K))
          (Pseq p mg G t) := by exact_mod_cast h1
      _ ≤ rfac mg ^ t * finrank K mg.Z := h2
      _ ≤ (3 / 4 : ℝ) ^ t * finrank K mg.Z :=
          mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
  have hsum : ∑ G ∈ 𝒢, finrank K (mg.W.map (f G)) < finrank K mg.W := by
    have hWpos : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
    have hZ' : (finrank K mg.Z : ℝ) ≤ 2 * finrank K mg.W := by exact_mod_cast hZ
    have hc := count_lt_one S
    have hq : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ t := by positivity
    have : (∑ G ∈ 𝒢, finrank K (mg.W.map (f G)) : ℝ) < finrank K mg.W :=
      calc (∑ G ∈ 𝒢, finrank K (mg.W.map (f G)) : ℝ)
          = ∑ G ∈ 𝒢, (finrank K (mg.W.map (f G)) : ℝ) := rfl
        _ ≤ ∑ _G ∈ 𝒢, (3 / 4 : ℝ) ^ t * finrank K mg.Z := Finset.sum_le_sum hW
        _ = 𝒢.card * ((3 / 4 : ℝ) ^ t * finrank K mg.Z) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S * ((3 / 4 : ℝ) ^ t * (2 * finrank K mg.W)) := by
            apply mul_le_mul (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_left hZ' hq)
              (by positivity) (Nat.cast_nonneg _)
        _ = (2 * S * (3 / 4 : ℝ) ^ t) * finrank K mg.W := by ring
        _ < 1 * finrank K mg.W := mul_lt_mul_of_pos_right hc hWpos
        _ = finrank K mg.W := one_mul _
    exact_mod_cast this
  obtain ⟨ξ, hξW, hξ0, hξ⟩ := exists_common_ker f mg.W 𝒢 hsum
  refine ⟨ξ, hξW, hξ0, fun G hG g hg => ?_⟩
  have := congrFun (hξ G hG) ⟨g, hg⟩
  exact this

end Xi

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S5 (part 4). `B_A` for the rule `Φ` of (3.3): Boolean values, degree `((p−1)t)^depth`,
and the disjunctions of the refutation -/

section BPhi

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var] {Fr : Type}

private theorem wm__gh_jkivilin_7ac4e514_9 : True := trivial

theorem eval_list_sum_bool (l : List (MvPolynomial Var K)) (h : ∀ g ∈ l, IsBool g)
    (x : Var → K) (hx : IsCube x) : ∃ n : ℕ, MvPolynomial.eval x l.sum = n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons g l ih =>
    obtain ⟨n, hn⟩ := ih (fun g' hg' => h g' (by simp [hg']))
    rw [List.sum_cons, map_add, hn]
    rcases h g (by simp) x hx with h' | h'
    · exact ⟨n, by rw [h', zero_add]⟩
    · exact ⟨n + 1, by rw [h']; push_cast; ring⟩

theorem deg_list_sum (l : List (MvPolynomial Var K)) {m : ℕ} (h : ∀ g ∈ l, g.totalDegree ≤ m) :
    l.sum.totalDegree ≤ m := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.sum_cons]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h g (by simp)) (ih (fun g' hg' => h g' (by simp [hg']))))

variable (p : ℕ) [Fact p.Prime] [CharP K p] {T : Var → Module.End K V} {U : Submodule K V}
  {a : ℕ} (mg : MinGrowth T U a) (t : ℕ)

/-- "All these polynomials are Boolean-valued on the cube." -/
theorem isBool_B : ∀ X : Fm p (Var ⊕ Fr), IsBool (Bpoly (Phi p mg t) X) := by
  intro X
  induction X using Fm.induct with
  | hvar v =>
    cases v with
    | inl i => rw [B_inl]; exact isBool_X i
    | inr f => rw [B_inr]; exact isBool_zero
  | hneg A ih => rw [B_neg]; exact ih.one_sub
  | hdisj l ih =>
    rw [B_disj]
    apply isBool_Phi
    intro g hg
    obtain ⟨x, hx, rfl⟩ := (mem_Bset _).1 hg
    exact ih x hx
  | hmod j l ih =>
    rw [B_mod]
    intro x hx
    obtain ⟨n, hn⟩ := eval_list_sum_bool (l.map (Bpoly (Phi p mg t))) (by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
      exact ih y hy) x hx
    rw [map_sub, map_one, map_pow, map_sub, hn, MvPolynomial.eval_C]
    have := castHom_pow_pred (K := K) p ((n : ZMod p) - j)
    rw [map_sub, map_natCast] at this
    rcases this with h | h <;> rw [h] <;> simp

/-- "Induction on the tree shows that the degree at depth `j` is at most `((p − 1) t)^j`." -/
theorem deg_B (ht : 1 ≤ t) :
    ∀ X : Fm p (Var ⊕ Fr), (Bpoly (Phi p mg t) X).totalDegree ≤ ((p - 1) * t) ^ Fm.depth X := by
  have hp := (Fact.out : p.Prime).two_le
  have hN : 1 ≤ (p - 1) * t := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  intro X
  induction X using Fm.induct with
  | hvar v =>
    cases v with
    | inl i => rw [B_inl, MvPolynomial.totalDegree_X]; simp [Fm.depth]
    | inr f => rw [B_inr]; simp
  | hneg A ih =>
    rw [B_neg, depth_neg]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ih)
    simp
  | hdisj l ih =>
    rw [B_disj]
    have hm : ∀ g ∈ Bset (Phi p mg t) l, g.totalDegree ≤ ((p - 1) * t) ^ (Fm.depth (disj l) - 1) := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := (mem_Bset _).1 hg
      have := depth_child_disj hx
      exact (ih x hx).trans (Nat.pow_le_pow_right hN (by omega))
    refine (deg_Phi p mg hp ht hm).trans (le_of_eq ?_)
    have h1 : Fm.depth (disj l) = (Fm.depth (disj l) - 1) + 1 := by rw [depth_disj]; omega
    conv_rhs => rw [h1, pow_succ]
    ring
  | hmod j l ih =>
    rw [B_mod]
    set m := ((p - 1) * t) ^ (Fm.depth (mod j l) - 1)
    have hm : ∀ g ∈ l.map (Bpoly (Phi p mg t)), g.totalDegree ≤ m := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      have := depth_child_mod (j := j) hx
      exact (ih x hx).trans (Nat.pow_le_pow_right hN (by omega))
    have hs : ((l.map (Bpoly (Phi p mg t))).sum -
        MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)).totalDegree ≤ m :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (deg_list_sum _ hm) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    refine (totalDegree_one_sub_pow_le _ _).trans ?_
    have h1 : Fm.depth (mod j l) = (Fm.depth (mod j l) - 1) + 1 := by rw [depth_mod]; omega
    calc (p - 1) * (((l.map (Bpoly (Phi p mg t))).sum -
          MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)).totalDegree) ≤ (p - 1) * m :=
          Nat.mul_le_mul_left _ hs
      _ ≤ (p - 1) * t * m := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = ((p - 1) * t) ^ Fm.depth (mod j l) := by
          conv_rhs => rw [h1, pow_succ]
          ring

end BPhi

section Regs

variable {K : Type} [Field K] {Var : Type} {Fr : Type} {p : ℕ} [CharP K p]

open Classical in
/-- The children-polynomial sets with at least two members, over the disjunction nodes of the
lines `L`: one map of Section 3.3 per such disjunction. -/
def regsL (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) (L : List (Fm p (Var ⊕ Fr))) :
    Finset (Finset (MvPolynomial Var K)) :=
  ((L.flatMap (fun X => (dkids X).map (Bset Φ))).toFinset).filter (fun G => 2 ≤ G.card)

variable (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K)

theorem nsub_sub_regsL {L : List (Fm p (Var ⊕ Fr))} {X : Fm p (Var ⊕ Fr)} (hX : X ∈ L) :
    nsub Φ X ⊆ ↑(regsL Φ L) := by
  classical
  rintro G ⟨l, hl, rfl, h2⟩
  simp only [regsL, Finset.coe_filter, Set.mem_setOf_eq, List.mem_toFinset, List.mem_flatMap,
    List.mem_map]
  exact ⟨⟨X, hX, l, hl, rfl⟩, h2⟩

theorem mem_regsL {L : List (Fm p (Var ⊕ Fr))} {G : Finset (MvPolynomial Var K)}
    (hG : G ∈ regsL Φ L) : ∃ X ∈ L, ∃ l ∈ dkids X, Bset Φ l = G := by
  classical
  simp only [regsL, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hG
  obtain ⟨⟨X, hX, l, hl, rfl⟩, _⟩ := hG
  exact ⟨X, hX, l, hl, rfl⟩

/-- "There are at most `S` such maps." -/
theorem card_regsL (L : List (Fm p (Var ⊕ Fr))) : (regsL Φ L).card ≤ (L.map Fm.size).sum := by
  classical
  unfold regsL
  refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_flatMap]
  simp only [List.length_map]
  exact sum_le_sum_map (fun X _ => length_dkids_le X)

end Regs

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S6 (part 1). Equalities at `ξ` in every context of bounded degree

`Kill T D ξ n f`: `(M f)(T) ξ = 0` for every multiplier `M` with `deg M + n ≤ D`; with `M = 1`
this is `f ≃ 0` of Section 3.3. -/

section KillSec

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Var : Type}
  [DecidableEq Var]

def Kill (T : Var → Module.End K V) (D : ℕ) (ξ : V) (n : ℕ) (f : MvPolynomial Var K) : Prop :=
  ∀ M : MvPolynomial Var K, M.totalDegree + n ≤ D → polyOp canonOrd T (M * f) ξ = 0

variable {T : Var → Module.End K V} {D : ℕ} {ξ : V}

theorem kill_of_ev (hξ : SetDepAt T D ξ) {n : ℕ} {f : MvPolynomial Var K}
    (hf : f.totalDegree ≤ n) (h : polyOp canonOrd T f ξ = 0) : Kill T D ξ n f := by
  intro M hM
  rw [← polyOp_mul_apply hξ (by omega), h, map_zero]

theorem kill_of_cube (hξ : SetDepAt T D ξ) {n : ℕ} {f : MvPolynomial Var K}
    (hf : f.totalDegree ≤ n) (h : CubeEq f 0) : Kill T D ξ n f := by
  intro M hM
  apply polyOp_eq_zero_of_cube hξ ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  intro x hx
  rw [map_mul, h x hx, map_zero, mul_zero]

theorem Kill.ev {n : ℕ} {f : MvPolynomial Var K} (h : Kill T D ξ n f) (hn : n ≤ D) :
    polyOp canonOrd T f ξ = 0 := by
  have := h 1 (by rw [MvPolynomial.totalDegree_one]; omega)
  rwa [one_mul] at this

theorem Kill.mono {n n' : ℕ} {f : MvPolynomial Var K} (h : Kill T D ξ n f) (hn : n ≤ n') :
    Kill T D ξ n' f :=
  fun M hM => h M (by omega)

theorem Kill.mul {n k : ℕ} {f : MvPolynomial Var K} (h : Kill T D ξ n f)
    {g : MvPolynomial Var K} (hg : g.totalDegree ≤ k) : Kill T D ξ (n + k) (g * f) := by
  intro M hM
  rw [← mul_assoc]
  exact h (M * g) ((Nat.add_le_add_right (MvPolynomial.totalDegree_mul M g) n).trans (by omega))

theorem Kill.zero (n : ℕ) : Kill T D ξ n (0 : MvPolynomial Var K) := by
  intro M _
  rw [mul_zero, polyOp_zero, LinearMap.zero_apply]

theorem Kill.add {n : ℕ} {f g : MvPolynomial Var K} (hf : Kill T D ξ n f) (hg : Kill T D ξ n g) :
    Kill T D ξ n (f + g) := by
  intro M hM
  rw [mul_add, polyOp_add, LinearMap.add_apply, hf M hM, hg M hM, add_zero]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_10

private theorem wm__gh_jkivilin_7ac4e514_10 : True := trivial

theorem Kill.neg {n : ℕ} {f : MvPolynomial Var K} (hf : Kill T D ξ n f) :
    Kill T D ξ n (-f) := by
  intro M hM
  rw [mul_neg, polyOp_neg, LinearMap.neg_apply, hf M hM, neg_zero]

theorem Kill.sub {n : ℕ} {f g : MvPolynomial Var K} (hf : Kill T D ξ n f) (hg : Kill T D ξ n g) :
    Kill T D ξ n (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Kill.congr {n : ℕ} {f g : MvPolynomial Var K} (hf : Kill T D ξ n f) (e : f = g) :
    Kill T D ξ n g := e ▸ hf

theorem Kill.sum {ι : Type} (s : Finset ι) {n : ℕ} {f : ι → MvPolynomial Var K}
    (h : ∀ i ∈ s, Kill T D ξ n (f i)) : Kill T D ξ n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Kill.zero n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem deg_one_sub_le (f : MvPolynomial Var K) : (1 - f).totalDegree ≤ f.totalDegree :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) le_rfl)

theorem deg_list_prod_le (l : List (MvPolynomial Var K)) :
    l.prod.totalDegree ≤ (l.map MvPolynomial.totalDegree).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

end KillSec

/-! ### The setting of Lemma 3.5 -/

section Setting

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

/-- The data fixed in Section 3.3 before Lemma 3.5: `W, Z` for `a`, the number of rounds `t`, a
degree bound `m` for the children of the registered disjunctions (`t (p − 1) m ≤ a`), the
registered children sets `𝒢`, and `ξ ∈ W` in the kernels of their maps. -/
structure Setup (p : ℕ) {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D) (a : ℕ) where
  mg : MinGrowth E.T E.U a
  t : ℕ
  m : ℕ
  𝒢 : Finset (Finset (MvPolynomial Var K))
  ξ : V
  hξ : ξ ∈ mg.W
  ht : 1 ≤ t
  hma : t * ((p - 1) * m) ≤ a
  kill : ∀ G ∈ 𝒢, ∀ g ∈ G, polyOp canonOrd E.T (Pseq p mg G t * g) ξ = 0

variable {p : ℕ} {F : Set (Clause Var)} {D : ℕ} {E : LocalEval K V F D} {a : ℕ}
  (st : Setup p E a) {Fr : Type}

/-- `B_A` for this setting. -/
abbrev Setup.B [CharP K p] (X : Fm p (Var ⊕ Fr)) : MvPolynomial Var K :=
  Bpoly (Phi p st.mg st.t) X

theorem Setup.hξU : st.ξ ∈ E.U := st.mg.le st.hξ

theorem Setup.sd : SetDepAt E.T D st.ξ := le_setDepAt E st.hξU

/-- The formulas the induction meets: all subformula polynomials have degree `≤ a`, and every
non-trivial disjunction is registered with children of degree `≤ m`. Invariant under `Eqv`. -/
def Setup.Adm [CharP K p] (X : Fm p (Var ⊕ Fr)) : Prop :=
  (∀ g ∈ bsub (Phi p st.mg st.t) X, g.totalDegree ≤ a) ∧
    (∀ G ∈ nsub (Phi p st.mg st.t) X, G ∈ st.𝒢 ∧ ∀ g ∈ G, g.totalDegree ≤ st.m)

variable [CharP K p]

theorem Setup.Adm.eqv {X Y : Fm p (Var ⊕ Fr)} (h : st.Adm X) (e : Eqv X Y) : st.Adm Y := by
  obtain ⟨hb, hn⟩ := sub_eqv (fun g => Phi_single p st.mg st.t g) e
  exact ⟨hb ▸ h.1, hn ▸ h.2⟩

theorem Setup.Adm.view {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))} (h : st.Adm X)
    (e : Eqv X (disj l)) {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) : st.Adm x := by
  obtain ⟨h1, _⟩ := view_sub (fun g => Phi_single p st.mg st.t g) e
  obtain ⟨hb, hn⟩ := h1 x hx
  exact ⟨fun g hg => h.1 g (hb hg), fun G hG => h.2 G (hn hG)⟩

theorem Setup.Adm.neg {A : Fm p (Var ⊕ Fr)} (h : st.Adm (Fm.neg A)) : st.Adm A :=
  ⟨fun g hg => h.1 g (bsub_child_neg A hg), fun G hG => h.2 G (mem_nsub_neg.2 hG)⟩

theorem Setup.Adm.deg {X : Fm p (Var ⊕ Fr)} (h : st.Adm X) : (st.B X).totalDegree ≤ a :=
  h.1 _ (B_mem_bsub X)

theorem Setup.B_eqv {X Y : Fm p (Var ⊕ Fr)} (e : Eqv X Y) : st.B X = st.B Y :=
  Bpoly_eqv (fun g => Phi_single p st.mg st.t g) e

/-- **(A.1), first part.** The complement of a disjunction kills each child:
`(1 − B_C) b_i ≃ 0`, in every context of degree up to `D − a − deg b_i`. -/
theorem Setup.A1a [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l)) {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) :
    Kill E.T D st.ξ (a + (st.B x).totalDegree) ((1 - st.B X) * st.B x) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [st.B_eqv e]
  unfold Setup.B
  rw [B_disj]
  have hxB : st.B x ∈ Bset (Phi p st.mg st.t) l := (mem_Bset _).2 ⟨x, hx, rfl⟩
  have hdx : (st.B x).totalDegree ≤ a := (h.view st e hx).deg st
  by_cases hc : (Bset (Phi p st.mg st.t) l).card ≤ 1
  · have hs : Bset (Phi p st.mg st.t) l = {st.B x} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hxB, fun g hg => Finset.card_le_one.1 hc g hg _ hxB⟩
    rw [hs, Phi_single]
    apply kill_of_cube st.sd
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_right ((deg_one_sub_le _).trans hdx) _)
    · intro y hy
      rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
  · have h2 : 2 ≤ (Bset (Phi p st.mg st.t) l).card := by omega
    have hreg := h.2 _ ((view_sub (fun g => Phi_single p st.mg st.t g) e).2 h2)
    rw [one_sub_Phi p st.mg h2]
    apply kill_of_ev st.sd
    · refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
      exact (deg_Pseq p st.mg hreg.2 st.t).trans st.hma
    · exact st.kill _ hreg.1 _ hxB

/-- **(A.1), second part.** A polynomial that kills every child kills the disjunction:
multiply each premise by `V_i` and add. -/
theorem Setup.A1b [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l)) {n : ℕ} {f : MvPolynomial Var K}
    (hf : ∀ x ∈ l, Kill E.T D st.ξ n (f * st.B x)) : Kill E.T D st.ξ (n + a) (f * st.B X) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [st.B_eqv e]
  unfold Setup.B
  rw [B_disj, Phi_eq_sum p st.mg hp, Finset.mul_sum]
  apply Kill.sum
  intro i _
  obtain ⟨x, hx, hxi⟩ := (mem_Bset _).1 i.2
  have hV : (Vc p st.mg st.t (Bset (Phi p st.mg st.t) l) i).totalDegree ≤ a := by
    by_cases hc : (Bset (Phi p st.mg st.t) l).card ≤ 1
    · simp [Vc, hc]
    · have h2 : 2 ≤ (Bset (Phi p st.mg st.t) l).card := by omega
      have hreg := h.2 _ ((view_sub (fun g => Phi_single p st.mg st.t g) e).2 h2)
      exact (deg_Vc p st.mg hp hreg.2 i).trans st.hma
  have := (hf x hx).mul hV
  refine this.congr ?_
  simp only [Setup.B]
  rw [← hxi]
  ring

/-- Telescoping over the children: `(1 − B_C)(1 − ∏_{x ∈ L} (1 − b_x)) ≃ 0`. -/
theorem Setup.tele [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l)) :
    ∀ L : List (Fm p (Var ⊕ Fr)), (∀ x ∈ L, x ∈ l) →
      Kill E.T D st.ξ (a + (L.map (fun x => (st.B x).totalDegree)).sum)
        ((1 - st.B X) * (1 - (L.map (fun x => 1 - st.B x)).prod)) := by
  intro L
  induction L with
  | nil => intro _; simp only [List.map_nil, List.prod_nil, sub_self, mul_zero]; exact Kill.zero _
  | cons x L ih =>
    intro hL
    have h1 := ih (fun y hy => hL y (by simp [hy]))
    have h2 := (st.A1a h e (hL x (by simp))).mul
      (deg_list_prod_le ((L.map (fun x => 1 - st.B x))))
    have hdeg : ((L.map (fun x => 1 - st.B x)).map MvPolynomial.totalDegree).sum ≤
        (L.map (fun x => (st.B x).totalDegree)).sum := by
      rw [List.map_map]
      exact sum_le_sum_map (fun y _ => deg_one_sub_le _)
    have h3 := h1.mono (n' := a + (List.map (fun x => (st.B x).totalDegree) (x :: L)).sum)
      (by simp only [List.map_cons, List.sum_cons]; omega)
    have h4 := h2.mono (n' := a + (List.map (fun x => (st.B x).totalDegree) (x :: L)).sum)
      (by simp only [List.map_cons, List.sum_cons]; omega)
    refine (h3.add h4).congr ?_
    simp only [List.map_cons, List.prod_cons]
    ring

/-- The value of a line through the telescoping identity. -/
theorem Setup.tele_ev [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l))
    (hD : a + (l.map (fun x => (st.B x).totalDegree)).sum ≤ D) :
    polyOp canonOrd E.T (1 - st.B X) st.ξ =
      polyOp canonOrd E.T ((1 - st.B X) * (l.map (fun x => 1 - st.B x)).prod) st.ξ := by
  have := (st.tele h e l (fun x hx => hx)).ev hD
  rw [mul_sub, mul_one, polyOp_sub, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

/-- **(A.2) for a binary disjunction:** `1 − B_C ≃ (1 − b_1)(1 − b_2)` in every context of degree
up to `D − 4a`. -/
theorem Setup.A2 [Fact p.Prime] {C x₁ x₂ : Fm p (Var ⊕ Fr)} (h : st.Adm C)
    (e : Eqv C (disj [x₁, x₂])) :
    Kill E.T D st.ξ (4 * a) ((1 - st.B C) - (1 - st.B x₁) * (1 - st.B x₂)) := by
  have d1 := (h.view st e (by simp : x₁ ∈ [x₁, x₂])).deg st
  have d2 := (h.view st e (by simp : x₂ ∈ [x₁, x₂])).deg st
  have ht := (st.tele h e [x₁, x₂] (fun x hx => hx)).mono (n' := 4 * a)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  have hb : Kill E.T D st.ξ (3 * a + a) ((1 - st.B x₁) * (1 - st.B x₂) * st.B C) := by
    apply st.A1b h e
    intro x hx
    apply kill_of_cube st.sd
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      have := (h.view st e hx).deg st
      have := deg_one_sub_le (st.B x₁)
      have := deg_one_sub_le (st.B x₂)
      omega
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
      · rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
  refine (ht.sub (hb.mono (by omega))).congr ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

end Setting

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S6 (part 2). Exact connectives in context, for the recurrence (2.1) -/

/-- Expressions over four leaves `X, Y, Z, B` with negation and binary disjunction. -/
inductive Ex
  | leaf (i : Fin 4)
  | neg (e : Ex)
  | or2 (e₁ e₂ : Ex)

namespace Ex

def toFm {p : ℕ} {α : Type} (env : Fin 4 → Fm p α) : Ex → Fm p α
  | leaf i => env i
  | neg e => Fm.neg (toFm env e)
  | or2 e₁ e₂ => Fm.disj [toFm env e₁, toFm env e₂]

/-- The exact polynomial of the connectives: `¬` is `1 − ·`, `∨` is `1 − (1 − ·)(1 − ·)`. -/
def exact {R : Type} [CommRing R] (env : Fin 4 → R) : Ex → R
  | leaf i => env i
  | neg e => 1 - exact env e
  | or2 e₁ e₂ => 1 - (1 - exact env e₁) * (1 - exact env e₂)

def leaves : Ex → ℕ
  | leaf _ => 1
  | neg e => leaves e
  | or2 e₁ e₂ => leaves e₁ + leaves e₂

/-- The degree cost, in units of `a`, of replacing all connectives by exact ones. -/
def cost : Ex → ℕ
  | leaf _ => 0
  | neg e => cost e
  | or2 e₁ e₂ => max 4 (max (cost e₁ + 1) (cost e₂ + leaves e₁))

theorem eval_exact {K Var : Type} [Field K] (x : Var → K) (env : Fin 4 → MvPolynomial Var K) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_11
    ∀ e : Ex, MvPolynomial.eval x (exact env e) = exact (fun i => MvPolynomial.eval x (env i)) e
  | leaf i => rfl
  | neg e => by simp only [exact, map_sub, map_one, eval_exact x env e]
  | or2 e₁ e₂ => by
    simp only [exact, map_sub, map_one, map_mul, eval_exact x env e₁, eval_exact x env e₂]

/-- `Y ↔ ((X ∧ ¬B) ∨ (Z ∧ B))` with leaves `0 = X`, `1 = Y`, `2 = Z`, `3 = B`. -/
def recEx : Ex :=
  let Q := or2 (neg (or2 (neg (leaf 0)) (neg (neg (leaf 3))))) (neg (or2 (neg (leaf 2)) (neg (leaf 3))))
  neg (or2 (neg (or2 (neg (leaf 1)) Q)) (neg (or2 (leaf 1) (neg Q))))

private theorem wm__gh_jkivilin_7ac4e514_11 : True := trivial

theorem toFm_recEx {p : ℕ} {α : Type} (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) :
    recEx.toFm ![Fm.mod j l, Fm.mod j (l ++ [B]), Fm.mod (j - 1) l, B] = recAx j l B := rfl

theorem cost_recEx : recEx.cost = 12 := by decide

theorem leaves_recEx : recEx.leaves = 10 := by decide

/-- On Boolean values with `Y = X` when `B = 0` and `Y = Z` when `B = 1`, the recurrence
evaluates exactly to one. -/
theorem exact_recEx {K : Type} [Field K] (v : Fin 4 → K) (h0 : v 0 = 0 ∨ v 0 = 1)
    (h2 : v 2 = 0 ∨ v 2 = 1) (h3 : v 3 = 0 ∨ v 3 = 1) (hu0 : v 3 = 0 → v 1 = v 0)
    (hu1 : v 3 = 1 → v 1 = v 2) : recEx.exact v = 1 := by
  rcases h3 with a3 | a3
  · have a1 := hu0 a3
    rcases h0 with a0 | a0 <;> simp [recEx, exact, a0, a1, a3]
  · have a1 := hu1 a3
    rcases h2 with a2 | a2 <;> simp [recEx, exact, a1, a2, a3]

end Ex

section Rules

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]
variable {p : ℕ} {F : Set (Clause Var)} {D : ℕ} {E : LocalEval K V F D} {a : ℕ}
  (st : Setup p E a) {Fr : Type} [CharP K p]

theorem Setup.B_neg' (A : Fm p (Var ⊕ Fr)) : st.B (Fm.neg A) = 1 - st.B A := B_neg _ A

theorem mul_le_mul_a {x y : ℕ} (a : ℕ) (h : x ≤ y) : x * a ≤ y * a := Nat.mul_le_mul_right a h

/-- **The connectives of an expression may be replaced by exact ones at `ξ`**, in context:
`B_e ≃ exact(e)` for multipliers of degree up to `D − cost(e) a` (the paper's replacement of
outer connectives using (A.2)). -/
theorem Setup.exact_kill [Fact p.Prime] (envF : Fin 4 → Fm p (Var ⊕ Fr)) :
    ∀ e : Ex, st.Adm (e.toFm envF) →
      Kill E.T D st.ξ (e.cost * a) (st.B (e.toFm envF) - e.exact (fun i => st.B (envF i))) ∧
        (e.exact (fun i => st.B (envF i))).totalDegree ≤ e.leaves * a
  | Ex.leaf i, h => by
    refine ⟨?_, ?_⟩
    · simp only [Ex.toFm, Ex.exact, sub_self]; exact Kill.zero _
    · simp only [Ex.exact, Ex.leaves, one_mul]; exact h.deg st
  | Ex.neg e, h => by
    have ih := exact_kill envF e (Setup.Adm.neg st h)
    refine ⟨?_, ?_⟩
    · simp only [Ex.toFm, Ex.exact, Ex.cost]
      rw [st.B_neg']
      exact ih.1.neg.congr (by ring)
    · simp only [Ex.exact, Ex.leaves]
      exact (deg_one_sub_le _).trans ih.2
  | Ex.or2 e₁ e₂, h => by
    have e0 : Eqv (Ex.toFm envF (Ex.or2 e₁ e₂)) (disj [e₁.toFm envF, e₂.toFm envF]) := Eqv.refl _
    have h1 := Setup.Adm.view st h e0 (by simp : e₁.toFm envF ∈ [e₁.toFm envF, e₂.toFm envF])
    have h2 := Setup.Adm.view st h e0 (by simp : e₂.toFm envF ∈ [e₁.toFm envF, e₂.toFm envF])
    have ih1 := exact_kill envF e₁ h1
    have ih2 := exact_kill envF e₂ h2
    have hA2 := st.A2 h e0
    have d2 := h2.deg st
    refine ⟨?_, ?_⟩
    · have k1 := ih1.1.mul (deg_one_sub_le (st.B (e₂.toFm envF)) |>.trans d2)
      have k2 := ih2.1.mul ((deg_one_sub_le (e₁.exact (fun i => st.B (envF i)))).trans ih1.2)
      have c1 : e₁.cost * a + a ≤ (Ex.or2 e₁ e₂).cost * a := by
        rw [← Nat.succ_mul]; exact mul_le_mul_a a (by simp only [Ex.cost]; omega)
      have c2 : e₂.cost * a + e₁.leaves * a ≤ (Ex.or2 e₁ e₂).cost * a := by
        rw [← Nat.add_mul]; exact mul_le_mul_a a (by simp only [Ex.cost]; omega)
      have c3 : 4 * a ≤ (Ex.or2 e₁ e₂).cost * a :=
        mul_le_mul_a a (by simp only [Ex.cost]; omega)
      refine ((hA2.mono c3).neg.add ((k1.mono c1).add (k2.mono c2))).congr ?_
      simp only [Ex.toFm, Ex.exact]
      ring
    · simp only [Ex.exact, Ex.leaves]
      refine (deg_one_sub_le _).trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
      have := (deg_one_sub_le (e₁.exact (fun i => st.B (envF i)))).trans ih1.2
      have := (deg_one_sub_le (e₂.exact (fun i => st.B (envF i)))).trans ih2.2
      rw [Nat.add_mul]; omega

/-- On the cube, `Y` agrees with `X` when `B = 0` and with `Z` when `B = 1`. -/
theorem Setup.mod_facts (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (Bf : Fm p (Var ⊕ Fr))
    (x : Var → K) :
    (MvPolynomial.eval x (st.B Bf) = 0 →
      MvPolynomial.eval x (st.B (Fm.mod j (l ++ [Bf]))) = MvPolynomial.eval x (st.B (Fm.mod j l))) ∧
    (MvPolynomial.eval x (st.B Bf) = 1 →
      MvPolynomial.eval x (st.B (Fm.mod j (l ++ [Bf]))) =
        MvPolynomial.eval x (st.B (Fm.mod (j - 1) l))) := by
  simp only [Setup.B, B_mod, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero, map_sub, map_one, map_pow, map_add, MvPolynomial.eval_C,
    map_sub (ZMod.castHom (dvd_refl p) K) j 1, map_one]
  constructor
  · intro h; rw [h, add_zero]
  · intro h; rw [h]; ring_nf

/-- A line whose children product `∏ (1 − b_i)` vanishes on the cube has value one. -/
theorem Setup.cube_line [Fact p.Prime] {Y : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (hY : st.Adm Y) (e : Eqv Y (disj l))
    (hD : a + (l.map (fun x => (st.B x).totalDegree)).sum ≤ D)
    (hc : CubeEq (l.map (fun x => 1 - st.B x)).prod 0) :
    polyOp canonOrd E.T (1 - st.B Y) st.ξ = 0 := by
  rw [st.tele_ev hY e hD]
  apply polyOp_eq_zero_of_cube st.sd
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := (deg_one_sub_le (st.B Y)).trans (hY.deg st)
    have h2 := deg_list_prod_le (l.map (fun x => 1 - st.B x))
    have h3 : ((l.map (fun x => 1 - st.B x)).map MvPolynomial.totalDegree).sum ≤
        (l.map (fun x => (st.B x).totalDegree)).sum := by
      rw [List.map_map]; exact sum_le_sum_map (fun y _ => deg_one_sub_le _)
    omega
  · intro y hy
    rw [map_mul, hc y hy, map_zero, mul_zero]

theorem sum_map_le_length_mul {β : Type} (l : List β) (f : β → ℕ) {c : ℕ} (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h b (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]; omega

theorem Setup.deg_sum_view {Y : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (hY : st.Adm Y) (e : Eqv Y (disj l)) :
    (l.map (fun x => (st.B x).totalDegree)).sum ≤ l.length * a :=
  sum_map_le_length_mul l _ (fun x hx => (hY.view st e hx).deg st)

end Rules

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S6 (part 3). Lemma 3.5: every line has value one at `ξ` -/

/-- The four leaves of the recurrence (2.1). -/
def recEnv {p : ℕ} {α : Type} (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) : Fin 4 → Fm p α :=
  ![Fm.mod j l, Fm.mod j (l ++ [B]), Fm.mod (j - 1) l, B]

section Lemma35

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]
variable {p : ℕ} {F : Set (Clause Var)} {D : ℕ} {E : LocalEval K V F D} {a : ℕ}
  (st : Setup p E a) {Fr : Type} [CharP K p] [Fact p.Prime]

/-- **One inference (Appendix A).** If every premise has value one at `ξ`, so does the
conclusion. Degree budget: `12 a` (the recurrence; every other rule needs at most `4 a`) and
`a + |C|` for an initial clause `C`. -/
theorem Setup.step_ok (hD : 12 * a ≤ D) (hw : ∀ C ∈ F, a + C.card ≤ D)
    {L : List (Fm p (Var ⊕ Fr))} {Y : Fm p (Var ⊕ Fr)} (hs : Step F L Y) (hY : st.Adm Y)
    (hL : ∀ X ∈ L, st.Adm X ∧ polyOp canonOrd E.T (1 - st.B X) st.ξ = 0) :
    polyOp canonOrd E.T (1 - st.B Y) st.ξ = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have prev : ∀ X ∈ L, Kill E.T D st.ξ a (1 - st.B X) := fun X hX =>
    kill_of_ev st.sd ((deg_one_sub_le _).trans ((hL X hX).1.deg st)) (hL X hX).2
  have dY := hY.deg st
  have dR : (1 - st.B Y).totalDegree ≤ a := (deg_one_sub_le _).trans dY
  cases hs with
  | init C hC h =>
    have hdl : ∀ x ∈ C.toList.map (litFm (p := p) (Fr := Fr)), (st.B x).totalDegree ≤ 1 := by
      intro x hx
      obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.1 hx
      cases b
      · simp only [litFm]
        rw [st.B_neg']
        refine (deg_one_sub_le _).trans ?_
        simp [Setup.B, B_inl]
      · simp [litFm, Setup.B, B_inl]
    have hsum := sum_map_le_length_mul _ _ hdl
    rw [List.length_map, Finset.length_toList, mul_one] at hsum
    have hprod : ((C.toList.map (litFm (p := p) (Fr := Fr))).map (fun x => 1 - st.B x)).prod =
        fC K C := by
      rw [List.map_map, Finset.prod_map_toList]
      unfold fC
      apply Finset.prod_congr rfl
      rintro ⟨i, b⟩ _
      cases b <;> simp [litFm, Setup.B, B_inl, B_neg]
    have hdf : (fC K C).totalDegree ≤ C.card := by
      rw [← hprod]
      refine (deg_list_prod_le _).trans ?_
      rw [List.map_map]
      exact (sum_le_sum_map (g := fun x => (st.B x).totalDegree)
        (fun y _ => deg_one_sub_le _)).trans hsum
    have hwC := hw C hC
    rw [st.tele_ev hY h (by omega), hprod, ← polyOp_mul_apply st.sd (by omega),
      E.kill C hC _ st.hξU, map_zero]
  | em A h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg']
      rcases isBool_B p st.mg st.t A y hy with h0 | h0 <;> simp [h0]
  | weak1 X B hX h =>
    have hXl : X ∈ [X, B] := by simp
    have k1 := (prev X hX).mul dR
    have k2 := (st.A1a hY h hXl).mono (n' := a + a) (by have := (hL X hX).1.deg st; omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | weak2 X Γ Δ hX hX' h =>
    have hXA := (hL X hX).1
    have kx : ∀ x ∈ Γ, Kill E.T D st.ξ (2 * a) ((1 - st.B Y) * st.B x) := fun x hx =>
      (st.A1a hY h (List.mem_append_left Δ hx)).mono
        (by have := (hY.view st h (List.mem_append_left Δ hx)).deg st; omega)
    have k1 := st.A1b hXA hX' kx
    have k2 := ((prev X hX).mul dR).mono (n' := 2 * a + a) (by omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | cut X₁ X₂ A Γ Δ h₁ h₂ e₁ e₂ h =>
    have hA1 := (hL X₁ h₁).1
    have hA2 := (hL X₂ h₂).1
    have hAA : st.Adm A := hA1.view st e₁ (by simp)
    have dA := hAA.deg st
    have dA' := (deg_one_sub_le (st.B A)).trans dA
    have f1 : Kill E.T D st.ξ (3 * a + a) ((1 - st.B Y) * (1 - st.B A)) := by
      have kc : ∀ x ∈ Γ ++ [A], Kill E.T D st.ξ (3 * a)
          ((1 - st.B Y) * (1 - st.B A) * st.B x) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := (st.A1a hY h (List.mem_append_left Δ hx)).mono (n' := 2 * a)
            (by have := (hY.view st h (List.mem_append_left Δ hx)).deg st; omega)
          exact ((this.mul dA').congr (by ring)).mono (by omega)
        · rw [List.mem_singleton] at hx
          subst hx
          apply kill_of_cube st.sd
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
            omega
          · intro y hy
            rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
      have k1 := st.A1b hA1 e₁ kc
      have k2 := ((prev X₁ h₁).mul (n := a)
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add dR dA'))).mono
        (n' := 3 * a + a) (by omega)
      exact (k1.add k2).congr (by ring)
    have f2 : Kill E.T D st.ξ (3 * a + a) ((1 - st.B Y) * st.B A) := by
      have kc : ∀ x ∈ Δ ++ [Fm.neg A], Kill E.T D st.ξ (3 * a)
          ((1 - st.B Y) * st.B A * st.B x) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := (st.A1a hY h (List.mem_append_right Γ hx)).mono (n' := 2 * a)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_12
            (by have := (hY.view st h (List.mem_append_right Γ hx)).deg st; omega)
          exact ((this.mul dA).congr (by ring)).mono (by omega)
        · rw [List.mem_singleton] at hx
          subst hx
          rw [st.B_neg']
          apply kill_of_cube st.sd
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
            omega
          · intro y hy
            rcases isBool_B p st.mg st.t A y hy with h0 | h0 <;> simp [h0]
      have k1 := st.A1b hA2 e₂ kc
      have k2 := ((prev X₂ h₂).mul (n := a)
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add dR dA))).mono
        (n' := 3 * a + a) (by omega)
      exact (k1.add k2).congr (by ring)
    exact ((f1.add f2).congr (by ring)).ev (by omega)
  | merge X Γ Δ hX e h =>
    have hXA := (hL X hX).1
    have hG : st.Adm (Fm.disj Γ) := hXA.view st e (by simp)
    have kΓ : ∀ x ∈ Γ, Kill E.T D st.ξ (2 * a) ((1 - st.B Y) * st.B x) := fun x hx =>
      (st.A1a hY h (List.mem_append_left Δ hx)).mono
        (by have := (hY.view st h (List.mem_append_left Δ hx)).deg st; omega)
    have kG := st.A1b hG (Eqv.refl _) kΓ
    have kc : ∀ x ∈ Fm.disj Γ :: Δ, Kill E.T D st.ξ (2 * a + a) ((1 - st.B Y) * st.B x) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact kG
      · exact (st.A1a hY h (List.mem_append_right Γ hx)).mono
          (by have := (hY.view st h (List.mem_append_right Γ hx)).deg st; omega)
    have k1 := st.A1b hXA e kc
    have k2 := ((prev X hX).mul dR).mono (n' := 2 * a + a + a) (by omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | unmerge X Γ Δ hX e h =>
    have hXA := (hL X hX).1
    have hG : st.Adm (Fm.disj Γ) := hY.view st h (by simp)
    have dG := hG.deg st
    have kG := (st.A1a hY h (by simp : Fm.disj Γ ∈ Fm.disj Γ :: Δ)).mono (n' := 2 * a)
      (by omega)
    have kc : ∀ x ∈ Γ ++ Δ, Kill E.T D st.ξ (2 * a + a) ((1 - st.B Y) * st.B x) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have dx := (hG.view st (Eqv.refl _) hx).deg st
        have k1 := kG.mul dx
        have k2 := ((st.A1a hG (Eqv.refl _) hx).mono (n' := 2 * a) (by omega)).mul dR
        exact (k1.add k2).congr (by ring)
      · exact (st.A1a hY h (List.mem_cons_of_mem _ hx)).mono
          (by have := (hY.view st h (List.mem_cons_of_mem _ hx)).deg st; omega)
    have k1 := st.A1b hXA e kc
    have k2 := ((prev X hX).mul dR).mono (n' := 2 * a + a + a) (by omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | mod0 h =>
    have hB : st.B (Fm.mod (0 : ZMod p) ([] : List (Fm p (Var ⊕ Fr)))) = 1 := by
      simp [Setup.B, B_mod, zero_pow (by omega : p - 1 ≠ 0)]
    rw [st.B_eqv h, hB, sub_self, polyOp_zero, LinearMap.zero_apply]
  | modj j hj h =>
    have hj' : (-j) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 hj)
    have hpow : (0 - MvPolynomial.C (ZMod.castHom (dvd_refl p) K j) :
        MvPolynomial Var K) ^ (p - 1) = 1 := by
      rw [zero_sub, ← MvPolynomial.C_neg, ← map_neg (ZMod.castHom (dvd_refl p) K),
        ← MvPolynomial.C_pow, ← map_pow, hj', map_one, MvPolynomial.C_1]
    have hB : st.B (Fm.neg (Fm.mod j ([] : List (Fm p (Var ⊕ Fr))))) = 1 := by
      rw [st.B_neg']
      simp only [Setup.B, B_mod, List.map_nil, List.sum_nil]
      rw [hpow]
      ring
    rw [st.B_eqv h, hB, sub_self, polyOp_zero, LinearMap.zero_apply]
  | recur j l B h =>
    have hR : Ex.recEx.toFm (recEnv j l B) = recAx j l B := Ex.toFm_recEx j l B
    have hA : st.Adm (Ex.recEx.toFm (recEnv j l B)) := by rw [hR]; exact hY.eqv st h
    have k := st.exact_kill (recEnv j l B) Ex.recEx hA
    rw [Ex.cost_recEx, Ex.leaves_recEx] at k
    have kc : Kill E.T D st.ξ (12 * a)
        (1 - Ex.recEx.exact (fun i => st.B (recEnv j l B i))) := by
      refine (kill_of_cube st.sd (n := 10 * a) ((deg_one_sub_le _).trans k.2) ?_).mono
        (by omega)
      intro y hy
      have mf := st.mod_facts j l B y
      rw [map_sub, map_one, Ex.eval_exact, Ex.exact_recEx, sub_self, map_zero]
      · exact isBool_B p st.mg st.t (Fm.mod j l) y hy
      · exact isBool_B p st.mg st.t (Fm.mod (j - 1) l) y hy
      · exact isBool_B p st.mg st.t B y hy
      · exact mf.1
      · exact mf.2
    rw [st.B_eqv h, ← hR]
    exact ((kc.sub k.1).congr (by ring)).ev hD
  | cl1 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · rw [mf.1 u]
        rcases isBool_B p st.mg st.t (Fm.mod j l) y hy with x0 | x0 <;> simp [u, x0]
      · simp [u]
  | cl2 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · rw [mf.1 u]
        rcases isBool_B p st.mg st.t (Fm.mod j l) y hy with x0 | x0 <;> simp [u, x0]
      · simp [u]
  | cl3 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · simp [u]
      · rw [mf.2 u]
        rcases isBool_B p st.mg st.t (Fm.mod (j - 1) l) y hy with x0 | x0 <;> simp [u, x0]
  | cl4 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · simp [u]
      · rw [mf.2 u]
        rcases isBool_B p st.mg st.t (Fm.mod (j - 1) l) y hy with x0 | x0 <;> simp [u, x0]

/-- **Lemma 3.5 (preservation of lines).** Every line `A` of a valid list satisfies
`B_A ≃ 1`, i.e. `(1 − B_A)(T) ξ = 0`. -/
theorem Setup.lemma35 (hD : 12 * a ≤ D) (hw : ∀ C ∈ F, a + C.card ≤ D)
    {L : List (Fm p (Var ⊕ Fr))} (hv : Valid F L) (hA : ∀ X ∈ L, st.Adm X) :
    ∀ X ∈ L, polyOp canonOrd E.T (1 - st.B X) st.ξ = 0 := by
  induction hv with
  | nil => intro X hX; simp at hX
  | @snoc L' Y hv' hs ih =>
    have ih' := ih (fun X hX => hA X (List.mem_append_left _ hX))
    intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · exact ih' X hX
    · rw [List.mem_singleton] at hX
      subst hX
      exact st.step_ok hD hw hs (hA _ (by simp))
        (fun Z hZ => ⟨hA Z (List.mem_append_left _ hZ), ih' Z hZ⟩)

end Lemma35

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S7. Proposition 3.2 -/

section Prop32

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

private theorem wm__gh_jkivilin_7ac4e514_12 : True := trivial

theorem depth_le_of_mem {p : ℕ} {Fr : Type} {F : Set (Clause Var)} (R : Refutation p F Fr)
    {X : Fm p (Var ⊕ Fr)} (hX : X ∈ R.lines) : X.depth ≤ R.depth :=
  le_foldr_max (List.mem_map_of_mem hX)

/-- **Proposition 3.2 with its degree budget made explicit.** Let `a = ((p−1)t)^d`,
`t = ⌈4 log(4S+4)⌉`. A refutation of depth at most `d ≥ 1` and size `S` contradicts a local
evaluation through degree `D` with `dim V ≤ 2 dim U` as soon as `(p + 2) a ≤ D`, `12 a ≤ D` and
`a + |C| ≤ D` for every clause `C`. -/
theorem prop32_core (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} {D : ℕ}
    (E : LocalEval K V F D) (hV : 0 < finrank K V) (hU : finrank K V ≤ 2 * finrank K E.U)
    {Fr : Type} (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d)
    (hD1 : (p + 2) * aPar p R.size d ≤ D) (hD2 : 12 * aPar p R.size d ≤ D)
    (hw : ∀ C ∈ F, aPar p R.size d + C.card ≤ D) : False := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have ht1 : 1 ≤ tPar R.size := tPar_pos R.size
  have hN1 : 1 ≤ (p - 1) * tPar R.size :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hma : tPar R.size * ((p - 1) * ((p - 1) * tPar R.size) ^ (d - 1)) = aPar p R.size d := by
    unfold aPar
    have : d = (d - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hmle : ((p - 1) * tPar R.size) ^ (d - 1) ≤ aPar p R.size d :=
    Nat.pow_le_pow_right hN1 (by omega)
  have hU0 : E.U ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hU
    omega
  obtain ⟨mg⟩ := exists_minGrowth E.T (aPar p R.size d) hU0
  have hZ := mg.finrank_Z_le hU
  have hUD : ∀ u ∈ E.U, SetDepAt E.T D u := fun u hu => le_setDepAt E hu
  have haD : aPar p R.size d ≤ D := by omega
  have hkid : ∀ X ∈ R.lines, ∀ l ∈ dkids X, ∀ g ∈ Bset (Phi p mg (tPar R.size)) l,
      IsBool g ∧ g.totalDegree ≤ ((p - 1) * tPar R.size) ^ (d - 1) := by
    intro X hX l hl g hg
    obtain ⟨x, hx, rfl⟩ := (mem_Bset _).1 hg
    refine ⟨isBool_B p mg (tPar R.size) x, ?_⟩
    have h1 := depth_dkids X l hl x hx
    have h2 := depth_le_of_mem R hX
    exact (deg_B p mg (tPar R.size) ht1 x).trans (Nat.pow_le_pow_right hN1 (by omega))
  have hG : ∀ G ∈ regsL (Phi p mg (tPar R.size)) R.lines, ∀ g ∈ G,
      IsBool g ∧ g.totalDegree ≤ ((p - 1) * tPar R.size) ^ (d - 1) := by
    intro G hG g hg
    obtain ⟨X, hX, l, hl, rfl⟩ := mem_regsL _ hG
    exact hkid X hX l hl g hg
  obtain ⟨ξ, hξW, hξ0, hkill⟩ := exists_xi p mg hUD haD hZ R.size
    (regsL (Phi p mg (tPar R.size)) R.lines) (card_regsL _ R.lines)
    (fun G' hG' g hg => (hG G' hG' g hg).1) (fun G' hG' g hg => (hG G' hG' g hg).2) hmle
    (by rw [hma]; linarith)
  let st : Setup p E (aPar p R.size d) :=
    { mg := mg, t := tPar R.size, m := ((p - 1) * tPar R.size) ^ (d - 1),
      𝒢 := regsL (Phi p mg (tPar R.size)) R.lines, ξ := ξ, hξ := hξW, ht := ht1,
      hma := hma.le, kill := hkill }
  have hAdm : ∀ X ∈ R.lines, st.Adm X := by
    intro X hX
    refine ⟨?_, ?_⟩
    · rintro g ⟨Y, hY, rfl⟩
      have h1 := depth_subs X Y hY
      have h2 := depth_le_of_mem R hX
      exact (deg_B p mg (tPar R.size) ht1 Y).trans (Nat.pow_le_pow_right hN1 (by omega))
    · intro G hGX
      refine ⟨nsub_sub_regsL _ hX hGX, ?_⟩
      obtain ⟨l, hl, rfl, _⟩ := hGX
      exact fun g hg => (hkid X hX l hl g hg).2
  have h35 := st.lemma35 hD2 hw R.valid hAdm
  obtain ⟨Y, hYl, hYb⟩ := R.last
  have hval := h35 Y (List.mem_of_getLast? hYl)
  have hB : st.B Y = 0 := by
    rw [st.B_eqv hYb]
    simp [Setup.B, bot, B_disj, Bset, Phi]
  rw [hB, sub_zero, polyOp_one, Module.End.one_apply] at hval
  exact hξ0 hval

/-- **Proposition 3.2 (size versus degree).** Suppose a CNF of width at most three has a local
evaluation through degree `D` over a field of characteristic `p` with `dim U ≥ dim V / 2`
(`V ≠ 0` finite-dimensional). If it has a refutation of depth at most `d ≥ 1` and size `S` in
the system of Section 2.2 (as formalised in `Refutation`), then
`D < 100 (p + 1) ((p − 1) ⌈4 log(4S + 4)⌉)^d`. -/
theorem prop32 (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_13
    (hF : ∀ C ∈ F, C.card ≤ 3) {D : ℕ} (E : LocalEval K V F D) (hV : 0 < finrank K V)
    (hU : finrank K V ≤ 2 * finrank K E.U) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have ha1 : 1 ≤ aPar p R.size d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  by_contra hcon
  rw [not_lt] at hcon
  have hcon' : 100 * (p + 1) * aPar p R.size d ≤ D := hcon
  apply prop32_core p E hV hU R d hd hdepth
  · nlinarith
  · nlinarith
  · intro C hC
    have := hF C hC
    nlinarith

/-- **Constant width (cf. 350's Proposition 3.2').** For clauses of width at most `w` the same
holds with `D < max(100 (p + 1) a, a + w)`, `a = ((p − 1) ⌈4 log(4S + 4)⌉)^d`: the width enters
only through the initial clauses, where the telescoping identity costs `a + |C|`. -/
theorem prop32_width (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} (w : ℕ)
    (hF : ∀ C ∈ F, C.card ≤ w) {D : ℕ} (E : LocalEval K V F D) (hV : 0 < finrank K V)
    (hU : finrank K V ≤ 2 * finrank K E.U) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < max (100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + w) := by
  have hp := (Fact.out : p.Prime).two_le
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 100 * (p + 1) * aPar p R.size d ≤ D := (le_max_left _ _).trans hcon
  have h2 : aPar p R.size d + w ≤ D := (le_max_right _ _).trans hcon
  apply prop32_core p E hV hU R d hd hdepth
  · nlinarith
  · nlinarith
  · intro C hC
    have := hF C hC
    omega

end Prop32

end SP363

/-! ## Axiom checks -/

-- S1
#print axioms SP363.no_refutation_of_sat
#print axioms SP363.refX
#print axioms SP363.refX_size
#print axioms SP363.refX_depth
#print axioms SP363.refMod
#print axioms SP363.refMod_size
#print axioms SP363.refMod_depth
#print axioms SP363.recAx_first_conjunct
-- S2
#print axioms SP363.polyOp_cube_eq
#print axioms SP363.polyOp_mul_apply
#print axioms SP363.boolEval_U
#print axioms SP363.boolEval_U_mul
-- S3
#print axioms SP363.exists_minGrowth
#print axioms SP363.MinGrowth.finrank_Z_le
#print axioms SP363.MinGrowth.setDep_Z
#print axioms SP363.lemma33
#print axioms SP363.lemma33_real
-- S4
#print axioms SP363.half_rank_claim
#print axioms SP363.lemma34
-- S5
#print axioms SP363.Bpoly_eqv
#print axioms SP363.sub_eqv
#print axioms SP363.Phi_eq_sum
#print axioms SP363.RR_Pseq
#print axioms SP363.count_lt_one
#print axioms SP363.exists_xi
#print axioms SP363.isBool_B
#print axioms SP363.deg_B
#print axioms SP363.card_regsL
-- S6
#print axioms SP363.Setup.A1a
#print axioms SP363.Setup.A1b
#print axioms SP363.Setup.A2
#print axioms SP363.Setup.exact_kill
#print axioms SP363.Setup.step_ok
#print axioms SP363.Setup.lemma35
-- S7
#print axioms SP363.prop32_core
#print axioms SP363.prop32
#print axioms SP363.prop32_width

-- ===== END OF VERBATIM COPY OF 363 Prop32.lean (sha256 39fbc05efa6387f1bc79ea651726a0d4467fa1804986941f4733cb8ec47b8979). Everything below is SP367. =====

/-! # SP367: Proposition 3.2 with a small good subspace

`prop32` asks `dim V ≤ 2 dim U`. Here `dim V ≤ 2^k dim U` suffices, at the cost of `(k − 1) a`
in the degree: iterate the word span `U_0 = U`, `U_{j+1} = 𝓜 U_j`; some `j < k` has
`dim U_{j+1} ≤ 2 dim U_j`; the local evaluation restricts to `U_j` through degree `D − j a`. -/

namespace SP363

open SP362 Fm Module

section Rho

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

/-- `deg f_C ≤ |C|`. -/
theorem totalDegree_fC_le (C : Clause Var) : (fC K C).totalDegree ≤ C.card := by
  unfold fC
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro l _
  split_ifs
  · exact (deg_one_sub_le _).trans (by rw [MvPolynomial.totalDegree_X])
  · rw [MvPolynomial.totalDegree_X]

/-- Set-dependence passes to the word span, through `a` fewer degrees. -/
theorem setDep_wspan {T : Var → Module.End K V} {Y : Submodule K V} {n a : ℕ}
    (hY : ∀ u ∈ Y, SetDepAt T n u) (han : a ≤ n) : ∀ z ∈ wspan T a Y, SetDepAt T (n - a) z := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, y, hy, rfl⟩ := hv
    exact SetDepAt.word w ((hY y hy).mono (by omega))
  | zero => exact SetDepAt.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

/-- A polynomial operator that vanishes on `Y` vanishes on the word span of `Y`, when its degree
plus the word length stays within the set-dependence of `Y` (move the word to the left). -/
theorem kill_wspan {T : Var → Module.End K V} {Y : Submodule K V} {n a : ℕ}
    (hY : ∀ u ∈ Y, SetDepAt T n u) {f : MvPolynomial Var K} (hf : f.totalDegree + a ≤ n)
    (h0 : ∀ u ∈ Y, polyOp canonOrd T f u = 0) : ∀ z ∈ wspan T a Y, polyOp canonOrd T f z = 0 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, y, hy, rfl⟩ := hv
    have hyU := hY y hy
    have hdw := totalDegree_wordMono (K := K) w
    rw [wordOp_eq_polyOp hyU w (by omega), polyOp_mul_apply hyU (by omega),
      mul_comm, ← polyOp_mul_apply hyU (by omega), h0 y hy, map_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- `U_j`: the word span iterated `j` times. -/
def itSpan (T : Var → Module.End K V) (a : ℕ) (U : Submodule K V) : ℕ → Submodule K V
  | 0 => U
  | j + 1 => wspan T a (itSpan T a U j)

private theorem wm__gh_jkivilin_7ac4e514_13 : True := trivial

theorem le_itSpan (T : Var → Module.End K V) (a : ℕ) (U : Submodule K V) (j : ℕ) :
    U ≤ itSpan T a U j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (le_wspan T a _)

/-- Set-dependence on `U_j` through `D − j a`. -/
theorem setDep_itSpan {T : Var → Module.End K V} {U : Submodule K V} {D a : ℕ}
    (hU : ∀ u ∈ U, SetDepAt T D u) (j : ℕ) (hj : j * a ≤ D) :
    ∀ z ∈ itSpan T a U j, SetDepAt T (D - j * a) z := by
  induction j with
  | zero => intro z hz; simpa using hU z hz
  | succ j ih =>
    have hja : j * a + a ≤ D := by rw [Nat.succ_mul] at hj; exact hj
    intro z hz
    have := setDep_wspan (ih (by omega)) (by omega) z hz
    refine this.mono ?_
    rw [Nat.succ_mul]; omega

/-- A polynomial operator vanishing on `U` vanishes on `U_j` when `deg f + j a ≤ D`. -/
theorem kill_itSpan {T : Var → Module.End K V} {U : Submodule K V} {D a : ℕ}
    (hU : ∀ u ∈ U, SetDepAt T D u) {f : MvPolynomial Var K}
    (h0 : ∀ u ∈ U, polyOp canonOrd T f u = 0) (j : ℕ) (hj : f.totalDegree + j * a ≤ D) :
    ∀ z ∈ itSpan T a U j, polyOp canonOrd T f z = 0 := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hja : f.totalDegree + (j * a + a) ≤ D := by rw [Nat.succ_mul] at hj; exact hj
    exact kill_wspan (setDep_itSpan hU j (by omega)) (by omega) (ih (by omega))

/-- **Pigeonhole.** If `dim V ≤ 2^k dim U` with `U ≠ 0` and `k ≥ 1`, some `j < k` has
`dim U_{j+1} ≤ 2 dim U_j`. -/
theorem exists_small_growth (T : Var → Module.End K V) (a : ℕ) {U : Submodule K V} (hU0 : U ≠ ⊥)
    {k : ℕ} (hk : 1 ≤ k) (hV : finrank K V ≤ 2 ^ k * finrank K U) :
    ∃ j, j < k ∧ finrank K (itSpan T a U (j + 1)) ≤ 2 * finrank K (itSpan T a U j) := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hUpos : 0 < finrank K U := finrank_pos_of_ne_bot hU0
  have key : ∀ j, j < k → 2 ^ (j + 1) * finrank K U + 1 ≤ finrank K (itSpan T a U (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro h0
      have h := hcon 0 h0
      change 2 * finrank K U < finrank K (wspan T a U) at h
      change 2 ^ (0 + 1) * finrank K U + 1 ≤ finrank K (wspan T a U)
      rw [zero_add, pow_one]
      exact h
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hcon (j + 1) hj
      have : 2 ^ (j + 1 + 1) * finrank K U = 2 * (2 ^ (j + 1) * finrank K U) := by ring
      omega
  have hlast := key (k - 1) (by omega)
  rw [Nat.sub_add_cancel hk] at hlast
  have hle : finrank K (itSpan T a U k) ≤ finrank K V := Submodule.finrank_le _
  omega

/-- The local evaluation restricted to `U_j`, through degree `D − j a`. -/
def iterLE {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D) (a j w : ℕ)
    (hF : ∀ C ∈ F, C.card ≤ w) (hD : w + j * a ≤ D) : LocalEval K V F (D - j * a) where
  T := E.T
  U := itSpan E.T a E.U j
  setDep := fun u hu => setDep_itSpan (fun u hu => le_setDepAt E hu) j (by omega) u hu
  deg := fun C hC => by
    have := totalDegree_fC_le (K := K) C
    have := hF C hC
    omega
  kill := fun C hC => kill_itSpan (fun u hu => le_setDepAt E hu) (E.kill C hC) j (by
    have := totalDegree_fC_le (K := K) C
    have := hF C hC
    omega)

/-- "Testing `U`" with the growth of `U` itself as the hypothesis: `dim Z ≤ 2 dim W` as soon as
`dim 𝓜U ≤ 2 dim U`. -/
theorem MinGrowth.finrank_Z_le_of_growth {T : Var → Module.End K V} {U : Submodule K V} {a : ℕ}
    (mg : MinGrowth T U a) (hg : finrank K (wspan T a U) ≤ 2 * finrank K U) :
    finrank K mg.Z ≤ 2 * finrank K mg.W := by
  have hU0 : U ≠ ⊥ := fun h => by
    have := mg.le.trans h.le
    exact mg.ne (le_bot_iff.1 this)
  have h := mg.min U le_rfl hU0
  have hUpos : 0 < finrank K U := finrank_pos_of_ne_bot hU0
  have : finrank K mg.Z * finrank K U ≤ 2 * finrank K mg.W * finrank K U := by
    calc finrank K mg.Z * finrank K U ≤ finrank K (wspan T a U) * finrank K mg.W := h
      _ ≤ 2 * finrank K U * finrank K mg.W := Nat.mul_le_mul_right _ hg
      _ = 2 * finrank K mg.W * finrank K U := by ring
  exact Nat.le_of_mul_le_mul_right this hUpos

/-- **`prop32_core` with the growth of `U` as the hypothesis** (the body is 363's, with
`finrank_Z_le_of_growth` in place of `finrank_Z_le`). -/
theorem prop32_core_gen (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} {D : ℕ}
    (E : LocalEval K V F D) (hU0 : E.U ≠ ⊥) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hgrow : finrank K (wspan E.T (aPar p R.size d) E.U) ≤ 2 * finrank K E.U)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d)
    (hD1 : (p + 2) * aPar p R.size d ≤ D) (hD2 : 12 * aPar p R.size d ≤ D)
    (hw : ∀ C ∈ F, aPar p R.size d + C.card ≤ D) : False := by
  classical
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_14
  have hp := (Fact.out : p.Prime).two_le
  have ht1 : 1 ≤ tPar R.size := tPar_pos R.size
  have hN1 : 1 ≤ (p - 1) * tPar R.size :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hma : tPar R.size * ((p - 1) * ((p - 1) * tPar R.size) ^ (d - 1)) = aPar p R.size d := by
    unfold aPar
    have : d = (d - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hmle : ((p - 1) * tPar R.size) ^ (d - 1) ≤ aPar p R.size d :=
    Nat.pow_le_pow_right hN1 (by omega)
  obtain ⟨mg⟩ := exists_minGrowth E.T (aPar p R.size d) hU0
  have hZ := mg.finrank_Z_le_of_growth hgrow
  have hUD : ∀ u ∈ E.U, SetDepAt E.T D u := fun u hu => le_setDepAt E hu
  have haD : aPar p R.size d ≤ D := by omega
  have hkid : ∀ X ∈ R.lines, ∀ l ∈ dkids X, ∀ g ∈ Bset (Phi p mg (tPar R.size)) l,
      IsBool g ∧ g.totalDegree ≤ ((p - 1) * tPar R.size) ^ (d - 1) := by
    intro X hX l hl g hg
    obtain ⟨x, hx, rfl⟩ := (mem_Bset _).1 hg
    refine ⟨isBool_B p mg (tPar R.size) x, ?_⟩
    have h1 := depth_dkids X l hl x hx
    have h2 := depth_le_of_mem R hX
    exact (deg_B p mg (tPar R.size) ht1 x).trans (Nat.pow_le_pow_right hN1 (by omega))
  have hG : ∀ G ∈ regsL (Phi p mg (tPar R.size)) R.lines, ∀ g ∈ G,
      IsBool g ∧ g.totalDegree ≤ ((p - 1) * tPar R.size) ^ (d - 1) := by
    intro G hG g hg
    obtain ⟨X, hX, l, hl, rfl⟩ := mem_regsL _ hG
    exact hkid X hX l hl g hg
  obtain ⟨ξ, hξW, hξ0, hkill⟩ := exists_xi p mg hUD haD hZ R.size
    (regsL (Phi p mg (tPar R.size)) R.lines) (card_regsL _ R.lines)
    (fun G' hG' g hg => (hG G' hG' g hg).1) (fun G' hG' g hg => (hG G' hG' g hg).2) hmle
    (by rw [hma]; linarith)
  let st : Setup p E (aPar p R.size d) :=
    { mg := mg, t := tPar R.size, m := ((p - 1) * tPar R.size) ^ (d - 1),
      𝒢 := regsL (Phi p mg (tPar R.size)) R.lines, ξ := ξ, hξ := hξW, ht := ht1,
      hma := hma.le, kill := hkill }
  have hAdm : ∀ X ∈ R.lines, st.Adm X := by
    intro X hX
    refine ⟨?_, ?_⟩
    · rintro g ⟨Y, hY, rfl⟩
      have h1 := depth_subs X Y hY
      have h2 := depth_le_of_mem R hX
      exact (deg_B p mg (tPar R.size) ht1 Y).trans (Nat.pow_le_pow_right hN1 (by omega))
    · intro G hGX
      refine ⟨nsub_sub_regsL _ hX hGX, ?_⟩
      obtain ⟨l, hl, rfl, _⟩ := hGX
      exact fun g hg => (hkid X hX l hl g hg).2
  have h35 := st.lemma35 hD2 hw R.valid hAdm
  obtain ⟨Y, hYl, hYb⟩ := R.last
  have hval := h35 Y (List.mem_of_getLast? hYl)
  have hB : st.B Y = 0 := by
    rw [st.B_eqv hYb]
    simp [Setup.B, bot, B_disj, Bset, Phi]
  rw [hB, sub_zero, polyOp_one, Module.End.one_apply] at hval
  exact hξ0 hval

/-- **Proposition 3.2 with a small good subspace, width `w`.** If a CNF of width at most `w` has
a local evaluation through degree `D` with `U ≠ 0` and `dim V ≤ 2^k dim U` (`k ≥ 1`), then every
refutation of depth at most `d ≥ 1` and size `S` in the system of Section 2.2 satisfies
`D < max((100 (p + 1) + (k − 1)) a, k a + w)`, `a = ((p − 1) ⌈4 log(4S + 4)⌉)^d`. -/
theorem prop32_rho_width (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} (w : ℕ)
    (hF : ∀ C ∈ F, C.card ≤ w) {D : ℕ} (E : LocalEval K V F D) (hU0 : E.U ≠ ⊥) (k : ℕ)
    (hk : 1 ≤ k) (hU : finrank K V ≤ 2 ^ k * finrank K E.U) {Fr : Type}
    (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < max ((100 * (p + 1) + (k - 1)) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (k * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + w) := by
  have hp := (Fact.out : p.Prime).two_le
  set a := aPar p R.size d with ha
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : (100 * (p + 1) + (k - 1)) * a ≤ D := (le_max_left _ _).trans hcon
  have h2 : k * a + w ≤ D := (le_max_right _ _).trans hcon
  obtain ⟨j, hjk, hgrow⟩ := exists_small_growth E.T a hU0 hk hU
  have hja : j * a ≤ (k - 1) * a := Nat.mul_le_mul_right _ (by omega)
  have hka : k * a = (k - 1) * a + a := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.succ_mul]
  have h1' : 100 * (p + 1) * a + (k - 1) * a ≤ D := by rw [← Nat.add_mul]; exact h1
  let E' := iterLE E a j w hF (by omega)
  have hU0' : E'.U ≠ ⊥ := fun h => hU0 (le_bot_iff.1 ((le_itSpan E.T a E.U j).trans h.le))
  have hpa : (p + 2) * a ≤ 100 * (p + 1) * a := Nat.mul_le_mul_right _ (by omega)
  have h12 : 12 * a ≤ 100 * (p + 1) * a := Nat.mul_le_mul_right _ (by omega)
  apply prop32_core_gen p E' hU0' R d hgrow hd hdepth
  · show (p + 2) * a ≤ D - j * a
    omega
  · show 12 * a ≤ D - j * a
    omega
  · intro C hC
    have := hF C hC
    show a + C.card ≤ D - j * a
    omega

/-- **Proposition 3.2 with a small good subspace** (width at most three):
`D < (100 (p + 1) + (k − 1)) a` when `dim V ≤ 2^k dim U`. -/
theorem prop32_rho (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
    (hF : ∀ C ∈ F, C.card ≤ 3) {D : ℕ} (E : LocalEval K V F D) (hU0 : E.U ≠ ⊥) (k : ℕ)
    (hk : 1 ≤ k) (hU : finrank K V ≤ 2 ^ k * finrank K E.U) {Fr : Type}
    (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < (100 * (p + 1) + (k - 1)) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have ha1 : 1 ≤ aPar p R.size d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  have h := prop32_rho_width p 3 hF E hU0 k hk hU R d hd hdepth
  rcases lt_max_iff.1 h with h | h
  · exact h
  · refine lt_of_lt_of_le h ?_
    show k * aPar p R.size d + 3 ≤ (100 * (p + 1) + (k - 1)) * aPar p R.size d
    have hk' : k * aPar p R.size d = (k - 1) * aPar p R.size d + aPar p R.size d := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.succ_mul]
    have : 4 * aPar p R.size d ≤ 100 * (p + 1) * aPar p R.size d :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul]
    omega

/-- **Test: `k = 1` is 363's `prop32`**, same statement, proved from `prop32_rho` alone. -/
theorem prop32_again (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
    (hF : ∀ C ∈ F, C.card ≤ 3) {D : ℕ} (E : LocalEval K V F D) (hV : 0 < finrank K V)
    (hU : finrank K V ≤ 2 * finrank K E.U) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hU0 : E.U ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hU
    omega
  have h := prop32_rho p hF E hU0 1 le_rfl (by simpa using hU) R d hd hdepth
  simpa using h

/-! ### A padded instance: the hypothesis of `prop32_rho` is strictly weaker

Add a junk summand `V'` on which every `T_i` is zero. The good subspace keeps its dimension and
`dim (V × V') = dim V + dim V'`, so `dim V ≤ 2 dim U` is lost while `dim ≤ 2^k dim U` holds for a
suitable `k`. (Padding can be undone by hand; the instance only shows that the new hypothesis
class is larger.) -/

section Pad

variable {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

/-- The padded operators `T_i × 0`. -/
def padT (T : Var → Module.End K V) (i : Var) : Module.End K (V × V') :=
  LinearMap.prodMap (T i) (0 : V' →ₗ[K] V')

private theorem wm__gh_jkivilin_7ac4e514_14 : True := trivial

theorem wordOp_pad (T : Var → Module.End K V) (w : List Var) (u : V) :
    wordOp (padT (V' := V') T) w (u, 0) = (wordOp T w u, 0) := by
  induction w with
  | nil => simp [wordOp]
  | cons i w ih =>
    have h1 : wordOp (padT (V' := V') T) (i :: w) = padT T i * wordOp (padT (V' := V') T) w := by
      simp [wordOp]
    have h2 : wordOp T (i :: w) = T i * wordOp T w := by simp [wordOp]
    rw [h1, h2, Module.End.mul_apply, ih, Module.End.mul_apply]
    simp [padT]

theorem polyOp_pad (T : Var → Module.End K V) (f : MvPolynomial Var K) (u : V) :
    polyOp canonOrd (padT (V' := V') T) f (u, 0) = (polyOp canonOrd T f u, 0) := by
  unfold polyOp
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  have : ∀ m ∈ f.support, (f.coeff m • wordOp (padT (V' := V') T) (canonOrd m)) (u, 0)
      = ((f.coeff m • wordOp T (canonOrd m)) u, (0 : V')) := by
    intro m _
    rw [LinearMap.smul_apply, wordOp_pad, LinearMap.smul_apply]
    simp
  rw [Finset.sum_congr rfl this]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

/-- The padded local evaluation on `V × V'`, same degree, good subspace `U × 0`. -/
def padLE {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D) : LocalEval K (V × V') F D where
  T := padT E.T
  U := E.U.map (LinearMap.inl K V V')
  setDep := by
    rintro _ ⟨u, hu, rfl⟩ w w' hw hw' he
    show wordOp (padT (V' := V') E.T) w (u, (0 : V')) = wordOp (padT (V' := V') E.T) w' (u, (0 : V'))
    rw [wordOp_pad, wordOp_pad, E.setDep u hu w w' hw hw' he]
  deg := E.deg
  kill := by
    rintro C hC _ ⟨u, hu, rfl⟩
    show polyOp canonOrd (padT (V' := V') E.T) (fC K C) (u, (0 : V')) = 0
    rw [polyOp_pad, E.kill C hC u hu]
    rfl

theorem finrank_padLE_U {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D) :
    finrank K (padLE (V' := V') E).U = finrank K E.U :=
  (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (LinearMap.inl K V V') LinearMap.inl_injective E.U)).symm

/-- **The bound for a padded instance.** If `dim V + dim V' ≤ 2^k dim U`, the padded local
evaluation gives `D < (100 (p + 1) + (k − 1)) a`, whatever the ratio `dim (V × V') / dim U`. -/
theorem prop32_pad (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
    (hF : ∀ C ∈ F, C.card ≤ 3) {D : ℕ} (E : LocalEval K V F D) (hU0 : E.U ≠ ⊥) (k : ℕ)
    (hk : 1 ≤ k) (hU : finrank K V + finrank K V' ≤ 2 ^ k * finrank K E.U) {Fr : Type}
    (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < (100 * (p + 1) + (k - 1)) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hfr := finrank_padLE_U (V' := V') E
  have hU0' : (padLE (V' := V') E).U ≠ ⊥ := by
    intro h
    have h1 : finrank K (padLE (V' := V') E).U = 0 := by rw [h, finrank_bot]
    have h2 := finrank_pos_of_ne_bot hU0
    omega
  refine prop32_rho p hF (padLE (V' := V') E) hU0' k hk ?_ R d hd hdepth
  rw [hfr, Module.finrank_prod]
  exact hU

end Pad

/-! ### The tight degree budget

`prop32_core_gen` needs `(p + 2) a`, `12 a` and `a + |C|` below `D − j a`, `j ≤ k − 1`. So the
constant `100 (p + 1)` of the paper has room for `k`. -/

/-- **Tight form.** For width at most `w` and `dim V ≤ 2^k dim U`:
`D < max((max(p + 2, 12) + (k − 1)) a, k a + w)`. -/
theorem prop32_rho_tight (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} (w : ℕ)
    (hF : ∀ C ∈ F, C.card ≤ w) {D : ℕ} (E : LocalEval K V F D) (hU0 : E.U ≠ ⊥) (k : ℕ)
    (hk : 1 ≤ k) (hU : finrank K V ≤ 2 ^ k * finrank K E.U) {Fr : Type}
    (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < max ((max (p + 2) 12 + (k - 1)) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (k * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + w) := by
  have hp := (Fact.out : p.Prime).two_le
  set a := aPar p R.size d with ha
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : (max (p + 2) 12 + (k - 1)) * a ≤ D := (le_max_left _ _).trans hcon
  have h2 : k * a + w ≤ D := (le_max_right _ _).trans hcon
  obtain ⟨j, hjk, hgrow⟩ := exists_small_growth E.T a hU0 hk hU
  have hja : j * a ≤ (k - 1) * a := Nat.mul_le_mul_right _ (by omega)
  have hka : k * a = (k - 1) * a + a := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.succ_mul]
  have h1' : max (p + 2) 12 * a + (k - 1) * a ≤ D := by rw [← Nat.add_mul]; exact h1
  have hpa : (p + 2) * a ≤ max (p + 2) 12 * a := Nat.mul_le_mul_right _ (le_max_left _ _)
  have h12 : 12 * a ≤ max (p + 2) 12 * a := Nat.mul_le_mul_right _ (le_max_right _ _)
  let E' := iterLE E a j w hF (by omega)
  have hU0' : E'.U ≠ ⊥ := fun h => hU0 (le_bot_iff.1 ((le_itSpan E.T a E.U j).trans h.le))
  apply prop32_core_gen p E' hU0' R d hgrow hd hdepth
  · show (p + 2) * a ≤ D - j * a
    omega
  · show 12 * a ≤ D - j * a
    omega
  · intro C hC
    have := hF C hC
    show a + C.card ≤ D - j * a
    omega

/-- **The paper's bound with no cost in `k`.** For width at most three and
`k + max(p + 1, 11) ≤ 100 (p + 1)` (in particular for every `k ≤ 89 (p + 1)`), the hypothesis
`dim V ≤ 2^k dim U` gives the bound of Proposition 3.2 unchanged: `D < 100 (p + 1) a`. -/
theorem prop32_rho_free (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
    (hF : ∀ C ∈ F, C.card ≤ 3) {D : ℕ} (E : LocalEval K V F D) (hU0 : E.U ≠ ⊥) (k : ℕ)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp367/lean/Prop32Rho.lean · wm__gh_jkivilin_7ac4e514_15
    (hk : 1 ≤ k) (hk2 : k + max (p + 1) 11 ≤ 100 * (p + 1))
    (hU : finrank K V ≤ 2 ^ k * finrank K E.U) {Fr : Type}
    (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have ha1 : 1 ≤ aPar p R.size d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  have h := prop32_rho_tight p 3 hF E hU0 k hk hU R d hd hdepth
  have hmax : max (p + 2) 12 + (k - 1) ≤ 100 * (p + 1) := by
    rcases le_total (p + 1) 11 with h11 | h11
    · rw [max_eq_right h11] at hk2
      have : max (p + 2) 12 = 12 := max_eq_right (by omega)
      omega
    · rw [max_eq_left h11] at hk2
      rcases le_total (p + 2) 12 with h12 | h12
      · rw [max_eq_right h12]; omega
      · rw [max_eq_left h12]; omega
  rcases lt_max_iff.1 h with h | h
  · exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ hmax)
  · refine lt_of_lt_of_le h ?_
    show k * aPar p R.size d + 3 ≤ 100 * (p + 1) * aPar p R.size d
    have h3 : (k + 3) * aPar p R.size d ≤ 100 * (p + 1) * aPar p R.size d :=
      Nat.mul_le_mul_right _ (by
        have := le_max_right (p + 1) 11
        omega)
    rw [Nat.add_mul] at h3
    omega

/-- `k ≤ 89 (p + 1)` is inside the range of `prop32_rho_free`. -/
theorem free_range (p k : ℕ) (hk : k ≤ 89 * (p + 1)) : k + max (p + 1) 11 ≤ 100 * (p + 1) := by
  rcases le_total (p + 1) 11 with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

end Rho

end SP363

#print axioms SP363.totalDegree_fC_le
#print axioms SP363.setDep_itSpan
#print axioms SP363.kill_itSpan
#print axioms SP363.exists_small_growth
#print axioms SP363.prop32_core_gen
#print axioms SP363.prop32_rho_width
#print axioms SP363.prop32_rho
#print axioms SP363.prop32_again
#print axioms SP363.padLE
#print axioms SP363.prop32_rho_tight
#print axioms SP363.prop32_rho_free
#print axioms SP363.free_range
#print axioms SP363.prop32_pad

-- End of pathfinding/sp367/lean/Prop32Rho.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7ac4e514
