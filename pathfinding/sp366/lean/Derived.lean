import Mathlib

/-
  pathfinding/sp366/lean/Derived.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_10dbffd6.
-/

/-!
# SP366: derived rules of the Section 2.2 proof system (as formalized in project 363)

Lines between the two marker lines are a verbatim copy of lines 6796-7025 of
side-project365_workdir/lean/Final.lean (the SP363 proof system: `Fm`, `Eqv`, `Step`, `Valid`,
`Refutation`, size, depth). `Clause` is 362's abbreviation, repeated. Below the second marker:
double negation in both directions and the introduction of a negated flattened disjunction, as
derived rules with explicit lines.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SP362
abbrev Clause (Var : Type) := Finset (Var × Bool)
end SP362

noncomputable section

namespace SP363

open SP362

-- ===== BEGIN VERBATIM COPY (Final.lean 6796-7025) =====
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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp366/lean/Derived.lean · wm__gh_jkivilin_10dbffd6_1
def Refutation.size {F : Set (Clause Var)} (R : Refutation p F Fr) : ℕ :=
  (R.lines.map Fm.size).sum

/-- Depth: the maximum depth of a line. -/
def Refutation.depth {F : Set (Clause Var)} (R : Refutation p F Fr) : ℕ :=
  (R.lines.map Fm.depth).foldr max 0
-- ===== END VERBATIM COPY. Everything below is SP366. =====

/-! ## Derived rules

`L` is the list of lines written so far. Each theorem appends explicit lines. -/

/-- Double negation introduction: from `⋁(Γ, A)` derive `⋁(Γ, ¬¬A)` in two lines
(excluded middle for `¬A`, one cut on `A`). -/
theorem dnI (F : Set (Clause Var)) {L : List (Fm p (Var ⊕ Fr))} (hL : Valid F L)
    {P : Fm p (Var ⊕ Fr)} (hP : P ∈ L) (Γ : List (Fm p (Var ⊕ Fr))) (A : Fm p (Var ⊕ Fr))
    (e : Eqv P (disj (Γ ++ [A]))) :
    Valid F ((L ++ [disj [neg A, neg (neg A)]]) ++ [disj (Γ ++ [neg (neg A)])]) := by
  have h1 := Valid.snoc hL (Y := disj [neg A, neg (neg A)]) (Step.em (neg A) (Eqv.refl _))
  exact Valid.snoc h1 (Y := disj (Γ ++ [neg (neg A)]))
    (Step.cut P (disj [neg A, neg (neg A)]) A Γ [neg (neg A)] (by simp [hP]) (by simp) e
      (Eqv.disj_perm (List.Perm.swap _ _ _)) (Eqv.refl _))

/-- Double negation elimination: from `⋁(Γ, ¬¬A)` derive `⋁(A, Γ)` in two lines
(excluded middle for `A`, one cut on `¬A`). -/
theorem dnE (F : Set (Clause Var)) {L : List (Fm p (Var ⊕ Fr))} (hL : Valid F L)
    {P : Fm p (Var ⊕ Fr)} (hP : P ∈ L) (Γ : List (Fm p (Var ⊕ Fr))) (A : Fm p (Var ⊕ Fr))
    (e : Eqv P (disj (Γ ++ [neg (neg A)]))) :
    Valid F ((L ++ [disj [A, neg A]]) ++ [disj ([A] ++ Γ)]) := by
  have h1 := Valid.snoc hL (Y := disj [A, neg A]) (Step.em A (Eqv.refl _))
  exact Valid.snoc h1 (Y := disj ([A] ++ Γ))
    (Step.cut (disj [A, neg A]) P (neg A) [A] Γ (by simp) (by simp [hP]) (Eqv.refl _) e
      (Eqv.refl _))

/-- Introduction of a negated flattened disjunction: from `⋁(Γ, ¬⋁as)` and `⋁(Γ, ¬⋁bs)` derive
`⋁(Γ, ¬⋁(as ∪ bs))` in six lines (excluded middle, merge, unmerge, cut, unmerge, cut). With
`∧ = ¬⋁¬` this is both the right-conjunction rule and the left-disjunction rule of a sequent
calculus, for connectives of unbounded arity written flat. -/
theorem negDisjI (F : Set (Clause Var)) {L : List (Fm p (Var ⊕ Fr))} (hL : Valid F L)
    {P₁ P₂ : Fm p (Var ⊕ Fr)} (hP₁ : P₁ ∈ L) (hP₂ : P₂ ∈ L)
    (Γ as bs : List (Fm p (Var ⊕ Fr)))
    (e₁ : Eqv P₁ (disj (Γ ++ [neg (disj as)]))) (e₂ : Eqv P₂ (disj (Γ ++ [neg (disj bs)]))) :
    let D := disj (as ++ bs)
    Valid F ((((((L ++ [disj [D, neg D]]) ++ [disj ((as ++ bs) ++ [neg D])])
      ++ [disj (disj as :: (bs ++ [neg D]))]) ++ [disj ((bs ++ [neg D]) ++ Γ)])
      ++ [disj (disj bs :: ([neg D] ++ Γ))]) ++ [disj (Γ ++ [neg D])]) := by
  intro D
  have h1 := Valid.snoc hL (Y := disj [D, neg D]) (Step.em D (Eqv.refl _))
  have h2 := Valid.snoc h1 (Y := disj ((as ++ bs) ++ [neg D]))
    (Step.merge (disj [D, neg D]) (as ++ bs) [neg D] (by simp) (Eqv.refl _) (Eqv.refl _))
  have h3 := Valid.snoc h2 (Y := disj (disj as :: (bs ++ [neg D])))
    (Step.unmerge (disj ((as ++ bs) ++ [neg D])) as (bs ++ [neg D]) (by simp)
      (by rw [List.append_assoc]; exact Eqv.refl _) (Eqv.refl _))
  have h4 := Valid.snoc h3 (Y := disj ((bs ++ [neg D]) ++ Γ))
    (Step.cut (disj (disj as :: (bs ++ [neg D]))) P₁ (disj as) (bs ++ [neg D]) Γ (by simp)
      (by simp [hP₁]) (Eqv.disj_perm (List.perm_append_singleton _ _).symm) e₁ (Eqv.refl _))
  have h5 := Valid.snoc h4 (Y := disj (disj bs :: ([neg D] ++ Γ)))
    (Step.unmerge (disj ((bs ++ [neg D]) ++ Γ)) bs ([neg D] ++ Γ) (by simp)
      (by rw [List.append_assoc]; exact Eqv.refl _) (Eqv.refl _))
  exact Valid.snoc h5 (Y := disj (Γ ++ [neg D]))
    (Step.cut (disj (disj bs :: ([neg D] ++ Γ))) P₂ (disj bs) ([neg D] ++ Γ) Γ (by simp)
      (by simp [hP₂]) (Eqv.disj_perm (List.perm_append_singleton _ _).symm) e₂
      (Eqv.disj_of (fun x hx => ⟨x, by simp at hx ⊢; tauto, Eqv.refl x⟩)
        (fun y hy => ⟨y, by simp at hy ⊢; tauto, Eqv.refl y⟩)))

/-- Depth of the six lines of `negDisjI`: none exceeds `1 + max (depth D) (depth of Γ)`,
which is the depth of the conclusion `⋁(Γ, ¬D)`. Stated for the two lines that nest a
sub-disjunction; the others are sub-lists of them. -/
theorem depth_disj_le (l : List (Fm p (Var ⊕ Fr))) (n : ℕ) (h : ∀ x ∈ l, Fm.depth x ≤ n) :
    Fm.depth (disj l) ≤ 1 + n := by
  have : (l.map Fm.depth).foldr max 0 ≤ n := by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, max_le_iff]
      exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩
  simp only [Fm.depth]; omega

private theorem wm__gh_jkivilin_10dbffd6_1 : True := trivial

theorem depth_mem_le (l : List (Fm p (Var ⊕ Fr))) {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) :
    Fm.depth x < Fm.depth (disj l) := by
  have : Fm.depth x ≤ (l.map Fm.depth).foldr max 0 := by
    induction l with
    | nil => simp at hx
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)
  simp only [Fm.depth]; omega

end System

end SP363

end

#print axioms SP363.dnI
#print axioms SP363.dnE
#print axioms SP363.negDisjI
#print axioms SP363.depth_disj_le
#print axioms SP363.depth_mem_le

-- End of pathfinding/sp366/lean/Derived.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_10dbffd6
