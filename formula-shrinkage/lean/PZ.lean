import Mathlib

/-
  formula-shrinkage/lean/PZ.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_78ce5fa4.
-/

/-!
The formula definitions that follow are those of the pequalnp.com project
(github.com/open-goat/pequalnp-proofs, PEqualNP/Defs/DeMorganFormula.lean, Apache 2.0).
-/

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

/-- `f` is computed by a de Morgan formula with at most `s` leaves. -/
def HasLeafSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ φ : DMFormula n, φ.leaves ≤ s ∧ ∀ x : Fin n → Bool, φ.eval x = f x

end PEqualNP.MetaComplexity

namespace SP47

open PEqualNP.MetaComplexity
open Finset

variable {n : ℕ}

/-- A constant or a formula: what is left of a formula after inputs are fixed. -/
abbrev Res (n : ℕ) := Bool ⊕ DMFormula n

def cost : Res n → ℕ
  | Sum.inl _ => 0
  | Sum.inr φ => φ.leaves

@[simp] theorem cost_inl (b : Bool) : cost (Sum.inl b : Res n) = 0 := rfl

def sev : Res n → (Fin n → Bool) → Bool
  | Sum.inl b, _ => b
  | Sum.inr φ, x => φ.eval x

def sand : Res n → Res n → Res n
  | Sum.inl false, _ => Sum.inl false
  | Sum.inl true, r => r
  | Sum.inr _, Sum.inl false => Sum.inl false
  | Sum.inr φ, Sum.inl true => Sum.inr φ
  | Sum.inr φ, Sum.inr ψ => Sum.inr (φ.and ψ)

def sor : Res n → Res n → Res n
  | Sum.inl true, _ => Sum.inl true
  | Sum.inl false, r => r
  | Sum.inr _, Sum.inl true => Sum.inl true
  | Sum.inr φ, Sum.inl false => Sum.inr φ
  | Sum.inr φ, Sum.inr ψ => Sum.inr (φ.or ψ)

theorem sev_sand (a b : Res n) (x : Fin n → Bool) : sev (sand a b) x = (sev a x && sev b x) := by
  rcases a with (_ | _) | φ <;> rcases b with (_ | _) | ψ <;> simp [sand, sev, DMFormula.eval]

theorem sev_sor (a b : Res n) (x : Fin n → Bool) : sev (sor a b) x = (sev a x || sev b x) := by
  rcases a with (_ | _) | φ <;> rcases b with (_ | _) | ψ <;> simp [sor, sev, DMFormula.eval]

theorem cost_sand (a b : Res n) : cost (sand a b) ≤ cost a + cost b := by
  rcases a with (_ | _) | φ <;> rcases b with (_ | _) | ψ <;> simp [sand, cost, DMFormula.leaves]

theorem cost_sor (a b : Res n) : cost (sor a b) ≤ cost a + cost b := by
  rcases a with (_ | _) | φ <;> rcases b with (_ | _) | ψ <;> simp [sor, cost, DMFormula.leaves]

theorem leaves_pos (φ : DMFormula n) : 1 ≤ φ.leaves := by
  induction φ with
  | lit i b => simp [DMFormula.leaves]
  | and φ ψ ih1 ih2 => simp only [DMFormula.leaves]; omega
  | or φ ψ ih1 ih2 => simp only [DMFormula.leaves]; omega

/-- Fix the input `i` to `b`. -/
def res (i : Fin n) (b : Bool) : DMFormula n → Res n
  | DMFormula.lit j c => if j = i then Sum.inl (if c then b else !b) else Sum.inr (DMFormula.lit j c)
  | DMFormula.and φ ψ => sand (res i b φ) (res i b ψ)
  | DMFormula.or φ ψ => sor (res i b φ) (res i b ψ)

/-- The number of leaves that read the input `i`. -/
def occ (i : Fin n) : DMFormula n → ℕ
  | DMFormula.lit j _ => if j = i then 1 else 0
  | DMFormula.and φ ψ => occ i φ + occ i ψ
  | DMFormula.or φ ψ => occ i φ + occ i ψ

theorem sev_res (i : Fin n) (b : Bool) (φ : DMFormula n) (x : Fin n → Bool) :
    sev (res i b φ) x = φ.eval (Function.update x i b) := by
  induction φ with
  | lit j c =>
    by_cases h : j = i
    · subst h; simp [res, sev, DMFormula.eval]
    · simp [res, sev, DMFormula.eval, h]
  | and φ ψ ih1 ih2 => simp [res, sev_sand, ih1, ih2, DMFormula.eval]
  | or φ ψ ih1 ih2 => simp [res, sev_sor, ih1, ih2, DMFormula.eval]

theorem cost_res (i : Fin n) (b : Bool) (φ : DMFormula n) :
    cost (res i b φ) + occ i φ ≤ φ.leaves := by
  induction φ with
  | lit j c =>
    by_cases h : j = i
    · simp [res, cost, occ, h, DMFormula.leaves]
    · simp [res, cost, occ, h, DMFormula.leaves]
  | and φ ψ ih1 ih2 =>
    have := cost_sand (res i b φ) (res i b ψ)
    simp only [res, occ, DMFormula.leaves]; omega
  | or φ ψ ih1 ih2 =>
    have := cost_sor (res i b φ) (res i b ψ)
    simp only [res, occ, DMFormula.leaves]; omega

theorem sum_occ (φ : DMFormula n) : ∑ i : Fin n, occ i φ = φ.leaves := by
  induction φ with
  | lit j c => simp [occ, DMFormula.leaves]
  | and φ ψ ih1 ih2 => simp [occ, DMFormula.leaves, Finset.sum_add_distrib, ih1, ih2]
  | or φ ψ ih1 ih2 => simp [occ, DMFormula.leaves, Finset.sum_add_distrib, ih1, ih2]

/-- The formula is a single literal of the input `i`. -/
def isLit (i : Fin n) : DMFormula n → Bool
  | DMFormula.lit j _ => decide (j = i)
  | _ => false

/-- No literal sits next to a subformula that reads the same input. -/
def Normal : DMFormula n → Prop
  | DMFormula.lit _ _ => True
  | DMFormula.and φ ψ => Normal φ ∧ Normal ψ ∧ (∀ i, isLit i φ = true → occ i ψ = 0) ∧
      (∀ i, isLit i ψ = true → occ i φ = 0)
  | DMFormula.or φ ψ => Normal φ ∧ Normal ψ ∧ (∀ i, isLit i φ = true → occ i ψ = 0) ∧
      (∀ i, isLit i ψ = true → occ i φ = 0)

theorem isLit_elim {i : Fin n} {φ : DMFormula n} (h : isLit i φ = true) :
    ∃ c, φ = DMFormula.lit i c := by
  cases φ with
  | lit j c => simp [isLit] at h; exact ⟨c, by rw [h]⟩
  | and φ ψ => simp [isLit] at h
  | or φ ψ => simp [isLit] at h

theorem cost_le (i : Fin n) (b : Bool) (φ : DMFormula n) : cost (res i b φ) ≤ φ.leaves := by
  have := cost_res i b φ; omega

/-- Subbotovskaya's count: fixing the input `i` both ways removes its leaves, and next to each of
them one more leaf for one of the two values. -/
theorem gain (φ : DMFormula n) (hN : Normal φ) (i : Fin n) :
    cost (res i false φ) + cost (res i true φ) + 3 * occ i φ
      ≤ 2 * φ.leaves + (if isLit i φ = true then 1 else 0) := by
  induction φ with
  | lit j c =>
    by_cases h : j = i
    · simp [res, cost, occ, h, DMFormula.leaves, isLit]
    · simp [res, cost, occ, h, DMFormula.leaves, isLit]
  | and φ ψ ih1 ih2 =>
    obtain ⟨h1, h2, h3, h4⟩ := hN
    have e1 := ih1 h1
    have e2 := ih2 h2
    have lp1 := leaves_pos φ
    have lp2 := leaves_pos ψ
    have s1 := cost_sand (res i false φ) (res i false ψ)
    have s2 := cost_sand (res i true φ) (res i true ψ)
    simp only [res, occ, DMFormula.leaves, isLit]
    by_cases a : isLit i φ = true
    · obtain ⟨c, rfl⟩ := isLit_elim a
      have o := h3 i a
      have c1 := cost_le i false ψ
      have c2 := cost_le i true ψ
      cases c <;> simp [res, sand, cost_inl, occ, o, DMFormula.leaves] <;> omega
    · by_cases a' : isLit i ψ = true
      · obtain ⟨c, rfl⟩ := isLit_elim a'
        have o := h4 i a'
        have c1 := cost_le i false φ
        have c2 := cost_le i true φ
        have k1 : ∀ r : Res n, cost (sand r (Sum.inl false)) = 0 := by
          intro r; rcases r with (_ | _) | φ <;> simp [sand, cost]
        have k2 : ∀ r : Res n, cost (sand r (Sum.inl true)) = cost r := by
          intro r; rcases r with (_ | _) | φ <;> simp [sand, cost]
        cases c <;> simp [res, k1, k2, occ, o, DMFormula.leaves] <;> omega
      · simp only [a, a'] at e1 e2
        simp at e1 e2
        omega
  | or φ ψ ih1 ih2 =>
    obtain ⟨h1, h2, h3, h4⟩ := hN
    have e1 := ih1 h1
    have e2 := ih2 h2
    have lp1 := leaves_pos φ
    have lp2 := leaves_pos ψ
    have s1 := cost_sor (res i false φ) (res i false ψ)
    have s2 := cost_sor (res i true φ) (res i true ψ)
    simp only [res, occ, DMFormula.leaves, isLit]
    by_cases a : isLit i φ = true
    · obtain ⟨c, rfl⟩ := isLit_elim a
      have o := h3 i a
      have c1 := cost_le i false ψ
      have c2 := cost_le i true ψ
      cases c <;> simp [res, sor, cost_inl, occ, o, DMFormula.leaves] <;> omega
    · by_cases a' : isLit i ψ = true
      · obtain ⟨c, rfl⟩ := isLit_elim a'
        have o := h4 i a'
        have c1 := cost_le i false φ
        have c2 := cost_le i true φ
        have k1 : ∀ r : Res n, cost (sor r (Sum.inl true)) = 0 := by
          intro r; rcases r with (_ | _) | φ <;> simp [sor, cost]
        have k2 : ∀ r : Res n, cost (sor r (Sum.inl false)) = cost r := by
          intro r; rcases r with (_ | _) | φ <;> simp [sor, cost]
        cases c <;> simp [res, k1, k2, occ, o, DMFormula.leaves] <;> omega
      · simp only [a, a'] at e1 e2
        simp at e1 e2
        omega

/-- A formula that is not normal can be made smaller. -/
theorem improve (φ : DMFormula n) (hN : ¬ Normal φ) :
    ∃ r : Res n, cost r < φ.leaves ∧ ∀ x, sev r x = φ.eval x := by
  induction φ with
  | lit j c => exact absurd trivial hN
  | and φ ψ ih1 ih2 =>
    by_cases h1 : Normal φ
    · by_cases h2 : Normal ψ
      · by_cases h3 : ∀ i, isLit i φ = true → occ i ψ = 0
        · have h4 : ¬ ∀ i, isLit i ψ = true → occ i φ = 0 := fun h4 => hN ⟨h1, h2, h3, h4⟩
          push Not at h4
          obtain ⟨i, a, o⟩ := h4
          obtain ⟨c, rfl⟩ := isLit_elim a
          refine ⟨sand (res i c φ) (Sum.inr (DMFormula.lit i c)), ?_, ?_⟩
          · have := cost_sand (res i c φ) (Sum.inr (DMFormula.lit i c))
            have := cost_res i c φ
            simp only [cost, DMFormula.leaves] at *
            omega
          · intro x
            rw [sev_sand, sev_res]
            simp only [sev, DMFormula.eval]
            by_cases e : x i = c
            · rw [← e, Function.update_eq_self]
            · cases c <;> simp_all
        · push Not at h3
          obtain ⟨i, a, o⟩ := h3
          obtain ⟨c, rfl⟩ := isLit_elim a
          refine ⟨sand (Sum.inr (DMFormula.lit i c)) (res i c ψ), ?_, ?_⟩
          · have := cost_sand (Sum.inr (DMFormula.lit i c)) (res i c ψ)
            have := cost_res i c ψ
            simp only [cost, DMFormula.leaves] at *
            omega
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/PZ.lean · wm__gh_jkivilin_78ce5fa4_1
          · intro x
            rw [sev_sand, sev_res]
            simp only [sev, DMFormula.eval]
            by_cases e : x i = c
            · rw [← e, Function.update_eq_self]
            · cases c <;> simp_all
      · obtain ⟨r, hr, hx⟩ := ih2 h2
        refine ⟨sand (Sum.inr φ) r, ?_, ?_⟩
        · have := cost_sand (Sum.inr φ) r
          simp only [cost, DMFormula.leaves] at *
          omega
        · intro x; rw [sev_sand, hx]; simp [sev, DMFormula.eval]
    · obtain ⟨r, hr, hx⟩ := ih1 h1
      refine ⟨sand r (Sum.inr ψ), ?_, ?_⟩
      · have := cost_sand r (Sum.inr ψ)
        simp only [cost, DMFormula.leaves] at *
        omega
      · intro x; rw [sev_sand, hx]; simp [sev, DMFormula.eval]
  | or φ ψ ih1 ih2 =>
    by_cases h1 : Normal φ
    · by_cases h2 : Normal ψ
      · by_cases h3 : ∀ i, isLit i φ = true → occ i ψ = 0
        · have h4 : ¬ ∀ i, isLit i ψ = true → occ i φ = 0 := fun h4 => hN ⟨h1, h2, h3, h4⟩
          push Not at h4
          obtain ⟨i, a, o⟩ := h4
          obtain ⟨c, rfl⟩ := isLit_elim a
          refine ⟨sor (res i (!c) φ) (Sum.inr (DMFormula.lit i c)), ?_, ?_⟩
          · have := cost_sor (res i (!c) φ) (Sum.inr (DMFormula.lit i c))
            have := cost_res i (!c) φ
            simp only [cost, DMFormula.leaves] at *
            omega
          · intro x
            rw [sev_sor, sev_res]
            simp only [sev, DMFormula.eval]
            by_cases e : x i = !c
            · rw [← e, Function.update_eq_self]
            · cases c <;> simp_all
        · push Not at h3
          obtain ⟨i, a, o⟩ := h3
          obtain ⟨c, rfl⟩ := isLit_elim a
          refine ⟨sor (Sum.inr (DMFormula.lit i c)) (res i (!c) ψ), ?_, ?_⟩
          · have := cost_sor (Sum.inr (DMFormula.lit i c)) (res i (!c) ψ)
            have := cost_res i (!c) ψ
            simp only [cost, DMFormula.leaves] at *
            omega
          · intro x
            rw [sev_sor, sev_res]
            simp only [sev, DMFormula.eval]
            by_cases e : x i = !c
            · rw [← e, Function.update_eq_self]
            · cases c <;> simp_all
      · obtain ⟨r, hr, hx⟩ := ih2 h2
        refine ⟨sor (Sum.inr φ) r, ?_, ?_⟩
        · have := cost_sor (Sum.inr φ) r
          simp only [cost, DMFormula.leaves] at *
          omega
        · intro x; rw [sev_sor, hx]; simp [sev, DMFormula.eval]
    · obtain ⟨r, hr, hx⟩ := ih1 h1
      refine ⟨sor r (Sum.inr ψ), ?_, ?_⟩
      · have := cost_sor r (Sum.inr ψ)
        simp only [cost, DMFormula.leaves] at *
        omega
      · intro x; rw [sev_sor, hx]; simp [sev, DMFormula.eval]

/-- The measure of the hub's statement: the least leaf size, and 0 for a constant function. -/
noncomputable def Lc (g : (Fin n → Bool) → Bool) : ℕ :=
  sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x, g x = b) ∨ HasLeafSize n g s}

private theorem wm__gh_jkivilin_78ce5fa4_1 : True := trivial

theorem Lc_le_cost (g : (Fin n → Bool) → Bool) (r : Res n) (h : ∀ x, sev r x = g x) :
    Lc g ≤ cost r := by
  apply Nat.sInf_le
  rcases r with b | φ
  · left; exact ⟨rfl, b, fun x => (h x).symm⟩
  · right; exact ⟨φ, le_rfl, h⟩

theorem Lc_mem (g : (Fin n → Bool) → Bool) (r : Res n) (h : ∀ x, sev r x = g x) :
    (Lc g = 0 ∧ ∃ b : Bool, ∀ x, g x = b) ∨ HasLeafSize n g (Lc g) := by
  have hne : {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x, g x = b) ∨ HasLeafSize n g s}.Nonempty := by
    refine ⟨cost r, ?_⟩
    rcases r with b | φ
    · left; exact ⟨rfl, b, fun x => (h x).symm⟩
    · right; exact ⟨φ, le_rfl, h⟩
  exact Nat.sInf_mem hne

theorem Lc_res_le (g : (Fin n → Bool) → Bool) (r : Res n) (h : ∀ x, sev r x = g x)
    (i : Fin n) (b : Bool) : Lc (fun x => g (Function.update x i b)) ≤ Lc g := by
  rcases Lc_mem g r h with ⟨h0, c, hc⟩ | ⟨φ, hl, he⟩
  · have := Lc_le_cost (fun x => g (Function.update x i b)) (Sum.inl c) (fun x => (hc _).symm)
    simp only [cost_inl] at this
    omega
  · have := Lc_le_cost (fun x => g (Function.update x i b)) (res i b φ)
      (fun x => by rw [sev_res, he])
    have := cost_le i b φ
    omega

theorem exists_opt (g : (Fin n → Bool) → Bool) (h1 : 1 ≤ Lc g) :
    ∃ ψ : DMFormula n, (∀ x, ψ.eval x = g x) ∧ ψ.leaves = Lc g := by
  have hne := Nat.nonempty_of_pos_sInf (s := {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x, g x = b) ∨
    HasLeafSize n g s}) h1
  rcases Nat.sInf_mem hne with ⟨h0, _⟩ | ⟨ψ, hl, he⟩
  · exfalso; change Lc g = 0 at h0; omega
  · refine ⟨ψ, he, le_antisymm hl ?_⟩
    exact Lc_le_cost g (Sum.inr ψ) he

/-- The leaf size, with the functions of leaf size at most 1 counted as 0. -/
noncomputable def T (g : (Fin n → Bool) → Bool) : ℕ := if Lc g ≤ 1 then 0 else Lc g

/-- The function `f` after the restriction `ρ`. -/
def rf (f : (Fin n → Bool) → Bool) (ρ : Fin n → Option Bool) : (Fin n → Bool) → Bool :=
  fun x => f (fun j => (ρ j).getD (x j))

def rs (ρ : Fin n → Option Bool) : DMFormula n → Res n
  | DMFormula.lit j c =>
    match ρ j with
    | none => Sum.inr (DMFormula.lit j c)
    | some b => Sum.inl (if c then b else !b)
  | DMFormula.and φ ψ => sand (rs ρ φ) (rs ρ ψ)
  | DMFormula.or φ ψ => sor (rs ρ φ) (rs ρ ψ)

theorem sev_rs (ρ : Fin n → Option Bool) (φ : DMFormula n) (x : Fin n → Bool) :
    sev (rs ρ φ) x = rf φ.eval ρ x := by
  induction φ with
  | lit j c =>
    unfold rf
    cases h : ρ j <;> simp [rs, sev, DMFormula.eval, h]
  | and φ ψ ih1 ih2 => simp [rs, sev_sand, ih1, ih2, DMFormula.eval, rf]  at *
  | or φ ψ ih1 ih2 => simp [rs, sev_sor, ih1, ih2, DMFormula.eval, rf]  at *

theorem rf_update (f : (Fin n → Bool) → Bool) (ρ : Fin n → Option Bool) (i : Fin n) (b : Bool)
    (h : ρ i = none) :
    rf f (Function.update ρ i (some b)) = fun x => rf f ρ (Function.update x i b) := by
  funext x
  unfold rf
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp [h]
  · simp [Function.update_of_ne e]

theorem rf_indep (f : (Fin n → Bool) → Bool) (ρ : Fin n → Option Bool) (j : Fin n) (c b : Bool)
    (h : ρ j = some c) (x : Fin n → Bool) : rf f ρ (Function.update x j b) = rf f ρ x := by
  unfold rf
  congr 1
  funext k
  by_cases e : k = j
  · subst e; simp [h]
  · simp [Function.update_of_ne e]

/-- The number of inputs that the restriction leaves free. -/
def st (ρ : Fin n → Option Bool) : ℕ := (Finset.univ.filter (fun i => ρ i = none)).card

theorem st_le (ρ : Fin n → Option Bool) : st ρ ≤ n := by
  have := Finset.card_le_univ (Finset.univ.filter (fun i => ρ i = none))
  simpa [st] using this

/-- One step: fix one more free input, in all ways. -/
theorem step (φ : DMFormula n) (ρ : Fin n → Option Bool) :
    ∑ i : Fin n, (if ρ i = none then T (rf φ.eval (Function.update ρ i (some false)))
        + T (rf φ.eval (Function.update ρ i (some true))) else 0) + 3 * T (rf φ.eval ρ)
      ≤ 2 * st ρ * T (rf φ.eval ρ) := by
  have hrep : ∀ x, sev (rs ρ φ) x = rf φ.eval ρ x := sev_rs ρ φ
  have mono : ∀ i b, ρ i = none →
      Lc (rf φ.eval (Function.update ρ i (some b))) ≤ Lc (rf φ.eval ρ) := by
    intro i b h
    rw [rf_update _ _ _ _ h]
    exact Lc_res_le _ _ hrep i b
  by_cases hL : Lc (rf φ.eval ρ) ≤ 1
  · have z : ∀ i b, ρ i = none → T (rf φ.eval (Function.update ρ i (some b))) = 0 := by
      intro i b h
      have := mono i b h
      unfold T
      simp only [ite_eq_left_iff]
      omega
    have z0 : T (rf φ.eval ρ) = 0 := by unfold T; simp [hL]
    rw [z0]
    simp only [mul_zero, add_zero, Nat.le_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : ρ i = none
    · simp [h, z i false h, z i true h]
    · simp [h]
  · have hL2 : 2 ≤ Lc (rf φ.eval ρ) := by omega
    obtain ⟨ψ, he, hl⟩ := exists_opt (rf φ.eval ρ) (by omega)
    have hT : T (rf φ.eval ρ) = ψ.leaves := by unfold T; simp [hL, hl]
    have hN : Normal ψ := by
      by_contra hN
      obtain ⟨r, hr, hx⟩ := improve ψ hN
      have := Lc_le_cost (rf φ.eval ρ) r (fun x => by rw [hx, he])
      omega
    have hocc : ∀ j, ρ j ≠ none → occ j ψ = 0 := by
      intro j hj
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hj
      by_contra ho
      have h1 := cost_res j false ψ
      have := Lc_le_cost (rf φ.eval ρ) (res j false ψ)
        (fun x => by rw [sev_res, he, rf_indep _ _ _ c _ hc])
      omega
    have hlit : ∀ i, isLit i ψ = false := by
      intro i
      by_contra h
      obtain ⟨c, rfl⟩ := isLit_elim (by simpa using h)
      simp [DMFormula.leaves] at hl
      omega
    have per : ∀ i : Fin n, (if ρ i = none then T (rf φ.eval (Function.update ρ i (some false)))
        + T (rf φ.eval (Function.update ρ i (some true))) else 0) + 3 * occ i ψ
        ≤ (if ρ i = none then 2 * ψ.leaves else 0) := by
      intro i
      by_cases h : ρ i = none
      · simp only [h, ↓reduceIte]
        have g := gain ψ hN i
        simp only [hlit i, Bool.false_eq_true, ↓reduceIte, add_zero] at g
        have b1 : ∀ b, T (rf φ.eval (Function.update ρ i (some b))) ≤ cost (res i b ψ) := by
          intro b
          have h1 : T (rf φ.eval (Function.update ρ i (some b)))
              ≤ Lc (rf φ.eval (Function.update ρ i (some b))) := by
            unfold T; split_ifs <;> omega
          have h2 := Lc_le_cost (rf φ.eval (Function.update ρ i (some b))) (res i b ψ)
            (fun x => by rw [sev_res, he, rf_update _ _ _ _ h])
          omega
        have := b1 false
        have := b1 true
        omega
      · simp [h, hocc i h]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => per i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_occ] at hs
    have hc : ∑ i : Fin n, (if ρ i = none then 2 * ψ.leaves else 0) = st ρ * (2 * ψ.leaves) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, st]
    rw [hc] at hs
    rw [hT]
    nlinarith [hs]

/-- The weight of a restriction in which each input is left free with probability `p`. -/
noncomputable def W (p : ℝ) (ρ : Fin n → Option Bool) : ℝ :=
  p ^ st ρ * ((1 - p) / 2) ^ (n - st ρ)

theorem st_update (ρ : Fin n → Option Bool) (i : Fin n) (b : Bool) (h : ρ i = none) :
    st (Function.update ρ i (some b)) + 1 = st ρ := by
  unfold st
  have e : (Finset.univ.filter (fun j => Function.update ρ i (some b) j = none))
      = (Finset.univ.filter (fun j => ρ j = none)).erase i := by
    ext j
    by_cases c : j = i
    · subst c; simp
    · simp [c]
  rw [e, Finset.card_erase_of_mem (by simp [h])]
  have : 0 < (Finset.univ.filter (fun j => ρ j = none)).card :=
    Finset.card_pos.mpr ⟨i, by simp [h]⟩
  omega

theorem W_update (p : ℝ) (ρ : Fin n → Option Bool) (i : Fin n) (b : Bool) (h : ρ i = none) :
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/PZ.lean · wm__gh_jkivilin_78ce5fa4_2
    W p ρ * ((1 - p) / 2) = p * W p (Function.update ρ i (some b)) := by
  have e := st_update ρ i b h
  have l := st_le ρ
  unfold W
  rw [← e]
  obtain ⟨k, hk⟩ : ∃ k, n = st (Function.update ρ i (some b)) + 1 + k := ⟨n - st ρ, by omega⟩
  have a1 : n - (st (Function.update ρ i (some b)) + 1) = k := by omega
  have a2 : n - st (Function.update ρ i (some b)) = k + 1 := by omega
  rw [a1, a2]
  ring

private theorem wm__gh_jkivilin_78ce5fa4_2 : True := trivial

theorem reindex (i : Fin n) (F : (Fin n → Option Bool) → ℝ) :
    ∑ ρ : Fin n → Option Bool, (if ρ i = none then F (Function.update ρ i (some false))
        + F (Function.update ρ i (some true)) else 0)
      = ∑ ρ : Fin n → Option Bool, (if ρ i = none then 0 else F ρ) := by
  have l : ∑ ρ : Fin n → Option Bool, (if ρ i = none then F (Function.update ρ i (some false))
        + F (Function.update ρ i (some true)) else 0)
      = ∑ x ∈ (Finset.univ.filter (fun ρ : Fin n → Option Bool => ρ i = none)) ×ˢ
          (Finset.univ : Finset Bool), F (Function.update x.1 i (some x.2)) := by
    rw [Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    by_cases h : ρ i = none
    · simp [h, add_comm]
    · simp [h]
  have r : ∑ ρ : Fin n → Option Bool, (if ρ i = none then 0 else F ρ)
      = ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin n → Option Bool => ¬ ρ i = none), F ρ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    by_cases h : ρ i = none
    · simp [h]
    · simp [h]
  rw [l, r]
  refine Finset.sum_nbij' (fun x => Function.update x.1 i (some x.2))
    (fun ρ => (Function.update ρ i none, (ρ i).getD false)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp
  · intro ρ hρ; simp
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx
    refine Prod.ext ?_ ?_
    · funext j
      by_cases c : j = i
      · subst c; simp [hx]
      · simp [Function.update_of_ne c]
    · simp
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hρ
    funext j
    by_cases c : j = i
    · subst c; simp [hb]
    · simp [Function.update_of_ne c]
  · intro x hx; rfl

/-- The expected value of `T` after a random restriction. -/
noncomputable def Hf (φ : DMFormula n) (p : ℝ) : ℝ :=
  ∑ ρ : Fin n → Option Bool, W p ρ * (T (rf φ.eval ρ) : ℝ)

theorem W_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Fin n → Option Bool) : 0 ≤ W p ρ := by
  unfold W
  have : 0 ≤ (1 - p) / 2 := by linarith
  positivity

theorem key (φ : DMFormula n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    3 / 2 * (1 - p) * Hf φ p
      ≤ ∑ ρ : Fin n → Option Bool, W p ρ * ((st ρ : ℝ) - n * p) * (T (rf φ.eval ρ) : ℝ) := by
  set G : (Fin n → Option Bool) → ℝ := fun ρ => W p ρ * (T (rf φ.eval ρ) : ℝ) with hG
  set a : (Fin n → Option Bool) → Fin n → ℝ := fun ρ i =>
    if ρ i = none then (T (rf φ.eval (Function.update ρ i (some false))) : ℝ)
      + (T (rf φ.eval (Function.update ρ i (some true))) : ℝ) else 0 with ha
  have A : ∀ ρ, W p ρ * (∑ i, a ρ i) + 3 * G ρ ≤ 2 * (st ρ : ℝ) * G ρ := by
    intro ρ
    have c : (∑ i, a ρ i) + 3 * (T (rf φ.eval ρ) : ℝ) ≤ 2 * (st ρ : ℝ) * (T (rf φ.eval ρ) : ℝ) := by
      have := step φ ρ
      have h2 : ((∑ i : Fin n, (if ρ i = none then T (rf φ.eval (Function.update ρ i (some false)))
        + T (rf φ.eval (Function.update ρ i (some true))) else 0) + 3 * T (rf φ.eval ρ) : ℕ) : ℝ)
        ≤ ((2 * st ρ * T (rf φ.eval ρ) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      simpa [ha] using h2
    have := mul_le_mul_of_nonneg_left c (W_nonneg p hp0 hp1 ρ)
    simp only [hG]
    linarith
  have B : (1 - p) / 2 * ∑ ρ, W p ρ * (∑ i, a ρ i) = p * ∑ ρ, ((n : ℝ) - st ρ) * G ρ := by
    calc (1 - p) / 2 * ∑ ρ, W p ρ * (∑ i, a ρ i)
        = ∑ i, ∑ ρ, (1 - p) / 2 * (W p ρ * a ρ i) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i, ∑ ρ : Fin n → Option Bool, (if ρ i = none then
            p * G (Function.update ρ i (some false)) + p * G (Function.update ρ i (some true))
            else 0) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ρ _ => ?_))
          by_cases h : ρ i = none
          · simp only [ha, hG, h, ↓reduceIte]
            linear_combination
              (T (rf φ.eval (Function.update ρ i (some false))) : ℝ) * W_update p ρ i false h
              + (T (rf φ.eval (Function.update ρ i (some true))) : ℝ) * W_update p ρ i true h
          · simp [ha, h]
      _ = ∑ i, ∑ ρ : Fin n → Option Bool, (if ρ i = none then 0 else p * G ρ) :=
          Finset.sum_congr rfl (fun i _ => reindex i (fun ρ => p * G ρ))
      _ = ∑ ρ : Fin n → Option Bool, ∑ i, (if ρ i = none then 0 else p * G ρ) := Finset.sum_comm
      _ = p * ∑ ρ, ((n : ℝ) - st ρ) * G ρ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          have : ∀ i, (if ρ i = none then 0 else p * G ρ)
              = p * G ρ - (if ρ i = none then p * G ρ else 0) := by
            intro i; split_ifs <;> ring
          simp_rw [this]
          rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const]
          simp [st]
          ring
  have As := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => A ρ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at As
  have hq : 0 ≤ (1 - p) / 2 := by linarith
  have Am := mul_le_mul_of_nonneg_left As hq
  rw [mul_add, B] at Am
  have e1 : ∑ ρ, ((n : ℝ) - st ρ) * G ρ = n * ∑ ρ, G ρ - ∑ ρ, (st ρ : ℝ) * G ρ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ρ _ => by ring)
  have e2 : ∑ ρ : Fin n → Option Bool, W p ρ * ((st ρ : ℝ) - n * p) * (T (rf φ.eval ρ) : ℝ)
      = ∑ ρ, (st ρ : ℝ) * G ρ - n * p * ∑ ρ, G ρ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ρ _ => by simp only [hG]; ring)
  have e3 : ∑ ρ, 2 * (st ρ : ℝ) * G ρ = 2 * ∑ ρ, (st ρ : ℝ) * G ρ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ρ _ => by ring)
  have e4 : Hf φ p = ∑ ρ, G ρ := rfl
  rw [e1, e3] at Am
  rw [e2, e4]
  linarith

/-- The derivative of the weight in `p`. -/
noncomputable def Dw (p : ℝ) (ρ : Fin n → Option Bool) : ℝ :=
  (st ρ : ℝ) * p ^ (st ρ - 1) * ((1 - p) / 2) ^ (n - st ρ)
    + p ^ st ρ * (((n - st ρ : ℕ) : ℝ) * ((1 - p) / 2) ^ (n - st ρ - 1) * (-1 / 2))

theorem hasDeriv_W (ρ : Fin n → Option Bool) (p : ℝ) :
    HasDerivAt (fun y : ℝ => W y ρ) (Dw p ρ) p := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ st ρ) ((st ρ : ℝ) * p ^ (st ρ - 1)) p :=
    hasDerivAt_pow (st ρ) p
  have h3 : HasDerivAt (fun y : ℝ => (1 - y) / 2) (-1 / 2) p := by
    have := ((hasDerivAt_id p).const_sub 1).div_const 2
    simpa using this
  have h2 := h3.pow (n - st ρ)
  exact h1.mul h2

theorem Dw_mul (ρ : Fin n → Option Bool) (p : ℝ) :
    p * (1 - p) * Dw p ρ = W p ρ * ((st ρ : ℝ) - n * p) := by
  have l := st_le ρ
  unfold Dw W
  obtain ⟨m, hm⟩ : ∃ m, n = st ρ + m := ⟨n - st ρ, by omega⟩
  have a1 : n - st ρ = m := by omega
  have a2 : (n : ℝ) = (st ρ : ℝ) + m := by exact_mod_cast hm
  rw [a1, a2]
  generalize st ρ = s
  cases s <;> cases m <;> simp [pow_succ] <;> ring

theorem Hf_le (φ : DMFormula n) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Hf φ p ≤ p ^ (3 / 2 : ℝ) * Hf φ 1 := by
  set h : ℝ → ℝ := fun x => Hf φ x * x ^ (-(3 / 2) : ℝ) with hh
  have hcH : Continuous (Hf φ) := by
    unfold Hf W
    fun_prop
  have hder : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h
      ((∑ ρ : Fin n → Option Bool, Dw x ρ * (T (rf φ.eval ρ) : ℝ)) * x ^ (-(3 / 2) : ℝ)
        + Hf φ x * (-(3 / 2) * x ^ (-(3 / 2) - 1 : ℝ))) x := by
    intro x hx
    have hH : HasDerivAt (Hf φ) (∑ ρ : Fin n → Option Bool, Dw x ρ * (T (rf φ.eval ρ) : ℝ)) x := by
      have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n → Option Bool)))
        (A := fun ρ y => W y ρ * (T (rf φ.eval ρ) : ℝ))
        (A' := fun ρ => Dw x ρ * (T (rf φ.eval ρ) : ℝ)) (x := x)
        (fun ρ _ => (hasDeriv_W ρ x).mul_const _)
      exact this
    have hr : HasDerivAt (fun y : ℝ => y ^ (-(3 / 2) : ℝ)) (-(3 / 2) * x ^ (-(3 / 2) - 1 : ℝ)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
    exact hH.mul hr
  have mono : MonotoneOn h (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hcH.continuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl hx.1.ne'))).continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hder x hx).deriv]
      have e := Real.rpow_add_one hx.1.ne' (-(3 / 2) - 1)
      have e' : x ^ (-(3 / 2) : ℝ) = x ^ (-(3 / 2) - 1 : ℝ) * x := by
        rw [← e]; congr 1; ring
      have rpos : 0 < x ^ (-(3 / 2) - 1 : ℝ) := Real.rpow_pos_of_pos hx.1 _
      have k := key φ x hx.1.le hx.2.le
      have d : x * (1 - x) * ∑ ρ : Fin n → Option Bool, Dw x ρ * (T (rf φ.eval ρ) : ℝ)
          = ∑ ρ : Fin n → Option Bool, W x ρ * ((st ρ : ℝ) - n * x) * (T (rf φ.eval ρ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        rw [← Dw_mul]; ring
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have q : 0 ≤ x * (∑ ρ : Fin n → Option Bool, Dw x ρ * (T (rf φ.eval ρ) : ℝ))
          - 3 / 2 * Hf φ x := by
        have : 0 ≤ (1 - x) * (x * (∑ ρ : Fin n → Option Bool, Dw x ρ * (T (rf φ.eval ρ) : ℝ))
          - 3 / 2 * Hf φ x) := by linarith
        exact (mul_nonneg_iff_of_pos_left h1x).mp this
      rw [e']
      have := mul_nonneg rpos.le q
      linarith
  have hm := mono ⟨hp0, hp1⟩ ⟨zero_lt_one, le_rfl⟩ hp1
  simp only [hh, Real.one_rpow, mul_one] at hm
  have pp : 0 < p ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have e : p ^ (-(3 / 2) : ℝ) * p ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hp0]; norm_num
  have := mul_le_mul_of_nonneg_left hm pp.le
  calc Hf φ p = p ^ (3 / 2 : ℝ) * (Hf φ p * p ^ (-(3 / 2) : ℝ)) := by
        rw [mul_comm (Hf φ p), ← mul_assoc, mul_comm (p ^ (3 / 2 : ℝ)), e, one_mul]
    _ ≤ p ^ (3 / 2 : ℝ) * Hf φ 1 := this

theorem Hf_one (φ : DMFormula n) : Hf φ 1 ≤ (φ.leaves : ℝ) := by
  unfold Hf
  rw [Finset.sum_eq_single (fun _ => none)]
  · have s : st (fun _ : Fin n => (none : Option Bool)) = n := by simp [st]
    have w : W 1 (fun _ : Fin n => (none : Option Bool)) = 1 := by simp [W, s]
    have r : rf φ.eval (fun _ => none) = φ.eval := by funext x; simp [rf]
    rw [w, r, one_mul]
    have h1 : T φ.eval ≤ Lc φ.eval := by unfold T; split_ifs <;> omega
    have h2 := Lc_le_cost φ.eval (Sum.inr φ) (fun x => rfl)
    exact_mod_cast le_trans h1 h2
  · intro ρ _ hρ
    have l := st_le ρ
    have : st ρ ≠ n := by
      intro e
      apply hρ
      have u := Finset.eq_univ_of_card _ (by simpa [st] using e :
        (Finset.univ.filter (fun i => ρ i = none)).card = Fintype.card (Fin n))
      funext j
      have : j ∈ Finset.univ.filter (fun i => ρ i = none) := by rw [u]; exact Finset.mem_univ j
      simpa using this
    have : n - st ρ ≠ 0 := by omega
    simp [W, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem prodW (p : ℝ) (ρ : Fin n → Option Bool) :
    (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) = W p ρ := by
  have m : ∀ o : Option Bool, (match o with | none => p | some _ => (1 - p) / 2)
      = if o = none then p else (1 - p) / 2 := by
    intro o; cases o <;> simp
  simp_rw [m]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp [W, st]

theorem sumW (p : ℝ) : ∑ ρ : Fin n → Option Bool, W p ρ = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Option Bool)))
    (fun _ o => match o with | none => p | some _ => (1 - p) / 2)
  rw [Fintype.piFinset_univ] at this
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/PZ.lean · wm__gh_jkivilin_78ce5fa4_3
  simp_rw [prodW] at this
  rw [← this]
  have s : ∑ o : Option Bool, (match o with | none => p | some _ => (1 - p) / 2) = 1 := by
    rw [Fintype.sum_option, Fintype.sum_bool]; ring
  simp [s]

/-- Subbotovskaya's shrinkage with exponent 3/2 and constant 1, in the hub's form. -/
theorem subbotovskaya : ∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n) (p : ℝ), 0 < p → p ≤ 1 → ∑ ρ : Fin n → Option Bool, (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ) ≤ (1 : ℝ) * (p ^ (3 / 2 : ℝ) * (φ.leaves : ℝ) + 1) := by
  intro n φ p hp0 hp1
  have c1 : ∀ ρ : Fin n → Option Bool,
      (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ)
        ≤ W p ρ * (T (rf φ.eval ρ) : ℝ) + W p ρ := by
    intro ρ
    rw [prodW]
    change W p ρ * ((Lc (rf φ.eval ρ) : ℕ) : ℝ) ≤ _
    have h : (Lc (rf φ.eval ρ) : ℝ) ≤ (T (rf φ.eval ρ) : ℝ) + 1 := by
      have : Lc (rf φ.eval ρ) ≤ T (rf φ.eval ρ) + 1 := by unfold T; split_ifs <;> omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_left h (W_nonneg p hp0.le hp1 ρ)
    linarith
  have c2 := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => c1 ρ)
  rw [Finset.sum_add_distrib, sumW] at c2
  have c3 := Hf_le φ p hp0 hp1
  have c4 := Hf_one φ
  have pp : 0 ≤ p ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hp0 _).le
  have c5 := mul_le_mul_of_nonneg_left c4 pp
  have c6 : Hf φ p = ∑ ρ : Fin n → Option Bool, W p ρ * (T (rf φ.eval ρ) : ℝ) := rfl
  linarith

/-! ## The weight of Paterson and Zwick: 7 for a leaf, 1 more for a twig -/

def isL : DMFormula n → Bool
  | DMFormula.lit _ _ => true
  | _ => false

/-- Seven times the leaves plus the number of twigs (nodes whose two children are leaves). -/
def wt : DMFormula n → ℕ
  | DMFormula.lit _ _ => 7
  | DMFormula.and a b => wt a + wt b + (isL a && isL b).toNat
  | DMFormula.or a b => wt a + wt b + (isL a && isL b).toNat

private theorem wm__gh_jkivilin_78ce5fa4_3 : True := trivial

theorem isL_and (a b : DMFormula n) : isL (DMFormula.and a b) = false := rfl
theorem isL_or (a b : DMFormula n) : isL (DMFormula.or a b) = false := rfl
theorem isL_lit (j : Fin n) (d : Bool) : isL (DMFormula.lit j d) = true := rfl

def wR : Res n → ℕ
  | Sum.inl _ => 0
  | Sum.inr φ => wt φ

def isLR : Res n → Bool
  | Sum.inl _ => false
  | Sum.inr φ => isL φ

theorem wt_lit_of_isL {φ : DMFormula n} (h : isL φ = true) : wt φ = 7 := by
  cases φ with
  | lit i b => rfl
  | and a b => simp [isL] at h
  | or a b => simp [isL] at h

theorem wt_ge (φ : DMFormula n) : 7 * φ.leaves ≤ wt φ := by
  induction φ with
  | lit i b => simp [wt, DMFormula.leaves]
  | and a b ih1 ih2 => simp only [wt, DMFormula.leaves]; omega
  | or a b ih1 ih2 => simp only [wt, DMFormula.leaves]; omega

theorem wt_nonlit (φ : DMFormula n) (h : isL φ = false) : 7 * φ.leaves + 1 ≤ wt φ := by
  induction φ with
  | lit i b => simp [isL] at h
  | and a b ih1 ih2 =>
    have ha := wt_ge a; have hb := wt_ge b
    simp only [wt, DMFormula.leaves]
    cases ea : isL a <;> cases eb : isL b
    · have := ih1 ea; simp; omega
    · have := ih1 ea; simp; omega
    · have := ih2 eb; simp; omega
    · simp; omega
  | or a b ih1 ih2 =>
    have ha := wt_ge a; have hb := wt_ge b
    simp only [wt, DMFormula.leaves]
    cases ea : isL a <;> cases eb : isL b
    · have := ih1 ea; simp; omega
    · have := ih1 ea; simp; omega
    · have := ih2 eb; simp; omega
    · simp; omega

theorem toNat_le_one (q : Bool) : q.toNat ≤ 1 := by cases q <;> simp

theorem wt_le (φ : DMFormula n) : wt φ + 1 ≤ 8 * φ.leaves := by
  induction φ with
  | lit i b => simp [wt, DMFormula.leaves]
  | and a b ih1 ih2 =>
    have := toNat_le_one (isL a && isL b)
    simp only [wt, DMFormula.leaves]; omega
  | or a b ih1 ih2 =>
    have := toNat_le_one (isL a && isL b)
    simp only [wt, DMFormula.leaves]; omega

theorem isL_of_wt {φ : DMFormula n} (h : wt φ ≤ 14) : isL φ = true := by
  by_contra hc
  have h1 := wt_nonlit φ (by simpa using hc)
  cases φ with
  | lit i b => simp [isL] at hc
  | and a b => have := leaves_pos a; have := leaves_pos b; simp only [DMFormula.leaves] at h1; omega
  | or a b => have := leaves_pos a; have := leaves_pos b; simp only [DMFormula.leaves] at h1; omega

theorem occ_le_leaves (i : Fin n) (φ : DMFormula n) : occ i φ ≤ φ.leaves := by
  induction φ with
  | lit j c => simp only [occ, DMFormula.leaves]; split_ifs <;> omega
  | and a b ih1 ih2 => simp only [occ, DMFormula.leaves]; omega
  | or a b ih1 ih2 => simp only [occ, DMFormula.leaves]; omega

theorem eval_indep (i : Fin n) (φ : DMFormula n) (h : occ i φ = 0) (x : Fin n → Bool) (b : Bool) :
    φ.eval (Function.update x i b) = φ.eval x := by
  induction φ with
  | lit j c =>
    have hj : j ≠ i := by
      intro e; simp [occ, e] at h
    simp [DMFormula.eval, Function.update_of_ne hj]
  | and a b ih1 ih2 =>
    simp only [occ] at h
    simp [DMFormula.eval, ih1 (by omega), ih2 (by omega)]
  | or a b ih1 ih2 =>
    simp only [occ] at h
    simp [DMFormula.eval, ih1 (by omega), ih2 (by omega)]

set_option linter.unusedSimpArgs false in
theorem sand_w (ra rb : Res n) (La Lb : Bool) (wa wb oa ob : ℕ)
    (h1 : wR ra + (isLR ra && !La).toNat + 7 * oa ≤ wa)
    (h2 : wR rb + (isLR rb && !Lb).toNat + 7 * ob ≤ wb)
    (na : La = false → 7 * oa + 1 ≤ wa) (nb : Lb = false → 7 * ob + 1 ≤ wb) :
    wR (sand ra rb) + (isLR (sand ra rb)).toNat + 7 * (oa + ob)
      ≤ wa + wb + (La && Lb).toNat := by
  rcases ra with (_ | _) | a' <;> rcases rb with (_ | _) | b'
  · cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and] at h1 h2 na nb ⊢ <;> omega
  · cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and] at h1 h2 na nb ⊢ <;> omega
  · cases eb : isL b' <;> cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and, eb] at h1 h2 na nb ⊢ <;> omega
  · cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and] at h1 h2 na nb ⊢ <;> omega
  · cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and] at h1 h2 na nb ⊢ <;> omega
  · cases eb : isL b' <;> cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and, eb] at h1 h2 na nb ⊢ <;> omega
  · cases ea : isL a' <;> cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and, ea] at h1 h2 na nb ⊢ <;> omega
  · cases ea : isL a' <;> cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and, ea] at h1 h2 na nb ⊢ <;> omega
  · cases ea : isL a' <;> cases eb : isL b' <;> cases La <;> cases Lb <;> simp [sand, wR, isLR, wt, isL_and, ea, eb] at h1 h2 na nb ⊢ <;> omega

set_option linter.unusedSimpArgs false in
theorem sor_w (ra rb : Res n) (La Lb : Bool) (wa wb oa ob : ℕ)
    (h1 : wR ra + (isLR ra && !La).toNat + 7 * oa ≤ wa)
    (h2 : wR rb + (isLR rb && !Lb).toNat + 7 * ob ≤ wb)
    (na : La = false → 7 * oa + 1 ≤ wa) (nb : Lb = false → 7 * ob + 1 ≤ wb) :
    wR (sor ra rb) + (isLR (sor ra rb)).toNat + 7 * (oa + ob)
      ≤ wa + wb + (La && Lb).toNat := by
  rcases ra with (_ | _) | a' <;> rcases rb with (_ | _) | b'
  · cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or] at h1 h2 na nb ⊢ <;> omega
  · cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or] at h1 h2 na nb ⊢ <;> omega
  · cases eb : isL b' <;> cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or, eb] at h1 h2 na nb ⊢ <;> omega
  · cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or] at h1 h2 na nb ⊢ <;> omega
  · cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or] at h1 h2 na nb ⊢ <;> omega
  · cases eb : isL b' <;> cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or, eb] at h1 h2 na nb ⊢ <;> omega
  · cases ea : isL a' <;> cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or, ea] at h1 h2 na nb ⊢ <;> omega
  · cases ea : isL a' <;> cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or, ea] at h1 h2 na nb ⊢ <;> omega
  · cases ea : isL a' <;> cases eb : isL b' <;> cases La <;> cases Lb <;> simp [sor, wR, isLR, wt, isL_or, ea, eb] at h1 h2 na nb ⊢ <;> omega

/-- Fixing an input lowers the weight by at least 7 for each leaf that reads it; and if the
result is a single leaf while the formula was not, by one more. -/
theorem wres (i : Fin n) (c : Bool) (φ : DMFormula n) :
    wR (res i c φ) + (isLR (res i c φ) && !isL φ).toNat + 7 * occ i φ ≤ wt φ := by
  induction φ with
  | lit j d =>
    by_cases h : j = i
    · simp [res, wR, isLR, occ, h, wt]
    · simp [res, wR, isLR, occ, h, wt, isL]
  | and a b ih1 ih2 =>
    have na : isL a = false → 7 * occ i a + 1 ≤ wt a := fun h => by
      have := wt_nonlit a h; have := occ_le_leaves i a; omega
    have nb : isL b = false → 7 * occ i b + 1 ≤ wt b := fun h => by
      have := wt_nonlit b h; have := occ_le_leaves i b; omega
    have := sand_w _ _ _ _ _ _ _ _ ih1 ih2 na nb
    simpa only [res, occ, wt, isL_and, Bool.not_false, Bool.and_true] using this
  | or a b ih1 ih2 =>
    have na : isL a = false → 7 * occ i a + 1 ≤ wt a := fun h => by
      have := wt_nonlit a h; have := occ_le_leaves i a; omega
    have nb : isL b = false → 7 * occ i b + 1 ≤ wt b := fun h => by
      have := wt_nonlit b h; have := occ_le_leaves i b; omega
    have := sor_w _ _ _ _ _ _ _ _ ih1 ih2 na nb
    simpa only [res, occ, wt, isL_or, Bool.not_false, Bool.and_true] using this

/-! ## The weight of a function -/

/-- The least weight of a formula for `g`, and 0 for a constant function. -/
noncomputable def Om (g : (Fin n → Bool) → Bool) : ℕ :=
  sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x, g x = b) ∨
    ∃ φ : DMFormula n, wt φ ≤ s ∧ ∀ x, φ.eval x = g x}

/-- `g` is a constant or is computed by a formula. -/
def Rep (g : (Fin n → Bool) → Bool) : Prop := ∃ r : Res n, ∀ x, sev r x = g x

theorem Om_le (g : (Fin n → Bool) → Bool) (r : Res n) (h : ∀ x, sev r x = g x) : Om g ≤ wR r := by
  apply Nat.sInf_le
  rcases r with b | φ
  · left; exact ⟨rfl, b, fun x => (h x).symm⟩
  · right; exact ⟨φ, le_rfl, h⟩

theorem Om_mem (g : (Fin n → Bool) → Bool) (hr : Rep g) :
    (Om g = 0 ∧ ∃ b : Bool, ∀ x, g x = b) ∨ ∃ φ : DMFormula n, wt φ ≤ Om g ∧ ∀ x, φ.eval x = g x := by
  obtain ⟨r, h⟩ := hr
  have hne : {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x, g x = b) ∨
      ∃ φ : DMFormula n, wt φ ≤ s ∧ ∀ x, φ.eval x = g x}.Nonempty := by
    refine ⟨wR r, ?_⟩
    rcases r with b | φ
    · left; exact ⟨rfl, b, fun x => (h x).symm⟩
    · right; exact ⟨φ, le_rfl, h⟩
  exact Nat.sInf_mem hne

theorem wt_pos (φ : DMFormula n) : 7 ≤ wt φ := by
  have := wt_ge φ; have := leaves_pos φ; omega

theorem Om_opt (g : (Fin n → Bool) → Bool) (hr : Rep g) (h : 1 ≤ Om g) :
    ∃ φ : DMFormula n, (∀ x, φ.eval x = g x) ∧ wt φ = Om g := by
  rcases Om_mem g hr with ⟨h0, _⟩ | ⟨φ, hl, he⟩
  · omega
  · exact ⟨φ, he, le_antisymm hl (Om_le g (Sum.inr φ) he)⟩

theorem Om_congr (g g' : (Fin n → Bool) → Bool) (h : ∀ x, g x = g' x) : Om g = Om g' := by
  have : g = g' := funext h
  rw [this]

theorem Om_const (g : (Fin n → Bool) → Bool) (b : Bool) (h : ∀ x, g x = b) : Om g = 0 :=
  Nat.le_zero.mp (Om_le g (Sum.inl b) (fun x => (h x).symm))

theorem const_of_Om (g : (Fin n → Bool) → Bool) (hr : Rep g) (h : Om g ≤ 6) :
    ∃ b : Bool, ∀ x, g x = b := by
  rcases Om_mem g hr with ⟨_, hc⟩ | ⟨φ, hl, _⟩
  · exact hc
  · have := wt_pos φ; omega

/-- The function `g` with the input `i` fixed to `c`. -/
def rst (g : (Fin n → Bool) → Bool) (i : Fin n) (c : Bool) : (Fin n → Bool) → Bool :=
  fun x => g (Function.update x i c)

theorem Rep_rst (g : (Fin n → Bool) → Bool) (hr : Rep g) (i : Fin n) (c : Bool) : Rep (rst g i c) := by
  obtain ⟨r, h⟩ := hr
  rcases r with b | φ
  · exact ⟨Sum.inl b, fun x => h (Function.update x i c)⟩
  · exact ⟨res i c φ, fun x => by rw [sev_res]; exact h _⟩

theorem wres' (i : Fin n) (c : Bool) (φ : DMFormula n) : wR (res i c φ) + 7 * occ i φ ≤ wt φ := by
  have := wres i c φ; omega

theorem Om_rst_le (g : (Fin n → Bool) → Bool) (hr : Rep g) (i : Fin n) (c : Bool) :
    Om (rst g i c) ≤ Om g := by
  rcases Om_mem g hr with ⟨_, b, hb⟩ | ⟨φ, hl, he⟩
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/PZ.lean · wm__gh_jkivilin_78ce5fa4_4
  · rw [Om_const (rst g i c) b (fun x => hb _)]; exact Nat.zero_le _
  · have h1 := Om_le (rst g i c) (res i c φ) (fun x => by rw [sev_res]; exact he _)
    have h2 := wres' i c φ
    omega

/-- Fixing an input on which the function depends lowers the weight by at least 7. -/
theorem Om_rst_dep (g : (Fin n → Bool) → Bool) (hr : Rep g) (i : Fin n) (c : Bool)
    (hd : ∃ x b, g (Function.update x i b) ≠ g x) : Om (rst g i c) + 7 ≤ Om g := by
  obtain ⟨x, b, hx⟩ := hd
  rcases Om_mem g hr with ⟨_, b', hb⟩ | ⟨φ, hl, he⟩
  · exact absurd (by rw [hb, hb]) hx
  · have ho : occ i φ ≠ 0 := by
      intro h0
      apply hx
      rw [← he, ← he, eval_indep i φ h0]
    have h1 := Om_le (rst g i c) (res i c φ) (fun x => by rw [sev_res]; exact he _)
    have h2 := wres' i c φ
    have : 1 ≤ occ i φ := Nat.one_le_iff_ne_zero.mpr ho
    omega

private theorem wm__gh_jkivilin_78ce5fa4_4 : True := trivial

theorem Om_lit (g : (Fin n → Bool) → Bool) (hr : Rep g) (h : Om g ≤ 14) :
    (∃ b : Bool, ∀ x, g x = b) ∨ ∃ j d, ∀ x, g x = (DMFormula.lit j d).eval x := by
  rcases Om_mem g hr with ⟨_, hc⟩ | ⟨φ, hl, he⟩
  · exact Or.inl hc
  · have hL := isL_of_wt (φ := φ) (by omega)
    cases φ with
    | lit j d => exact Or.inr ⟨j, d, fun x => (he x).symm⟩
    | and a b => simp [isL] at hL
    | or a b => simp [isL] at hL

theorem lit_not_const (j : Fin n) (d b : Bool) : ¬ ∀ x, (DMFormula.lit j d).eval x = b := by
  intro h
  have h1 := h (fun _ => true)
  have h2 := h (fun _ => false)
  cases d <;> cases b <;> simp [DMFormula.eval] at h1 h2

theorem Om_lit_eq (g : (Fin n → Bool) → Bool) (j : Fin n) (d : Bool)
    (h : ∀ x, g x = (DMFormula.lit j d).eval x) : Om g = 7 := by
  have hr : Rep g := ⟨Sum.inr (DMFormula.lit j d), fun x => (h x).symm⟩
  have h1 := Om_le g (Sum.inr (DMFormula.lit j d)) (fun x => (h x).symm)
  have h2 : 7 ≤ Om g := by
    by_contra hc
    obtain ⟨b, hb⟩ := const_of_Om g hr (by omega)
    exact lit_not_const j d b (fun x => by rw [← h, hb])
  simp only [wR, wt] at h1
  omega

/-- OR when `b` is true, AND when `b` is false. -/
def bop (b u v : Bool) : Bool := if b then (u || v) else (u && v)

def bform (b : Bool) (φ ψ : DMFormula n) : DMFormula n :=
  if b then DMFormula.or φ ψ else DMFormula.and φ ψ

/-- 1 when both numbers are 7 (both functions are literals), else 0. -/
def sp (a b : ℕ) : ℕ := if a = 7 ∧ b = 7 then 1 else 0

theorem sp_cases (a b : ℕ) : (a = 7 ∧ b = 7 ∧ sp a b = 1) ∨ (¬(a = 7 ∧ b = 7) ∧ sp a b = 0) := by
  unfold sp
  by_cases h : a = 7 ∧ b = 7
  · left; exact ⟨h.1, h.2, by simp [h]⟩
  · right; exact ⟨h, by simp [h]⟩

theorem Om_bop (b : Bool) (f f1 f2 : (Fin n → Bool) → Bool) (r1 : Rep f1) (r2 : Rep f2)
    (hf : ∀ x, f x = bop b (f1 x) (f2 x)) : Om f ≤ Om f1 + Om f2 + sp (Om f1) (Om f2) := by
  rcases Om_mem f1 r1 with ⟨_, b1, hb1⟩ | ⟨φ1, hl1, he1⟩
  · by_cases e : b1 = b
    · rw [Om_const f b (fun x => by rw [hf, hb1, e]; cases b <;> simp [bop])]
      exact Nat.zero_le _
    · rw [Om_congr f f2 (fun x => by rw [hf, hb1]; cases b <;> cases b1 <;> simp_all [bop])]
      omega
  · rcases Om_mem f2 r2 with ⟨_, b2, hb2⟩ | ⟨φ2, hl2, he2⟩
    · by_cases e : b2 = b
      · rw [Om_const f b (fun x => by rw [hf, hb2, e]; cases b <;> simp [bop])]
        exact Nat.zero_le _
      · rw [Om_congr f f1 (fun x => by rw [hf, hb2]; cases b <;> cases b2 <;> simp_all [bop])]
        omega
    · have h := Om_le f (Sum.inr (bform b φ1 φ2)) (fun x => by
        rw [hf, ← he1, ← he2]; cases b <;> simp [bform, bop, sev, DMFormula.eval])
      have hw : wR (Sum.inr (bform b φ1 φ2) : Res n) = wt φ1 + wt φ2 + (isL φ1 && isL φ2).toNat := by
        cases b <;> simp [bform, wR, wt]
      rw [hw] at h
      have g1 := Om_le f1 (Sum.inr φ1) he1
      have g2 := Om_le f2 (Sum.inr φ2) he2
      simp only [wR] at g1 g2
      rcases sp_cases (Om f1) (Om f2) with ⟨s1, s2, s3⟩ | ⟨s1, s3⟩
      · have := toNat_le_one (isL φ1 && isL φ2); omega
      · have : (isL φ1 && isL φ2).toNat = 0 := by
          cases e1 : isL φ1 <;> cases e2 : isL φ2 <;> simp
          have := wt_lit_of_isL e1; have := wt_lit_of_isL e2
          exact s1 ⟨by omega, by omega⟩
        omega

/-! ## The inequality of Paterson and Zwick, with twig weight 1/7 and exponent 23/15 -/

/-- The sum of the weights of the 2n functions obtained by fixing one input. -/
noncomputable def Sg (g : (Fin n → Bool) → Bool) : ℕ := ∑ i : Fin n, ∑ c : Bool, Om (rst g i c)

theorem bop_comm (b u v : Bool) : bop b u v = bop b v u := by
  cases b <;> cases u <;> cases v <;> rfl

theorem bop_kill (b v : Bool) : bop b b v = b := by cases b <;> cases v <;> rfl

theorem bop_neut (b v : Bool) : bop b (!b) v = v := by cases b <;> cases v <;> rfl

/-- The value of the input that makes the literal equal to `b`. -/
def ckill (b d : Bool) : Bool := if d then b else !b

theorem lit_kill (j : Fin n) (d b : Bool) (x : Fin n → Bool) :
    (DMFormula.lit j d).eval (Function.update x j (ckill b d)) = b := by
  cases d <;> cases b <;> simp [DMFormula.eval, ckill]

theorem lit_neut (j : Fin n) (d b : Bool) (x : Fin n → Bool) :
    (DMFormula.lit j d).eval (Function.update x j (!ckill b d)) = !b := by
  cases d <;> cases b <;> simp [DMFormula.eval, ckill]

theorem lit_other (j i : Fin n) (d c : Bool) (x : Fin n → Bool) (h : j ≠ i) :
    (DMFormula.lit j d).eval (Function.update x i c) = (DMFormula.lit j d).eval x := by
  simp [DMFormula.eval, Function.update_of_ne h]

theorem Om_unary (g : (Fin n → Bool) → Bool) (j : Fin n) (h : Bool → Bool)
    (hg : ∀ x, g x = h (x j)) : Om g ≤ 7 := by
  cases ht : h true <;> cases hf : h false
  · rw [Om_const g false (fun x => by rw [hg]; cases e : x j <;> simp [ht, hf])]; omega
  · have := Om_le g (Sum.inr (DMFormula.lit j false)) (fun x => by
      rw [hg]; cases e : x j <;> simp [sev, DMFormula.eval, e, ht, hf])
    simpa [wR, wt] using this
  · have := Om_le g (Sum.inr (DMFormula.lit j true)) (fun x => by
      rw [hg]; cases e : x j <;> simp [sev, DMFormula.eval, e, ht, hf])
    simpa [wR, wt] using this
  · rw [Om_const g true (fun x => by rw [hg]; cases e : x j <;> simp [ht, hf])]; omega

theorem sum_bool_kill (F : Bool → ℕ) (ck : Bool) (m : ℕ) (h0 : F ck = 0) (h1 : F (!ck) ≤ m) :
    ∑ c : Bool, F c ≤ m := by
  rw [Fintype.sum_bool]
  cases ck <;> simp at h0 h1 <;> omega

theorem lit_of_Om7 (f : (Fin n → Bool) → Bool) (r : Rep f) (h : Om f = 7) :
    ∃ j d, ∀ x, f x = (DMFormula.lit j d).eval x := by
  rcases Om_lit f r (by omega) with ⟨b, hb⟩ | h'
  · have := Om_const f b hb; omega
  · exact h'

/-- The twig: an AND or OR of two literals. -/
theorem caseTwig (b : Bool) (g f1 f2 : (Fin n → Bool) → Bool) (rg : Rep g) (r1 : Rep f1)
    (r2 : Rep f2) (hg : ∀ x, g x = bop b (f1 x) (f2 x)) (h1 : Om f1 = 7) (h2 : Om f2 = 7)
    (hO : Om g = 15) : 15 * Sg g + 46 * Om g ≤ 30 * n * Om g := by
  obtain ⟨j1, d1, hl1⟩ := lit_of_Om7 f1 r1 h1
  obtain ⟨j2, d2, hl2⟩ := lit_of_Om7 f2 r2 h2
  have hne : j1 ≠ j2 := by
    intro e
    subst e
    have := Om_unary g j1 (fun v => bop b (if d1 then v else !v) (if d2 then v else !v))
      (fun x => by rw [hg, hl1, hl2]; simp [DMFormula.eval])
    omega
  have hT : ∀ i, ∑ c : Bool, Om (rst g i c) ≤ 30 := by
    intro i
    rw [Fintype.sum_bool]
    have := Om_rst_le g rg i true
    have := Om_rst_le g rg i false
    omega
  have hT1 : ∑ c : Bool, Om (rst g j1 c) ≤ 7 := by
    refine sum_bool_kill _ (ckill b d1) 7 ?_ ?_
    · exact Om_const _ b (fun x => by
        show g (Function.update x j1 _) = b
        rw [hg, hl1, lit_kill, bop_kill])
    · have e : ∀ x, rst g j1 (!ckill b d1) x = rst f2 j1 (!ckill b d1) x := fun x => by
        show g _ = f2 _
        rw [hg, hl1, lit_neut, bop_neut]
      rw [Om_congr _ _ e]
      have := Om_rst_le f2 r2 j1 (!ckill b d1)
      omega
  have hT2 : ∑ c : Bool, Om (rst g j2 c) ≤ 7 := by
    refine sum_bool_kill _ (ckill b d2) 7 ?_ ?_
    · exact Om_const _ b (fun x => by
        show g (Function.update x j2 _) = b
        rw [hg, hl2, lit_kill, bop_comm, bop_kill])
    · have e : ∀ x, rst g j2 (!ckill b d2) x = rst f1 j2 (!ckill b d2) x := fun x => by
        show g _ = f1 _
        rw [hg, hl2, lit_neut, bop_comm, bop_neut]
      rw [Om_congr _ _ e]
      have := Om_rst_le f1 r1 j2 (!ckill b d2)
      omega
  have per : ∀ i : Fin n, ∑ c : Bool, Om (rst g i c) + (if i = j1 then 23 else 0)
      + (if i = j2 then 23 else 0) ≤ 30 := by
    intro i
    by_cases e1 : i = j1
    · simp only [e1, hne, ↓reduceIte]; omega
    · by_cases e2 : i = j2
      · simp only [e2, hne.symm, ↓reduceIte]; omega
      · simp only [e1, e2, ↓reduceIte]; have := hT i; omega
  have s := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => per i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at s
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at s
  unfold Sg
  rw [hO]
  omega

theorem Om_ge15 (h : (Fin n → Bool) → Bool) (rh : Rep h) (hh : 8 ≤ Om h) : 15 ≤ Om h := by
  by_contra hc
  rcases Om_lit h rh (by omega) with ⟨b, hb⟩ | ⟨j, d, hl⟩
  · have := Om_const h b hb; omega
  · have := Om_lit_eq h j d hl; omega

theorem sp_le_one (a b : ℕ) : sp a b ≤ 1 := by
  rcases sp_cases a b with ⟨_, _, s⟩ | ⟨_, s⟩ <;> omega

/-- A literal joined with a function that is not a constant or a literal. -/
theorem caseL (b : Bool) (g l h : (Fin n → Bool) → Bool) (rl : Rep l) (rh : Rep h)
    (hg : ∀ x, g x = bop b (l x) (h x)) (hl : Om l = 7) (hh : 8 ≤ Om h) (hO : Om g = 7 + Om h)
    (ih : 15 * Sg h + 46 * Om h ≤ 30 * n * Om h) : 15 * Sg g + 46 * Om g ≤ 30 * n * Om g := by
  obtain ⟨j, d, hlit⟩ := lit_of_Om7 l rl hl
  have hh15 := Om_ge15 h rh hh
  have indep : ∀ x c, h (Function.update x j c) = h x := by
    by_contra hc
    push Not at hc
    obtain ⟨x, c, hx⟩ := hc
    have dep := Om_rst_dep h rh j (!ckill b d) ⟨x, c, hx⟩
    have e : ∀ x, g x = bop b (l x) (rst h j (!ckill b d) x) := by
      intro x
      rw [hg]
      by_cases hxj : x j = ckill b d
      · have : l x = b := by
          rw [hlit]
          have := lit_kill j d b x
          rwa [← hxj, Function.update_eq_self] at this
        rw [this, bop_kill, bop_kill]
      · have e2 : Function.update x j (!ckill b d) = x := by
          have : x j = !ckill b d := by
            cases h1 : x j <;> cases h2 : ckill b d <;> simp_all
          rw [← this, Function.update_eq_self]
        show bop b (l x) (h x) = bop b (l x) (h (Function.update x j (!ckill b d)))
        rw [e2]
    have h1 := Om_bop b g l (rst h j (!ckill b d)) rl (Rep_rst h rh j _) e
    have h2 := sp_le_one (Om l) (Om (rst h j (!ckill b d)))
    omega
  have Aj : ∑ c : Bool, Om (rst g j c) ≤ Om h := by
    refine sum_bool_kill _ (ckill b d) _ ?_ ?_
    · exact Om_const _ b (fun x => by
        show g (Function.update x j _) = b
        rw [hg, hlit, lit_kill, bop_kill])
    · have e : ∀ x, rst g j (!ckill b d) x = h x := fun x => by
        show g _ = h x
        rw [hg, hlit, lit_neut, bop_neut, indep]
      rw [Om_congr _ _ e]
  have Bj : ∑ c : Bool, Om (rst h j c) = 2 * Om h := by
    rw [Fintype.sum_bool, Om_congr (rst h j true) h (fun x => indep x true),
      Om_congr (rst h j false) h (fun x => indep x false)]
    ring
  have Ai : ∀ i, i ≠ j → ∑ c : Bool, Om (rst g i c)
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/PZ.lean · wm__gh_jkivilin_78ce5fa4_5
      ≤ 14 + ∑ c : Bool, Om (rst h i c) + ∑ c : Bool, sp 7 (Om (rst h i c)) := by
    intro i hi
    have per : ∀ c, Om (rst g i c) ≤ 7 + Om (rst h i c) + sp 7 (Om (rst h i c)) := by
      intro c
      have e : ∀ x, rst g i c x = bop b (l x) (rst h i c x) := fun x => by
        show g _ = bop b (l x) (h _)
        rw [hg, hlit, lit_other j i d c x (fun e => hi e.symm), ← hlit]
      have := Om_bop b _ l (rst h i c) rl (Rep_rst h rh i c) e
      rw [hl] at this
      exact this
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have := per true
    have := per false
    omega
  have Kb : 7 * (∑ i : Fin n, ∑ c : Bool, sp 7 (Om (rst h i c))) + 2 ≤ 2 * Om h := by
    obtain ⟨ψ, he, hw⟩ := Om_opt h rh (by omega)
    have nl : isL ψ = false := by
      by_contra hc
      have := wt_lit_of_isL (by simpa using hc : isL ψ = true)
      omega
    have hwl := wt_nonlit ψ nl
    have per : ∀ i : Fin n, ∑ c : Bool, sp 7 (Om (rst h i c)) ≤ 2 * occ i ψ := by
      intro i
      by_cases ho : occ i ψ = 0
      · have z : ∀ c, sp 7 (Om (rst h i c)) = 0 := by
          intro c
          have : Om (rst h i c) = Om h := Om_congr _ _ (fun x => by
            show h _ = h x
            rw [← he, ← he, eval_indep i ψ ho])
          rcases sp_cases 7 (Om (rst h i c)) with ⟨_, s2, _⟩ | ⟨_, s3⟩
          · omega
          · exact s3
        rw [Fintype.sum_bool, z, z]; omega
      · rw [Fintype.sum_bool]
        have a1 := sp_le_one 7 (Om (rst h i true))
        have a2 := sp_le_one 7 (Om (rst h i false))
        omega
    have s := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => per i)
    rw [← Finset.mul_sum, sum_occ] at s
    omega
  have npos : 1 ≤ n := Fin.pos j
  have tot : Sg g + Om h + 14
      ≤ Sg h + 14 * n + ∑ i : Fin n, ∑ c : Bool, sp 7 (Om (rst h i c)) := by
    unfold Sg
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add (f := fun i => ∑ c : Bool, Om (rst h i c)) _ (Finset.mem_univ j),
      ← Finset.sum_erase_add (f := fun i => ∑ c : Bool, sp 7 (Om (rst h i c))) _
        (Finset.mem_univ j)]
    have s := Finset.sum_le_sum (fun i (hi : i ∈ (Finset.univ : Finset (Fin n)).erase j) =>
      Ai i (Finset.ne_of_mem_erase hi))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at s
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at s
    omega
  have e1 : 30 * n * (7 + Om h) = 210 * n + 30 * (n * Om h) := by ring
  have e2 : 30 * n * Om h = 30 * (n * Om h) := by ring
  rw [hO, e1]
  rw [e2] at ih
  generalize n * Om h = X at *
  omega

private theorem wm__gh_jkivilin_78ce5fa4_5 : True := trivial

theorem lit_eq_kill (z : Fin n) (q b : Bool) (u : Fin n → Bool)
    (h : (DMFormula.lit z q).eval u = b) : u z = ckill b q := by
  cases q <;> cases b <;> simp [DMFormula.eval, ckill] at h ⊢ <;> exact h

theorem lit_dep (y x : Fin n) (p c : Bool) (f : (Fin n → Bool) → Bool)
    (hy : ∀ u, f (Function.update u x c) = (DMFormula.lit y p).eval u) : y ≠ x := by
  intro e
  subst e
  have h1 := hy (fun _ => true)
  have h2 := hy (Function.update (fun _ => true) y false)
  rw [Function.update_idem] at h2
  rw [h1] at h2
  cases p <;> simp [DMFormula.eval] at h2

/-- If fixing one input turns both parts into literals, some assignment saves at least 6 more
than the two parts save separately. -/
theorem target (b : Bool) (g f1 f2 : (Fin n → Bool) → Bool) (r1 : Rep f1) (r2 : Rep f2)
    (hg : ∀ x, g x = bop b (f1 x) (f2 x)) (x : Fin n) (c : Bool)
    (s1 : Om (rst f1 x c) = 7) (s2 : Om (rst f2 x c) = 7) :
    ∃ i1 c1, Om (rst g i1 c1) + 6 ≤ Om (rst f1 i1 c1) + Om (rst f2 i1 c1) := by
  obtain ⟨y, p, hy⟩ := lit_of_Om7 (rst f1 x c) (Rep_rst f1 r1 x c) s1
  obtain ⟨z, q, hz⟩ := lit_of_Om7 (rst f2 x c) (Rep_rst f2 r2 x c) s2
  have hyx : y ≠ x := lit_dep y x p c f1 hy
  have hzx : z ≠ x := lit_dep z x q c f2 hz
  by_cases hyz : y = z
  · subst hyz
    refine ⟨x, c, ?_⟩
    have := Om_unary (rst g x c) y (fun v => bop b (if p then v else !v) (if q then v else !v))
      (fun u => by
        show g _ = _
        rw [hg]
        show bop b (rst f1 x c u) (rst f2 x c u) = _
        rw [hy, hz]; simp [DMFormula.eval])
    omega
  · have K1 : ∀ u, u x = c → f1 (Function.update u y (ckill b p)) = b := by
      intro u hu
      have e : Function.update (Function.update u y (ckill b p)) x c
          = Function.update u y (ckill b p) := by
        rw [Function.update_eq_self_iff, Function.update_of_ne (Ne.symm hyx)]; exact hu.symm
      have := hy (Function.update u y (ckill b p))
      show f1 _ = b
      rw [← e]
      show rst f1 x c _ = b
      rw [this, lit_kill]
    have K2 : ∀ u, u x = c → f2 (Function.update u z (ckill b q)) = b := by
      intro u hu
      have e : Function.update (Function.update u z (ckill b q)) x c
          = Function.update u z (ckill b q) := by
        rw [Function.update_eq_self_iff, Function.update_of_ne (Ne.symm hzx)]; exact hu.symm
      have := hz (Function.update u z (ckill b q))
      rw [← e]
      show rst f2 x c _ = b
      rw [this, lit_kill]
    have neg : ∀ u : Fin n → Bool, u x ≠ c → Function.update u x (!c) = u := by
      intro u hu
      have : u x = !c := by cases h1 : u x <;> cases h2 : c <;> simp_all
      rw [← this, Function.update_eq_self]
    by_cases dB : ∃ u v, rst f2 y (ckill b p) (Function.update u x v) ≠ rst f2 y (ckill b p) u
    · refine ⟨y, ckill b p, ?_⟩
      have e : ∀ u, rst g y (ckill b p) u
          = bop b (rst f1 y (ckill b p) u) (rst (rst f2 y (ckill b p)) x (!c) u) := by
        intro u
        show g _ = _
        rw [hg]
        by_cases hu : u x = c
        · show bop b (f1 _) (f2 _) = bop b (f1 _) _
          rw [K1 u hu, bop_kill, bop_kill]
        · show bop b (f1 _) (f2 _) = bop b (f1 _) (f2 (Function.update (Function.update u x (!c)) y _))
          rw [neg u hu]
      have h1 := Om_bop b _ _ _ (Rep_rst f1 r1 y _) (Rep_rst _ (Rep_rst f2 r2 y _) x (!c)) e
      have h2 := Om_rst_dep (rst f2 y (ckill b p)) (Rep_rst f2 r2 y _) x (!c) dB
      have h3 := sp_le_one (Om (rst f1 y (ckill b p))) (Om (rst (rst f2 y (ckill b p)) x (!c)))
      omega
    · push Not at dB
      have Blit : ∀ u, f2 (Function.update u y (ckill b p)) = (DMFormula.lit z q).eval u := by
        intro u
        have h1 := dB u c
        have h2 := hz (Function.update u y (ckill b p))
        have h3 : rst f2 y (ckill b p) (Function.update u x c)
            = rst f2 x c (Function.update u y (ckill b p)) := by
          show f2 _ = f2 _
          rw [Function.update_comm hyx]
        rw [h3, h2, lit_other z y q _ u (fun e => hyz e.symm)] at h1
        exact h1.symm
      by_cases dA : ∃ u v, rst f1 z (ckill b q) (Function.update u x v) ≠ rst f1 z (ckill b q) u
      · refine ⟨z, ckill b q, ?_⟩
        have e : ∀ u, rst g z (ckill b q) u
            = bop b (rst (rst f1 z (ckill b q)) x (!c) u) (rst f2 z (ckill b q) u) := by
          intro u
          show g _ = _
          rw [hg]
          by_cases hu : u x = c
          · show bop b (f1 _) (f2 _) = bop b _ (f2 _)
            rw [K2 u hu, bop_comm, bop_kill, bop_comm, bop_kill]
          · show bop b (f1 _) (f2 _) = bop b (f1 (Function.update (Function.update u x (!c)) z _)) (f2 _)
            rw [neg u hu]
        have h1 := Om_bop b _ _ _ (Rep_rst _ (Rep_rst f1 r1 z _) x (!c)) (Rep_rst f2 r2 z _) e
        have h2 := Om_rst_dep (rst f1 z (ckill b q)) (Rep_rst f1 r1 z _) x (!c) dA
        have h3 := sp_le_one (Om (rst (rst f1 z (ckill b q)) x (!c))) (Om (rst f2 z (ckill b q)))
        omega
      · push Not at dA
        have Alit : ∀ u, f1 (Function.update u z (ckill b q)) = (DMFormula.lit y p).eval u := by
          intro u
          have h1 := dA u c
          have h2 := hy (Function.update u z (ckill b q))
          have h3 : rst f1 z (ckill b q) (Function.update u x c)
              = rst f1 x c (Function.update u z (ckill b q)) := by
            show f1 _ = f1 _
            rw [Function.update_comm hzx]
          rw [h3, h2, lit_other y z p _ u hyz] at h1
          exact h1.symm
        refine ⟨y, ckill b p, ?_⟩
        have e : ∀ u, rst g y (ckill b p) u = rst f1 y (ckill b p) u := by
          intro u
          show g _ = f1 _
          rw [hg, Blit]
          by_cases hb : (DMFormula.lit z q).eval u = b
          · have hz' := lit_eq_kill z q b u hb
            have e2 : Function.update (Function.update u y (ckill b p)) z (ckill b q)
                = Function.update u y (ckill b p) := by
              rw [Function.update_eq_self_iff, Function.update_of_ne (fun e => hyz e.symm)]
              exact hz'.symm
            have := Alit (Function.update u y (ckill b p))
            rw [e2, lit_kill] at this
            rw [this, hb, bop_kill]
          · have : (DMFormula.lit z q).eval u = !b := by
              cases h1 : (DMFormula.lit z q).eval u <;> cases h2 : b <;> simp_all
            rw [this, bop_comm, bop_neut]
        have h1 := Om_congr _ _ e
        have h2 := Om_lit_eq (rst f2 y (ckill b p)) z q Blit
        omega

theorem dsum (A D : Fin n → Bool → ℕ) (i1 : Fin n) (c1 : Bool) (m : ℕ)
    (h : ∀ i c, A i c ≤ D i c) (h1 : A i1 c1 + m ≤ D i1 c1) :
    ∑ i : Fin n, ∑ c : Bool, A i c + m ≤ ∑ i : Fin n, ∑ c : Bool, D i c := by
  have inner : ∑ c : Bool, A i1 c + m ≤ ∑ c : Bool, D i1 c := by
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have := h i1 true
    have := h i1 false
    cases c1 <;> omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i1),
    ← Finset.sum_erase_add (f := fun i => ∑ c : Bool, D i c) _ (Finset.mem_univ i1)]
  have s := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n)).erase i1) =>
    Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset Bool)) => h i c))
  omega

/-- Two parts, neither a constant or a literal. -/
theorem caseN (b : Bool) (g f1 f2 : (Fin n → Bool) → Bool) (rg : Rep g) (r1 : Rep f1)
    (r2 : Rep f2) (hg : ∀ x, g x = bop b (f1 x) (f2 x)) (h1 : 8 ≤ Om f1) (h2 : 8 ≤ Om f2)
    (hO : Om g = Om f1 + Om f2)
    (ih1 : 15 * Sg f1 + 46 * Om f1 ≤ 30 * n * Om f1)
    (ih2 : 15 * Sg f2 + 46 * Om f2 ≤ 30 * n * Om f2) :
    15 * Sg g + 46 * Om g ≤ 30 * n * Om g := by
  have g1 := Om_ge15 f1 r1 h1
  have g2 := Om_ge15 f2 r2 h2
  have per : ∀ i c, Om (rst g i c)
      ≤ Om (rst f1 i c) + Om (rst f2 i c) + sp (Om (rst f1 i c)) (Om (rst f2 i c)) := by
    intro i c
    exact Om_bop b _ _ _ (Rep_rst f1 r1 i c) (Rep_rst f2 r2 i c) (fun x => hg _)
  by_cases hk7 : 7 ≤ ∑ i : Fin n, ∑ c : Bool, sp (Om (rst f1 i c)) (Om (rst f2 i c))
  · have per2 : ∀ i c, Om (rst g i c) + sp (Om (rst f1 i c)) (Om (rst f2 i c)) * Om g
        ≤ Om g + 15 * sp (Om (rst f1 i c)) (Om (rst f2 i c)) := by
      intro i c
      have a := per i c
      have a2 := Om_rst_le g rg i c
      rcases sp_cases (Om (rst f1 i c)) (Om (rst f2 i c)) with ⟨u1, u2, u3⟩ | ⟨_, u3⟩
      · rw [u3]; omega
      · rw [u3]; omega
    have s := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset Bool)) => per2 i c))
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at s
    obtain ⟨k', hk'⟩ : ∃ k', ∑ i : Fin n, ∑ c : Bool, sp (Om (rst f1 i c)) (Om (rst f2 i c))
        = k' + 7 := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk7
      exact ⟨k', by rw [hk', Nat.add_comm]⟩
    rw [hk'] at s
    have hG : 30 ≤ Om g := by omega
    have hP : k' * 30 ≤ k' * Om g := Nat.mul_le_mul_left k' hG
    have s' : Sg g + (k' + 7) * Om g ≤ n * 2 * Om g + 15 * (k' + 7) := s
    have a1 : (k' + 7) * Om g = k' * Om g + 7 * Om g := by ring
    have a2 : n * 2 * Om g = 2 * (n * Om g) := by ring
    have a3 : 30 * n * Om g = 30 * (n * Om g) := by ring
    rw [a1, a2] at s'
    rw [a3]
    clear ih1 ih2 s per per2 hk7 hk' hO
    generalize n * Om g = X at s' ⊢
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/PZ.lean · wm__gh_jkivilin_78ce5fa4_6
    generalize k' * Om g = P at s' hP
    omega
  · have tot : Sg g ≤ Sg f1 + Sg f2 := by
      by_cases hk0 : ∀ i c, sp (Om (rst f1 i c)) (Om (rst f2 i c)) = 0
      · have s := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
          Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset Bool)) => per i c))
        simp only [hk0, add_zero, Finset.sum_add_distrib] at s
        exact s
      · push Not at hk0
        obtain ⟨x, c, hx⟩ := hk0
        rcases sp_cases (Om (rst f1 x c)) (Om (rst f2 x c)) with ⟨u1, u2, _⟩ | ⟨_, u3⟩
        · obtain ⟨i1, c1, ht⟩ := target b g f1 f2 r1 r2 hg x c u1 u2
          have ds := dsum (fun i c => Om (rst g i c))
            (fun i c => Om (rst f1 i c) + Om (rst f2 i c) + sp (Om (rst f1 i c)) (Om (rst f2 i c)))
            i1 c1 6 per (by omega)
          simp only [Finset.sum_add_distrib] at ds
          unfold Sg
          omega
        · exact absurd u3 hx
    have e1 : 30 * n * (Om f1 + Om f2) = 30 * (n * Om f1) + 30 * (n * Om f2) := by ring
    have e2 : 30 * n * Om f1 = 30 * (n * Om f1) := by ring
    have e3 : 30 * n * Om f2 = 30 * (n * Om f2) := by ring
    rw [hO, e1]
    rw [e2] at ih1
    rw [e3] at ih2
    omega

/-- The inequality of Paterson and Zwick (their Theorem 2.1, with twig weight 1/7): for a function
that is not a constant or a literal, fixing one input in all 2n ways saves in total at least
46/15 of the weight. -/
theorem pz : ∀ m : ℕ, ∀ g : (Fin n → Bool) → Bool, Om g = m → Rep g → 8 ≤ Om g →
    15 * Sg g + 46 * Om g ≤ 30 * n * Om g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hm rg h8
    obtain ⟨φ, he, hw⟩ := Om_opt g rg (by omega)
    have key : ∀ (b : Bool) (a c : DMFormula n), (∀ x, g x = bop b (a.eval x) (c.eval x)) →
        Om g = wt a + wt c + (isL a && isL c).toNat → 15 * Sg g + 46 * Om g ≤ 30 * n * Om g := by
      intro b a c hg hO
      have ra : Rep a.eval := ⟨Sum.inr a, fun x => rfl⟩
      have rc : Rep c.eval := ⟨Sum.inr c, fun x => rfl⟩
      have la := Om_le a.eval (Sum.inr a) (fun _ => rfl)
      have lc := Om_le c.eval (Sum.inr c) (fun _ => rfl)
      simp only [wR] at la lc
      have ub := Om_bop b g a.eval c.eval ra rc hg
      have t := toNat_le_one (isL a && isL c)
      have pa := wt_pos a
      have pc := wt_pos c
      have fa : wt a ≤ 14 → wt a = 7 := fun h => wt_lit_of_isL (isL_of_wt h)
      have fc : wt c ≤ 14 → wt c = 7 := fun h => wt_lit_of_isL (isL_of_wt h)
      have ea : Om a.eval = wt a ∧ Om c.eval = wt c := by
        rcases sp_cases (Om a.eval) (Om c.eval) with ⟨u1, u2, u3⟩ | ⟨u1, u3⟩
        · have := fa (by omega); have := fc (by omega); omega
        · omega
      have na : 8 ≤ wt a → isL a = false := by
        intro h
        cases e : isL a
        · rfl
        · have := wt_lit_of_isL e; omega
      have nc : 8 ≤ wt c → isL c = false := by
        intro h
        cases e : isL c
        · rfl
        · have := wt_lit_of_isL e; omega
      by_cases c1 : Om a.eval = 7
      · by_cases c2 : Om c.eval = 7
        · have : (isL a && isL c).toNat = 1 := by
            rw [isL_of_wt (φ := a) (by omega), isL_of_wt (φ := c) (by omega)]; rfl
          exact caseTwig b g a.eval c.eval rg ra rc hg c1 c2 (by omega)
        · have i0 : isL c = false := nc (by omega)
          have : (isL a && isL c).toNat = 0 := by rw [i0]; simp
          exact caseL b g a.eval c.eval ra rc hg c1 (by omega) (by omega)
            (ih (Om c.eval) (by omega) c.eval rfl rc (by omega))
      · by_cases c2 : Om c.eval = 7
        · have i0 : isL a = false := na (by omega)
          have : (isL a && isL c).toNat = 0 := by rw [i0]; simp
          exact caseL b g c.eval a.eval rc ra (fun x => by rw [hg, bop_comm]) c2 (by omega)
            (by omega) (ih (Om a.eval) (by omega) a.eval rfl ra (by omega))
        · have i0 : isL a = false := na (by omega)
          have : (isL a && isL c).toNat = 0 := by rw [i0]; simp
          exact caseN b g a.eval c.eval rg ra rc hg (by omega) (by omega) (by omega)
            (ih (Om a.eval) (by omega) a.eval rfl ra (by omega))
            (ih (Om c.eval) (by omega) c.eval rfl rc (by omega))
    cases φ with
    | lit j d => simp only [wt] at hw; omega
    | and a c =>
      exact key false a c (fun x => by rw [← he]; simp [DMFormula.eval, bop])
        (by rw [← hw]; simp [wt])
    | or a c =>
      exact key true a c (fun x => by rw [← he]; simp [DMFormula.eval, bop])
        (by rw [← hw]; simp [wt])

/-- The weight, with constants and literals counted as 0. -/
noncomputable def Th (g : (Fin n → Bool) → Bool) : ℕ := if Om g ≤ 7 then 0 else Om g

private theorem wm__gh_jkivilin_78ce5fa4_6 : True := trivial

theorem Th_le (g : (Fin n → Bool) → Bool) : Th g ≤ Om g := by unfold Th; split_ifs <;> omega

theorem rep_rf (φ : DMFormula n) (ρ : Fin n → Option Bool) : Rep (rf φ.eval ρ) :=
  ⟨rs ρ φ, sev_rs ρ φ⟩

/-- One step in the form used for random restrictions. -/
theorem stepPZ (φ : DMFormula n) (ρ : Fin n → Option Bool) :
    15 * ∑ i : Fin n, (if ρ i = none then Th (rf φ.eval (Function.update ρ i (some false)))
        + Th (rf φ.eval (Function.update ρ i (some true))) else 0) + 46 * Th (rf φ.eval ρ)
      ≤ 30 * st ρ * Th (rf φ.eval ρ) := by
  have rg := rep_rf φ ρ
  have upd : ∀ i c, ρ i = none →
      Om (rf φ.eval (Function.update ρ i (some c))) = Om (rst (rf φ.eval ρ) i c) := by
    intro i c h
    rw [rf_update _ _ _ _ h]
    rfl
  by_cases hL : Om (rf φ.eval ρ) ≤ 7
  · have z0 : Th (rf φ.eval ρ) = 0 := by unfold Th; simp [hL]
    have z : ∀ i c, ρ i = none → Th (rf φ.eval (Function.update ρ i (some c))) = 0 := by
      intro i c h
      have := Om_rst_le (rf φ.eval ρ) rg i c
      have e := upd i c h
      unfold Th
      simp only [ite_eq_left_iff]
      omega
    rw [z0]
    simp only [mul_zero, add_zero, Nat.le_zero, mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : ρ i = none
    · simp [h, z i false h, z i true h]
    · simp [h]
  · have hT : Th (rf φ.eval ρ) = Om (rf φ.eval ρ) := by unfold Th; simp [hL]
    have P := pz (Om (rf φ.eval ρ)) (rf φ.eval ρ) rfl rg (by omega)
    have per : ∀ i : Fin n, (if ρ i = none then Th (rf φ.eval (Function.update ρ i (some false)))
        + Th (rf φ.eval (Function.update ρ i (some true))) else 0)
        + (if ρ i = none then 0 else 2 * Om (rf φ.eval ρ))
        ≤ ∑ c : Bool, Om (rst (rf φ.eval ρ) i c) := by
      intro i
      rw [Fintype.sum_bool]
      by_cases h : ρ i = none
      · simp only [h, ↓reduceIte, add_zero]
        have a1 := Th_le (rf φ.eval (Function.update ρ i (some false)))
        have a2 := Th_le (rf φ.eval (Function.update ρ i (some true)))
        have b1 := upd i false h
        have b2 := upd i true h
        omega
      · simp only [h, ↓reduceIte, zero_add]
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
        have e : ∀ d, Om (rst (rf φ.eval ρ) i d) = Om (rf φ.eval ρ) := fun d =>
          Om_congr _ _ (fun x => rf_indep _ _ _ c _ hc x)
        rw [e true, e false]
        omega
    have s := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => per i)
    rw [Finset.sum_add_distrib] at s
    have cnt : ∑ i : Fin n, (if ρ i = none then 0 else 2 * Om (rf φ.eval ρ))
        = (n - st ρ) * (2 * Om (rf φ.eval ρ)) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
        Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp [st]
    rw [cnt] at s
    have l := st_le ρ
    obtain ⟨d, hd⟩ : ∃ d, n = st ρ + d := ⟨n - st ρ, by omega⟩
    have e0 : n - st ρ = d := by omega
    rw [e0] at s
    rw [hT]
    have s' : ∑ i : Fin n, (if ρ i = none then Th (rf φ.eval (Function.update ρ i (some false)))
        + Th (rf φ.eval (Function.update ρ i (some true))) else 0)
        + d * (2 * Om (rf φ.eval ρ)) ≤ Sg (rf φ.eval ρ) := s
    have e1 : 30 * n * Om (rf φ.eval ρ)
        = 30 * (st ρ * Om (rf φ.eval ρ)) + 30 * (d * Om (rf φ.eval ρ)) := by
      have h30 : 30 * n * Om (rf φ.eval ρ) = 30 * (st ρ + d) * Om (rf φ.eval ρ) :=
        congrArg (fun t => 30 * t * Om (rf φ.eval ρ)) hd
      rw [h30]; ring
    have e2 : d * (2 * Om (rf φ.eval ρ)) = 2 * (d * Om (rf φ.eval ρ)) := by ring
    have e3 : 30 * st ρ * Om (rf φ.eval ρ) = 30 * (st ρ * Om (rf φ.eval ρ)) := by ring
    rw [e1] at P
    rw [e2] at s'
    rw [e3]
    generalize st ρ * Om (rf φ.eval ρ) = X at *
    generalize d * Om (rf φ.eval ρ) = Y at *
    omega

/-! ## Random restrictions: exponent 23/15 -/

/-- The expected value of `Th` after a random restriction. -/
noncomputable def Hth (φ : DMFormula n) (p : ℝ) : ℝ :=
  ∑ ρ : Fin n → Option Bool, W p ρ * (Th (rf φ.eval ρ) : ℝ)

theorem keyPZ (φ : DMFormula n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    23 / 15 * (1 - p) * Hth φ p
      ≤ ∑ ρ : Fin n → Option Bool, W p ρ * ((st ρ : ℝ) - n * p) * (Th (rf φ.eval ρ) : ℝ) := by
  set G : (Fin n → Option Bool) → ℝ := fun ρ => W p ρ * (Th (rf φ.eval ρ) : ℝ) with hG
  set a : (Fin n → Option Bool) → Fin n → ℝ := fun ρ i =>
    if ρ i = none then (Th (rf φ.eval (Function.update ρ i (some false))) : ℝ)
      + (Th (rf φ.eval (Function.update ρ i (some true))) : ℝ) else 0 with ha
  have A : ∀ ρ, 15 * (W p ρ * (∑ i, a ρ i)) + 46 * G ρ ≤ 30 * (st ρ : ℝ) * G ρ := by
    intro ρ
    have c : 15 * (∑ i, a ρ i) + 46 * (Th (rf φ.eval ρ) : ℝ) ≤ 30 * (st ρ : ℝ) * (Th (rf φ.eval ρ) : ℝ) := by
      have := stepPZ φ ρ
      have h2 : ((15 * ∑ i : Fin n, (if ρ i = none then Th (rf φ.eval (Function.update ρ i (some false)))
        + Th (rf φ.eval (Function.update ρ i (some true))) else 0) + 46 * Th (rf φ.eval ρ) : ℕ) : ℝ)
        ≤ ((30 * st ρ * Th (rf φ.eval ρ) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      simpa [ha] using h2
    have := mul_le_mul_of_nonneg_left c (W_nonneg p hp0 hp1 ρ)
    simp only [hG]
    linarith
  have B : (1 - p) / 2 * ∑ ρ, W p ρ * (∑ i, a ρ i) = p * ∑ ρ, ((n : ℝ) - st ρ) * G ρ := by
    calc (1 - p) / 2 * ∑ ρ, W p ρ * (∑ i, a ρ i)
        = ∑ i, ∑ ρ, (1 - p) / 2 * (W p ρ * a ρ i) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i, ∑ ρ : Fin n → Option Bool, (if ρ i = none then
            p * G (Function.update ρ i (some false)) + p * G (Function.update ρ i (some true))
            else 0) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ρ _ => ?_))
          by_cases h : ρ i = none
          · simp only [ha, hG, h, ↓reduceIte]
            linear_combination
              (Th (rf φ.eval (Function.update ρ i (some false))) : ℝ) * W_update p ρ i false h
              + (Th (rf φ.eval (Function.update ρ i (some true))) : ℝ) * W_update p ρ i true h
          · simp [ha, h]
      _ = ∑ i, ∑ ρ : Fin n → Option Bool, (if ρ i = none then 0 else p * G ρ) :=
          Finset.sum_congr rfl (fun i _ => reindex i (fun ρ => p * G ρ))
      _ = ∑ ρ : Fin n → Option Bool, ∑ i, (if ρ i = none then 0 else p * G ρ) := Finset.sum_comm
      _ = p * ∑ ρ, ((n : ℝ) - st ρ) * G ρ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          have : ∀ i, (if ρ i = none then 0 else p * G ρ)
              = p * G ρ - (if ρ i = none then p * G ρ else 0) := by
            intro i; split_ifs <;> ring
          simp_rw [this]
          rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const]
          simp [st]
          ring
  have As := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => A ρ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at As
  have hq : 0 ≤ (1 - p) / 2 := by linarith
  have Am := mul_le_mul_of_nonneg_left As hq
  have e0 : (1 - p) / 2 * (15 * ∑ ρ, W p ρ * ∑ i, a ρ i + 46 * ∑ ρ, G ρ)
      = 15 * ((1 - p) / 2 * ∑ ρ, W p ρ * ∑ i, a ρ i) + 46 * ((1 - p) / 2) * ∑ ρ, G ρ := by ring
  rw [e0, B] at Am
  have e1 : ∑ ρ, ((n : ℝ) - st ρ) * G ρ = n * ∑ ρ, G ρ - ∑ ρ, (st ρ : ℝ) * G ρ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ρ _ => by ring)
  have e2 : ∑ ρ : Fin n → Option Bool, W p ρ * ((st ρ : ℝ) - n * p) * (Th (rf φ.eval ρ) : ℝ)
      = ∑ ρ, (st ρ : ℝ) * G ρ - n * p * ∑ ρ, G ρ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ρ _ => by simp only [hG]; ring)
  have e3 : ∑ ρ, 30 * (st ρ : ℝ) * G ρ = 30 * ∑ ρ, (st ρ : ℝ) * G ρ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ρ _ => by ring)
  have e4 : Hth φ p = ∑ ρ, G ρ := rfl
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/PZ.lean · wm__gh_jkivilin_78ce5fa4_7
  rw [e1, e3] at Am
  rw [e2, e4]
  linarith

private theorem wm__gh_jkivilin_78ce5fa4_7 : True := trivial

theorem Hth_le (φ : DMFormula n) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Hth φ p ≤ p ^ (23 / 15 : ℝ) * Hth φ 1 := by
  set h : ℝ → ℝ := fun x => Hth φ x * x ^ (-(23 / 15) : ℝ) with hh
  have hcH : Continuous (Hth φ) := by
    unfold Hth W
    fun_prop
  have hder : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h
      ((∑ ρ : Fin n → Option Bool, Dw x ρ * (Th (rf φ.eval ρ) : ℝ)) * x ^ (-(23 / 15) : ℝ)
        + Hth φ x * (-(23 / 15) * x ^ (-(23 / 15) - 1 : ℝ))) x := by
    intro x hx
    have hH : HasDerivAt (Hth φ) (∑ ρ : Fin n → Option Bool, Dw x ρ * (Th (rf φ.eval ρ) : ℝ)) x := by
      have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n → Option Bool)))
        (A := fun ρ y => W y ρ * (Th (rf φ.eval ρ) : ℝ))
        (A' := fun ρ => Dw x ρ * (Th (rf φ.eval ρ) : ℝ)) (x := x)
        (fun ρ _ => (hasDeriv_W ρ x).mul_const _)
      exact this
    have hr : HasDerivAt (fun y : ℝ => y ^ (-(23 / 15) : ℝ)) (-(23 / 15) * x ^ (-(23 / 15) - 1 : ℝ)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
    exact hH.mul hr
  have mono : MonotoneOn h (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hcH.continuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl hx.1.ne'))).continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hder x hx).deriv]
      have e := Real.rpow_add_one hx.1.ne' (-(23 / 15) - 1)
      have e' : x ^ (-(23 / 15) : ℝ) = x ^ (-(23 / 15) - 1 : ℝ) * x := by
        rw [← e]; congr 1; ring
      have rpos : 0 < x ^ (-(23 / 15) - 1 : ℝ) := Real.rpow_pos_of_pos hx.1 _
      have k := keyPZ φ x hx.1.le hx.2.le
      have d : x * (1 - x) * ∑ ρ : Fin n → Option Bool, Dw x ρ * (Th (rf φ.eval ρ) : ℝ)
          = ∑ ρ : Fin n → Option Bool, W x ρ * ((st ρ : ℝ) - n * x) * (Th (rf φ.eval ρ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        rw [← Dw_mul]; ring
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have q : 0 ≤ x * (∑ ρ : Fin n → Option Bool, Dw x ρ * (Th (rf φ.eval ρ) : ℝ))
          - 23 / 15 * Hth φ x := by
        have : 0 ≤ (1 - x) * (x * (∑ ρ : Fin n → Option Bool, Dw x ρ * (Th (rf φ.eval ρ) : ℝ))
          - 23 / 15 * Hth φ x) := by linarith
        exact (mul_nonneg_iff_of_pos_left h1x).mp this
      rw [e']
      have := mul_nonneg rpos.le q
      linarith
  have hm := mono ⟨hp0, hp1⟩ ⟨zero_lt_one, le_rfl⟩ hp1
  simp only [hh, Real.one_rpow, mul_one] at hm
  have pp : 0 < p ^ (23 / 15 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have e : p ^ (-(23 / 15) : ℝ) * p ^ (23 / 15 : ℝ) = 1 := by
    rw [← Real.rpow_add hp0]; norm_num
  have := mul_le_mul_of_nonneg_left hm pp.le
  calc Hth φ p = p ^ (23 / 15 : ℝ) * (Hth φ p * p ^ (-(23 / 15) : ℝ)) := by
        rw [mul_comm (Hth φ p), ← mul_assoc, mul_comm (p ^ (23 / 15 : ℝ)), e, one_mul]
    _ ≤ p ^ (23 / 15 : ℝ) * Hth φ 1 := this

theorem Hth_one (φ : DMFormula n) : Hth φ 1 ≤ 8 * (φ.leaves : ℝ) := by
  unfold Hth
  rw [Finset.sum_eq_single (fun _ => none)]
  · have s : st (fun _ : Fin n => (none : Option Bool)) = n := by simp [st]
    have w : W 1 (fun _ : Fin n => (none : Option Bool)) = 1 := by simp [W, s]
    have r : rf φ.eval (fun _ => none) = φ.eval := by funext x; simp [rf]
    rw [w, r, one_mul]
    have h1 := Th_le φ.eval
    have h2 := Om_le φ.eval (Sum.inr φ) (fun x => rfl)
    have h3 := wt_le φ
    simp only [wR] at h2
    have : Th φ.eval ≤ 8 * φ.leaves := by omega
    exact_mod_cast this
  · intro ρ _ hρ
    have l := st_le ρ
    have : st ρ ≠ n := by
      intro e
      apply hρ
      have u := Finset.eq_univ_of_card _ (by simpa [st] using e :
        (Finset.univ.filter (fun i => ρ i = none)).card = Fintype.card (Fin n))
      funext j
      have : j ∈ Finset.univ.filter (fun i => ρ i = none) := by rw [u]; exact Finset.mem_univ j
      simpa using this
    have : n - st ρ ≠ 0 := by omega
    simp [W, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Lc_le_Th (g : (Fin n → Bool) → Bool) (rg : Rep g) : 7 * Lc g ≤ Th g + 7 := by
  by_cases h : Om g ≤ 7
  · have : Lc g ≤ 1 := by
      rcases Om_lit g rg (by omega) with ⟨b, hb⟩ | ⟨j, d, hl⟩
      · have := Lc_le_cost g (Sum.inl b) (fun x => (hb x).symm)
        simp only [cost_inl] at this; omega
      · have := Lc_le_cost g (Sum.inr (DMFormula.lit j d)) (fun x => (hl x).symm)
        simpa [cost, DMFormula.leaves] using this
    omega
  · obtain ⟨ψ, he, hw⟩ := Om_opt g rg (by omega)
    have h1 := Lc_le_cost g (Sum.inr ψ) he
    have h2 := wt_ge ψ
    simp only [cost] at h1
    have : Th g = Om g := by unfold Th; simp [h]
    omega

/-- Shrinkage with exponent 23/15 and constant 8/7, in the hub's form. -/
theorem shrinkage_pz : ∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n) (p : ℝ), 0 < p → p ≤ 1 → ∑ ρ : Fin n → Option Bool, (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ) ≤ (8 / 7 : ℝ) * (p ^ (23 / 15 : ℝ) * (φ.leaves : ℝ) + 1) := by
  intro n φ p hp0 hp1
  have c1 : ∀ ρ : Fin n → Option Bool,
      (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ)
        ≤ (W p ρ * (Th (rf φ.eval ρ) : ℝ)) / 7 + W p ρ := by
    intro ρ
    rw [prodW]
    change W p ρ * ((Lc (rf φ.eval ρ) : ℕ) : ℝ) ≤ _
    have h : 7 * (Lc (rf φ.eval ρ) : ℝ) ≤ (Th (rf φ.eval ρ) : ℝ) + 7 := by
      exact_mod_cast Lc_le_Th (rf φ.eval ρ) (rep_rf φ ρ)
    have := mul_le_mul_of_nonneg_left h (W_nonneg p hp0.le hp1 ρ)
    linarith
  have c2 := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => c1 ρ)
  rw [Finset.sum_add_distrib, sumW, ← Finset.sum_div] at c2
  have c3 := Hth_le φ p hp0 hp1
  have c4 := Hth_one φ
  have pp : 0 ≤ p ^ (23 / 15 : ℝ) := (Real.rpow_pos_of_pos hp0 _).le
  have c5 := mul_le_mul_of_nonneg_left c4 pp
  have c6 : Hth φ p = ∑ ρ : Fin n → Option Bool, W p ρ * (Th (rf φ.eval ρ) : ℝ) := rfl
  rw [← c6] at c2
  linarith

/-- The hub's ANDREEV-JOIN statement (task 6ed01ecec206), word for word: a shrinkage law with
exponent `G` gives Andreev's function a floor of about `N ^ (G + 1)`. -/
def Join : Prop :=
  ∀ (c G : ℝ), 1 ≤ c → 0 < G → (∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n) (p : ℝ), 0 < p → p ≤ 1 → ∑ ρ : Fin n → Option Bool, (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ) ≤ c * (p ^ G * (φ.leaves : ℝ) + 1)) → ∀ (m : ℕ), 1 ≤ m → 4 * c * Real.logb 2 (16 * (m : ℝ)) ≤ (2 : ℝ) ^ m → ∀ (φ : PEqualNP.MetaComplexity.DMFormula ((m + 1) * 2 ^ m)), (∀ x : Fin ((m + 1) * 2 ^ m) → Bool, φ.eval x = let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false) → (((m + 1) * 2 ^ m : ℕ) : ℝ) ^ (G + 1) / (16 * c * (Real.logb 2 (((m + 1) * 2 ^ m : ℕ) : ℝ)) ^ (2 * G + 2)) ≤ (φ.leaves : ℝ)

theorem side_cond (m : ℕ) (hm : 5 ≤ m) :
    4 * (8 / 7 : ℝ) * Real.logb 2 (16 * (m : ℝ)) ≤ (2 : ℝ) ^ m := by
  have h1 : ∀ k : ℕ, 5 ≤ k → 4 * k ≤ 2 ^ k ∧ 32 * (k + 2) ≤ 7 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  obtain ⟨a, b⟩ := h1 m hm
  have mpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have l : Real.logb 2 (16 * (m : ℝ)) ≤ (m : ℝ) + 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have e : (2 : ℝ) ^ ((m : ℝ) + 2) = 2 ^ m * 4 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; norm_num
    rw [e]
    have : ((4 * m : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast a
    push_cast at this
    linarith
  have b' : ((32 * (m + 2) : ℕ) : ℝ) ≤ ((7 * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast b
  push_cast at b'
  linarith

/-- What the join gives with exponent 23/15: Andreev's function on `N = (m + 1) * 2 ^ m` inputs
needs at least `N ^ (38 / 15) / (16 * (8 / 7) * (log N) ^ (76 / 15))` leaves, for every `m ≥ 5`. -/
theorem andreev_of_join (J : Join) : ∀ (m : ℕ), 5 ≤ m → ∀ (φ : PEqualNP.MetaComplexity.DMFormula ((m + 1) * 2 ^ m)), (∀ x : Fin ((m + 1) * 2 ^ m) → Bool, φ.eval x = let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false) → (((m + 1) * 2 ^ m : ℕ) : ℝ) ^ (38 / 15 : ℝ) / (16 * (8 / 7) * (Real.logb 2 (((m + 1) * 2 ^ m : ℕ) : ℝ)) ^ (76 / 15 : ℝ)) ≤ (φ.leaves : ℝ) := by
  intro m hm φ hφ
  have h := J (8 / 7) (23 / 15) (by norm_num) (by norm_num) shrinkage_pz m (by omega)
    (side_cond m hm) φ hφ
  have e1 : (23 / 15 : ℝ) + 1 = 38 / 15 := by norm_num
  have e2 : (2 : ℝ) * (23 / 15) + 2 = 76 / 15 := by norm_num
  rw [e1, e2] at h
  exact h

end SP47

#print axioms SP47.shrinkage_pz
#print axioms SP47.andreev_of_join

-- End of formula-shrinkage/lean/PZ.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_78ce5fa4
