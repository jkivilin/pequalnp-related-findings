import Mathlib

/-
  formula-shrinkage/lean/Shrinkage.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_41801038.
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

namespace SP43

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Shrinkage.lean · wm__gh_jkivilin_41801038_1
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

private theorem wm__gh_jkivilin_41801038_1 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Shrinkage.lean · wm__gh_jkivilin_41801038_2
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

private theorem wm__gh_jkivilin_41801038_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Shrinkage.lean · wm__gh_jkivilin_41801038_3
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

/-- The hub's ANDREEV-JOIN statement (task 6ed01ecec206), word for word: a shrinkage law with
exponent `G` gives Andreev's function a floor of about `N ^ (G + 1)`. -/
def Join : Prop :=
  ∀ (c G : ℝ), 1 ≤ c → 0 < G → (∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n) (p : ℝ), 0 < p → p ≤ 1 → ∑ ρ : Fin n → Option Bool, (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ) ≤ c * (p ^ G * (φ.leaves : ℝ) + 1)) → ∀ (m : ℕ), 1 ≤ m → 4 * c * Real.logb 2 (16 * (m : ℝ)) ≤ (2 : ℝ) ^ m → ∀ (φ : PEqualNP.MetaComplexity.DMFormula ((m + 1) * 2 ^ m)), (∀ x : Fin ((m + 1) * 2 ^ m) → Bool, φ.eval x = let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false) → (((m + 1) * 2 ^ m : ℕ) : ℝ) ^ (G + 1) / (16 * c * (Real.logb 2 (((m + 1) * 2 ^ m : ℕ) : ℝ)) ^ (2 * G + 2)) ≤ (φ.leaves : ℝ)

private theorem wm__gh_jkivilin_41801038_3 : True := trivial

theorem side_cond (m : ℕ) (hm : 5 ≤ m) : 4 * (1 : ℝ) * Real.logb 2 (16 * (m : ℝ)) ≤ (2 : ℝ) ^ m := by
  have h1 : ∀ k : ℕ, 5 ≤ k → 2 * k ≤ 2 ^ k ∧ 4 * (k + 3) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  obtain ⟨a, b⟩ := h1 m hm
  have mpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have l : Real.logb 2 (16 * (m : ℝ)) ≤ (m : ℝ) + 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have e : (2 : ℝ) ^ ((m : ℝ) + 3) = 2 ^ m * 8 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; norm_num
    rw [e]
    have : ((2 * m : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast a
    push_cast at this
    linarith
  have b' : ((4 * (m + 3) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast b
  push_cast at b'
  linarith

/-- What the join gives with Subbotovskaya's law: Andreev's function on `N = (m + 1) * 2 ^ m`
inputs needs at least `N ^ (5 / 2) / (16 * (log N) ^ 5)` leaves, for every `m ≥ 5`. -/
theorem andreev_of_join (J : Join) : ∀ (m : ℕ), 5 ≤ m → ∀ (φ : PEqualNP.MetaComplexity.DMFormula ((m + 1) * 2 ^ m)), (∀ x : Fin ((m + 1) * 2 ^ m) → Bool, φ.eval x = let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false) → (((m + 1) * 2 ^ m : ℕ) : ℝ) ^ (5 / 2 : ℝ) / (16 * (Real.logb 2 (((m + 1) * 2 ^ m : ℕ) : ℝ)) ^ (5 : ℝ)) ≤ (φ.leaves : ℝ) := by
  intro m hm φ hφ
  have h := J 1 (3 / 2) le_rfl (by norm_num) subbotovskaya m (by omega) (side_cond m hm) φ hφ
  have e1 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
  have e2 : (2 : ℝ) * (3 / 2) + 2 = 5 := by norm_num
  rw [e1, e2, mul_one] at h
  exact h

end SP43

#print axioms SP43.subbotovskaya
#print axioms SP43.andreev_of_join

-- End of formula-shrinkage/lean/Shrinkage.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_41801038
