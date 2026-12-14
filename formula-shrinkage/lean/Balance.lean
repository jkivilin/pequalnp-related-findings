import Mathlib

/-
  formula-shrinkage/lean/Balance.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5684d80c.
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

namespace SP49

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_1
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

private theorem wm__gh_jkivilin_5684d80c_1 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_2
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

private theorem wm__gh_jkivilin_5684d80c_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_3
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

/-- The input `x` with the bit `i` flipped. -/
def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

private theorem wm__gh_jkivilin_5684d80c_3 : True := trivial

theorem flip_flip (x : Fin n → Bool) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases c : j = i
  · subst c; simp [flip]
  · simp [flip, Function.update_of_ne c]

/-- The number of pairs `(a, i)` with `a` in `A` and the flip of `a` at `i` in `B`. -/
def Sn (A B : Finset (Fin n → Bool)) : ℕ := ∑ i : Fin n, (A.filter (fun a => flip a i ∈ B)).card

theorem comb (e1 e2 l1 l2 a1 a2 b : ℕ) (h1 : e1 ^ 2 ≤ l1 * (a1 * b)) (h2 : e2 ^ 2 ≤ l2 * (a2 * b)) :
    (e1 + e2) ^ 2 ≤ (l1 + l2) * ((a1 + a2) * b) := by
  have key : 2 * (e1 * e2) ≤ l1 * (a2 * b) + l2 * (a1 * b) := by
    by_contra h
    have h' : l1 * (a2 * b) + l2 * (a1 * b) < 2 * (e1 * e2) := Nat.lt_of_not_le h
    have h3 : (l1 * (a2 * b) + l2 * (a1 * b)) ^ 2 < (2 * (e1 * e2)) ^ 2 :=
      Nat.pow_lt_pow_left h' (by norm_num)
    have h4 : (e1 ^ 2) * (e2 ^ 2) ≤ (l1 * (a1 * b)) * (l2 * (a2 * b)) := Nat.mul_le_mul h1 h2
    have h5 : 4 * ((l1 * (a1 * b)) * (l2 * (a2 * b))) ≤ (l1 * (a2 * b) + l2 * (a1 * b)) ^ 2 := by
      have : (l1 * (a1 * b)) * (l2 * (a2 * b)) = (l1 * (a2 * b)) * (l2 * (a1 * b)) := by ring
      rw [this]
      calc 4 * (l1 * (a2 * b) * (l2 * (a1 * b))) = 4 * (l1 * (a2 * b)) * (l2 * (a1 * b)) := by ring
        _ ≤ (l1 * (a2 * b) + l2 * (a1 * b)) ^ 2 := four_mul_le_sq_add _ _
    have h6 : (2 * (e1 * e2)) ^ 2 = 4 * ((e1 ^ 2) * (e2 ^ 2)) := by ring
    omega
  nlinarith [key]

/-- Khrapchenko's bound, by induction on the formula. -/
theorem khr (φ : DMFormula n) : ∀ A B : Finset (Fin n → Bool), (∀ a ∈ A, φ.eval a = false) →
    (∀ b ∈ B, φ.eval b = true) → Sn A B ^ 2 ≤ φ.leaves * (A.card * B.card) := by
  induction φ with
  | lit j c =>
    intro A B hA hB
    have z : ∀ i, i ≠ j → (A.filter (fun a => flip a i ∈ B)).card = 0 := by
      intro i hi
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hb
      have e1 := hA a ha
      have e2 := hB _ hb
      have fj : flip a i j = a j := by simp [flip, Function.update_of_ne (Ne.symm hi)]
      simp only [DMFormula.eval, fj] at e1 e2
      rw [e1] at e2
      exact absurd e2 (by simp)
    have s : Sn A B = (A.filter (fun a => flip a j ∈ B)).card := by
      unfold Sn
      rw [Finset.sum_eq_single j (fun i _ hi => z i hi) (fun h => absurd (Finset.mem_univ j) h)]
    have c1 : (A.filter (fun a => flip a j ∈ B)).card ≤ A.card := Finset.card_filter_le _ _
    have c2 : (A.filter (fun a => flip a j ∈ B)).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun a => flip a j)
      · intro a ha
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      · intro a _ a' _ h
        have := congrArg (fun y => flip y j) h
        simpa [flip_flip] using this
    rw [s]
    simp only [DMFormula.leaves, one_mul, sq]
    exact Nat.mul_le_mul c1 c2
  | and φ ψ ih1 ih2 =>
    intro A B hA hB
    have i1 := ih1 (A.filter (fun a => φ.eval a = false)) B
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun b hb => by have := hB b hb; simp [DMFormula.eval] at this; exact this.1)
    have i2 := ih2 (A.filter (fun a => ¬ φ.eval a = false)) B
      (fun a ha => by
        have h := Finset.mem_filter.mp ha
        have := hA a h.1
        simp [DMFormula.eval] at this
        have h2 := h.2
        simp at h2
        exact this h2)
      (fun b hb => by have := hB b hb; simp [DMFormula.eval] at this; exact this.2)
    have sp : Sn A B = Sn (A.filter (fun a => φ.eval a = false)) B
        + Sn (A.filter (fun a => ¬ φ.eval a = false)) B := by
      unfold Sn
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.card_filter_add_card_filter_not (s := A.filter (fun a => flip a i ∈ B))
        (fun a => φ.eval a = false)]
      congr 2 <;> (ext a; simp only [Finset.mem_filter]; tauto)
    have ca := Finset.card_filter_add_card_filter_not (s := A) (fun a => φ.eval a = false)
    rw [sp, ← ca]
    simp only [DMFormula.leaves]
    exact comb _ _ _ _ _ _ _ i1 i2
  | or φ ψ ih1 ih2 =>
    intro A B hA hB
    have i1 := ih1 A (B.filter (fun b => φ.eval b = true))
      (fun a ha => by have := hA a ha; simp [DMFormula.eval] at this; exact this.1)
      (fun b hb => (Finset.mem_filter.mp hb).2)
    have i2 := ih2 A (B.filter (fun b => ¬ φ.eval b = true))
      (fun a ha => by have := hA a ha; simp [DMFormula.eval] at this; exact this.2)
      (fun b hb => by
        have h := Finset.mem_filter.mp hb
        have := hB b h.1
        simp [DMFormula.eval] at this
        have h2 := h.2
        simp at h2
        rcases this with t | t
        · rw [t] at h2; exact absurd h2 (by simp)
        · exact t)
    have sp : Sn A B = Sn A (B.filter (fun b => φ.eval b = true))
        + Sn A (B.filter (fun b => ¬ φ.eval b = true)) := by
      unfold Sn
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.card_filter_add_card_filter_not (s := A.filter (fun a => flip a i ∈ B))
        (fun a => φ.eval (flip a i) = true)]
      congr 2 <;> (ext a; simp only [Finset.mem_filter]; tauto)
    have cb := Finset.card_filter_add_card_filter_not (s := B) (fun b => φ.eval b = true)
    rw [sp, ← cb]
    simp only [DMFormula.leaves]
    have i1' : Sn A (B.filter (fun b => φ.eval b = true)) ^ 2
        ≤ φ.leaves * ((B.filter (fun b => φ.eval b = true)).card * A.card) := by
      rw [Nat.mul_comm _ A.card]; exact i1
    have i2' : Sn A (B.filter (fun b => ¬ φ.eval b = true)) ^ 2
        ≤ ψ.leaves * ((B.filter (fun b => ¬ φ.eval b = true)).card * A.card) := by
      rw [Nat.mul_comm _ A.card]; exact i2
    have := comb _ _ _ _ _ _ _ i1' i2'
    rw [Nat.mul_comm A.card]
    exact this

/-- The number of pairs `(x, i)` such that flipping the bit `i` of `x` changes the value of `g`:
`2 ^ n` times the average sensitivity. -/
def sens (g : (Fin n → Bool) → Bool) : ℕ :=
  ∑ i : Fin n, (Finset.univ.filter (fun x => g x ≠ g (flip x i))).card

/-- The average sensitivity of a formula with `L` leaves is at most `sqrt L`. -/
theorem sens_sq (φ : DMFormula n) : sens φ.eval ^ 2 ≤ φ.leaves * 4 ^ n := by
  set A : Finset (Fin n → Bool) := Finset.univ.filter (fun a => φ.eval a = false) with hA
  set B : Finset (Fin n → Bool) := Finset.univ.filter (fun a => φ.eval a = true) with hB
  have k := khr φ A B (fun a ha => (Finset.mem_filter.mp ha).2) (fun b hb => (Finset.mem_filter.mp hb).2)
  have per : ∀ i : Fin n, (Finset.univ.filter (fun x => φ.eval x ≠ φ.eval (flip x i))).card
      = 2 * (A.filter (fun a => flip a i ∈ B)).card := by
    intro i
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x => φ.eval x ≠ φ.eval (flip x i))) (fun x => φ.eval x = false)]
    have e1 : (Finset.univ.filter (fun x => φ.eval x ≠ φ.eval (flip x i))).filter
        (fun x => φ.eval x = false) = A.filter (fun a => flip a i ∈ B) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA, hB]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rw [h2] at h1
        cases h : φ.eval (flip x i)
        · exact absurd h.symm h1
        · rfl
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, h2]; simp, h1⟩
    have e2 : ((Finset.univ.filter (fun x => φ.eval x ≠ φ.eval (flip x i))).filter
        (fun x => ¬ φ.eval x = false)).card = (A.filter (fun a => flip a i ∈ B)).card := by
      refine Finset.card_nbij' (fun x => flip x i) (fun x => flip x i) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA, hB, Finset.mem_coe] at hx ⊢
        obtain ⟨h1, h2⟩ := hx
        have h3 : φ.eval x = true := by simpa using h2
        rw [flip_flip]
        refine ⟨?_, h3⟩
        rw [h3] at h1
        cases h : φ.eval (flip x i)
        · rfl
        · exact absurd h.symm h1
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA, hB, Finset.mem_coe] at hx ⊢
        obtain ⟨h1, h2⟩ := hx
        rw [flip_flip, h1, h2]
        simp
      · intro x _; exact flip_flip x i
      · intro x _; exact flip_flip x i
    rw [e1, e2]; ring
  have s2 : sens φ.eval = 2 * Sn A B := by
    unfold sens Sn
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => per i)
  have cab : A.card + B.card = 2 ^ n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (fun a => φ.eval a = false)
    have eB : (Finset.univ.filter (fun a : Fin n → Bool => ¬ φ.eval a = false)) = B := by
      ext x; simp [hB]
    rw [eB] at this
    rw [this]
    simp
  have h4 : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
    have := four_mul_le_sq_add A.card B.card
    calc 4 * (A.card * B.card) = 4 * A.card * B.card := by ring
      _ ≤ _ := this
  rw [cab] at h4
  have h5 : (2 ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [s2]
  calc (2 * Sn A B) ^ 2 = 4 * Sn A B ^ 2 := by ring
    _ ≤ 4 * (φ.leaves * (A.card * B.card)) := Nat.mul_le_mul_left 4 k
    _ = φ.leaves * (4 * (A.card * B.card)) := by ring
    _ ≤ φ.leaves * (2 ^ n) ^ 2 := Nat.mul_le_mul_left _ h4
    _ = φ.leaves * 4 ^ n := by rw [h5]

/-- A random restriction followed by a uniform filling of the free inputs is a uniform input,
also when one input is asked to be free. -/
theorem avgR (p : ℝ) (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    ∑ ρ : Fin n → Option Bool, W p ρ * (if ρ i = none then
        ∑ x : Fin n → Bool, F (fun j => (ρ j).getD (x j)) else 0) = p * ∑ y, F y := by
  set θ : (Fin n → Bool) → Fin n → Option Bool → Bool → ℝ := fun y j o b =>
    (match o with | none => p | some _ => (1 - p) / 2)
      * (if j = i then (if o = none then 1 else 0) else 1) * (if o.getD b = y j then 1 else 0) with hθ
  have term : ∀ (y : Fin n → Bool) (ρ : Fin n → Option Bool) (x : Fin n → Bool),
      ∏ j, θ y j (ρ j) (x j)
        = W p ρ * (if ρ i = none then 1 else 0) * (if (fun j => (ρ j).getD (x j)) = y then 1 else 0) := by
    intro y ρ x
    simp only [hθ]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prodW, Finset.prod_ite_eq',
      Fintype.prod_boole]
    simp [funext_iff]
  have one : ∀ (y : Fin n → Bool) (j : Fin n),
      ∑ o : Option Bool, ∑ b : Bool, θ y j o b = if j = i then p else 1 := by
    intro y j
    simp only [hθ, Fintype.sum_option, Fintype.sum_bool]
    by_cases c : j = i
    · cases y j <;> simp [c]
    · cases y j <;> simp [c]
  have key : ∀ y : Fin n → Bool, ∑ ρ : Fin n → Option Bool, ∑ x : Fin n → Bool,
      W p ρ * (if ρ i = none then 1 else 0) * (if (fun j => (ρ j).getD (x j)) = y then 1 else 0)
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_4
        = p := by
    intro y
    have h1 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Option Bool)))
      (fun j o => ∑ b : Bool, θ y j o b)
    rw [Fintype.piFinset_univ] at h1
    have h2 : ∀ ρ : Fin n → Option Bool,
        ∏ j, ∑ b : Bool, θ y j (ρ j) b = ∑ x : Fin n → Bool, ∏ j, θ y j (ρ j) (x j) := by
      intro ρ
      have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
        (fun j b => θ y j (ρ j) b)
      rw [Fintype.piFinset_univ] at this
      exact this
    simp_rw [h2, term, one] at h1
    rw [← h1, Finset.prod_ite_eq']
    simp
  calc ∑ ρ : Fin n → Option Bool, W p ρ * (if ρ i = none then
        ∑ x : Fin n → Bool, F (fun j => (ρ j).getD (x j)) else 0)
      = ∑ ρ : Fin n → Option Bool, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          F y * (W p ρ * (if ρ i = none then 1 else 0)
            * (if (fun j => (ρ j).getD (x j)) = y then 1 else 0)) := by
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        by_cases h : ρ i = none
        · simp only [h, ↓reduceIte, mul_one]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single (fun j => (ρ j).getD (x j))]
          · simp; ring
          · intro y _ hy; simp [Ne.symm hy]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · simp [h]
    _ = ∑ y : Fin n → Bool, F y * ∑ ρ : Fin n → Option Bool, ∑ x : Fin n → Bool,
          W p ρ * (if ρ i = none then 1 else 0)
            * (if (fun j => (ρ j).getD (x j)) = y then 1 else 0) := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl (fun ρ _ => Finset.sum_comm)).trans Finset.sum_comm
    _ = p * ∑ y, F y := by
        simp_rw [key]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun y _ => by ring)

private theorem wm__gh_jkivilin_5684d80c_4 : True := trivial

theorem lit_struct (g : (Fin n → Bool) → Bool) (h : Lc g = 1) :
    ∃ i c, ∀ x, g x = (DMFormula.lit i c).eval x := by
  obtain ⟨ψ, he, hl⟩ := exists_opt g (by omega)
  cases ψ with
  | lit i c => exact ⟨i, c, fun x => (he x).symm⟩
  | and a b =>
    have := leaves_pos a; have := leaves_pos b
    simp only [DMFormula.leaves] at hl; omega
  | or a b =>
    have := leaves_pos a; have := leaves_pos b
    simp only [DMFormula.leaves] at hl; omega

theorem lit_free (f : (Fin n → Bool) → Bool) (ρ : Fin n → Option Bool) (h : Lc (rf f ρ) = 1) :
    ∃ i, ρ i = none ∧ ∀ x, rf f ρ x ≠ rf f ρ (flip x i) := by
  obtain ⟨i, c, hg⟩ := lit_struct _ h
  have hne : ∀ x, rf f ρ x ≠ rf f ρ (flip x i) := by
    intro x
    rw [hg, hg]
    simp only [DMFormula.eval, flip, Function.update_self]
    cases c <;> cases x i <;> simp
  refine ⟨i, ?_, hne⟩
  by_contra hn
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
  exact hne (fun _ => false) (rf_indep f ρ i b _ hb _).symm

theorem rf_flip (f : (Fin n → Bool) → Bool) (ρ : Fin n → Option Bool) (i : Fin n)
    (h : ρ i = none) (x : Fin n → Bool) :
    rf f ρ (flip x i) = f (flip (fun j => (ρ j).getD (x j)) i) := by
  unfold rf
  congr 1
  funext j
  by_cases c : j = i
  · subst c; simp [flip, h]
  · simp [flip, Function.update_of_ne c]

/-- Hastad's first lemma: a random restriction leaves a formula with `L` leaves equal to a single
literal with probability at most `p * sqrt L`. -/
theorem literal_prob (φ : DMFormula n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ρ : Fin n → Option Bool, W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0)
      ≤ p * Real.sqrt φ.leaves := by
  set F : Fin n → (Fin n → Bool) → ℝ := fun i y =>
    if φ.eval y ≠ φ.eval (flip y i) then 1 else 0 with hF
  have ind : ∀ ρ : Fin n → Option Bool,
      (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0) * 2 ^ n
        ≤ ∑ i, (if ρ i = none then ∑ x : Fin n → Bool, F i (fun j => (ρ j).getD (x j)) else 0) := by
    intro ρ
    have nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (if ρ i = none then ∑ x : Fin n → Bool, F i (fun j => (ρ j).getD (x j)) else 0) := by
      intro i _
      split_ifs
      · exact Finset.sum_nonneg (fun x _ => by simp only [hF]; split_ifs <;> norm_num)
      · exact le_rfl
    by_cases h : Lc (rf φ.eval ρ) = 1
    · obtain ⟨i, hi, hne⟩ := lit_free _ ρ h
      have t : (if ρ i = none then ∑ x : Fin n → Bool, F i (fun j => (ρ j).getD (x j)) else 0)
          = 2 ^ n := by
        simp only [hi, ↓reduceIte, hF]
        have : ∀ x : Fin n → Bool, φ.eval (fun j => (ρ j).getD (x j))
            ≠ φ.eval (flip (fun j => (ρ j).getD (x j)) i) := by
          intro x
          have := hne x
          rw [rf_flip _ _ _ hi] at this
          exact this
        simp [this]
      have := Finset.single_le_sum nn (Finset.mem_univ i)
      rw [t] at this
      simpa [h] using this
    · simp only [h, ↓reduceIte, zero_mul]
      exact Finset.sum_nonneg nn
  have tot : (∑ ρ : Fin n → Option Bool, W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0)) * 2 ^ n
      ≤ p * (sens φ.eval : ℝ) := by
    calc (∑ ρ : Fin n → Option Bool, W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0)) * 2 ^ n
        = ∑ ρ : Fin n → Option Bool, W p ρ * ((if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0) * 2 ^ n) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun ρ _ => by ring)
      _ ≤ ∑ ρ : Fin n → Option Bool, W p ρ * ∑ i, (if ρ i = none then
            ∑ x : Fin n → Bool, F i (fun j => (ρ j).getD (x j)) else 0) :=
          Finset.sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left (ind ρ) (W_nonneg p hp0 hp1 ρ))
      _ = ∑ i, ∑ ρ : Fin n → Option Bool, W p ρ * (if ρ i = none then
            ∑ x : Fin n → Bool, F i (fun j => (ρ j).getD (x j)) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i, p * ∑ y, F i y := Finset.sum_congr rfl (fun i _ => avgR p i (F i))
      _ = p * (sens φ.eval : ℝ) := by
          have e : ∀ i : Fin n, ∑ y, F i y
              = ((Finset.univ.filter (fun x => φ.eval x ≠ φ.eval (flip x i))).card : ℝ) := by
            intro i
            simp only [hF]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [← Finset.mul_sum]
          congr 1
          unfold sens
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl (fun i _ => e i)
  have hs : (sens φ.eval : ℝ) ≤ Real.sqrt φ.leaves * 2 ^ n := by
    have h1 : ((sens φ.eval : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt φ.leaves * 2 ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have h5 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h5]
      exact_mod_cast sens_sq φ
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp h1
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  have := le_trans tot (mul_le_mul_of_nonneg_left hs hp0)
  rw [← mul_assoc] at this
  exact le_of_mul_le_mul_right this pos

/-- The same statement with the weights and the measure written as in the hub's shrinkage
statements. -/
theorem literal_prob_hub : ∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n) (p : ℝ), 0 < p → p ≤ 1 → ∑ ρ : Fin n → Option Bool, (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * (if sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} = 1 then (1 : ℝ) else 0) ≤ p * Real.sqrt (φ.leaves : ℝ) := by
  intro n φ p hp0 hp1
  have := literal_prob φ p hp0.le hp1
  simp_rw [← prodW] at this
  exact this

/-- Exponent 3/2 without the additive constant: the expected size after a random restriction is
at most `p ^ (3/2) * L + p * sqrt L`. -/
theorem shrink_sharp : ∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n) (p : ℝ), 0 < p → p ≤ 1 → ∑ ρ : Fin n → Option Bool, (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ) ≤ p ^ (3 / 2 : ℝ) * (φ.leaves : ℝ) + p * Real.sqrt (φ.leaves : ℝ) := by
  intro n φ p hp0 hp1
  have c1 : ∀ ρ : Fin n → Option Bool,
      (∏ i : Fin n, (match ρ i with | none => p | some _ => (1 - p) / 2)) * ((sInf {s : ℕ | (s = 0 ∧ ∃ b : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = b) ∨ PEqualNP.MetaComplexity.HasLeafSize n (fun x => φ.eval (fun i => (ρ i).getD (x i))) s} : ℕ) : ℝ)
        ≤ W p ρ * (T (rf φ.eval ρ) : ℝ)
          + W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0) := by
    intro ρ
    rw [prodW]
    change W p ρ * ((Lc (rf φ.eval ρ) : ℕ) : ℝ) ≤ _
    have h : (Lc (rf φ.eval ρ) : ℝ)
        ≤ (T (rf φ.eval ρ) : ℝ) + (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0) := by
      by_cases e : Lc (rf φ.eval ρ) = 1
      · simp [e, T]
      · have : Lc (rf φ.eval ρ) ≤ T (rf φ.eval ρ) := by unfold T; split_ifs <;> omega
        simp only [e, ↓reduceIte, add_zero]
        exact_mod_cast this
    have := mul_le_mul_of_nonneg_left h (W_nonneg p hp0.le hp1 ρ)
    linarith
  have c2 := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => c1 ρ)
  rw [Finset.sum_add_distrib] at c2
  have c3 := Hf_le φ p hp0 hp1
  have c4 := Hf_one φ
  have pp : 0 ≤ p ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hp0 _).le
  have c5 := mul_le_mul_of_nonneg_left c4 pp
  have c6 : Hf φ p = ∑ ρ : Fin n → Option Bool, W p ρ * (T (rf φ.eval ρ) : ℝ) := rfl
  have c7 := literal_prob φ p hp0.le hp1
  linarith

/-! ## Restrictions with weights: Khrapchenko's bound and the literal lemma under a filter -/

theorem ifp {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-- Fill the free inputs with `true`. -/
def fill (ρ : Fin n → Option Bool) : Fin n → Bool := fun j => (ρ j).getD true

/-- Change the value of a fixed input (a free input stays free). -/
def flipR (a : Fin n → Option Bool) (i : Fin n) : Fin n → Option Bool :=
  Function.update a i ((a i).map not)

theorem flipR_flipR (a : Fin n → Option Bool) (i : Fin n) : flipR (flipR a i) i = a := by
  funext j
  by_cases c : j = i
  · subst c; cases h : a j <;> simp [flipR, h]
  · simp [flipR, Function.update_of_ne c]

theorem flipR_none (a : Fin n → Option Bool) (i j : Fin n) : flipR a i j = none ↔ a j = none := by
  by_cases c : j = i
  · subst c; cases h : a j <;> simp [flipR, h]
  · simp [flipR, Function.update_of_ne c]

theorem st_flipR (a : Fin n → Option Bool) (i : Fin n) : st (flipR a i) = st a := by
  unfold st
  congr 1
  ext j
  simp [flipR_none]

theorem W_flipR (p : ℝ) (a : Fin n → Option Bool) (i : Fin n) : W p (flipR a i) = W p a := by
  unfold W
  rw [st_flipR]

theorem fill_flipR_ne (a : Fin n → Option Bool) (i j : Fin n) (h : j ≠ i) :
    fill (flipR a i) j = fill a j := by
  simp [fill, flipR, Function.update_of_ne h]

/-- The total weight of a set of restrictions. -/
noncomputable def mu (p : ℝ) (A : Finset (Fin n → Option Bool)) : ℝ := ∑ a ∈ A, W p a

theorem mu_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin n → Option Bool)) :
    0 ≤ mu p A := Finset.sum_nonneg (fun a _ => W_nonneg p hp0 hp1 a)

theorem mu_ind (p : ℝ) (A : Finset (Fin n → Option Bool)) :
    ∑ ρ : Fin n → Option Bool, (if ρ ∈ A then W p ρ else 0) = mu p A := by
  unfold mu
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The weight of the pairs `(a, i)` with `a` in `A`, the input `i` fixed in `a`, and `a` with
that value changed in `B`. -/
noncomputable def SnW (p : ℝ) (A B : Finset (Fin n → Option Bool)) : ℝ :=
  ∑ i : Fin n, ∑ ρ : Fin n → Option Bool,
    (if ρ ∈ A ∧ ρ i ≠ none ∧ flipR ρ i ∈ B then W p ρ else 0)

theorem SnW_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : Finset (Fin n → Option Bool)) :
    0 ≤ SnW p A B :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun ρ _ => by
    split_ifs
    · exact W_nonneg p hp0 hp1 ρ
    · exact le_rfl))

theorem combR (e1 e2 l1 l2 a1 a2 b : ℝ) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hl1 : 0 ≤ l1)
    (hl2 : 0 ≤ l2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb : 0 ≤ b)
    (h1 : e1 ^ 2 ≤ l1 * (a1 * b)) (h2 : e2 ^ 2 ≤ l2 * (a2 * b)) :
    (e1 + e2) ^ 2 ≤ (l1 + l2) * ((a1 + a2) * b) := by
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_5
  have hu : 0 ≤ l1 * (a2 * b) := by positivity
  have hv : 0 ≤ l2 * (a1 * b) := by positivity
  have h3 : (e1 * e2) ^ 2 ≤ (l1 * (a2 * b)) * (l2 * (a1 * b)) := by
    have : (e1 * e2) ^ 2 = e1 ^ 2 * e2 ^ 2 := by ring
    rw [this]
    calc e1 ^ 2 * e2 ^ 2 ≤ (l1 * (a1 * b)) * (l2 * (a2 * b)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (l1 * (a2 * b)) * (l2 * (a1 * b)) := by ring
  have h4 : (2 * (e1 * e2)) ^ 2 ≤ (l1 * (a2 * b) + l2 * (a1 * b)) ^ 2 := by
    nlinarith [sq_nonneg (l1 * (a2 * b) - l2 * (a1 * b))]
  have h5 : 2 * (e1 * e2) ≤ l1 * (a2 * b) + l2 * (a1 * b) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  nlinarith [h5]

/-- Khrapchenko's bound for restrictions, with weights. -/
theorem khrW (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    ∀ A B : Finset (Fin n → Option Bool), (∀ a ∈ A, φ.eval (fill a) = false) →
      (∀ b ∈ B, φ.eval (fill b) = true) →
      SnW p A B ^ 2 ≤ (φ.leaves : ℝ) * (mu p A * mu p B) := by
  induction φ with
  | lit j c =>
    intro A B hA hB
    have z : ∀ i, i ≠ j → ∑ ρ : Fin n → Option Bool,
        (if ρ ∈ A ∧ ρ i ≠ none ∧ flipR ρ i ∈ B then W p ρ else 0) = 0 := by
      intro i hi
      apply Finset.sum_eq_zero
      intro ρ _
      rw [ifn]
      rintro ⟨h1, _, h3⟩
      have e1 := hA ρ h1
      have e2 := hB _ h3
      simp only [DMFormula.eval, fill_flipR_ne ρ i j (Ne.symm hi)] at e1 e2
      rw [e1] at e2
      exact absurd e2 (by simp)
    have s : SnW p A B = ∑ ρ : Fin n → Option Bool,
        (if ρ ∈ A ∧ ρ j ≠ none ∧ flipR ρ j ∈ B then W p ρ else 0) := by
      unfold SnW
      rw [Finset.sum_eq_single j (fun i _ hi => z i hi) (fun h => absurd (Finset.mem_univ j) h)]
    have c1 : SnW p A B ≤ mu p A := by
      rw [s, ← mu_ind]
      refine Finset.sum_le_sum (fun ρ _ => ?_)
      by_cases h : ρ ∈ A
      · rw [ifp h]; split_ifs
        · exact le_rfl
        · exact W_nonneg p hp0 hp1 ρ
      · rw [ifn (fun h' => h h'.1), ifn h]
    have c2 : SnW p A B ≤ mu p B := by
      rw [s, ← mu_ind]
      have inv : Function.Involutive (fun ρ : Fin n → Option Bool => flipR ρ j) :=
        fun ρ => flipR_flipR ρ j
      rw [← Equiv.sum_comp inv.toPerm (fun ρ => if ρ ∈ B then W p ρ else 0)]
      refine Finset.sum_le_sum (fun ρ _ => ?_)
      show _ ≤ (if flipR ρ j ∈ B then W p (flipR ρ j) else 0)
      by_cases h : flipR ρ j ∈ B
      · rw [ifp h, W_flipR]; split_ifs
        · exact le_rfl
        · exact W_nonneg p hp0 hp1 ρ
      · rw [ifn (fun h' => h h'.2.2), ifn h]
    have n0 := SnW_nonneg p hp0 hp1 A B
    simp only [DMFormula.leaves, Nat.cast_one, one_mul, sq]
    exact mul_le_mul c1 c2 n0 (mu_nonneg p hp0 hp1 A)
  | and φ ψ ih1 ih2 =>
    intro A B hA hB
    have i1 := ih1 (A.filter (fun a => φ.eval (fill a) = false)) B
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun b hb => by have := hB b hb; simp [DMFormula.eval] at this; exact this.1)
    have i2 := ih2 (A.filter (fun a => ¬ φ.eval (fill a) = false)) B
      (fun a ha => by
        have h := Finset.mem_filter.mp ha
        have := hA a h.1
        simp [DMFormula.eval] at this
        have h2 := h.2
        simp at h2
        exact this h2)
      (fun b hb => by have := hB b hb; simp [DMFormula.eval] at this; exact this.2)
    have sp : SnW p A B = SnW p (A.filter (fun a => φ.eval (fill a) = false)) B
        + SnW p (A.filter (fun a => ¬ φ.eval (fill a) = false)) B := by
      unfold SnW
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      by_cases h : φ.eval (fill ρ) = false <;> by_cases h2 : ρ ∈ A ∧ ρ i ≠ none ∧ flipR ρ i ∈ B <;>
        simp [Finset.mem_filter, h, h2]
    have ca : mu p A = mu p (A.filter (fun a => φ.eval (fill a) = false))
        + mu p (A.filter (fun a => ¬ φ.eval (fill a) = false)) := by
      unfold mu
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [sp, ca]
    simp only [DMFormula.leaves, Nat.cast_add]
    exact combR _ _ _ _ _ _ _ (SnW_nonneg p hp0 hp1 _ _) (SnW_nonneg p hp0 hp1 _ _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (mu_nonneg p hp0 hp1 _) (mu_nonneg p hp0 hp1 _)
      (mu_nonneg p hp0 hp1 _) i1 i2
  | or φ ψ ih1 ih2 =>
    intro A B hA hB
    have i1 := ih1 A (B.filter (fun b => φ.eval (fill b) = true))
      (fun a ha => by have := hA a ha; simp [DMFormula.eval] at this; exact this.1)
      (fun b hb => (Finset.mem_filter.mp hb).2)
    have i2 := ih2 A (B.filter (fun b => ¬ φ.eval (fill b) = true))
      (fun a ha => by have := hA a ha; simp [DMFormula.eval] at this; exact this.2)
      (fun b hb => by
        have h := Finset.mem_filter.mp hb
        have := hB b h.1
        simp [DMFormula.eval] at this
        have h2 := h.2
        simp at h2
        rcases this with t | t
        · rw [t] at h2; exact absurd h2 (by simp)
        · exact t)
    have sp : SnW p A B = SnW p A (B.filter (fun b => φ.eval (fill b) = true))
        + SnW p A (B.filter (fun b => ¬ φ.eval (fill b) = true)) := by
      unfold SnW
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      by_cases h : φ.eval (fill (flipR ρ i)) = true <;>
        by_cases h2 : ρ ∈ A <;> by_cases h3 : ρ i = none <;> by_cases h4 : flipR ρ i ∈ B <;>
        simp [Finset.mem_filter, h, h2, h3, h4]
    have cb : mu p B = mu p (B.filter (fun b => φ.eval (fill b) = true))
        + mu p (B.filter (fun b => ¬ φ.eval (fill b) = true)) := by
      unfold mu
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [sp, cb]
    simp only [DMFormula.leaves, Nat.cast_add]
    have i1' : SnW p A (B.filter (fun b => φ.eval (fill b) = true)) ^ 2
        ≤ (φ.leaves : ℝ) * (mu p (B.filter (fun b => φ.eval (fill b) = true)) * mu p A) := by
      rw [mul_comm (mu p _) (mu p A)]; exact i1
    have i2' : SnW p A (B.filter (fun b => ¬ φ.eval (fill b) = true)) ^ 2
        ≤ (ψ.leaves : ℝ) * (mu p (B.filter (fun b => ¬ φ.eval (fill b) = true)) * mu p A) := by
      rw [mul_comm (mu p _) (mu p A)]; exact i2
    have := combR _ _ _ _ _ _ _ (SnW_nonneg p hp0 hp1 _ _) (SnW_nonneg p hp0 hp1 _ _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (mu_nonneg p hp0 hp1 _) (mu_nonneg p hp0 hp1 _)
      (mu_nonneg p hp0 hp1 A) i1' i2'
    rw [mul_comm (mu p A)]
    exact this

/-- A set of restrictions that is closed under fixing one more input (Håstad's filter). -/
def IsFilter (Δ : Finset (Fin n → Option Bool)) : Prop :=
  ∀ ρ ∈ Δ, ∀ i, ρ i = none → ∀ u : Bool, Function.update ρ i (some u) ∈ Δ

private theorem wm__gh_jkivilin_5684d80c_5 : True := trivial

theorem lit_data (f : (Fin n → Bool) → Bool) (ρ : Fin n → Option Bool) (h : Lc (rf f ρ) = 1) :
    ∃ i c, ρ i = none ∧ ∀ x, rf f ρ x = (DMFormula.lit i c).eval x := by
  obtain ⟨i, c, hg⟩ := lit_struct _ h
  refine ⟨i, c, ?_, hg⟩
  by_contra hn
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
  have e := rf_indep f ρ i b true hb (fun _ => false)
  rw [hg, hg] at e
  cases c <;> simp [DMFormula.eval] at e

/-- The weight of the restrictions in `Δ` that leave a single literal. -/
noncomputable def P1 (p : ℝ) (φ : DMFormula n) (Δ : Finset (Fin n → Option Bool)) : ℝ :=
  ∑ ρ ∈ Δ, W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0)

/-- Håstad's Lemma 4.1 in its simple form: inside any filter, the restrictions that leave a single
literal have weight at most `q/2 * sqrt L` times the weight of the filter, `q = 2p/(1-p)`. -/
theorem litProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n)
    (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ) :
    (1 - p) * P1 p φ Δ ≤ p * Real.sqrt φ.leaves * mu p Δ := by
  classical
  set A : Finset (Fin n → Option Bool) := Δ.filter (fun σ => ∀ x, rf φ.eval σ x = false) with hA
  set B : Finset (Fin n → Option Bool) := Δ.filter (fun σ => ∀ x, rf φ.eval σ x = true) with hB
  have K := khrW p hp0 hp1 φ A B
    (fun a ha => (Finset.mem_filter.mp ha).2 (fun _ => true))
    (fun b hb => (Finset.mem_filter.mp hb).2 (fun _ => true))
  set G : Fin n → (Fin n → Option Bool) → ℝ := fun i ρ =>
    if ρ ∈ A ∧ ρ i ≠ none ∧ flipR ρ i ∈ B then W p ρ else 0 with hG
  have Gnn : ∀ i ρ, 0 ≤ G i ρ := by
    intro i ρ
    simp only [hG]
    split_ifs
    · exact W_nonneg p hp0 hp1 ρ
    · exact le_rfl
  have per : ∀ ρ : Fin n → Option Bool,
      (1 - p) / 2 * (if ρ ∈ Δ then W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0) else 0)
        ≤ p * ∑ i, (if ρ i = none then G i (Function.update ρ i (some false))
          + G i (Function.update ρ i (some true)) else 0) := by
    intro ρ
    have nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (if ρ i = none then
        G i (Function.update ρ i (some false)) + G i (Function.update ρ i (some true)) else 0) := by
      intro i _
      split_ifs
      · exact add_nonneg (Gnn _ _) (Gnn _ _)
      · exact le_rfl
    by_cases h : ρ ∈ Δ ∧ Lc (rf φ.eval ρ) = 1
    · obtain ⟨hρ, hl⟩ := h
      obtain ⟨i, c, hi, hg⟩ := lit_data φ.eval ρ hl
      have ea : Function.update ρ i (some (!c)) ∈ A := by
        refine Finset.mem_filter.mpr ⟨hΔ ρ hρ i hi _, fun x => ?_⟩
        rw [rf_update _ _ _ _ hi]
        show rf φ.eval ρ _ = false
        rw [hg]; cases c <;> simp [DMFormula.eval]
      have eb : flipR (Function.update ρ i (some (!c))) i ∈ B := by
        have e : flipR (Function.update ρ i (some (!c))) i = Function.update ρ i (some c) := by
          simp [flipR]
        rw [e]
        refine Finset.mem_filter.mpr ⟨hΔ ρ hρ i hi _, fun x => ?_⟩
        rw [rf_update _ _ _ _ hi]
        show rf φ.eval ρ _ = true
        rw [hg]; cases c <;> simp [DMFormula.eval]
      have gv : G i (Function.update ρ i (some (!c))) = W p (Function.update ρ i (some (!c))) := by
        simp only [hG]
        rw [ifp ⟨ea, by simp, eb⟩]
      have t1 : W p (Function.update ρ i (some (!c)))
          ≤ G i (Function.update ρ i (some false)) + G i (Function.update ρ i (some true)) := by
        rw [← gv]
        cases c
        · simp only [Bool.not_false]; linarith [Gnn i (Function.update ρ i (some false))]
        · simp only [Bool.not_true]; linarith [Gnn i (Function.update ρ i (some true))]
      have t2 := Finset.single_le_sum nn (Finset.mem_univ i)
      simp only [hi, ↓reduceIte] at t2
      have t3 := W_update p ρ i (!c) hi
      simp only [hρ, hl, ↓reduceIte, mul_one]
      have : p * W p (Function.update ρ i (some (!c)))
          ≤ p * ∑ i, (if ρ i = none then G i (Function.update ρ i (some false))
            + G i (Function.update ρ i (some true)) else 0) :=
        mul_le_mul_of_nonneg_left (le_trans t1 t2) hp0
      linarith
    · have z : (if ρ ∈ Δ then W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0) else 0) = 0 := by
        by_cases h1 : ρ ∈ Δ
        · have h2 : ¬ Lc (rf φ.eval ρ) = 1 := fun h2 => h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [z, mul_zero]
      exact mul_nonneg hp0 (Finset.sum_nonneg nn)
  have s := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => per ρ)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_comm] at s
  have r : ∑ i : Fin n, ∑ ρ : Fin n → Option Bool, (if ρ i = none then
      G i (Function.update ρ i (some false)) + G i (Function.update ρ i (some true)) else 0)
      ≤ SnW p A B := by
    unfold SnW
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [reindex i (G i)]
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    show (if ρ i = none then 0 else G i ρ) ≤ G i ρ
    by_cases h : ρ i = none
    · rw [ifp h]; exact Gnn i ρ
    · rw [ifn h]
  have mAB : mu p A + mu p B ≤ mu p Δ := by
    unfold mu
    rw [hA, hB, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    have w := W_nonneg p hp0 hp1 ρ
    by_cases h1 : ∀ x, rf φ.eval ρ x = false
    · have h2 : ¬ ∀ x, rf φ.eval ρ x = true := fun h2 => by
        have := h1 (fun _ => true); rw [h2] at this; exact absurd this (by simp)
      rw [ifp h1, ifn h2]; linarith
    · rw [ifn h1]; split_ifs <;> linarith
  have nA := mu_nonneg p hp0 hp1 A
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_6
  have nB := mu_nonneg p hp0 hp1 B
  have nS := SnW_nonneg p hp0 hp1 A B
  have nL : (0 : ℝ) ≤ φ.leaves := Nat.cast_nonneg _
  have sq : SnW p A B ≤ Real.sqrt φ.leaves * (mu p Δ / 2) := by
    have h1 : SnW p A B ^ 2 ≤ (Real.sqrt φ.leaves * (mu p Δ / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt nL]
      have h2 : mu p A * mu p B ≤ (mu p Δ / 2) ^ 2 := by nlinarith [sq_nonneg (mu p A - mu p B)]
      calc SnW p A B ^ 2 ≤ (φ.leaves : ℝ) * (mu p A * mu p B) := K
        _ ≤ (φ.leaves : ℝ) * (mu p Δ / 2) ^ 2 := mul_le_mul_of_nonneg_left h2 nL
    have nD : 0 ≤ mu p Δ := by linarith
    exact (pow_le_pow_iff_left₀ nS (by positivity) (by norm_num)).mp h1
  have fin := le_trans s (mul_le_mul_of_nonneg_left (le_trans r sq) hp0)
  unfold P1
  linarith

/-! ## Exponent 2 with the depth in place of the logarithm -/

def depth : DMFormula n → ℕ
  | DMFormula.lit _ _ => 0
  | DMFormula.and a b => max (depth a) (depth b) + 1
  | DMFormula.or a b => max (depth a) (depth b) + 1

/-- OR when `b` is true, AND when `b` is false. -/
def bop (b u v : Bool) : Bool := if b then (u || v) else (u && v)

private theorem wm__gh_jkivilin_5684d80c_6 : True := trivial

theorem bop_comm (b u v : Bool) : bop b u v = bop b v u := by
  cases b <;> cases u <;> cases v <;> rfl

theorem Lc_congr (g g' : (Fin n → Bool) → Bool) (h : ∀ x, g x = g' x) : Lc g = Lc g' := by
  have : g = g' := funext h
  rw [this]

theorem Lc_const (g : (Fin n → Bool) → Bool) (b : Bool) (h : ∀ x, g x = b) : Lc g = 0 := by
  have := Lc_le_cost g (Sum.inl b) (fun x => (h x).symm)
  simpa using this

theorem Lc_zero_const (g : (Fin n → Bool) → Bool) (r : Res n) (hr : ∀ x, sev r x = g x)
    (h0 : Lc g = 0) : ∃ b : Bool, ∀ x, g x = b := by
  rcases Lc_mem g r hr with ⟨_, hc⟩ | ⟨φ, hl, _⟩
  · exact hc
  · have := leaves_pos φ; omega

theorem Lc_unary (g : (Fin n → Bool) → Bool) (j : Fin n) (h : Bool → Bool)
    (hg : ∀ x, g x = h (x j)) : Lc g ≤ 1 := by
  cases ht : h true <;> cases hf : h false
  · rw [Lc_const g false (fun x => by rw [hg]; cases e : x j <;> simp [ht, hf])]; omega
  · have := Lc_le_cost g (Sum.inr (DMFormula.lit j false)) (fun x => by
      rw [hg]; cases e : x j <;> simp [sev, DMFormula.eval, e, ht, hf])
    simpa [cost, DMFormula.leaves] using this
  · have := Lc_le_cost g (Sum.inr (DMFormula.lit j true)) (fun x => by
      rw [hg]; cases e : x j <;> simp [sev, DMFormula.eval, e, ht, hf])
    simpa [cost, DMFormula.leaves] using this
  · rw [Lc_const g true (fun x => by rw [hg]; cases e : x j <;> simp [ht, hf])]; omega

theorem Lc_bop (b : Bool) (f f1 f2 : (Fin n → Bool) → Bool) (r1 r2 : Res n)
    (h1 : ∀ x, sev r1 x = f1 x) (h2 : ∀ x, sev r2 x = f2 x)
    (hf : ∀ x, f x = bop b (f1 x) (f2 x)) :
    Lc f ≤ Lc f1 + Lc f2 ∧ (Lc f1 = 0 → Lc f ≤ Lc f2) ∧ (Lc f2 = 0 → Lc f ≤ Lc f1) := by
  rcases Lc_mem f1 r1 h1 with ⟨_, b1, hb1⟩ | ⟨φ1, hl1, he1⟩
  · by_cases e : b1 = b
    · have : Lc f = 0 := Lc_const f b (fun x => by rw [hf, hb1, e]; cases b <;> simp [bop])
      omega
    · have : Lc f = Lc f2 := Lc_congr f f2 (fun x => by
        rw [hf, hb1]; cases b <;> cases b1 <;> simp_all [bop])
      omega
  · have p1 := leaves_pos φ1
    rcases Lc_mem f2 r2 h2 with ⟨_, b2, hb2⟩ | ⟨φ2, hl2, he2⟩
    · by_cases e : b2 = b
      · have : Lc f = 0 := Lc_const f b (fun x => by rw [hf, hb2, e]; cases b <;> simp [bop])
        omega
      · have : Lc f = Lc f1 := Lc_congr f f1 (fun x => by
          rw [hf, hb2]; cases b <;> cases b2 <;> simp_all [bop])
        omega
    · have p2 := leaves_pos φ2
      have h := Lc_le_cost f (Sum.inr (if b then DMFormula.or φ1 φ2 else DMFormula.and φ1 φ2))
        (fun x => by rw [hf, ← he1, ← he2]; cases b <;> simp [bop, sev, DMFormula.eval])
      have hw : cost (Sum.inr (if b then DMFormula.or φ1 φ2 else DMFormula.and φ1 φ2) : Res n)
          = φ1.leaves + φ2.leaves := by
        cases b <;> simp [cost, DMFormula.leaves]
      rw [hw] at h
      omega

set_option linter.unusedVariables false in
theorem pointwise (L L1 L2 : ℕ) (h : L ≤ L1 + L2) (h1 : L1 = 0 → L ≤ L2) (h2 : L2 = 0 → L ≤ L1) :
    (if 2 ≤ L then (L : ℝ) else 0) ≤ (if 2 ≤ L1 then (L1 : ℝ) else 0) + (if 2 ≤ L2 then (L2 : ℝ) else 0)
      + 2 * (if L1 = 1 ∧ 2 ≤ L then (1 : ℝ) else 0) + 2 * (if L2 = 1 ∧ 2 ≤ L then (1 : ℝ) else 0) := by
  have key : (if 2 ≤ L then L else 0) ≤ (if 2 ≤ L1 then L1 else 0) + (if 2 ≤ L2 then L2 else 0)
      + 2 * (if L1 = 1 ∧ 2 ≤ L then 1 else 0) + 2 * (if L2 = 1 ∧ 2 ≤ L then 1 else 0) := by
    split_ifs <;> omega
  have := (Nat.cast_le (α := ℝ)).mpr key
  push_cast at this
  exact this

/-- The weight in `Δ` of the restrictions after which a formula of size at least 2 is left, each
counted with that size. -/
noncomputable def M2 (p : ℝ) (φ : DMFormula n) (Δ : Finset (Fin n → Option Bool)) : ℝ :=
  ∑ ρ ∈ Δ, W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (Lc (rf φ.eval ρ) : ℝ) else 0)

theorem swap3 (Δ : Finset (Fin n → Option Bool)) (F : (Fin n → Option Bool) → Fin n → Bool → ℝ) :
    ∑ ρ ∈ Δ, ∑ i : Fin n, ∑ v : Bool, F ρ i v = ∑ i : Fin n, ∑ v : Bool, ∑ ρ ∈ Δ, F ρ i v := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

set_option linter.unusedSimpArgs false in
/-- The side estimate: the weight of the restrictions that turn the part `a` into a literal
while the whole still has size at least 2. -/
theorem sideBound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (a c : DMFormula n) (D : ℕ)
    (hD : depth c + 1 ≤ D)
    (IHc : ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * M2 p c Δ' ≤ 4 * p ^ 2 * (depth c : ℝ) ^ 2 * c.leaves * mu p Δ')
    (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ) :
    (1 - p) ^ 2 * ∑ ρ ∈ Δ, W p ρ * (if Lc (rf a.eval ρ) = 1 ∧
        2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) then (1 : ℝ) else 0)
      ≤ 2 * D * p ^ 2 * Real.sqrt a.leaves * Real.sqrt c.leaves * mu p Δ := by
  classical
  have nμ := mu_nonneg p hp0 hp1 Δ
  have nsa := Real.sqrt_nonneg (a.leaves : ℝ)
  have nsc := Real.sqrt_nonneg (c.leaves : ℝ)
  by_cases hp : p = 1
  · subst hp
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  have t0 : 0 < 1 - p := by
    rcases lt_or_eq_of_le hp1 with h | h
    · linarith
    · exact absurd h hp
  set ind2 : (Fin n → Option Bool) → ℝ := fun ρ => if Lc (rf a.eval ρ) = 1 ∧
      2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) then (1 : ℝ) else 0 with hind2
  set ind1 : (Fin n → Option Bool) → ℝ := fun σ => if 1 ≤ Lc (rf c.eval σ) then (1 : ℝ) else 0
    with hind1
  have i2le : ∀ ρ, ind2 ρ ≤ 1 := fun ρ => by simp only [hind2]; split_ifs <;> norm_num
  have i2nn : ∀ ρ, 0 ≤ ind2 ρ := fun ρ => by simp only [hind2]; split_ifs <;> norm_num
  have i1le : ∀ ρ, ind1 ρ ≤ 1 := fun ρ => by simp only [hind1]; split_ifs <;> norm_num
  have i1nn : ∀ ρ, 0 ≤ ind1 ρ := fun ρ => by simp only [hind1]; split_ifs <;> norm_num
  set Pr : Fin n → Bool → (Fin n → Option Bool) → Prop := fun i v ρ =>
    ρ i = none ∧ ∀ x, rf a.eval ρ x = (if x i = v then !b else b) with hPr
  set Γ : Fin n → Bool → Finset (Fin n → Option Bool) := fun i v => Δ.filter (Pr i v) with hΓ
  set Δ' : Fin n → Bool → Finset (Fin n → Option Bool) := fun i v =>
    (Γ i v).image (fun ρ => Function.update ρ i (some v)) with hΔ'
  have memΓ : ∀ i v ρ, ρ ∈ Γ i v → ρ ∈ Δ ∧ ρ i = none ∧
      ∀ x, rf a.eval ρ x = (if x i = v then !b else b) := by
    intro i v ρ h
    have := Finset.mem_filter.mp h
    exact ⟨this.1, this.2.1, this.2.2⟩
  have filt : ∀ i v, IsFilter (Δ' i v) := by
    intro i v σ hσ j hj u
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hρΔ, hi, hfun⟩ := memΓ i v ρ hρ
    have hji : j ≠ i := by
      intro e; subst e; simp at hj
    have hjn : ρ j = none := by simpa [Function.update_of_ne hji] using hj
    refine Finset.mem_image.mpr ⟨Function.update ρ j (some u), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hΔ ρ hρΔ j hjn u, ?_, fun x => ?_⟩
      · rw [Function.update_of_ne (Ne.symm hji)]; exact hi
      · rw [rf_update _ _ _ _ hjn]
        show rf a.eval ρ _ = _
        rw [hfun, Function.update_of_ne (Ne.symm hji)]
    · exact Function.update_comm hji _ _ _
  have inj : ∀ i v, Set.InjOn (fun ρ : Fin n → Option Bool => Function.update ρ i (some v))
      (Γ i v : Set (Fin n → Option Bool)) := by
    intro i v ρ1 h1 ρ2 h2 h
    have n1 := (memΓ i v ρ1 (Finset.mem_coe.mp h1)).2.1
    have n2 := (memΓ i v ρ2 (Finset.mem_coe.mp h2)).2.1
    have e1 : Function.update (Function.update ρ1 i (some v)) i none = ρ1 := by
      rw [Function.update_idem, ← n1, Function.update_eq_self]
    have e2 : Function.update (Function.update ρ2 i (some v)) i none = ρ2 := by
      rw [Function.update_idem, ← n2, Function.update_eq_self]
    have h' : Function.update ρ1 i (some v) = Function.update ρ2 i (some v) := h
    rw [← e1, ← e2, h']
  have N2 : ∀ i v ρ, ρ ∈ Γ i v → ind2 ρ ≤ ind1 (Function.update ρ i (some v)) := by
    intro i v ρ hρ
    obtain ⟨hρΔ, hi, hfun⟩ := memΓ i v ρ hρ
    by_cases h1 : 1 ≤ Lc (rf c.eval (Function.update ρ i (some v)))
    · simp only [hind1, h1, ↓reduceIte]; exact i2le ρ
    · have h0 : Lc (rf c.eval (Function.update ρ i (some v))) = 0 := by omega
      obtain ⟨k, hk⟩ := Lc_zero_const _ (rs _ c) (sev_rs _ c) h0
      have un := Lc_unary (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) i
        (fun w => if w = v then bop b (!b) k else b) (fun x => by
          show bop b (rf a.eval ρ x) (rf c.eval ρ x) = _
          by_cases hx : x i = v
          · have e : rf c.eval ρ x = k := by
              have := hk x
              rw [rf_update _ _ _ _ hi] at this
              have this' : rf c.eval ρ (Function.update x i v) = k := this
              have e2 : Function.update x i v = x := by rw [← hx, Function.update_eq_self]
              rw [e2] at this'
              exact this'
            rw [hfun, e]; simp [hx]
          · rw [hfun]; simp only [hx, ↓reduceIte]; cases b <;> simp [bop])
      have : ind2 ρ = 0 := by
        simp only [hind2]
        rw [ifn]
        rintro ⟨_, h2⟩
        omega
      rw [this]; exact i1nn _
  have S3 : ∀ i v, (1 - p) / 2 * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ
      ≤ p * ∑ σ ∈ Δ' i v, W p σ * ind1 σ := by
    intro i v
    rw [Finset.sum_image (inj i v), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun ρ hρ => ?_)
    obtain ⟨hρΔ, hi, hfun⟩ := memΓ i v ρ hρ
    have wu := W_update p ρ i v hi
    have i12 := N2 i v ρ hρ
    have w0 := W_nonneg p hp0 hp1 (Function.update ρ i (some v))
    calc (1 - p) / 2 * (W p ρ * ind2 ρ)
        = p * W p (Function.update ρ i (some v)) * ind2 ρ := by rw [← wu]; ring
      _ ≤ p * W p (Function.update ρ i (some v)) * ind1 (Function.update ρ i (some v)) :=
          mul_le_mul_of_nonneg_left i12 (mul_nonneg hp0 w0)
      _ = p * (W p (Function.update ρ i (some v)) * ind1 (Function.update ρ i (some v))) := by
          ring
  have Smu : ∀ i v, (1 - p) / 2 * mu p (Γ i v) = p * mu p (Δ' i v) := by
    intro i v
    unfold mu
    rw [Finset.sum_image (inj i v), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    have wu := W_update p ρ i v (memΓ i v ρ hρ).2.1
    rw [← wu]; ring
  have hDr : (1 : ℝ) ≤ D := by
    have : 1 ≤ D := by omega
    exact_mod_cast this
  have hdc : (depth c : ℝ) ≤ (D : ℝ) - 1 := by
    have : ((depth c + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast hD
    push_cast at this
    linarith
  have ndc : (0 : ℝ) ≤ depth c := Nat.cast_nonneg _
  have N1 : ∀ i v, (1 - p) * ∑ σ ∈ Δ' i v, W p σ * ind1 σ
      ≤ D * (2 * p * Real.sqrt c.leaves) * mu p (Δ' i v) := by
    intro i v
    have hP := litProb p hp0 hp1 c (Δ' i v) (filt i v)
    have hM := IHc (Δ' i v) (filt i v)
    have nμ' := mu_nonneg p hp0 hp1 (Δ' i v)
    have b1 : ∑ σ ∈ Δ' i v, W p σ * ind1 σ ≤ mu p (Δ' i v) := by
      unfold mu
      refine Finset.sum_le_sum (fun σ _ => ?_)
      have := W_nonneg p hp0 hp1 σ
      nlinarith [i1le σ]
    have b2 : ∑ σ ∈ Δ' i v, W p σ * ind1 σ ≤ P1 p c (Δ' i v) + M2 p c (Δ' i v) / 2 := by
      unfold P1 M2
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun σ _ => ?_)
      have w := W_nonneg p hp0 hp1 σ
      simp only [hind1]
      by_cases h2 : 2 ≤ Lc (rf c.eval σ)
      · have h1 : 1 ≤ Lc (rf c.eval σ) := by omega
        have hne : ¬ Lc (rf c.eval σ) = 1 := by omega
        have : (2 : ℝ) ≤ Lc (rf c.eval σ) := by exact_mod_cast h2
        simp only [h1, h2, hne, ↓reduceIte, mul_one, mul_zero, zero_add]
        nlinarith
      · by_cases h1 : Lc (rf c.eval σ) = 1
        · have : 1 ≤ Lc (rf c.eval σ) := by omega
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_7
          simp only [h1, h2, ↓reduceIte, le_refl, mul_one, mul_zero, zero_div, add_zero]
          simp
        · have : ¬ 1 ≤ Lc (rf c.eval σ) := by omega
          simp only [h1, h2, this, ↓reduceIte, mul_zero, zero_div, add_zero, le_refl]
    set Y : ℝ := 2 * p * Real.sqrt c.leaves with hY
    have nY : 0 ≤ Y := by positivity
    have Ysq : Y ^ 2 = 4 * p ^ 2 * c.leaves := by
      rw [hY, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hM' : (1 - p) ^ 2 * M2 p c (Δ' i v) ≤ Y ^ 2 * (depth c : ℝ) ^ 2 * mu p (Δ' i v) := by
      rw [Ysq]; linarith
    have hP' : (1 - p) * P1 p c (Δ' i v) ≤ Y / 2 * mu p (Δ' i v) := by
      rw [hY]; linarith
    by_cases hc : 1 - p ≤ ((D : ℝ) - 1) * Y
    · have : (1 - p) * ∑ σ ∈ Δ' i v, W p σ * ind1 σ ≤ (1 - p) * mu p (Δ' i v) :=
        mul_le_mul_of_nonneg_left b1 t0.le
      nlinarith [mul_le_mul_of_nonneg_right hc nμ', mul_nonneg nY nμ']
    · push Not at hc
      have dsq : (depth c : ℝ) ^ 2 ≤ ((D : ℝ) - 1) ^ 2 := pow_le_pow_left₀ ndc hdc 2
      have nD1 : 0 ≤ (D : ℝ) - 1 := by linarith
      have e1 : (1 - p) * ((1 - p) * M2 p c (Δ' i v))
          ≤ (1 - p) * (Y * ((D : ℝ) - 1) * mu p (Δ' i v)) := by
        have s1 : Y ^ 2 * (depth c : ℝ) ^ 2 * mu p (Δ' i v)
            ≤ Y ^ 2 * ((D : ℝ) - 1) ^ 2 * mu p (Δ' i v) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dsq (by positivity)) nμ'
        have s2 : Y ^ 2 * ((D : ℝ) - 1) ^ 2 * mu p (Δ' i v)
            ≤ (1 - p) * (Y * ((D : ℝ) - 1) * mu p (Δ' i v)) := by
          have : ((D : ℝ) - 1) * Y * (Y * ((D : ℝ) - 1) * mu p (Δ' i v))
              ≤ (1 - p) * (Y * ((D : ℝ) - 1) * mu p (Δ' i v)) :=
            mul_le_mul_of_nonneg_right hc.le (by positivity)
          nlinarith
        nlinarith
      have e2 : (1 - p) * M2 p c (Δ' i v) ≤ Y * ((D : ℝ) - 1) * mu p (Δ' i v) :=
        le_of_mul_le_mul_left e1 t0
      have e3 : (1 - p) * ∑ σ ∈ Δ' i v, W p σ * ind1 σ
          ≤ (1 - p) * (P1 p c (Δ' i v) + M2 p c (Δ' i v) / 2) :=
        mul_le_mul_of_nonneg_left b2 t0.le
      nlinarith [mul_nonneg nY nμ']
  have N5 : ∀ i v, (1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ
      ≤ D * (2 * p * Real.sqrt c.leaves) * mu p (Γ i v) := by
    intro i v
    have a1 := S3 i v
    have a2 := N1 i v
    have a3 := Smu i v
    have h2 : 0 < (1 - p) / 2 := by linarith
    have e : (1 - p) / 2 * ((1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ)
        ≤ (1 - p) / 2 * (D * (2 * p * Real.sqrt c.leaves) * mu p (Γ i v)) := by
      calc (1 - p) / 2 * ((1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ)
          = (1 - p) * ((1 - p) / 2 * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ) := by ring
        _ ≤ (1 - p) * (p * ∑ σ ∈ Δ' i v, W p σ * ind1 σ) :=
            mul_le_mul_of_nonneg_left a1 t0.le
        _ = p * ((1 - p) * ∑ σ ∈ Δ' i v, W p σ * ind1 σ) := by ring
        _ ≤ p * (D * (2 * p * Real.sqrt c.leaves) * mu p (Δ' i v)) :=
            mul_le_mul_of_nonneg_left a2 hp0
        _ = D * (2 * p * Real.sqrt c.leaves) * (p * mu p (Δ' i v)) := by ring
        _ = (1 - p) / 2 * (D * (2 * p * Real.sqrt c.leaves) * mu p (Γ i v)) := by
            rw [← a3]; ring
    exact le_of_mul_le_mul_left e h2
  have cov1 : ∀ ρ, ind2 ρ ≤ ∑ i : Fin n, ∑ v : Bool, (if Pr i v ρ then ind2 ρ else 0) := by
    intro ρ
    have nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∑ v : Bool, (if Pr i v ρ then ind2 ρ else 0) := fun i _ =>
      Finset.sum_nonneg (fun v _ => by split_ifs; exact i2nn ρ; exact le_rfl)
    by_cases h : Lc (rf a.eval ρ) = 1 ∧ 2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x))
    · obtain ⟨i, cc, hi, hg⟩ := lit_data a.eval ρ h.1
      have hP : Pr i (if cc then !b else b) ρ := by
        refine ⟨hi, fun x => ?_⟩
        rw [hg]
        cases cc <;> cases b <;> cases hx : x i <;> simp [DMFormula.eval, hx]
      have t1 := Finset.single_le_sum nn (Finset.mem_univ i)
      have nn2 : ∀ v ∈ (Finset.univ : Finset Bool), 0 ≤ (if Pr i v ρ then ind2 ρ else 0) :=
        fun v _ => by split_ifs; exact i2nn ρ; exact le_rfl
      have t2 := Finset.single_le_sum nn2 (Finset.mem_univ (if cc then !b else b))
      rw [ifp hP] at t2
      exact le_trans t2 t1
    · have : ind2 ρ = 0 := by simp only [hind2]; rw [ifn h]
      rw [this]
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => by split_ifs <;> exact le_rfl))
  have cov2 : ∀ ρ, ∑ i : Fin n, ∑ v : Bool, (if Pr i v ρ then (1 : ℝ) else 0)
      ≤ (if Lc (rf a.eval ρ) = 1 then (1 : ℝ) else 0) := by
    intro ρ
    by_cases hex : ∃ i v, Pr i v ρ
    · obtain ⟨i0, v0, h0⟩ := hex
      have uniq : ∀ i v, Pr i v ρ → i = i0 ∧ v = v0 := by
        intro i v h
        have e : ∀ x : Fin n → Bool, (if x i = v then !b else b) = (if x i0 = v0 then !b else b) :=
          fun x => by rw [← h.2 x, ← h0.2 x]
        have hi : i = i0 := by
          by_contra hne
          have := e (Function.update (fun _ => v) i0 (!v0))
          simp [Function.update_of_ne hne] at this
        subst hi
        refine ⟨rfl, ?_⟩
        have := e (fun _ => v)
        simp only [↓reduceIte] at this
        by_contra hv
        rw [ifn hv] at this
        cases b <;> simp at this
      have hL : Lc (rf a.eval ρ) = 1 := by
        have u1 := Lc_unary (rf a.eval ρ) i0 (fun w => if w = v0 then !b else b) h0.2
        have u2 : Lc (rf a.eval ρ) ≠ 0 := by
          intro hz
          obtain ⟨k, hk⟩ := Lc_zero_const _ (rs ρ a) (sev_rs ρ a) hz
          have x1 := h0.2 (fun _ => v0)
          have x2 := h0.2 (fun _ => !v0)
          rw [hk] at x1 x2
          simp at x1 x2
          rw [x1] at x2
          cases b <;> cases v0 <;> simp at x2
        omega
      rw [ifp hL]
      have le1 : ∀ i v, (if Pr i v ρ then (1 : ℝ) else 0)
          ≤ (if i = i0 then (if v = v0 then (1 : ℝ) else 0) else 0) := by
        intro i v
        by_cases h : Pr i v ρ
        · obtain ⟨e1, e2⟩ := uniq i v h
          rw [ifp h, ifp e1, ifp e2]
        · rw [ifn h]; split_ifs <;> norm_num
      calc ∑ i : Fin n, ∑ v : Bool, (if Pr i v ρ then (1 : ℝ) else 0)
          ≤ ∑ i : Fin n, ∑ v : Bool, (if i = i0 then (if v = v0 then (1 : ℝ) else 0) else 0) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun v _ => le1 i v))
        _ = 1 := by simp
    · push Not at hex
      have : ∑ i : Fin n, ∑ v : Bool, (if Pr i v ρ then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun v _ => ifn (hex i v)))
      rw [this]; split_ifs <;> norm_num
  have X1 : ∑ ρ ∈ Δ, W p ρ * ind2 ρ ≤ ∑ i : Fin n, ∑ v : Bool, ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ := by
    calc ∑ ρ ∈ Δ, W p ρ * ind2 ρ
        ≤ ∑ ρ ∈ Δ, ∑ i : Fin n, ∑ v : Bool, (if Pr i v ρ then W p ρ * ind2 ρ else 0) := by
          refine Finset.sum_le_sum (fun ρ _ => ?_)
          have := mul_le_mul_of_nonneg_left (cov1 ρ) (W_nonneg p hp0 hp1 ρ)
          rw [Finset.mul_sum] at this
          refine le_trans this (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          split_ifs <;> simp
      _ = ∑ i : Fin n, ∑ v : Bool, ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ := by
          rw [swap3]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => ?_))
          rw [hΓ, Finset.sum_filter]
  have X2 : ∑ i : Fin n, ∑ v : Bool, mu p (Γ i v) ≤ P1 p a Δ := by
    unfold P1
    have e : ∑ i : Fin n, ∑ v : Bool, mu p (Γ i v)
        = ∑ ρ ∈ Δ, ∑ i : Fin n, ∑ v : Bool, (if Pr i v ρ then W p ρ else 0) := by
      rw [swap3]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => ?_))
      unfold mu
      rw [hΓ, Finset.sum_filter]
    rw [e]
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    have := mul_le_mul_of_nonneg_left (cov2 ρ) (W_nonneg p hp0 hp1 ρ)
    rw [Finset.mul_sum] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> simp
  have hPa := litProb p hp0 hp1 a Δ hΔ
  have step1 : (1 - p) * ∑ ρ ∈ Δ, W p ρ * ind2 ρ
      ≤ D * (2 * p * Real.sqrt c.leaves) * P1 p a Δ := by
    calc (1 - p) * ∑ ρ ∈ Δ, W p ρ * ind2 ρ
        ≤ (1 - p) * ∑ i : Fin n, ∑ v : Bool, ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ :=
          mul_le_mul_of_nonneg_left X1 t0.le
      _ = ∑ i : Fin n, ∑ v : Bool, (1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
      _ ≤ ∑ i : Fin n, ∑ v : Bool, D * (2 * p * Real.sqrt c.leaves) * mu p (Γ i v) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun v _ => N5 i v))
      _ = D * (2 * p * Real.sqrt c.leaves) * ∑ i : Fin n, ∑ v : Bool, mu p (Γ i v) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
      _ ≤ D * (2 * p * Real.sqrt c.leaves) * P1 p a Δ :=
          mul_le_mul_of_nonneg_left X2 (by positivity)
  have nK : 0 ≤ (D : ℝ) * (2 * p * Real.sqrt c.leaves) := by positivity
  calc (1 - p) ^ 2 * ∑ ρ ∈ Δ, W p ρ * ind2 ρ
      = (1 - p) * ((1 - p) * ∑ ρ ∈ Δ, W p ρ * ind2 ρ) := by ring
    _ ≤ (1 - p) * (D * (2 * p * Real.sqrt c.leaves) * P1 p a Δ) :=
        mul_le_mul_of_nonneg_left step1 t0.le
    _ = D * (2 * p * Real.sqrt c.leaves) * ((1 - p) * P1 p a Δ) := by ring
    _ ≤ D * (2 * p * Real.sqrt c.leaves) * (p * Real.sqrt a.leaves * mu p Δ) :=
        mul_le_mul_of_nonneg_left hPa nK
    _ = 2 * D * p ^ 2 * Real.sqrt a.leaves * Real.sqrt c.leaves * mu p Δ := by ring

private theorem wm__gh_jkivilin_5684d80c_7 : True := trivial

theorem cost_rs_le (ρ : Fin n → Option Bool) (φ : DMFormula n) : cost (rs ρ φ) ≤ φ.leaves := by
  induction φ with
  | lit j c => cases h : ρ j <;> simp [rs, h, cost, DMFormula.leaves]
  | and a b ih1 ih2 =>
    have := cost_sand (rs ρ a) (rs ρ b)
    simp only [rs, DMFormula.leaves]; omega
  | or a b ih1 ih2 =>
    have := cost_sor (rs ρ a) (rs ρ b)
    simp only [rs, DMFormula.leaves]; omega

theorem Lc_rf_le (ρ : Fin n → Option Bool) (φ : DMFormula n) : Lc (rf φ.eval ρ) ≤ φ.leaves :=
  le_trans (Lc_le_cost _ (rs ρ φ) (sev_rs ρ φ)) (cost_rs_le ρ φ)

theorem stepD (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x)) (hs : φ.leaves = a.leaves + c.leaves)
    (hd : depth φ = max (depth a) (depth c) + 1)
    (IHa : ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * M2 p a Δ' ≤ 4 * p ^ 2 * (depth a : ℝ) ^ 2 * a.leaves * mu p Δ')
    (IHc : ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * M2 p c Δ' ≤ 4 * p ^ 2 * (depth c : ℝ) ^ 2 * c.leaves * mu p Δ')
    (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ) :
    (1 - p) ^ 2 * M2 p φ Δ ≤ 4 * p ^ 2 * (depth φ : ℝ) ^ 2 * φ.leaves * mu p Δ := by
  have nμ := mu_nonneg p hp0 hp1 Δ
  have hDa : depth a + 1 ≤ depth φ := by rw [hd]; omega
  have hDc : depth c + 1 ≤ depth φ := by rw [hd]; omega
  have rfφ : ∀ ρ x, rf φ.eval ρ x = bop b (rf a.eval ρ x) (rf c.eval ρ x) := fun ρ x => hφ _
  have eL : ∀ ρ, Lc (rf φ.eval ρ) = Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) :=
    fun ρ => Lc_congr _ _ (rfφ ρ)
  have eL' : ∀ ρ, Lc (rf φ.eval ρ) = Lc (fun x => bop b (rf c.eval ρ x) (rf a.eval ρ x)) :=
    fun ρ => Lc_congr _ _ (fun x => by rw [rfφ, bop_comm])
  have per : ∀ ρ, W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (Lc (rf φ.eval ρ) : ℝ) else 0)
      ≤ W p ρ * (if 2 ≤ Lc (rf a.eval ρ) then (Lc (rf a.eval ρ) : ℝ) else 0)
        + W p ρ * (if 2 ≤ Lc (rf c.eval ρ) then (Lc (rf c.eval ρ) : ℝ) else 0)
        + 2 * (W p ρ * (if Lc (rf a.eval ρ) = 1 ∧
            2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) then (1 : ℝ) else 0))
        + 2 * (W p ρ * (if Lc (rf c.eval ρ) = 1 ∧
            2 ≤ Lc (fun x => bop b (rf c.eval ρ x) (rf a.eval ρ x)) then (1 : ℝ) else 0)) := by
    intro ρ
    obtain ⟨k1, k2, k3⟩ := Lc_bop b (rf φ.eval ρ) (rf a.eval ρ) (rf c.eval ρ) (rs ρ a) (rs ρ c)
      (sev_rs ρ a) (sev_rs ρ c) (rfφ ρ)
    have pw := pointwise _ _ _ k1 k2 k3
    rw [← eL ρ, ← eL' ρ]
    have := mul_le_mul_of_nonneg_left pw (W_nonneg p hp0 hp1 ρ)
    linarith
  have s := Finset.sum_le_sum (fun ρ (_ : ρ ∈ Δ) => per ρ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s
  have sb1 := sideBound p hp0 hp1 b a c (depth φ) hDc IHc Δ hΔ
  have sb2 := sideBound p hp0 hp1 b c a (depth φ) hDa IHa Δ hΔ
  have ia := IHa Δ hΔ
  have ic := IHc Δ hΔ
  have t2 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
  have sm := mul_le_mul_of_nonneg_left s t2
  have hDr : (1 : ℝ) ≤ depth φ := by
    have : 1 ≤ depth φ := by omega
    exact_mod_cast this
  have ha : (depth a : ℝ) ≤ (depth φ : ℝ) - 1 := by
    have : ((depth a + 1 : ℕ) : ℝ) ≤ depth φ := by exact_mod_cast hDa
    push_cast at this; linarith
  have hc : (depth c : ℝ) ≤ (depth φ : ℝ) - 1 := by
    have : ((depth c + 1 : ℕ) : ℝ) ≤ depth φ := by exact_mod_cast hDc
    push_cast at this; linarith
  have na : (0 : ℝ) ≤ depth a := Nat.cast_nonneg _
  have nc : (0 : ℝ) ≤ depth c := Nat.cast_nonneg _
  have nsa : (0 : ℝ) ≤ a.leaves := Nat.cast_nonneg _
  have nsc : (0 : ℝ) ≤ c.leaves := Nat.cast_nonneg _
  have qa := Real.sq_sqrt nsa
  have qc := Real.sq_sqrt nsc
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_8
  have r2 : 2 * (Real.sqrt a.leaves * Real.sqrt c.leaves) ≤ (a.leaves : ℝ) + c.leaves := by
    nlinarith [sq_nonneg (Real.sqrt (a.leaves : ℝ) - Real.sqrt (c.leaves : ℝ))]
  have da2 : (depth a : ℝ) ^ 2 ≤ ((depth φ : ℝ) - 1) ^ 2 := pow_le_pow_left₀ na ha 2
  have dc2 : (depth c : ℝ) ^ 2 ≤ ((depth φ : ℝ) - 1) ^ 2 := pow_le_pow_left₀ nc hc 2
  have hsr : (φ.leaves : ℝ) = (a.leaves : ℝ) + c.leaves := by exact_mod_cast hs
  have B : (depth a : ℝ) ^ 2 * a.leaves + (depth c : ℝ) ^ 2 * c.leaves
      + 2 * (depth φ : ℝ) * (Real.sqrt a.leaves * Real.sqrt c.leaves)
      ≤ (depth φ : ℝ) ^ 2 * φ.leaves := by
    rw [hsr]
    have e1 := mul_le_mul_of_nonneg_right da2 nsa
    have e2 := mul_le_mul_of_nonneg_right dc2 nsc
    have e3 : 2 * (depth φ : ℝ) * (Real.sqrt a.leaves * Real.sqrt c.leaves)
        ≤ (depth φ : ℝ) * ((a.leaves : ℝ) + c.leaves) := by nlinarith
    nlinarith
  have np : 0 ≤ 4 * p ^ 2 * mu p Δ := by positivity
  have Bm := mul_le_mul_of_nonneg_left B np
  unfold M2 at ia ic ⊢
  linarith [sm, sb1, sb2, ia, ic, Bm]

/-- Exponent 2 with the depth: inside any filter, the expected size of what is left (sizes below
2 not counted) is at most `q² d² L` times the weight of the filter, `q = 2p/(1-p)`. -/
theorem thmD (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    ∀ Δ : Finset (Fin n → Option Bool), IsFilter Δ →
      (1 - p) ^ 2 * M2 p φ Δ ≤ 4 * p ^ 2 * (depth φ : ℝ) ^ 2 * φ.leaves * mu p Δ := by
  induction φ with
  | lit j d =>
    intro Δ _
    have z : M2 p (DMFormula.lit j d) Δ = 0 := by
      unfold M2
      apply Finset.sum_eq_zero
      intro ρ _
      have := Lc_rf_le ρ (DMFormula.lit j d)
      simp only [DMFormula.leaves] at this
      rw [ifn (by omega), mul_zero]
    rw [z]
    simp [depth]
  | and a c ih1 ih2 =>
    exact stepD p hp0 hp1 false _ a c (fun x => by simp [DMFormula.eval, bop])
      (by simp [DMFormula.leaves]) (by simp [depth]) ih1 ih2
  | or a c ih1 ih2 =>
    exact stepD p hp0 hp1 true _ a c (fun x => by simp [DMFormula.eval, bop])
      (by simp [DMFormula.leaves]) (by simp [depth]) ih1 ih2

private theorem wm__gh_jkivilin_5684d80c_8 : True := trivial

theorem univ_filter : IsFilter (Finset.univ : Finset (Fin n → Option Bool)) :=
  fun _ _ _ _ _ => Finset.mem_univ _

theorem mu_univ (p : ℝ) : mu p (Finset.univ : Finset (Fin n → Option Bool)) = 1 := sumW p

/-- The expected size after a random restriction, for every `p`: at most
`17 p² L (d + 1)² + 1`, with `d` the depth of the formula. -/
theorem expected_depth (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
      ≤ 17 * p ^ 2 * φ.leaves * ((depth φ : ℝ) + 1) ^ 2 + 1 := by
  have nL : (0 : ℝ) ≤ φ.leaves := Nat.cast_nonneg _
  have nd : (0 : ℝ) ≤ depth φ := Nat.cast_nonneg _
  have L1 : (1 : ℝ) ≤ φ.leaves := by exact_mod_cast leaves_pos φ
  by_cases hp : p ≤ 1 / 2
  · have D := thmD p hp0 hp1 φ Finset.univ univ_filter
    rw [mu_univ, mul_one] at D
    have P := literal_prob φ p hp0 hp1
    have split : ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
        = M2 p φ Finset.univ
          + ∑ ρ : Fin n → Option Bool, W p ρ * (if Lc (rf φ.eval ρ) = 1 then (1 : ℝ) else 0) := by
      unfold M2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      by_cases h2 : 2 ≤ Lc (rf φ.eval ρ)
      · have : ¬ Lc (rf φ.eval ρ) = 1 := by omega
        rw [ifp h2, ifn this]; ring
      · by_cases h1 : Lc (rf φ.eval ρ) = 1
        · rw [ifn h2, ifp h1, h1]; simp
        · have : Lc (rf φ.eval ρ) = 0 := by omega
          rw [ifn h2, ifn h1, this]; simp
    rw [split]
    have t : (1 : ℝ) / 4 ≤ (1 - p) ^ 2 := by nlinarith
    have nM : 0 ≤ M2 p φ Finset.univ := by
      unfold M2
      refine Finset.sum_nonneg (fun ρ _ => mul_nonneg (W_nonneg p hp0 hp1 ρ) ?_)
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have M : M2 p φ Finset.univ ≤ 16 * p ^ 2 * (depth φ : ℝ) ^ 2 * φ.leaves := by nlinarith
    have s : p * Real.sqrt φ.leaves ≤ (p ^ 2 * φ.leaves + 1) / 2 := by
      have := Real.sq_sqrt nL
      nlinarith [sq_nonneg (p * Real.sqrt (φ.leaves : ℝ) - 1)]
    have e : 16 * p ^ 2 * (depth φ : ℝ) ^ 2 * φ.leaves + p ^ 2 * φ.leaves
        ≤ 17 * p ^ 2 * φ.leaves * ((depth φ : ℝ) + 1) ^ 2 := by
      have : 0 ≤ p ^ 2 * φ.leaves := by positivity
      nlinarith [mul_nonneg this nd, mul_nonneg this (sq_nonneg (depth φ : ℝ))]
    have : 0 ≤ p ^ 2 * (φ.leaves : ℝ) := by positivity
    linarith
  · push Not at hp
    have b : ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ) ≤ φ.leaves := by
      calc ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
          ≤ ∑ ρ : Fin n → Option Bool, W p ρ * (φ.leaves : ℝ) :=
            Finset.sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left
              (by exact_mod_cast Lc_rf_le ρ φ) (W_nonneg p hp0 hp1 ρ))
        _ = φ.leaves := by rw [← Finset.sum_mul, sumW, one_mul]
    have : (φ.leaves : ℝ) ≤ 17 * p ^ 2 * φ.leaves * ((depth φ : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((depth φ : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : (1 : ℝ) / 4 ≤ p ^ 2 := by nlinarith
      have h3 : (1 : ℝ) / 4 ≤ p ^ 2 * ((depth φ : ℝ) + 1) ^ 2 := by nlinarith
      have h4 := mul_nonneg nL (sub_nonneg.mpr h3)
      linarith
    linarith

theorem card_fixed (ρ : Fin n → Option Bool) :
    (Finset.univ.filter (fun i => ρ i ≠ none)).card = n - st ρ := by
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp [st]

theorem weight_cast (a b : ℕ) (hb : 0 < b) (ρ : Fin n → Option Bool) :
    (2 * (a : ℝ)) ^ st ρ * ((b : ℝ) - a) ^ (n - st ρ)
      = (2 * (b : ℝ)) ^ n * W ((a : ℝ) / b) ρ := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have l := st_le ρ
  obtain ⟨m, hm⟩ : ∃ m, n = st ρ + m := ⟨n - st ρ, by omega⟩
  have e1 : n - st ρ = m := by omega
  have e2 : (2 * (b : ℝ)) ^ n = (2 * (b : ℝ)) ^ st ρ * (2 * (b : ℝ)) ^ m := by
    rw [← pow_add, ← hm]
  unfold W
  rw [e1, e2]
  have g1 : (2 * (b : ℝ)) ^ st ρ * ((a : ℝ) / b) ^ st ρ = (2 * (a : ℝ)) ^ st ρ := by
    rw [← mul_pow]; congr 1; field_simp
  have g2 : (2 * (b : ℝ)) ^ m * ((1 - (a : ℝ) / b) / 2) ^ m = ((b : ℝ) - a) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  rw [← g1, ← g2]
  ring

/-- The hub's SHRINK-2 statement with `(depth + 1)²` in place of the power of the logarithm,
with c = 17 and c' = 1: exponent 2 for every formula, at the price of its depth. -/
theorem shrink_depth_hub : ∀ (n a b : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n), a ≤ b → ∃ s : (Fin n → Option Bool) → ℕ, (∀ ρ : Fin n → Option Bool, (∃ k : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = k) ∨ ∃ ψ : PEqualNP.MetaComplexity.DMFormula n, ψ.leaves ≤ s ρ ∧ ∀ x : Fin n → Bool, ψ.eval x = φ.eval (fun i => (ρ i).getD (x i))) ∧ b ^ 2 * ∑ ρ : Fin n → Option Bool, (2 * a) ^ (Finset.univ.filter (fun i => ρ i = none)).card * (b - a) ^ (Finset.univ.filter (fun i => ρ i ≠ none)).card * s ρ ≤ (2 * b) ^ n * (17 * a ^ 2 * φ.leaves * (depth φ + 1) ^ 2 + b ^ 2) := by
  intro n a b φ hab
  refine ⟨fun ρ => Lc (rf φ.eval ρ), fun ρ => ?_, ?_⟩
  · rcases Lc_mem (rf φ.eval ρ) (rs ρ φ) (sev_rs ρ φ) with ⟨_, k, hk⟩ | h
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr h
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · have hbr : (0 : ℝ) < b := by exact_mod_cast hb
      have hp0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
      have hp1 : (a : ℝ) / b ≤ 1 := by
        rw [div_le_one hbr]; exact_mod_cast hab
      have E := expected_depth ((a : ℝ) / b) hp0 hp1 φ
      have realIneq : (b : ℝ) ^ 2 * ∑ ρ : Fin n → Option Bool,
          (2 * (a : ℝ)) ^ st ρ * ((b : ℝ) - a) ^ (n - st ρ) * (Lc (rf φ.eval ρ) : ℝ)
          ≤ (2 * (b : ℝ)) ^ n * (17 * (a : ℝ) ^ 2 * φ.leaves * ((depth φ : ℝ) + 1) ^ 2 + (b : ℝ) ^ 2) := by
        have e : ∑ ρ : Fin n → Option Bool,
            (2 * (a : ℝ)) ^ st ρ * ((b : ℝ) - a) ^ (n - st ρ) * (Lc (rf φ.eval ρ) : ℝ)
            = (2 * (b : ℝ)) ^ n * ∑ ρ : Fin n → Option Bool,
              W ((a : ℝ) / b) ρ * (Lc (rf φ.eval ρ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          rw [weight_cast a b hb ρ]; ring
        rw [e]
        have n2 : (0 : ℝ) ≤ (2 * (b : ℝ)) ^ n := by positivity
        have nb : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
        have Eb := mul_le_mul_of_nonneg_left E nb
        have pa : (b : ℝ) ^ 2 * (17 * ((a : ℝ) / b) ^ 2 * φ.leaves * ((depth φ : ℝ) + 1) ^ 2 + 1)
            = 17 * (a : ℝ) ^ 2 * φ.leaves * ((depth φ : ℝ) + 1) ^ 2 + (b : ℝ) ^ 2 := by
          field_simp
        rw [pa] at Eb
        calc (b : ℝ) ^ 2 * ((2 * (b : ℝ)) ^ n * ∑ ρ : Fin n → Option Bool,
              W ((a : ℝ) / b) ρ * (Lc (rf φ.eval ρ) : ℝ))
            = (2 * (b : ℝ)) ^ n * ((b : ℝ) ^ 2 * ∑ ρ : Fin n → Option Bool,
              W ((a : ℝ) / b) ρ * (Lc (rf φ.eval ρ) : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left Eb n2
      have goalN : b ^ 2 * ∑ ρ : Fin n → Option Bool,
          (2 * a) ^ st ρ * (b - a) ^ (n - st ρ) * Lc (rf φ.eval ρ)
          ≤ (2 * b) ^ n * (17 * a ^ 2 * φ.leaves * (depth φ + 1) ^ 2 + b ^ 2) := by
        have := realIneq
        rw [← Nat.cast_le (α := ℝ)]
        push_cast [Nat.cast_sub hab]
        exact this
      simp_rw [card_fixed]
      exact goalN

/-- The hub's SHRINK-2 statement itself, for the formulas whose depth is at most `K` times the
logarithm of their size (balanced formulas): c = 17 K², c' = 1, e = 2. -/
theorem shrink2_balanced (K : ℕ) : ∃ c c' e : ℕ, ∀ (n a b : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n), a ≤ b → depth φ + 1 ≤ K * (Nat.log 2 φ.leaves + 1) → ∃ s : (Fin n → Option Bool) → ℕ, (∀ ρ : Fin n → Option Bool, (∃ k : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = k) ∨ ∃ ψ : PEqualNP.MetaComplexity.DMFormula n, ψ.leaves ≤ s ρ ∧ ∀ x : Fin n → Bool, ψ.eval x = φ.eval (fun i => (ρ i).getD (x i))) ∧ b ^ 2 * ∑ ρ : Fin n → Option Bool, (2 * a) ^ (Finset.univ.filter (fun i => ρ i = none)).card * (b - a) ^ (Finset.univ.filter (fun i => ρ i ≠ none)).card * s ρ ≤ (2 * b) ^ n * (c * a ^ 2 * φ.leaves * (Nat.log 2 φ.leaves + 1) ^ e + c' * b ^ 2) := by
  refine ⟨17 * K ^ 2, 1, 2, fun n a b φ hab hd => ?_⟩
  obtain ⟨s, h1, h2⟩ := shrink_depth_hub n a b φ hab
  refine ⟨s, h1, le_trans h2 (Nat.mul_le_mul_left _ ?_)⟩
  have hsq : (depth φ + 1) ^ 2 ≤ (K * (Nat.log 2 φ.leaves + 1)) ^ 2 := Nat.pow_le_pow_left hd 2
  have e : 17 * K ^ 2 * a ^ 2 * φ.leaves * (Nat.log 2 φ.leaves + 1) ^ 2
      = 17 * a ^ 2 * φ.leaves * (K * (Nat.log 2 φ.leaves + 1)) ^ 2 := by ring
  rw [e, one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsq) _

/-! ## Balancing: depth O(log L) at size L^(1+ε) -/

def depthR : Res n → ℕ
  | Sum.inl _ => 0
  | Sum.inr φ => depth φ

theorem depth_sand (a b : Res n) : depthR (sand a b) ≤ max (depthR a) (depthR b) + 1 := by
  rcases a with (_ | _) | φ <;> rcases b with (_ | _) | ψ <;> simp [sand, depthR, depth]

theorem depth_sor (a b : Res n) : depthR (sor a b) ≤ max (depthR a) (depthR b) + 1 := by
  rcases a with (_ | _) | φ <;> rcases b with (_ | _) | ψ <;> simp [sor, depthR, depth]

theorem sev_inr (φ : DMFormula n) (x : Fin n → Bool) : sev (Sum.inr φ : Res n) x = φ.eval x := rfl

/-- Cut a formula at a subformula `G` on its heavy path: `F = (G ∧ C1) ∨ C0`, where `G` has at
least `T` leaves (if `F` has) and the two children of `G` have fewer than `T`. -/
theorem split (T : ℕ) : ∀ F : DMFormula n, ∃ (G : DMFormula n) (C1 C0 : Res n),
    (∀ A B, G = DMFormula.and A B → A.leaves < T ∧ B.leaves < T) ∧
    (∀ A B, G = DMFormula.or A B → A.leaves < T ∧ B.leaves < T) ∧
    min T F.leaves ≤ G.leaves ∧ cost C1 + G.leaves ≤ F.leaves ∧ cost C0 + G.leaves ≤ F.leaves ∧
    ∀ x, F.eval x = ((G.eval x && sev C1 x) || sev C0 x) := by
  intro F
  induction F with
  | lit j c =>
    refine ⟨DMFormula.lit j c, Sum.inl true, Sum.inl false, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B h; cases h
    · intro A B h; cases h
    · exact min_le_right _ _
    · simp [cost]
    · simp [cost]
    · intro x; simp [sev]
  | and A B ihA ihB =>
    by_cases h : A.leaves < T ∧ B.leaves < T
    · refine ⟨DMFormula.and A B, Sum.inl true, Sum.inl false, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro A' B' e; cases e; exact h
      · intro A' B' e; cases e
      · exact min_le_right _ _
      · simp [cost]
      · simp [cost]
      · intro x; simp [sev]
    · by_cases hA : T ≤ A.leaves
      · obtain ⟨G, C1, C0, g1, g2, g3, g4, g5, g6⟩ := ihA
        refine ⟨G, sand C1 (Sum.inr B), sand C0 (Sum.inr B), g1, g2, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_left hA] at g3
          exact le_trans (min_le_left _ _) g3
        · have := cost_sand C1 (Sum.inr B); simp only [cost, DMFormula.leaves] at *; omega
        · have := cost_sand C0 (Sum.inr B); simp only [cost, DMFormula.leaves] at *; omega
        · intro x
          rw [show (DMFormula.and A B).eval x = (A.eval x && B.eval x) from rfl, g6 x,
            sev_sand, sev_sand, sev_inr]
          cases G.eval x <;> cases sev C1 x <;> cases sev C0 x <;> cases B.eval x <;> rfl
      · have hB : T ≤ B.leaves := by omega
        obtain ⟨G, C1, C0, g1, g2, g3, g4, g5, g6⟩ := ihB
        refine ⟨G, sand (Sum.inr A) C1, sand (Sum.inr A) C0, g1, g2, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_left hB] at g3
          exact le_trans (min_le_left _ _) g3
        · have := cost_sand (Sum.inr A) C1; simp only [cost, DMFormula.leaves] at *; omega
        · have := cost_sand (Sum.inr A) C0; simp only [cost, DMFormula.leaves] at *; omega
        · intro x
          rw [show (DMFormula.and A B).eval x = (A.eval x && B.eval x) from rfl, g6 x,
            sev_sand, sev_sand, sev_inr]
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_9
          cases G.eval x <;> cases sev C1 x <;> cases sev C0 x <;> cases A.eval x <;> rfl
  | or A B ihA ihB =>
    by_cases h : A.leaves < T ∧ B.leaves < T
    · refine ⟨DMFormula.or A B, Sum.inl true, Sum.inl false, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro A' B' e; cases e
      · intro A' B' e; cases e; exact h
      · exact min_le_right _ _
      · simp [cost]
      · simp [cost]
      · intro x; simp [sev]
    · by_cases hA : T ≤ A.leaves
      · obtain ⟨G, C1, C0, g1, g2, g3, g4, g5, g6⟩ := ihA
        refine ⟨G, C1, sor C0 (Sum.inr B), g1, g2, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_left hA] at g3
          exact le_trans (min_le_left _ _) g3
        · simp only [DMFormula.leaves]; omega
        · have := cost_sor C0 (Sum.inr B); simp only [cost, DMFormula.leaves] at *; omega
        · intro x
          rw [show (DMFormula.or A B).eval x = (A.eval x || B.eval x) from rfl, g6 x,
            sev_sor, sev_inr]
          cases G.eval x <;> cases sev C1 x <;> cases sev C0 x <;> cases B.eval x <;> rfl
      · have hB : T ≤ B.leaves := by omega
        obtain ⟨G, C1, C0, g1, g2, g3, g4, g5, g6⟩ := ihB
        refine ⟨G, C1, sor (Sum.inr A) C0, g1, g2, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_left hB] at g3
          exact le_trans (min_le_left _ _) g3
        · simp only [DMFormula.leaves]; omega
        · have := cost_sor (Sum.inr A) C0; simp only [cost, DMFormula.leaves] at *; omega
        · intro x
          rw [show (DMFormula.or A B).eval x = (A.eval x || B.eval x) from rfl, g6 x,
            sev_sor, sev_inr]
          cases G.eval x <;> cases sev C1 x <;> cases sev C0 x <;> cases A.eval x <;> rfl

/-- The size inequality of the recursion: two parts of `G`, two copies of a small context. -/
theorem sizeIneq (ε : ℝ) (hε : 0 < ε) (g1 g2 c1 c0 c L Kr : ℝ) (h1 : 0 ≤ g1) (h2 : 0 ≤ g2)
    (h3 : 0 ≤ c1) (h4 : 0 ≤ c0) (hK : 0 < Kr) (hsum : g1 + g2 + c ≤ L) (hc1 : c1 ≤ c)
    (hc0 : c0 ≤ c) (hcK : c * Kr ≤ L) (hKε : 2 ≤ Kr ^ ε) :
    g1 ^ (1 + ε) + g2 ^ (1 + ε) + c1 ^ (1 + ε) + c0 ^ (1 + ε) ≤ L ^ (1 + ε) := by
  have hc : 0 ≤ c := le_trans h3 hc1
  have hL : 0 ≤ L := by linarith
  have ne : (1 : ℝ) + ε ≠ 0 := by linarith
  have ex : ∀ x : ℝ, 0 ≤ x → x ^ (1 + ε) = x * x ^ ε := fun x hx => Real.rpow_one_add' hx ne
  have Le := Real.rpow_nonneg hL ε
  have m1 : g1 ^ ε ≤ L ^ ε := Real.rpow_le_rpow h1 (by linarith) hε.le
  have m2 : g2 ^ ε ≤ L ^ ε := Real.rpow_le_rpow h2 (by linarith) hε.le
  have cK : c ≤ L / Kr := by rw [le_div_iff₀ hK]; exact hcK
  have m3 : c ^ ε ≤ L ^ ε / 2 := by
    calc c ^ ε ≤ (L / Kr) ^ ε := Real.rpow_le_rpow hc cK hε.le
      _ = L ^ ε / Kr ^ ε := Real.div_rpow hL hK.le ε
      _ ≤ L ^ ε / 2 := div_le_div_of_nonneg_left Le (by norm_num) hKε
  have m4 : c1 ^ ε ≤ L ^ ε / 2 := le_trans (Real.rpow_le_rpow h3 hc1 hε.le) m3
  have m5 : c0 ^ ε ≤ L ^ ε / 2 := le_trans (Real.rpow_le_rpow h4 hc0 hε.le) m3
  rw [ex g1 h1, ex g2 h2, ex c1 h3, ex c0 h4, ex L hL]
  have a1 := mul_le_mul_of_nonneg_left m1 h1
  have a2 := mul_le_mul_of_nonneg_left m2 h2
  have a3 : c1 * c1 ^ ε ≤ c * (L ^ ε / 2) :=
    mul_le_mul hc1 m4 (Real.rpow_nonneg h3 ε) hc
  have a4 : c0 * c0 ^ ε ≤ c * (L ^ ε / 2) :=
    mul_le_mul hc0 m5 (Real.rpow_nonneg h4 ε) hc
  have a5 := mul_le_mul_of_nonneg_right hsum Le
  nlinarith

private theorem wm__gh_jkivilin_5684d80c_9 : True := trivial

theorem shrinkT (K L x t : ℕ) (hK : 0 < K) (hx : x * K ≤ L * (K - 1))
    (hL : L * (K - 1) ^ (t + 1) ≤ K ^ (t + 1)) : x * (K - 1) ^ t ≤ K ^ t := by
  apply Nat.le_of_mul_le_mul_left _ hK
  calc K * (x * (K - 1) ^ t) = (x * K) * (K - 1) ^ t := by ring
    _ ≤ (L * (K - 1)) * (K - 1) ^ t := Nat.mul_le_mul_right _ hx
    _ = L * (K - 1) ^ (t + 1) := by ring
    _ ≤ K ^ (t + 1) := hL
    _ = K * K ^ t := by ring

theorem ctxK (K L c : ℕ) (hK : 2 ≤ K) (h : c ≤ L / K) : c * K ≤ L * (K - 1) := by
  have h1 : c * K ≤ L / K * K := Nat.mul_le_mul_right K h
  have h2 : L / K * K ≤ L := Nat.div_mul_le_self L K
  have h3 : L * 1 ≤ L * (K - 1) := Nat.mul_le_mul_left L (by omega)
  omega

theorem childK (K L a : ℕ) (hK : 2 ≤ K) (h : a < L - L / K) : a * K ≤ L * (K - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hd := Nat.div_add_mod L (k + 1)
  have hr := Nat.mod_lt L (Nat.succ_pos k)
  have h' : a + L / (k + 1) + 1 ≤ L := by omega
  have hm := Nat.mul_le_mul_right (k + 1) h'
  simp only [Nat.add_sub_cancel]
  nlinarith [hm, hd, hr]

theorem leaves_one_depth (φ : DMFormula n) (h : φ.leaves = 1) : depth φ = 0 := by
  cases φ with
  | lit j c => rfl
  | and a b => have := leaves_pos a; have := leaves_pos b; simp only [DMFormula.leaves] at h; omega
  | or a b => have := leaves_pos a; have := leaves_pos b; simp only [DMFormula.leaves] at h; omega

/-- Balancing, for constants and formulas together: an equivalent one of size at most
`L ^ (1 + ε)` whose depth is at most `3 t` whenever `L ≤ (K / (K - 1)) ^ t`. -/
theorem balRes (ε : ℝ) (hε : 0 < ε) (K : ℕ) (hK : 2 ≤ K) (hKε : (2 : ℝ) ≤ (K : ℝ) ^ ε) :
    ∀ L : ℕ, ∀ r : Res n, cost r = L → ∃ r' : Res n, (∀ x, sev r' x = sev r x) ∧
      (cost r' : ℝ) ≤ (L : ℝ) ^ (1 + ε) ∧ ∀ t : ℕ, L * (K - 1) ^ t ≤ K ^ t → depthR r' ≤ 3 * t := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro r hr
    have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    rcases r with b | F
    · refine ⟨Sum.inl b, fun _ => rfl, ?_, fun t _ => by simp [depthR]⟩
      simp only [cost, Nat.cast_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · have hL : F.leaves = L := hr
      by_cases h1 : L ≤ 1
      · have hL1 : L = 1 := by have := leaves_pos F; omega
        refine ⟨Sum.inr F, fun _ => rfl, ?_, fun t _ => ?_⟩
        · simp [cost, hL, hL1]
        · simp only [depthR]
          rw [leaves_one_depth F (by omega)]; omega
      · have hL2 : 2 ≤ L := by omega
        obtain ⟨G, C1, C0, gA, gO, g3, g4, g5, g6⟩ := split (L - L / K) F
        have hT : L - L / K ≤ L := Nat.sub_le _ _
        rw [hL, min_eq_left hT] at g3
        rw [hL] at g4 g5
        have Gpos := leaves_pos G
        have hdiv : L / K ≤ L := Nat.div_le_self _ _
        have c1 : cost C1 ≤ L / K := by omega
        have c0 : cost C0 ≤ L / K := by omega
        obtain ⟨C1', e1, s1, d1⟩ := ih (cost C1) (by omega) C1 rfl
        obtain ⟨C0', e0, s0, d0⟩ := ih (cost C0) (by omega) C0 rfl
        have hG' : ∃ (G' : Res n) (g1 g2 : ℕ), (∀ x, sev G' x = G.eval x) ∧ g1 + g2 ≤ G.leaves ∧
            (cost G' : ℝ) ≤ (g1 : ℝ) ^ (1 + ε) + (g2 : ℝ) ^ (1 + ε) ∧
            ∀ t, L * (K - 1) ^ (t + 1) ≤ K ^ (t + 1) → depthR G' ≤ 3 * t + 1 := by
          cases G with
          | lit j c =>
            refine ⟨Sum.inr (DMFormula.lit j c), 1, 0, fun _ => rfl, by simp [DMFormula.leaves],
              ?_, fun t _ => by simp [depthR, depth]⟩
            have : (0 : ℝ) ^ (1 + ε) = 0 := Real.zero_rpow (by linarith)
            simp [cost, DMFormula.leaves, this]
          | and A B =>
            obtain ⟨hAl, hBl⟩ := gA A B rfl
            obtain ⟨A', ea, sa, da⟩ := ih A.leaves (by omega) (Sum.inr A) rfl
            obtain ⟨B', eb, sb, db⟩ := ih B.leaves (by omega) (Sum.inr B) rfl
            refine ⟨sand A' B', A.leaves, B.leaves, ?_, by simp [DMFormula.leaves], ?_, ?_⟩
            · intro x; rw [sev_sand, ea, eb]; rfl
            · have hc : ((cost (sand A' B') : ℕ) : ℝ) ≤ (cost A' : ℝ) + cost B' := by
                exact_mod_cast cost_sand A' B'
              linarith
            · intro t ht
              have h1 := da t (shrinkT K L A.leaves t (by omega) (childK K L _ hK hAl) ht)
              have h2 := db t (shrinkT K L B.leaves t (by omega) (childK K L _ hK hBl) ht)
              have := depth_sand A' B'
              omega
          | or A B =>
            obtain ⟨hAl, hBl⟩ := gO A B rfl
            obtain ⟨A', ea, sa, da⟩ := ih A.leaves (by omega) (Sum.inr A) rfl
            obtain ⟨B', eb, sb, db⟩ := ih B.leaves (by omega) (Sum.inr B) rfl
            refine ⟨sor A' B', A.leaves, B.leaves, ?_, by simp [DMFormula.leaves], ?_, ?_⟩
            · intro x; rw [sev_sor, ea, eb]; rfl
            · have hc : ((cost (sor A' B') : ℕ) : ℝ) ≤ (cost A' : ℝ) + cost B' := by
                exact_mod_cast cost_sor A' B'
              linarith
            · intro t ht
              have h1 := da t (shrinkT K L A.leaves t (by omega) (childK K L _ hK hAl) ht)
              have h2 := db t (shrinkT K L B.leaves t (by omega) (childK K L _ hK hBl) ht)
              have := depth_sor A' B'
              omega
        obtain ⟨G', g1, g2, eG, hg, sG, dG⟩ := hG'
        refine ⟨sor (sand G' C1') C0', ?_, ?_, ?_⟩
        · intro x
          rw [sev_sor, sev_sand, eG, e1, e0]
          exact (g6 x).symm
        · have hc : ((cost (sor (sand G' C1') C0') : ℕ) : ℝ)
              ≤ (cost G' : ℝ) + cost C1' + cost C0' := by
            have a1 := cost_sor (sand G' C1') C0'
            have a2 := cost_sand G' C1'
            exact_mod_cast (by omega : cost (sor (sand G' C1') C0') ≤ cost G' + cost C1' + cost C0')
          have hsum : (g1 : ℝ) + g2 + ((L - G.leaves : ℕ) : ℝ) ≤ L := by
            exact_mod_cast (by omega : g1 + g2 + (L - G.leaves) ≤ L)
          have hc1 : (cost C1 : ℝ) ≤ ((L - G.leaves : ℕ) : ℝ) := by
            exact_mod_cast (by omega : cost C1 ≤ L - G.leaves)
          have hc0 : (cost C0 : ℝ) ≤ ((L - G.leaves : ℕ) : ℝ) := by
            exact_mod_cast (by omega : cost C0 ≤ L - G.leaves)
          have hcK : ((L - G.leaves : ℕ) : ℝ) * K ≤ L := by
            have h1 : (L - G.leaves) * K ≤ L / K * K := Nat.mul_le_mul_right K (by omega)
            have h2 : L / K * K ≤ L := Nat.div_mul_le_self L K
            exact_mod_cast le_trans h1 h2
          have := sizeIneq ε hε g1 g2 (cost C1) (cost C0) ((L - G.leaves : ℕ) : ℝ) L K
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            hKr hsum hc1 hc0 hcK hKε
          linarith
        · intro t ht
          cases t with
          | zero => simp at ht; omega
          | succ t =>
            have h1 := d1 t (shrinkT K L _ t (by omega) (ctxK K L _ hK c1) ht)
            have h0 := d0 t (shrinkT K L _ t (by omega) (ctxK K L _ hK c0) ht)
            have hg := dG t ht
            have a1 := depth_sor (sand G' C1') C0'
            have a2 := depth_sand G' C1'
            omega

theorem twoK (k : ℕ) : ∀ m : ℕ, k ^ (m + 1) + (m + 1) * k ^ m ≤ (k + 1) ^ (m + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : (k + 1) ^ (m + 1 + 1) = (k + 1) * (k + 1) ^ (m + 1) := by ring
    have h := Nat.mul_le_mul_left (k + 1) ih
    have e2 : k ^ (m + 1 + 1) + (m + 1 + 1) * k ^ (m + 1)
        ≤ (k + 1) * (k ^ (m + 1) + (m + 1) * k ^ m) := by
      have : (k + 1) * (k ^ (m + 1) + (m + 1) * k ^ m)
          = k ^ (m + 1 + 1) + (m + 1 + 1) * k ^ (m + 1) + (m + 1) * k ^ m := by ring
      omega
    rw [e1]
    exact le_trans e2 h

theorem KK (K : ℕ) (hK : 2 ≤ K) : 2 * (K - 1) ^ K ≤ K ^ K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := twoK k k
  have e : k ^ (k + 1) = k * k ^ k := by ring
  have : k * k ^ k ≤ (k + 1) * k ^ k := Nat.mul_le_mul_right _ (by omega)
  omega

theorem tK (K L m : ℕ) (hK : 2 ≤ K) (hL : L ≤ 2 ^ m) : L * (K - 1) ^ (K * m) ≤ K ^ (K * m) := by
  calc L * (K - 1) ^ (K * m) ≤ 2 ^ m * (K - 1) ^ (K * m) := Nat.mul_le_mul_right _ hL
    _ = (2 * (K - 1) ^ K) ^ m := by rw [mul_pow, pow_mul]
    _ ≤ (K ^ K) ^ m := Nat.pow_le_pow_left (KK K hK) m
    _ = K ^ (K * m) := by rw [pow_mul]

def firstVar : DMFormula n → Fin n
  | DMFormula.lit i _ => i
  | DMFormula.and a _ => firstVar a
  | DMFormula.or a _ => firstVar a

/-- Balancing: for every ε > 0 there is c such that every formula with L leaves has an equivalent
formula with at most `L ^ (1 + ε)` leaves and depth at most `c * (log2 L + 1)`. -/
theorem balance (ε : ℝ) (hε : 0 < ε) : ∃ c : ℕ, ∀ (n : ℕ) (φ : DMFormula n),
    ∃ ψ : DMFormula n, (∀ x, ψ.eval x = φ.eval x) ∧
      (ψ.leaves : ℝ) ≤ (φ.leaves : ℝ) ^ (1 + ε) ∧ depth ψ ≤ c * (Nat.log 2 φ.leaves + 1) := by
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / ε))
  set K : ℕ := max K0 2 with hKdef
  have hK : 2 ≤ K := le_max_right _ _
  have hKε : (2 : ℝ) ≤ (K : ℝ) ^ ε := by
    have h1 : (2 : ℝ) ^ (1 / ε) ≤ (K : ℝ) := by
      have : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left K0 2
      linarith
    have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε = 2 := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
    rw [h2] at h3
    exact h3
  refine ⟨3 * K, fun n φ => ?_⟩
  obtain ⟨r', er, sr, dr⟩ := balRes ε hε K hK hKε φ.leaves (Sum.inr φ) rfl
  have hlog : φ.leaves ≤ 2 ^ (Nat.log 2 φ.leaves + 1) :=
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_10
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hd := dr (K * (Nat.log 2 φ.leaves + 1)) (tK K _ _ hK hlog)
  have L1 := leaves_pos φ
  rcases r' with b | ψ
  · have hL2 : 2 ≤ φ.leaves := by
      cases φ with
      | lit j d =>
        exfalso
        have x1 := er (fun _ => true)
        have x2 := er (fun _ => false)
        simp only [sev, DMFormula.eval] at x1 x2
        cases d <;> cases b <;> simp at x1 x2
      | and A B => have := leaves_pos A; have := leaves_pos B; simp only [DMFormula.leaves]; omega
      | or A B => have := leaves_pos A; have := leaves_pos B; simp only [DMFormula.leaves]; omega
    have hLr : (2 : ℝ) ≤ φ.leaves := by exact_mod_cast hL2
    have hpow : (φ.leaves : ℝ) ≤ (φ.leaves : ℝ) ^ (1 + ε) :=
      Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    have hm : 1 ≤ 3 * K * (Nat.log 2 φ.leaves + 1) := by
      have : 1 ≤ K := by omega
      nlinarith
    cases b
    · refine ⟨DMFormula.and (DMFormula.lit (firstVar φ) true) (DMFormula.lit (firstVar φ) false),
        fun x => ?_, ?_, ?_⟩
      · have hx := er x
        simp only [sev] at hx
        rw [← hx]; simp [DMFormula.eval]
      · simp only [DMFormula.leaves]; push_cast; linarith
      · simp only [depth]; omega
    · refine ⟨DMFormula.or (DMFormula.lit (firstVar φ) true) (DMFormula.lit (firstVar φ) false),
        fun x => ?_, ?_, ?_⟩
      · have hx := er x
        simp only [sev] at hx
        rw [← hx]; simp [DMFormula.eval]
      · simp only [DMFormula.leaves]; push_cast; linarith
      · simp only [depth]; omega
  · refine ⟨ψ, er, sr, ?_⟩
    simp only [depthR] at hd
    calc depth ψ ≤ 3 * (K * (Nat.log 2 φ.leaves + 1)) := hd
      _ = 3 * K * (Nat.log 2 φ.leaves + 1) := by ring

/-- Exponent 2 for all formulas, at the price of `L ^ ε`: the expected size after a random
restriction is at most `C p² L^(1+ε) (log2 L + 1)² + 1`. -/
theorem shrink_all (ε : ℝ) (hε : 0 < ε) : ∃ C : ℕ, ∀ (n : ℕ) (φ : DMFormula n) (p : ℝ),
    0 ≤ p → p ≤ 1 → ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
      ≤ C * p ^ 2 * (φ.leaves : ℝ) ^ (1 + ε) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + 1 := by
  obtain ⟨c, hc⟩ := balance ε hε
  refine ⟨17 * (c + 1) ^ 2, fun n φ p hp0 hp1 => ?_⟩
  obtain ⟨ψ, he, hs, hd⟩ := hc n φ
  have efun : ψ.eval = φ.eval := funext he
  have E := expected_depth p hp0 hp1 ψ
  rw [efun] at E
  have m1 : (1 : ℝ) ≤ (Nat.log 2 φ.leaves : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (Nat.log 2 φ.leaves : ℝ) := Nat.cast_nonneg _
    linarith
  have hdr : (depth ψ : ℝ) + 1 ≤ ((c : ℝ) + 1) * ((Nat.log 2 φ.leaves : ℝ) + 1) := by
    have : ((depth ψ : ℕ) : ℝ) ≤ ((c * (Nat.log 2 φ.leaves + 1) : ℕ) : ℝ) := by exact_mod_cast hd
    push_cast at this
    nlinarith
  have nd : (0 : ℝ) ≤ (depth ψ : ℝ) + 1 := by positivity
  have sq : ((depth ψ : ℝ) + 1) ^ 2 ≤ (((c : ℝ) + 1) * ((Nat.log 2 φ.leaves : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ nd hdr 2
  have nψ : (0 : ℝ) ≤ ψ.leaves := Nat.cast_nonneg _
  have np : 0 ≤ 17 * p ^ 2 := by positivity
  calc ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
      ≤ 17 * p ^ 2 * ψ.leaves * ((depth ψ : ℝ) + 1) ^ 2 + 1 := E
    _ ≤ 17 * p ^ 2 * (φ.leaves : ℝ) ^ (1 + ε)
          * (((c : ℝ) + 1) * ((Nat.log 2 φ.leaves : ℝ) + 1)) ^ 2 + 1 := by
        have a1 : 17 * p ^ 2 * (ψ.leaves : ℝ) ≤ 17 * p ^ 2 * (φ.leaves : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hs np
        have a2 := mul_le_mul a1 sq (sq_nonneg _) (by positivity)
        linarith
    _ = ((17 * (c + 1) ^ 2 : ℕ) : ℝ) * p ^ 2 * (φ.leaves : ℝ) ^ (1 + ε)
          * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + 1 := by
        push_cast; ring

/-- The SHRINK-2 shape for all formulas with `L ^ (1 + 1/j)` where SHRINK-2 has `L`: the number
`M` below satisfies `M ^ j ≤ L ^ (j + 1)`. -/
theorem shrink_all_hub (j : ℕ) (hj : 1 ≤ j) : ∃ c c' : ℕ, ∀ (n a b : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n), a ≤ b → ∃ s : (Fin n → Option Bool) → ℕ, (∀ ρ : Fin n → Option Bool, (∃ k : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = k) ∨ ∃ ψ : PEqualNP.MetaComplexity.DMFormula n, ψ.leaves ≤ s ρ ∧ ∀ x : Fin n → Bool, ψ.eval x = φ.eval (fun i => (ρ i).getD (x i))) ∧ ∃ M : ℕ, M ^ j ≤ φ.leaves ^ (j + 1) ∧ b ^ 2 * ∑ ρ : Fin n → Option Bool, (2 * a) ^ (Finset.univ.filter (fun i => ρ i = none)).card * (b - a) ^ (Finset.univ.filter (fun i => ρ i ≠ none)).card * s ρ ≤ (2 * b) ^ n * (c * a ^ 2 * M * (Nat.log 2 φ.leaves + 1) ^ 2 + c' * b ^ 2) := by
  have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨c, hc⟩ := balance (1 / (j : ℝ)) (by positivity)
  refine ⟨17 * (c + 1) ^ 2, 1, fun n a b φ hab => ?_⟩
  obtain ⟨ψ, he, hs, hd⟩ := hc n φ
  obtain ⟨s, h1, h2⟩ := shrink_depth_hub n a b ψ hab
  refine ⟨s, fun ρ => ?_, ψ.leaves, ?_, ?_⟩
  · rcases h1 ρ with ⟨k, hk⟩ | ⟨χ, hl, hx⟩
    · exact Or.inl ⟨k, fun x => by rw [← he]; exact hk x⟩
    · exact Or.inr ⟨χ, hl, fun x => by rw [hx, he]⟩
  · have nL : (0 : ℝ) ≤ φ.leaves := Nat.cast_nonneg _
    have hr : ((ψ.leaves : ℝ)) ^ j ≤ ((φ.leaves : ℝ) ^ (1 + 1 / (j : ℝ))) ^ j :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hs j
    have e : ((φ.leaves : ℝ) ^ (1 + 1 / (j : ℝ))) ^ j = (φ.leaves : ℝ) ^ (j + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul nL]
      have : (1 + 1 / (j : ℝ)) * (j : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [this, Real.rpow_natCast]
    rw [e] at hr
    exact_mod_cast hr
  · refine le_trans h2 (Nat.mul_le_mul_left _ ?_)
    have hsq : (depth ψ + 1) ^ 2 ≤ ((c + 1) * (Nat.log 2 φ.leaves + 1)) ^ 2 := by
      apply Nat.pow_le_pow_left
      nlinarith
    have e : 17 * (c + 1) ^ 2 * a ^ 2 * ψ.leaves * (Nat.log 2 φ.leaves + 1) ^ 2
        = 17 * a ^ 2 * ψ.leaves * ((c + 1) * (Nat.log 2 φ.leaves + 1)) ^ 2 := by ring
    rw [e, one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsq) _

/-! ## A hard function, by counting -/

/-- The tokens of the prefix code of a formula: AND, OR, or a literal. -/
abbrev Tok (m : ℕ) := Bool ⊕ (Fin m × Bool)

private theorem wm__gh_jkivilin_5684d80c_10 : True := trivial

def enc {m : ℕ} : DMFormula m → List (Tok m)
  | DMFormula.lit i b => [Sum.inr (i, b)]
  | DMFormula.and a b => Sum.inl false :: (enc a ++ enc b)
  | DMFormula.or a b => Sum.inl true :: (enc a ++ enc b)

theorem enc_inj {m : ℕ} : ∀ (φ ψ : DMFormula m) (l1 l2 : List (Tok m)),
    enc φ ++ l1 = enc ψ ++ l2 → φ = ψ ∧ l1 = l2 := by
  intro φ
  induction φ with
  | lit i b =>
    intro ψ l1 l2 h
    cases ψ with
    | lit j c =>
      simp only [enc, List.singleton_append, List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      subst h1; subst h2
      exact ⟨rfl, h3⟩
    | and a c => simp [enc] at h
    | or a c => simp [enc] at h
  | and a c iha ihc =>
    intro ψ l1 l2 h
    cases ψ with
    | lit j d => simp [enc] at h
    | and a' c' =>
      simp only [enc, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨e1, h2⟩ := iha a' _ _ h
      obtain ⟨e2, h3⟩ := ihc c' _ _ h2
      subst e1; subst e2
      exact ⟨rfl, h3⟩
    | or a' c' => simp [enc] at h
  | or a c iha ihc =>
    intro ψ l1 l2 h
    cases ψ with
    | lit j d => simp [enc] at h
    | and a' c' => simp [enc] at h
    | or a' c' =>
      simp only [enc, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨e1, h2⟩ := iha a' _ _ h
      obtain ⟨e2, h3⟩ := ihc c' _ _ h2
      subst e1; subst e2
      exact ⟨rfl, h3⟩

theorem enc_length {m : ℕ} (φ : DMFormula m) : (enc φ).length + 1 = 2 * φ.leaves := by
  induction φ with
  | lit i b => simp [enc, DMFormula.leaves]
  | and a c iha ihc => simp only [enc, List.length_cons, List.length_append, DMFormula.leaves]; omega
  | or a c iha ihc => simp only [enc, List.length_cons, List.length_append, DMFormula.leaves]; omega

/-- The code of a constant or a formula, padded to a fixed length. -/
def code {m : ℕ} (S : ℕ) : Res m → Bool ⊕ (Fin (2 * S) → Option (Tok m))
  | Sum.inl b => Sum.inl b
  | Sum.inr φ => Sum.inr (fun i => (enc φ)[i.val]?)

theorem code_inj {m : ℕ} (S : ℕ) (r1 r2 : Res m) (h1 : cost r1 ≤ S) (h2 : cost r2 ≤ S)
    (h : code S r1 = code S r2) : r1 = r2 := by
  rcases r1 with b1 | φ1 <;> rcases r2 with b2 | φ2
  · simp only [code, Sum.inl.injEq] at h; rw [h]
  · simp [code] at h
  · simp [code] at h
  · simp only [code, Sum.inr.injEq] at h
    have l1 := enc_length φ1
    have l2 := enc_length φ2
    simp only [cost] at h1 h2
    have e : enc φ1 = enc φ2 := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 2 * S
      · exact congrFun h ⟨k, hk⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have := enc_inj φ1 φ2 [] [] (by simpa using e)
    rw [this.1]

/-- The point of `Fin (2 ^ m)` with the binary digits `z`. -/
def addrZ {m : ℕ} (z : Fin m → Bool) : Fin (2 ^ m) :=
  finFunctionFinEquiv (fun j => if z j then (1 : Fin 2) else 0)

theorem addrZ_surj {m : ℕ} : Function.Surjective (addrZ (m := m)) := by
  intro k
  refine ⟨fun j => decide (finFunctionFinEquiv.symm k j = 1), ?_⟩
  unfold addrZ
  have : (fun j => if decide (finFunctionFinEquiv.symm k j = 1) = true then (1 : Fin 2) else 0)
      = finFunctionFinEquiv.symm k := by
    funext j
    have h2 : ∀ a : Fin 2, (if decide (a = 1) = true then (1 : Fin 2) else 0) = a := by decide
    exact h2 _
  rw [this, Equiv.apply_symm_apply]

/-- If there are more truth tables than codes, some truth table has no formula with at most `S`
leaves (and is not constant). -/
theorem exists_hard (m S : ℕ) (hS : 2 + (2 * m + 3) ^ (2 * S) < 2 ^ (2 ^ m)) :
    ∃ T : Fin (2 ^ m) → Bool, ∀ r : Res m, cost r ≤ S → ¬ ∀ z, sev r z = T (addrZ z) := by
  classical
  by_contra hno
  push Not at hno
  choose f hf1 hf2 using hno
  have inj : Function.Injective (fun T : Fin (2 ^ m) → Bool => code S (f T)) := by
    intro T1 T2 h
    have e := code_inj S (f T1) (f T2) (hf1 T1) (hf1 T2) h
    funext k
    obtain ⟨z, rfl⟩ := addrZ_surj k
    rw [← hf2 T1 z, ← hf2 T2 z, e]
  have c := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod] at c
  have e : 2 + m * 2 + 1 = 2 * m + 3 := by ring
  rw [e] at c
  omega

theorem difp {α : Type} {c : Prop} [Decidable c] (h : c) {t : c → α} {e : ¬ c → α} :
    dite c t e = t h := by simp [h]

/-! ## Substituting literals and constants -/

/-- Replace each input by a constant or by a literal on `m` other inputs. -/
def subst {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) : DMFormula n → Res m
  | DMFormula.lit j c =>
    match σ j with
    | Sum.inl b => Sum.inl (if c then b else !b)
    | Sum.inr (i, d) => Sum.inr (DMFormula.lit i (if c then d else !d))
  | DMFormula.and a b => sand (subst σ a) (subst σ b)
  | DMFormula.or a b => sor (subst σ a) (subst σ b)

def valσ {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) (z : Fin m → Bool) : Fin n → Bool :=
  fun j => match σ j with
    | Sum.inl b => b
    | Sum.inr (i, d) => if d then z i else !z i

theorem sev_subst {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) (φ : DMFormula n)
    (z : Fin m → Bool) : sev (subst σ φ) z = φ.eval (valσ σ z) := by
  induction φ with
  | lit j c =>
    simp only [subst, valσ, DMFormula.eval]
    rcases h : σ j with b | ⟨i, d⟩
    · cases c <;> simp [sev]
    · cases c <;> cases d <;> simp [sev, DMFormula.eval]
  | and a b ih1 ih2 => simp [subst, sev_sand, ih1, ih2, DMFormula.eval]
  | or a b ih1 ih2 => simp [subst, sev_sor, ih1, ih2, DMFormula.eval]

theorem cost_subst {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) (φ : DMFormula n) :
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_11
    cost (subst σ φ) ≤ φ.leaves := by
  induction φ with
  | lit j c =>
    simp only [subst, DMFormula.leaves]
    rcases h : σ j with b | ⟨i, d⟩ <;> simp [cost, DMFormula.leaves]
  | and a b ih1 ih2 =>
    have := cost_sand (subst σ a) (subst σ b)
    simp only [subst, DMFormula.leaves]; omega
  | or a b ih1 ih2 =>
    have := cost_sor (subst σ a) (subst σ b)
    simp only [subst, DMFormula.leaves]; omega

/-- The probability that a random restriction fixes every input of the set `B`. -/
theorem prob_fixed (p : ℝ) (B : Finset (Fin n)) :
    ∑ ρ : Fin n → Option Bool, W p ρ * (if ∀ i ∈ B, ρ i ≠ none then (1 : ℝ) else 0)
      = (1 - p) ^ B.card := by
  classical
  set θ : Fin n → Option Bool → ℝ := fun i o =>
    (match o with | none => p | some _ => (1 - p) / 2)
      * (if i ∈ B → o ≠ none then (1 : ℝ) else 0) with hθ
  have term : ∀ ρ : Fin n → Option Bool, ∏ i, θ i (ρ i)
      = W p ρ * (if ∀ i ∈ B, ρ i ≠ none then (1 : ℝ) else 0) := by
    intro ρ
    simp only [hθ]
    rw [Finset.prod_mul_distrib, prodW, Fintype.prod_boole]
    congr 1
    by_cases h : ∀ i ∈ B, ρ i ≠ none
    · rw [ifp h]; simp only [ite_eq_left_iff]; intro h'; exact absurd h h'
    · rw [ifn h]; simp only [ite_eq_right_iff]; intro h'; exact absurd h' h
  have one : ∀ i : Fin n, ∑ o : Option Bool, θ i o = if i ∈ B then (1 - p) else 1 := by
    intro i
    simp only [hθ, Fintype.sum_option, Fintype.sum_bool]
    by_cases h : i ∈ B
    · simp [h]
    · simp [h]
  have h1 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Option Bool))) θ
  rw [Fintype.piFinset_univ] at h1
  simp_rw [term, one] at h1
  rw [← h1, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-! ## Andreev's function in the hub's layout -/

/-- Andreev's function on `(m + 1) * 2 ^ m` inputs, in the hub's words: the first `2 ^ m` inputs
are a truth table, the other `m` blocks of `2 ^ m` inputs give by their parities an address. -/
def andr (m : ℕ) (x : Fin ((m + 1) * 2 ^ m) → Bool) : Bool :=
  let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false

private theorem wm__gh_jkivilin_5684d80c_11 : True := trivial

theorem idx_lt (m : ℕ) (j : Fin m) (k : Fin (2 ^ m)) :
    (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m := by
  have h1 : (j.val + 1 + 1) * 2 ^ m ≤ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
  have h2 := k.isLt
  nlinarith

/-- The input number `k` of the block `j`. -/
def idx (m : ℕ) (j : Fin m) (k : Fin (2 ^ m)) : Fin ((m + 1) * 2 ^ m) :=
  ⟨(j.val + 1) * 2 ^ m + k.val, idx_lt m j k⟩

theorem tab_lt (m : ℕ) (i : Fin (2 ^ m)) : i.val < (m + 1) * 2 ^ m := by
  have := i.isLt
  nlinarith [Nat.zero_le (m * 2 ^ m)]

/-- The entry `i` of the truth table. -/
def tab (m : ℕ) (i : Fin (2 ^ m)) : Fin ((m + 1) * 2 ^ m) := ⟨i.val, tab_lt m i⟩

theorem idx_inj (m : ℕ) (j j' : Fin m) (k k' : Fin (2 ^ m)) (h : idx m j k = idx m j' k') :
    j = j' ∧ k = k' := by
  have hv : (j.val + 1) * 2 ^ m + k.val = (j'.val + 1) * 2 ^ m + k'.val := congrArg Fin.val h
  have hk := k.isLt
  have hk' := k'.isLt
  have hj : j.val = j'.val := by
    rcases Nat.lt_trichotomy j.val j'.val with c | c | c
    · have := Nat.mul_le_mul_right (2 ^ m) (by omega : j.val + 1 + 1 ≤ j'.val + 1)
      nlinarith
    · exact c
    · have := Nat.mul_le_mul_right (2 ^ m) (by omega : j'.val + 1 + 1 ≤ j.val + 1)
      nlinarith
  refine ⟨Fin.ext hj, Fin.ext ?_⟩
  rw [hj] at hv
  omega

theorem idx_ge (m : ℕ) (j : Fin m) (k : Fin (2 ^ m)) : 2 ^ m ≤ (idx m j k).val := by
  show 2 ^ m ≤ (j.val + 1) * 2 ^ m + k.val
  nlinarith [Nat.zero_le (j.val * 2 ^ m)]

/-- The parity of the block `j`. -/
def par (m : ℕ) (x : Fin ((m + 1) * 2 ^ m) → Bool) (j : Fin m) : Bool :=
  decide ((Finset.univ.filter (fun k : Fin (2 ^ m) => x (idx m j k) = true)).card % 2 = 1)

theorem addrZ_val {m : ℕ} (z : Fin m → Bool) :
    (addrZ z).val = ∑ j : Fin m, if z j then 2 ^ j.val else 0 := by
  unfold addrZ
  rw [finFunctionFinEquiv_apply_val]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : z j <;> simp [h]

theorem andr_eq (m : ℕ) (x : Fin ((m + 1) * 2 ^ m) → Bool) :
    andr m x = x (tab m (addrZ (par m x))) := by
  have e : (∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0)
      = (addrZ (par m x)).val := by
    rw [addrZ_val]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e2 : (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true))
        = Finset.univ.filter (fun k : Fin (2 ^ m) => x (idx m j k) = true) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, difp (idx_lt m j k)]
      rfl
    rw [e2]
    simp [par]
  unfold andr
  simp only [e]
  rw [difp (tab_lt m _)]
  rfl

theorem difn {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {t : c → α} {e : ¬ c → α} :
    dite c t e = e h := by simp [h]

def substR {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) : Res n → Res m
  | Sum.inl b => Sum.inl b
  | Sum.inr ψ => subst σ ψ

theorem sev_substR {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) (r : Res n) (z : Fin m → Bool) :
    sev (substR σ r) z = sev r (valσ σ z) := by
  rcases r with b | ψ
  · rfl
  · exact sev_subst σ ψ z

theorem cost_substR {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) (r : Res n) :
    cost (substR σ r) ≤ cost r := by
  rcases r with b | ψ
  · exact le_rfl
  · exact cost_subst σ ψ

/-- The restriction that writes the truth table `T` into the first block. -/
def rhoT (m : ℕ) (T : Fin (2 ^ m) → Bool) : Fin ((m + 1) * 2 ^ m) → Option Bool :=
  fun i => if h : i.val < 2 ^ m then some (T ⟨i.val, h⟩) else none

/-- Andreev's function with the truth table `T` written in. -/
def gT (m : ℕ) (T : Fin (2 ^ m) → Bool) (x : Fin ((m + 1) * 2 ^ m) → Bool) : Bool :=
  andr m (fun i => (rhoT m T i).getD (x i))

theorem gT_eq (m : ℕ) (T : Fin (2 ^ m) → Bool) (x : Fin ((m + 1) * 2 ^ m) → Bool) :
    gT m T x = T (addrZ (par m x)) := by
  unfold gT
  rw [andr_eq]
  have hp : par m (fun i => (rhoT m T i).getD (x i)) = par m x := by
    funext j
    unfold par
    have : ∀ k : Fin (2 ^ m), (rhoT m T (idx m j k)).getD (x (idx m j k)) = x (idx m j k) := by
      intro k
      have hge := idx_ge m j k
      unfold rhoT
      rw [difn (by omega)]
      rfl
    simp only [this]
  rw [hp]
  have hk := (addrZ (par m x)).isLt
  show (rhoT m T (tab m (addrZ (par m x)))).getD _ = _
  unfold rhoT
  rw [difp (show (tab m (addrZ (par m x))).val < 2 ^ m from hk)]
  rfl

/-- If the restriction leaves a free input in every block, what is left of Andreev's function
with a hard truth table still needs more than `S` leaves. -/
theorem hardStar (m S : ℕ) (T : Fin (2 ^ m) → Bool)
    (hT : ∀ r : Res m, cost r ≤ S → ¬ ∀ z, sev r z = T (addrZ z))
    (ρ : Fin ((m + 1) * 2 ^ m) → Option Bool) (kst : Fin m → Fin (2 ^ m))
    (hst : ∀ j, ρ (idx m j (kst j)) = none) (r : Res ((m + 1) * 2 ^ m))
    (hr : ∀ x, sev r x = gT m T (fun i => (ρ i).getD (x i))) : S < cost r := by
  classical
  by_contra hle
  have hle' : cost r ≤ S := by omega
  set c : Fin m → Bool := fun j => decide ((Finset.univ.filter (fun k : Fin (2 ^ m) =>
    k ≠ kst j ∧ (ρ (idx m j k)).getD false = true)).card % 2 = 1) with hc
  set σ : Fin ((m + 1) * 2 ^ m) → Bool ⊕ (Fin m × Bool) := fun i =>
    if h : ∃ j, i = idx m j (kst j) then Sum.inr (h.choose, !c h.choose) else Sum.inl false with hσ
  have σ_star : ∀ j, σ (idx m j (kst j)) = Sum.inr (j, !c j) := by
    intro j
    have hex : ∃ j', idx m j (kst j) = idx m j' (kst j') := ⟨j, rfl⟩
    simp only [hσ]
    rw [difp hex]
    have := (idx_inj m _ _ _ _ hex.choose_spec).1
    rw [← this]
  have σ_other : ∀ j k, k ≠ kst j → σ (idx m j k) = Sum.inl false := by
    intro j k hk
    simp only [hσ]
    rw [difn]
    rintro ⟨j', hj'⟩
    obtain ⟨e1, e2⟩ := idx_inj m _ _ _ _ hj'
    subst e1
    exact hk e2
  have hpar : ∀ z : Fin m → Bool, par m (fun i => (ρ i).getD (valσ σ z i)) = z := by
    intro z
    funext j
    unfold par
    have y_other : ∀ k, k ≠ kst j → ((ρ (idx m j k)).getD (valσ σ z (idx m j k)) = true
        ↔ (ρ (idx m j k)).getD false = true) := by
      intro k hk
      simp only [valσ, σ_other j k hk]
    have y_star : (ρ (idx m j (kst j))).getD (valσ σ z (idx m j (kst j)))
        = (if !c j then z j else !z j) := by
      rw [hst j]
      simp only [Option.getD_none, valσ, σ_star j]
    have split := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
      (fun k : Fin (2 ^ m) => (ρ (idx m j k)).getD (valσ σ z (idx m j k)) = true))
      (fun k => k = kst j)
    have e1 : ((Finset.univ.filter (fun k : Fin (2 ^ m) =>
        (ρ (idx m j k)).getD (valσ σ z (idx m j k)) = true)).filter (fun k => k = kst j)).card
        = if (if !c j then z j else !z j) = true then 1 else 0 := by
      by_cases hv : (if !c j then z j else !z j) = true
      · rw [ifp hv, Finset.card_eq_one]
        refine ⟨kst j, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨by rw [y_star]; exact hv, rfl⟩
      · rw [ifn hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk hk2
        have h1 := (Finset.mem_filter.mp hk).2
        rw [hk2, y_star] at h1
        exact hv h1
    have e2 : ((Finset.univ.filter (fun k : Fin (2 ^ m) =>
        (ρ (idx m j k)).getD (valσ σ z (idx m j k)) = true)).filter (fun k => ¬ k = kst j))
        = Finset.univ.filter (fun k : Fin (2 ^ m) =>
          k ≠ kst j ∧ (ρ (idx m j k)).getD false = true) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (y_other k h2).mp h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨(y_other k h1).mpr h2, h1⟩
    rw [e1, e2] at split
    have hcj : c j = decide ((Finset.univ.filter (fun k : Fin (2 ^ m) =>
        k ≠ kst j ∧ (ρ (idx m j k)).getD false = true)).card % 2 = 1) := rfl
    rw [← split]
    generalize (Finset.univ.filter (fun k : Fin (2 ^ m) =>
        k ≠ kst j ∧ (ρ (idx m j k)).getD false = true)).card = A at hcj ⊢
    by_cases hA : A % 2 = 1
    · have : c j = true := by rw [hcj]; simp [hA]
      rw [this]
      cases hz : z j <;> simp <;> omega
    · have : c j = false := by rw [hcj]; simp [hA]
      rw [this]
      cases hz : z j <;> simp <;> omega
  have key : ∀ z, sev (substR σ r) z = T (addrZ z) := by
    intro z
    rw [sev_substR, hr, gT_eq, hpar z]
  exact hT _ (le_trans (cost_substR σ r) hle') key

/-- A random restriction leaves a free input in every block with probability at least
`1 - m (1 - p) ^ (2 ^ m)`. -/
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_12
theorem probStar (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (m : ℝ) * (1 - p) ^ (2 ^ m)
      ≤ ∑ ρ : Fin ((m + 1) * 2 ^ m) → Option Bool,
          W p ρ * (if ∀ j : Fin m, ∃ k, ρ (idx m j k) = none then (1 : ℝ) else 0) := by
  classical
  set B : Fin m → Finset (Fin ((m + 1) * 2 ^ m)) := fun j => Finset.univ.image (idx m j) with hB
  have cB : ∀ j, (B j).card = 2 ^ m := by
    intro j
    rw [hB, Finset.card_image_of_injective _ (fun k k' h => (idx_inj m j j k k' h).2)]
    simp
  have pw : ∀ ρ : Fin ((m + 1) * 2 ^ m) → Option Bool, (1 : ℝ)
      ≤ (if ∀ j : Fin m, ∃ k, ρ (idx m j k) = none then (1 : ℝ) else 0)
        + ∑ j : Fin m, (if ∀ i ∈ B j, ρ i ≠ none then (1 : ℝ) else 0) := by
    intro ρ
    have nn : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        (0 : ℝ) ≤ (if ∀ i ∈ B j, ρ i ≠ none then (1 : ℝ) else 0) := fun j _ => by
      split_ifs <;> norm_num
    by_cases h : ∀ j : Fin m, ∃ k, ρ (idx m j k) = none
    · rw [ifp h]
      linarith [Finset.sum_nonneg nn]
    · rw [ifn h, zero_add]
      push Not at h
      obtain ⟨j, hj⟩ := h
      have hj' : ∀ i ∈ B j, ρ i ≠ none := by
        intro i hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        exact hj k
      have := Finset.single_le_sum nn (Finset.mem_univ j)
      rw [ifp hj'] at this
      exact this
  have s := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ :
    Finset (Fin ((m + 1) * 2 ^ m) → Option Bool))) =>
    mul_le_mul_of_nonneg_left (pw ρ) (W_nonneg p hp0 hp1 ρ))
  simp only [mul_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at s
  rw [sumW, Finset.sum_comm] at s
  have e : ∀ j : Fin m, ∑ ρ : Fin ((m + 1) * 2 ^ m) → Option Bool,
      W p ρ * (if ∀ i ∈ B j, ρ i ≠ none then (1 : ℝ) else 0) = (1 - p) ^ (2 ^ m) := by
    intro j
    rw [prob_fixed, cB]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  linarith

/-- The core inequality: for a formula computing Andreev's function and a size `S` below the
counting bound, `(S + 1) · P[every block keeps a free input]` is at most the shrinkage bound. -/
theorem andreev_core (ε : ℝ) (hε : 0 < ε) : ∃ C : ℕ, ∀ (m S : ℕ),
    2 + (2 * m + 3) ^ (2 * S) < 2 ^ (2 ^ m) →
    ∀ φ : DMFormula ((m + 1) * 2 ^ m), (∀ x, φ.eval x = andr m x) → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ((S : ℝ) + 1) * (1 - (m : ℝ) * (1 - p) ^ (2 ^ m))
        ≤ C * p ^ 2 * (φ.leaves : ℝ) ^ (1 + ε) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + 1 := by
  obtain ⟨C, hC⟩ := shrink_all ε hε
  refine ⟨C, fun m S hS φ hφ p hp0 hp1 => ?_⟩
  classical
  obtain ⟨T, hT⟩ := exists_hard m S hS
  have r0e : ∀ x, sev (rs (rhoT m T) φ) x = gT m T x := by
    intro x
    rw [sev_rs]
    show φ.eval _ = _
    rw [hφ]
    rfl
  have pos : 0 < 2 ^ m := by positivity
  have h0 := hardStar m S T hT (fun _ => none) (fun _ => ⟨0, pos⟩) (fun _ => rfl)
    (rs (rhoT m T) φ) (fun x => by rw [r0e]; rfl)
  have hcl := cost_rs_le (rhoT m T) φ
  rcases hr0 : rs (rhoT m T) φ with b | φ'
  · rw [hr0] at h0; simp [cost] at h0
  · rw [hr0] at r0e hcl
    have hl : φ'.leaves ≤ φ.leaves := hcl
    have law := hC _ φ' p hp0 hp1
    have efun : φ'.eval = gT m T := funext r0e
    have low : ∀ ρ : Fin ((m + 1) * 2 ^ m) → Option Bool,
        ((S : ℝ) + 1) * (if ∀ j : Fin m, ∃ k, ρ (idx m j k) = none then (1 : ℝ) else 0)
          ≤ (Lc (rf φ'.eval ρ) : ℝ) := by
      intro ρ
      by_cases h : ∀ j : Fin m, ∃ k, ρ (idx m j k) = none
      · rw [ifp h, mul_one]
        choose kst hk using h
        have : S + 1 ≤ Lc (rf φ'.eval ρ) := by
          rcases Lc_mem (rf φ'.eval ρ) (rs ρ φ') (sev_rs ρ φ') with ⟨_, b, hb⟩ | ⟨ψ, hl', he⟩
          · have := hardStar m S T hT ρ kst hk (Sum.inl b) (fun x => by
              show b = _
              rw [← hb x]
              show φ'.eval _ = _
              rw [efun])
            simp [cost] at this
          · have := hardStar m S T hT ρ kst hk (Sum.inr ψ) (fun x => by
              show ψ.eval x = _
              rw [he]
              show φ'.eval _ = _
              rw [efun])
            simp only [cost] at this
            omega
        exact_mod_cast this
      · rw [ifn h, mul_zero]; exact Nat.cast_nonneg _
    have ps := probStar m p hp0 hp1
    have nS : (0 : ℝ) ≤ (S : ℝ) + 1 := by positivity
    have s1 := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ :
      Finset (Fin ((m + 1) * 2 ^ m) → Option Bool))) =>
      mul_le_mul_of_nonneg_left (low ρ) (W_nonneg p hp0 hp1 ρ))
    have e : ∑ ρ : Fin ((m + 1) * 2 ^ m) → Option Bool, W p ρ * (((S : ℝ) + 1)
        * (if ∀ j : Fin m, ∃ k, ρ (idx m j k) = none then (1 : ℝ) else 0))
        = ((S : ℝ) + 1) * ∑ ρ : Fin ((m + 1) * 2 ^ m) → Option Bool,
          W p ρ * (if ∀ j : Fin m, ∃ k, ρ (idx m j k) = none then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun ρ _ => by ring)
    rw [e] at s1
    have m1 := mul_le_mul_of_nonneg_left ps nS
    have mono : (C : ℝ) * p ^ 2 * (φ'.leaves : ℝ) ^ (1 + ε) * ((Nat.log 2 φ'.leaves : ℝ) + 1) ^ 2
        ≤ C * p ^ 2 * (φ.leaves : ℝ) ^ (1 + ε) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
      have a1 : (φ'.leaves : ℝ) ^ (1 + ε) ≤ (φ.leaves : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hl) (by linarith)
      have a2 : (Nat.log 2 φ'.leaves : ℝ) + 1 ≤ (Nat.log 2 φ.leaves : ℝ) + 1 := by
        have : Nat.log 2 φ'.leaves ≤ Nat.log 2 φ.leaves := Nat.log_mono_right hl
        have : (Nat.log 2 φ'.leaves : ℝ) ≤ (Nat.log 2 φ.leaves : ℝ) := by exact_mod_cast this
        linarith
      have a3 : ((Nat.log 2 φ'.leaves : ℝ) + 1) ^ 2 ≤ ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) a2 2
      have nC : (0 : ℝ) ≤ C * p ^ 2 := by positivity
      have a4 := mul_le_mul a1 a3 (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have := mul_le_mul_of_nonneg_left a4 nC
      linarith
    linarith

private theorem wm__gh_jkivilin_5684d80c_12 : True := trivial

theorem pow7 (m : ℕ) (hm : 7 ≤ m) : 8 * m + 20 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- A near-cubic bound for Andreev's function, with no use of SHRINK-2 or of the hub's join:
`8^m ≤ C (m+2)³ L^(1+ε) (log2 L + 1)²` for every formula with `L` leaves computing it on
`N = (m+1) 2^m` inputs, `m ≥ 7`. Since `8^m = N³ / (m+1)³`, this is `L ≥ N^(3-ε')` for large `m`. -/
theorem andreev_cubic (ε : ℝ) (hε : 0 < ε) : ∃ C : ℕ, ∀ (m : ℕ), 7 ≤ m → ∀ (φ : PEqualNP.MetaComplexity.DMFormula ((m + 1) * 2 ^ m)), (∀ x : Fin ((m + 1) * 2 ^ m) → Bool, φ.eval x = let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false) → (8 : ℝ) ^ m ≤ C * ((m : ℝ) + 2) ^ 3 * (φ.leaves : ℝ) ^ (1 + ε) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
  obtain ⟨C0, hC0⟩ := andreev_core ε hε
  refine ⟨32 * C0, fun m hm φ hφ => ?_⟩
  have h7 := pow7 m hm
  set S : ℕ := (2 ^ m - 2) / (2 * (m + 2)) with hSdef
  have hS : 2 + (2 * m + 3) ^ (2 * S) < 2 ^ (2 ^ m) := by
    have b1 : 2 * m + 3 ≤ 2 ^ (m + 2) := by rw [pow_add]; omega
    have b2 : (2 * m + 3) ^ (2 * S) ≤ 2 ^ ((m + 2) * (2 * S)) := by
      calc (2 * m + 3) ^ (2 * S) ≤ (2 ^ (m + 2)) ^ (2 * S) := Nat.pow_le_pow_left b1 _
        _ = 2 ^ ((m + 2) * (2 * S)) := by rw [← pow_mul]
    have b3 : (m + 2) * (2 * S) ≤ 2 ^ m - 2 := by
      have := Nat.mul_div_le (2 ^ m - 2) (2 * (m + 2))
      calc (m + 2) * (2 * S) = 2 * (m + 2) * S := by ring
        _ ≤ 2 ^ m - 2 := this
    have b4 : (2 : ℕ) ^ ((m + 2) * (2 * S)) ≤ 2 ^ (2 ^ m - 2) :=
      Nat.pow_le_pow_right (by norm_num) b3
    obtain ⟨E, hE⟩ : ∃ E, 2 ^ m = E + 2 := ⟨2 ^ m - 2, by omega⟩
    have hE1 : 1 ≤ E := by omega
    have b5 : 2 ≤ 2 ^ E := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE1
    have e6 : 2 ^ m - 2 = E := by omega
    rw [e6] at b4
    rw [hE, pow_add]
    omega
  have Mpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m : (2 * (m : ℝ)) ≤ (2 : ℝ) ^ m := by
    have : 2 * m ≤ 2 ^ m := by omega
    exact_mod_cast this
  set p : ℝ := 2 * (m : ℝ) / (2 : ℝ) ^ m with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one Mpos]; exact h2m
  have hpM : p * (2 : ℝ) ^ m = 2 * m := by rw [hp]; field_simp
  have core := hC0 m S hS φ (fun x => hφ x) p hp0 hp1
  have mpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have pr : (m : ℝ) * (1 - p) ^ (2 ^ m) ≤ 1 / 2 := by
    have a1 : 1 - p ≤ Real.exp (-p) := by have := Real.add_one_le_exp (-p); linarith
    have a2 : (1 - p) ^ (2 ^ m) ≤ Real.exp (-p) ^ (2 ^ m) :=
      pow_le_pow_left₀ (by linarith) a1 _
    have a3 : Real.exp (-p) ^ (2 ^ m) = Real.exp (-(2 * (m : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      linarith
    have a4 : Real.exp (2 * (m : ℝ)) ≥ 2 * m + 1 := by
      have := Real.add_one_le_exp (2 * (m : ℝ)); linarith
    have a5 : Real.exp (-(2 * (m : ℝ))) ≤ 1 / (2 * m + 1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) a4
    have a6 : (m : ℝ) * (1 / (2 * m + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (m : ℝ) * (1 - p) ^ (2 ^ m) ≤ m * (1 / (2 * m + 1)) :=
          mul_le_mul_of_nonneg_left (by rw [a3] at a2; exact le_trans a2 a5) mpos.le
      _ ≤ 1 / 2 := a6
  set Λ : ℝ := (φ.leaves : ℝ) ^ (1 + ε) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 with hΛ
  have nΛ : 0 ≤ Λ := by
    rw [hΛ]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  have core' : ((S : ℝ) + 1) / 2 ≤ C0 * p ^ 2 * Λ + 1 := by
    have nS : (0 : ℝ) ≤ (S : ℝ) + 1 := by positivity
    have : ((S : ℝ) + 1) * (1 / 2) ≤ ((S : ℝ) + 1) * (1 - (m : ℝ) * (1 - p) ^ (2 ^ m)) :=
      mul_le_mul_of_nonneg_left (by linarith) nS
    have e : (C0 : ℝ) * p ^ 2 * (φ.leaves : ℝ) ^ (1 + ε) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2
        = C0 * p ^ 2 * Λ := by rw [hΛ]; ring
    rw [e] at core
    linarith
  have hM : (2 : ℝ) ^ m ≤ 2 * ((m : ℝ) + 2) * ((S : ℝ) + 1) + 2 := by
    have d : 2 * (m + 2) * S + (2 ^ m - 2) % (2 * (m + 2)) = 2 ^ m - 2 :=
      Nat.div_add_mod (2 ^ m - 2) (2 * (m + 2))
    have r := Nat.mod_lt (2 ^ m - 2) (show 0 < 2 * (m + 2) by omega)
    have : 2 ^ m ≤ 2 * (m + 2) * (S + 1) + 2 := by
      have e : 2 * (m + 2) * (S + 1) = 2 * (m + 2) * S + 2 * (m + 2) := by ring
      rw [e]
      generalize 2 * (m + 2) * S = X at d ⊢
      omega
    have : ((2 ^ m : ℕ) : ℝ) ≤ ((2 * (m + 2) * (S + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    exact this
  have h7r : 4 * (m : ℝ) + 10 ≤ (2 : ℝ) ^ m / 2 := by
    have : ((8 * m + 20 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h7
    push_cast at this
    linarith
  have nC0 : (0 : ℝ) ≤ C0 := Nat.cast_nonneg _
  have nm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  -- 2^m ≤ 4 (m+2) C0 p² Λ + 4m + 10
  have s1 : (2 : ℝ) ^ m ≤ 4 * ((m : ℝ) + 2) * (C0 * p ^ 2 * Λ) + (4 * m + 10) := by
    have := mul_le_mul_of_nonneg_left core' (show (0 : ℝ) ≤ 4 * ((m : ℝ) + 2) by positivity)
    nlinarith
  -- multiply by (2^m)²
  have s2 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2
      ≤ 4 * ((m : ℝ) + 2) * (C0 * (2 * m) ^ 2 * Λ) + (4 * m + 10) * ((2 : ℝ) ^ m) ^ 2 := by
    have := mul_le_mul_of_nonneg_right s1 (sq_nonneg ((2 : ℝ) ^ m))
    have e : 4 * ((m : ℝ) + 2) * (C0 * p ^ 2 * Λ) * ((2 : ℝ) ^ m) ^ 2
        = 4 * ((m : ℝ) + 2) * (C0 * (p * (2 : ℝ) ^ m) ^ 2 * Λ) := by ring
    rw [add_mul, e, hpM] at this
    exact this
  have s3 : (4 * (m : ℝ) + 10) * ((2 : ℝ) ^ m) ^ 2 ≤ (2 : ℝ) ^ m / 2 * ((2 : ℝ) ^ m) ^ 2 :=
    mul_le_mul_of_nonneg_right h7r (sq_nonneg _)
  have s4 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
  have s5 : 4 * ((m : ℝ) + 2) * (C0 * (2 * m) ^ 2 * Λ) ≤ 16 * C0 * ((m : ℝ) + 2) ^ 3 * Λ := by
    have : (C0 : ℝ) * Λ * ((m : ℝ) + 2) * (m : ℝ) ^ 2 ≤ C0 * Λ * ((m : ℝ) + 2) * ((m : ℝ) + 2) ^ 2 :=
      mul_le_mul_of_nonneg_left s4 (by positivity)
    nlinarith
  have e8 : (8 : ℝ) ^ m = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_succ', ← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    congr 1
    ring
  rw [e8]
  have fin : (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 ≤ 32 * C0 * ((m : ℝ) + 2) ^ 3 * Λ := by nlinarith
  calc (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 ≤ 32 * C0 * ((m : ℝ) + 2) ^ 3 * Λ := fin
    _ = ((32 * C0 : ℕ) : ℝ) * ((m : ℝ) + 2) ^ 3 * (φ.leaves : ℝ) ^ (1 + ε)
          * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
        rw [hΛ]; push_cast; ring

/-- Andreev's function needs at least `N ^ (3 - ε')` leaves, for every ε' > 0 and all large `m`
(`N = (m + 1) * 2 ^ m` inputs). No SHRINK-2 and no join are used. -/
theorem andreev_floor (ε' : ℝ) (hε' : 0 < ε') : ∃ m0 : ℕ, ∀ (m : ℕ), m0 ≤ m → ∀ (φ : PEqualNP.MetaComplexity.DMFormula ((m + 1) * 2 ^ m)), (∀ x : Fin ((m + 1) * 2 ^ m) → Bool, φ.eval x = let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false) → (((m + 1) * 2 ^ m : ℕ) : ℝ) ^ (3 - ε') ≤ (φ.leaves : ℝ) := by
  obtain ⟨C, hC⟩ := andreev_cubic (ε' / 6) (by positivity)
  set r : ℝ := (2 : ℝ) ^ (ε' / 2) with hr
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Balance.lean · wm__gh_jkivilin_5684d80c_13
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have tend := tendsto_pow_const_div_const_pow_of_one_lt 8 hr1
  have cpos : (0 : ℝ) < 1 / ((C : ℝ) * 8 ^ 8 + 1) := by positivity
  obtain ⟨m1, hm1⟩ := Filter.eventually_atTop.mp (tend.eventually (gt_mem_nhds cpos))
  refine ⟨max m1 7, fun m hm φ hφ => ?_⟩
  have hm7 : 7 ≤ m := le_trans (le_max_right _ _) hm
  have hmm1 : m1 ≤ m := le_trans (le_max_left _ _) hm
  have L1 : (1 : ℝ) ≤ φ.leaves := by exact_mod_cast leaves_pos φ
  have N1n : 1 ≤ (m + 1) * 2 ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set Nr : ℝ := (((m + 1) * 2 ^ m : ℕ) : ℝ) with hNr
  have N1 : (1 : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast N1n
  have N0 : (0 : ℝ) < Nr := by linarith
  by_cases h3 : 3 ≤ ε'
  · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos N1 (by linarith)) L1
  push Not at h3
  by_contra hlt
  push Not at hlt
  have hlt' : (φ.leaves : ℝ) < Nr ^ (3 - ε') := hlt
  -- L ≤ N³ ≤ 2^(6m)
  have a1 : (φ.leaves : ℝ) ≤ Nr ^ (3 : ℕ) := by
    have : Nr ^ (3 - ε') ≤ Nr ^ ((3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le N1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at this
    linarith
  have a1n : φ.leaves ≤ ((m + 1) * 2 ^ m) ^ 3 := by
    have a1' := a1
    rw [hNr] at a1'
    exact_mod_cast a1'
  have mlt : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have a2 : φ.leaves ≤ 2 ^ (6 * m) := by
    have : (m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ mlt
    calc φ.leaves ≤ ((m + 1) * 2 ^ m) ^ 3 := a1n
      _ ≤ (2 ^ m * 2 ^ m) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 2 ^ (6 * m) := by rw [← pow_add, ← pow_mul]; congr 1; ring
  have a3 : Nat.log 2 φ.leaves ≤ 6 * m := by
    calc Nat.log 2 φ.leaves ≤ Nat.log 2 (2 ^ (6 * m)) := Nat.log_mono_right a2
      _ = 6 * m := Nat.log_pow (by norm_num) _
  have a3r : (Nat.log 2 φ.leaves : ℝ) + 1 ≤ 6 * (m : ℝ) + 1 := by
    have : (Nat.log 2 φ.leaves : ℝ) ≤ ((6 * m : ℕ) : ℝ) := by exact_mod_cast a3
    push_cast at this
    linarith
  -- L^(1+ε) ≤ N^(3 - ε'/2)
  have a4 : (φ.leaves : ℝ) ^ (1 + ε' / 6) ≤ Nr ^ (3 - ε' / 2) := by
    calc (φ.leaves : ℝ) ^ (1 + ε' / 6) ≤ (Nr ^ (3 - ε')) ^ (1 + ε' / 6) :=
          Real.rpow_le_rpow (by linarith) hlt'.le (by positivity)
      _ = Nr ^ ((3 - ε') * (1 + ε' / 6)) := by rw [← Real.rpow_mul N0.le]
      _ ≤ Nr ^ (3 - ε' / 2) := Real.rpow_le_rpow_of_exponent_le N1 (by nlinarith)
  have core := hC m hm7 φ hφ
  have mr7 : (7 : ℝ) ≤ m := by exact_mod_cast hm7
  have nC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  -- N^(3 - ε'/2) = N³ / N^(ε'/2), N³ = (m+1)³ 8^m, N^(ε'/2) ≥ r^m
  have b1 : Nr ^ (3 - ε' / 2) = Nr ^ (3 : ℕ) / Nr ^ (ε' / 2) := by
    rw [Real.rpow_sub N0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have b2 : Nr ^ (3 : ℕ) = ((m : ℝ) + 1) ^ 3 * (8 : ℝ) ^ m := by
    rw [hNr]
    push_cast
    rw [mul_pow, ← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    congr 2
    ring
  have b3 : r ^ m ≤ Nr ^ (ε' / 2) := by
    have h2 : ((2 : ℝ) ^ m) ≤ Nr := by
      rw [hNr]; push_cast
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m, mr7]
    calc r ^ m = ((2 : ℝ) ^ m) ^ (ε' / 2) := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ Nr ^ (ε' / 2) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have rpos : 0 < r ^ m := by positivity
  have Np : 0 < Nr ^ (ε' / 2) := Real.rpow_pos_of_pos N0 _
  have p8 : (0 : ℝ) < (8 : ℝ) ^ m := by positivity
  -- 8^m ≤ C (m+2)³ (6m+1)² (m+1)³ 8^m / N^(ε'/2)
  have c1 : (8 : ℝ) ^ m ≤ C * ((m : ℝ) + 2) ^ 3 * (Nr ^ (3 - ε' / 2)) * (6 * (m : ℝ) + 1) ^ 2 := by
    have s2 : ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 ≤ (6 * (m : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) a3r 2
    have nK : (0 : ℝ) ≤ C * ((m : ℝ) + 2) ^ 3 := by positivity
    have s3 := mul_le_mul a4 s2 (by positivity) (Real.rpow_nonneg N0.le _)
    have s4 := mul_le_mul_of_nonneg_left s3 nK
    calc (8 : ℝ) ^ m ≤ C * ((m : ℝ) + 2) ^ 3 * (φ.leaves : ℝ) ^ (1 + ε' / 6)
          * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := core
      _ = C * ((m : ℝ) + 2) ^ 3 * ((φ.leaves : ℝ) ^ (1 + ε' / 6)
          * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2) := by ring
      _ ≤ C * ((m : ℝ) + 2) ^ 3 * (Nr ^ (3 - ε' / 2) * (6 * (m : ℝ) + 1) ^ 2) := s4
      _ = _ := by ring
  rw [b1, b2] at c1
  have c2 : Nr ^ (ε' / 2) ≤ C * ((m : ℝ) + 2) ^ 3 * ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) + 1) ^ 2 := by
    have e : (C : ℝ) * ((m : ℝ) + 2) ^ 3 * (((m : ℝ) + 1) ^ 3 * (8 : ℝ) ^ m / Nr ^ (ε' / 2))
        * (6 * (m : ℝ) + 1) ^ 2
        = (C * ((m : ℝ) + 2) ^ 3 * ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) + 1) ^ 2) * (8 : ℝ) ^ m
          / Nr ^ (ε' / 2) := by ring
    rw [e, le_div_iff₀ Np] at c1
    have := le_of_mul_le_mul_left (by linarith : (8 : ℝ) ^ m * Nr ^ (ε' / 2)
      ≤ (8 : ℝ) ^ m * (C * ((m : ℝ) + 2) ^ 3 * ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) + 1) ^ 2)) p8
    exact this
  have c3 : ((m : ℝ) + 2) ^ 3 * ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) + 1) ^ 2 ≤ 8 ^ 8 * (m : ℝ) ^ 8 := by
    have h1 : ((m : ℝ) + 2) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h3' : (6 * (m : ℝ) + 1) ^ 2 ≤ (7 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3' (by positivity)
      (by positivity)
    have h5 : (2 * (m : ℝ)) ^ 3 * (2 * (m : ℝ)) ^ 3 * (7 * (m : ℝ)) ^ 2 = 3136 * (m : ℝ) ^ 8 := by ring
    have h6 : (0 : ℝ) ≤ (m : ℝ) ^ 8 := by positivity
    nlinarith
  have c4 : r ^ m ≤ C * 8 ^ 8 * (m : ℝ) ^ 8 := by
    have := mul_le_mul_of_nonneg_left c3 nC
    calc r ^ m ≤ Nr ^ (ε' / 2) := b3
      _ ≤ C * ((m : ℝ) + 2) ^ 3 * ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) + 1) ^ 2 := c2
      _ = C * (((m : ℝ) + 2) ^ 3 * ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) + 1) ^ 2) := by ring
      _ ≤ C * (8 ^ 8 * (m : ℝ) ^ 8) := this
      _ = C * 8 ^ 8 * (m : ℝ) ^ 8 := by ring
  have c5 := hm1 m hmm1
  have c5' : (m : ℝ) ^ 8 / r ^ m < 1 / ((C : ℝ) * 8 ^ 8 + 1) := c5
  rw [div_lt_div_iff₀ rpos (by positivity)] at c5'
  have m8 : (0 : ℝ) < (m : ℝ) ^ 8 := by positivity
  nlinarith

end SP49

#print axioms SP49.balance
#print axioms SP49.shrink_all
#print axioms SP49.andreev_floor

-- End of formula-shrinkage/lean/Balance.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5684d80c
