import Mathlib

/-
  formula-shrinkage/lean/Hastad.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f81a9e25.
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

namespace SP58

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_1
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

private theorem wm__gh_jkivilin_f81a9e25_1 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_2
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

private theorem wm__gh_jkivilin_f81a9e25_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_3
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

private theorem wm__gh_jkivilin_f81a9e25_3 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_4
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

private theorem wm__gh_jkivilin_f81a9e25_4 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_5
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

private theorem wm__gh_jkivilin_f81a9e25_5 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_6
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

private theorem wm__gh_jkivilin_f81a9e25_6 : True := trivial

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

/-! ## Håstad's Lemma 6.1: the probability that size at least 2 is left -/

open Classical in
/-- The restrictions in `Δ` that make `φ` the constant `k`. -/
noncomputable def Zc (φ : DMFormula n) (Δ : Finset (Fin n → Option Bool)) (k : Bool) :
    Finset (Fin n → Option Bool) := Δ.filter (fun σ => ∀ x, rf φ.eval σ x = k)

theorem mem_Zc (φ : DMFormula n) (Δ : Finset (Fin n → Option Bool)) (k : Bool)
    (σ : Fin n → Option Bool) : σ ∈ Zc φ Δ k ↔ σ ∈ Δ ∧ ∀ x, rf φ.eval σ x = k := by
  unfold Zc
  exact Finset.mem_filter

theorem Zc_sub (φ : DMFormula n) (Δ : Finset (Fin n → Option Bool)) (k : Bool) : Zc φ Δ k ⊆ Δ :=
  fun σ h => ((mem_Zc φ Δ k σ).mp h).1

theorem Zc_filter (φ : DMFormula n) (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ)
    (k : Bool) : IsFilter (Zc φ Δ k) := by
  intro σ hσ i hi u
  obtain ⟨h1, h2⟩ := (mem_Zc φ Δ k σ).mp hσ
  refine (mem_Zc φ Δ k _).mpr ⟨hΔ σ h1 i hi u, fun x => ?_⟩
  rw [rf_update _ _ _ _ hi]
  exact h2 _

theorem mu_mono (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : Finset (Fin n → Option Bool)}
    (h : A ⊆ B) : mu p A ≤ mu p B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ => W_nonneg p hp0 hp1 a)

theorem Zc_mass (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n)
    (Δ : Finset (Fin n → Option Bool)) :
    mu p (Zc φ Δ false) + mu p (Zc φ Δ true) ≤ mu p Δ := by
  classical
  have hd : Disjoint (Zc φ Δ false) (Zc φ Δ true) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have a := ((mem_Zc φ Δ false σ).mp h1).2 (fun _ => true)
    have b := ((mem_Zc φ Δ true σ).mp h2).2 (fun _ => true)
    rw [a] at b
    exact absurd b (by simp)
  have hu : Zc φ Δ false ∪ Zc φ Δ true ⊆ Δ := Finset.union_subset (Zc_sub φ Δ false) (Zc_sub φ Δ true)
  have := mu_mono p hp0 hp1 hu
  unfold mu at this ⊢
  rw [Finset.sum_union hd] at this
  exact this

theorem P1_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n)
    (Δ : Finset (Fin n → Option Bool)) : 0 ≤ P1 p φ Δ :=
  Finset.sum_nonneg (fun ρ _ => mul_nonneg (W_nonneg p hp0 hp1 ρ) (by split_ifs <;> norm_num))

/-- Håstad's Lemma 4.1 in full: the weight of the restrictions in a filter that leave a single
literal, against the weights of those that leave the constant 0 and the constant 1. -/
theorem litProbS (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n)
    (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ) :
    ((1 - p) * P1 p φ Δ) ^ 2 ≤
      4 * p ^ 2 * φ.leaves * (mu p (Zc φ Δ false) * mu p (Zc φ Δ true)) := by
  classical
  set A : Finset (Fin n → Option Bool) := Zc φ Δ false with hA
  set B : Finset (Fin n → Option Bool) := Zc φ Δ true with hB
  have K := khrW p hp0 hp1 φ A B
    (fun a ha => ((mem_Zc φ Δ false a).mp ha).2 (fun _ => true))
    (fun b hb => ((mem_Zc φ Δ true b).mp hb).2 (fun _ => true))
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
        refine (mem_Zc φ Δ false _).mpr ⟨hΔ ρ hρ i hi _, fun x => ?_⟩
        rw [rf_update _ _ _ _ hi]
        show rf φ.eval ρ _ = false
        rw [hg]; cases c <;> simp [DMFormula.eval]
      have eb : flipR (Function.update ρ i (some (!c))) i ∈ B := by
        have e : flipR (Function.update ρ i (some (!c))) i = Function.update ρ i (some c) := by
          simp [flipR]
        rw [e]
        refine (mem_Zc φ Δ true _).mpr ⟨hΔ ρ hρ i hi _, fun x => ?_⟩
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
  have fin := le_trans s (mul_le_mul_of_nonneg_left r hp0)
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_7
  have h1 : (1 - p) * P1 p φ Δ ≤ 2 * p * SnW p A B := by
    unfold P1
    linarith
  have h0 : 0 ≤ (1 - p) * P1 p φ Δ := mul_nonneg (by linarith) (P1_nonneg p hp0 hp1 φ Δ)
  calc ((1 - p) * P1 p φ Δ) ^ 2 ≤ (2 * p * SnW p A B) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * p ^ 2 * SnW p A B ^ 2 := by ring
    _ ≤ 4 * p ^ 2 * ((φ.leaves : ℝ) * (mu p A * mu p B)) :=
        mul_le_mul_of_nonneg_left K (by positivity)
    _ = 4 * p ^ 2 * φ.leaves * (mu p A * mu p B) := by ring

set_option linter.unusedSimpArgs false in
/-- The side estimate, in general form: if inside every filter the part `c` stays non-constant
with weight at most `t / (1 - p)`, then the restrictions that turn the part `a` into a literal
while the whole keeps size at least 2 weigh at most `t / (1 - p)` times the weight of those that
turn `a` into a literal. -/
theorem sideGen (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p < 1) (b : Bool) (a c : DMFormula n)
    (t : ℝ) (ht : 0 ≤ t)
    (Hc : ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) * ∑ σ ∈ Δ', W p σ * (if 1 ≤ Lc (rf c.eval σ) then (1 : ℝ) else 0) ≤ t * mu p Δ')
    (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ) :
    (1 - p) * ∑ ρ ∈ Δ, W p ρ * (if Lc (rf a.eval ρ) = 1 ∧
        2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) then (1 : ℝ) else 0)
      ≤ t * P1 p a Δ := by
  classical
  have t0 : 0 < 1 - p := by linarith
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
  have N1 : ∀ i v, (1 - p) * ∑ σ ∈ Δ' i v, W p σ * ind1 σ ≤ t * mu p (Δ' i v) :=
    fun i v => Hc (Δ' i v) (filt i v)
  have N5 : ∀ i v, (1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ ≤ t * mu p (Γ i v) := by
    intro i v
    have a1 := S3 i v
    have a2 := N1 i v
    have a3 := Smu i v
    have h2 : 0 < (1 - p) / 2 := by linarith
    have e : (1 - p) / 2 * ((1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ)
        ≤ (1 - p) / 2 * (t * mu p (Γ i v)) := by
      calc (1 - p) / 2 * ((1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ)
          = (1 - p) * ((1 - p) / 2 * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ) := by ring
        _ ≤ (1 - p) * (p * ∑ σ ∈ Δ' i v, W p σ * ind1 σ) :=
            mul_le_mul_of_nonneg_left a1 t0.le
        _ = p * ((1 - p) * ∑ σ ∈ Δ' i v, W p σ * ind1 σ) := by ring
        _ ≤ p * (t * mu p (Δ' i v)) := mul_le_mul_of_nonneg_left a2 hp0
        _ = t * (p * mu p (Δ' i v)) := by ring
        _ = (1 - p) / 2 * (t * mu p (Γ i v)) := by rw [← a3]; ring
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
  calc (1 - p) * ∑ ρ ∈ Δ, W p ρ * ind2 ρ
      ≤ (1 - p) * ∑ i : Fin n, ∑ v : Bool, ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ :=
        mul_le_mul_of_nonneg_left X1 t0.le
    _ = ∑ i : Fin n, ∑ v : Bool, (1 - p) * ∑ ρ ∈ Γ i v, W p ρ * ind2 ρ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    _ ≤ ∑ i : Fin n, ∑ v : Bool, t * mu p (Γ i v) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun v _ => N5 i v))
    _ = t * ∑ i : Fin n, ∑ v : Bool, mu p (Γ i v) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    _ ≤ t * P1 p a Δ := mul_le_mul_of_nonneg_left X2 ht

/-- The weight of the restrictions in `Δ` that leave a function of size at least 2. -/
noncomputable def N2 (p : ℝ) (φ : DMFormula n) (Δ : Finset (Fin n → Option Bool)) : ℝ :=
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_8
  ∑ ρ ∈ Δ, W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (1 : ℝ) else 0)

private theorem wm__gh_jkivilin_f81a9e25_8 : True := trivial

theorem N2_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n)
    (Δ : Finset (Fin n → Option Bool)) : 0 ≤ N2 p φ Δ :=
  Finset.sum_nonneg (fun ρ _ => mul_nonneg (W_nonneg p hp0 hp1 ρ) (by split_ifs <;> norm_num))

/-- Inside any filter, a part that obeys the bound of Lemma 6.1 stays non-constant with weight
at most `q sqrt L`, `q = 2p / (1 - p)`. -/
theorem nc_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p < 1) (c : DMFormula n) (s2 : ℝ)
    (hq : 4 * p * (Real.sqrt c.leaves * s2) ≤ 1 - p)
    (IH : ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * N2 p c Δ' ≤ 4 * p ^ 2 * c.leaves * s2 * mu p Δ')
    (Δ' : Finset (Fin n → Option Bool)) (hΔ' : IsFilter Δ') :
    (1 - p) * ∑ σ ∈ Δ', W p σ * (if 1 ≤ Lc (rf c.eval σ) then (1 : ℝ) else 0)
      ≤ 2 * p * Real.sqrt c.leaves * mu p Δ' := by
  have t0 : 0 < 1 - p := by linarith
  have nμ := mu_nonneg p hp0 hp1 Δ'
  have hP := litProb p hp0 hp1 c Δ' hΔ'
  have hM := IH Δ' hΔ'
  have split : ∑ σ ∈ Δ', W p σ * (if 1 ≤ Lc (rf c.eval σ) then (1 : ℝ) else 0)
      = P1 p c Δ' + N2 p c Δ' := by
    unfold P1 N2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases h2 : 2 ≤ Lc (rf c.eval σ)
    · have h1 : 1 ≤ Lc (rf c.eval σ) := by omega
      have hne : ¬ Lc (rf c.eval σ) = 1 := by omega
      rw [ifp h1, ifp h2, ifn hne]; ring
    · by_cases h1 : Lc (rf c.eval σ) = 1
      · have : 1 ≤ Lc (rf c.eval σ) := by omega
        rw [ifp this, ifn h2, ifp h1]; ring
      · have : ¬ 1 ≤ Lc (rf c.eval σ) := by omega
        rw [ifn this, ifn h2, ifn h1]; ring
  rw [split]
  set Y : ℝ := Real.sqrt c.leaves with hY
  have nY : 0 ≤ Y := Real.sqrt_nonneg _
  have Ysq : (c.leaves : ℝ) = Y * Y := by
    rw [hY, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have a1 : (1 - p) * ((1 - p) * P1 p c Δ') ≤ (1 - p) * (p * Y * mu p Δ') :=
    mul_le_mul_of_nonneg_left hP t0.le
  have a2 : 4 * p ^ 2 * (c.leaves : ℝ) * s2 * mu p Δ' ≤ (1 - p) * (p * Y * mu p Δ') := by
    have h3 : 4 * p * (Y * s2) * (p * Y * mu p Δ') ≤ (1 - p) * (p * Y * mu p Δ') :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    have e : 4 * p ^ 2 * (c.leaves : ℝ) * s2 * mu p Δ' = 4 * p * (Y * s2) * (p * Y * mu p Δ') := by
      rw [Ysq]; ring
    rw [e]; exact h3
  have e1 : (1 - p) * ((1 - p) * (P1 p c Δ' + N2 p c Δ'))
      ≤ (1 - p) * (2 * p * Y * mu p Δ') := by
    have e2 : (1 - p) * ((1 - p) * (P1 p c Δ' + N2 p c Δ'))
        = (1 - p) * ((1 - p) * P1 p c Δ') + (1 - p) ^ 2 * N2 p c Δ' := by ring
    rw [e2]
    linarith
  exact le_of_mul_le_mul_left e1 t0

/-- The arithmetic of the induction step. -/
theorem combine (L1 L2 s s1 s2 M mb mn E : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hs1 : 0 ≤ s1)
    (hs2 : 0 ≤ s2) (h1s : s1 ≤ s) (h2s : s2 ≤ s) (hmb : 0 ≤ mb) (hmn : 0 ≤ mn)
    (hsum : mb + mn ≤ M) (hE0 : 0 ≤ E) (hE : E ^ 2 ≤ L1 * L2 * (mb * mn))
    (hcase : (L1 = 1 ∧ L2 = 1 ∧ s1 = 0 ∧ s2 = 0 ∧ 1 ≤ s) ∨ 1 ≤ 4 * s2 * (s - s1)) :
    L1 * s1 * M + E + L2 * s2 * mn ≤ (L1 + L2) * s * M := by
  have hM : 0 ≤ M := by linarith
  rcases hcase with ⟨e1, e2, e3, e4, hs⟩ | h4
  · subst e1 e2 e3 e4
    have h1 : E ^ 2 ≤ (M / 2) ^ 2 := by nlinarith [sq_nonneg (mb - mn)]
    have h2 : E ≤ M / 2 := (pow_le_pow_iff_left₀ hE0 (by positivity) (by norm_num)).mp h1
    have h3 : M ≤ s * M := by nlinarith
    linarith
  · have hθ : 0 ≤ s - s1 := by linarith
    have hu : 0 ≤ M - mn := by linarith
    have hX : 0 ≤ L2 * s2 * (M - mn) := by positivity
    have hY : 0 ≤ L1 * (s - s1) * M := by positivity
    have ha : mb * mn ≤ (M - mn) * M := mul_le_mul (by linarith) (by linarith) hmn hu
    have hb : L1 * L2 * (mb * mn) ≤ L1 * L2 * ((M - mn) * M) :=
      mul_le_mul_of_nonneg_left ha (mul_nonneg hL1 hL2)
    have hc : L1 * L2 * ((M - mn) * M) ≤ (4 * s2 * (s - s1)) * (L1 * L2 * ((M - mn) * M)) :=
      le_mul_of_one_le_left (by positivity) h4
    have hd : (4 * s2 * (s - s1)) * (L1 * L2 * ((M - mn) * M))
        = 4 * (L2 * s2 * (M - mn)) * (L1 * (s - s1) * M) := by ring
    have he : 4 * (L2 * s2 * (M - mn)) * (L1 * (s - s1) * M)
        ≤ (L2 * s2 * (M - mn) + L1 * (s - s1) * M) ^ 2 := by
      nlinarith [sq_nonneg (L2 * s2 * (M - mn) - L1 * (s - s1) * M)]
    have hE2 : E ^ 2 ≤ (L2 * s2 * (M - mn) + L1 * (s - s1) * M) ^ 2 := by linarith
    have hE3 : E ≤ L2 * s2 * (M - mn) + L1 * (s - s1) * M :=
      (pow_le_pow_iff_left₀ hE0 (by positivity) (by norm_num)).mp hE2
    have hf : L2 * s2 * M ≤ L2 * s * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2s hL2) hM
    linarith

/-- The induction step of Lemma 6.1 for a gate, the first part being the smaller one. -/
theorem step61 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p < 1) (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x))
    (s s1 s2 : ℝ) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (h1s : s1 ≤ s) (h2s : s2 ≤ s)
    (hcase : (a.leaves = 1 ∧ c.leaves = 1 ∧ s1 = 0 ∧ s2 = 0 ∧ 1 ≤ s) ∨ 1 ≤ 4 * s2 * (s - s1))
    (hq : 4 * p * (Real.sqrt c.leaves * s2) ≤ 1 - p)
    (IHa : ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * N2 p a Δ' ≤ 4 * p ^ 2 * a.leaves * s1 * mu p Δ')
    (IHc : ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * N2 p c Δ' ≤ 4 * p ^ 2 * c.leaves * s2 * mu p Δ')
    (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ) :
    (1 - p) ^ 2 * N2 p φ Δ ≤ 4 * p ^ 2 * ((a.leaves : ℝ) + c.leaves) * s * mu p Δ := by
  classical
  have t0 : 0 < 1 - p := by linarith
  have nμ := mu_nonneg p hp0 hp1 Δ
  set Z : Finset (Fin n → Option Bool) := Zc a Δ (!b) with hZ
  set side : ℝ := ∑ ρ ∈ Δ, W p ρ * (if Lc (rf a.eval ρ) = 1 ∧
        2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) then (1 : ℝ) else 0) with hside
  have eL : ∀ ρ, Lc (rf φ.eval ρ) = Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) :=
    fun ρ => Lc_congr _ _ (fun x => hφ _)
  have per : ∀ ρ ∈ Δ, W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (1 : ℝ) else 0)
      ≤ W p ρ * (if 2 ≤ Lc (rf a.eval ρ) then (1 : ℝ) else 0)
        + W p ρ * (if Lc (rf a.eval ρ) = 1 ∧
          2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) then (1 : ℝ) else 0)
        + (if ρ ∈ Z then W p ρ * (if 2 ≤ Lc (rf c.eval ρ) then (1 : ℝ) else 0) else 0) := by
    intro ρ hρ
    have w := W_nonneg p hp0 hp1 ρ
    have n1 : 0 ≤ W p ρ * (if 2 ≤ Lc (rf a.eval ρ) then (1 : ℝ) else 0) :=
      mul_nonneg w (by split_ifs <;> norm_num)
    have n2 : 0 ≤ W p ρ * (if Lc (rf a.eval ρ) = 1 ∧
          2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) then (1 : ℝ) else 0) :=
      mul_nonneg w (by split_ifs <;> norm_num)
    have n3 : 0 ≤ (if ρ ∈ Z then W p ρ * (if 2 ≤ Lc (rf c.eval ρ) then (1 : ℝ) else 0) else 0) := by
      split_ifs <;> first | exact le_rfl | (simp only [mul_one, mul_zero]; first | exact w | exact le_rfl)
    by_cases h2 : 2 ≤ Lc (rf φ.eval ρ)
    · rw [ifp h2, mul_one]
      by_cases ha2 : 2 ≤ Lc (rf a.eval ρ)
      · rw [ifp ha2, mul_one]; linarith
      · by_cases ha1 : Lc (rf a.eval ρ) = 1
        · have hc2 : Lc (rf a.eval ρ) = 1 ∧
              2 ≤ Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) := ⟨ha1, by rw [← eL]; exact h2⟩
          rw [ifp hc2, mul_one]; linarith
        · have ha0 : Lc (rf a.eval ρ) = 0 := by omega
          obtain ⟨k, hk⟩ := Lc_zero_const _ (rs ρ a) (sev_rs ρ a) ha0
          have hB := Lc_bop b (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) (rf a.eval ρ)
            (rf c.eval ρ) (rs ρ a) (rs ρ c) (sev_rs ρ a) (sev_rs ρ c) (fun x => rfl)
          have hc2 : 2 ≤ Lc (rf c.eval ρ) := by
            have := hB.2.1 ha0
            rw [← eL] at this
            omega
          have hkb : k = !b := by
            by_contra hne
            have hkb' : k = b := by cases k <;> cases b <;> simp at hne ⊢
            have : Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) = 0 :=
              Lc_const _ b (fun x => by
                show bop b (rf a.eval ρ x) (rf c.eval ρ x) = b
                rw [hk, hkb']; cases b <;> simp [bop])
            rw [← eL] at this
            omega
          have hZm : ρ ∈ Z := (mem_Zc a Δ (!b) ρ).mpr ⟨hρ, fun x => by rw [hk, hkb]⟩
          rw [ifp hZm, ifp hc2, mul_one]; linarith
    · rw [ifn h2, mul_zero]; linarith
  have hsum : N2 p φ Δ ≤ N2 p a Δ + side + N2 p c Z := by
    have h := Finset.sum_le_sum per
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Zc_sub a Δ (!b))] at h
    exact h
  have hA := IHa Δ hΔ
  have hC := IHc Z (Zc_filter a Δ hΔ (!b))
  have nY : 0 ≤ Real.sqrt c.leaves := Real.sqrt_nonneg _
  have hS := sideGen p hp0 hp1 hp b a c (2 * p * Real.sqrt c.leaves) (by positivity)
    (fun Δ' hΔ' => nc_bound p hp0 hp1 hp c s2 hq IHc Δ' hΔ') Δ hΔ
  have hLit := litProbS p hp0 hp1 a Δ hΔ
  have nf := mu_nonneg p hp0 hp1 (Zc a Δ false)
  have nt := mu_nonneg p hp0 hp1 (Zc a Δ true)
  have hmass := Zc_mass p hp0 hp1 a Δ
  set R : ℝ := Real.sqrt ((a.leaves : ℝ) * (mu p (Zc a Δ false) * mu p (Zc a Δ true))) with hR
  have nR : 0 ≤ R := Real.sqrt_nonneg _
  have Rsq : R ^ 2 = (a.leaves : ℝ) * (mu p (Zc a Δ false) * mu p (Zc a Δ true)) :=
    Real.sq_sqrt (by positivity)
  have hP1 : (1 - p) * P1 p a Δ ≤ 2 * p * R := by
    have h1 : ((1 - p) * P1 p a Δ) ^ 2 ≤ (2 * p * R) ^ 2 := by
      have e : (2 * p * R) ^ 2 = (2 * p) ^ 2 * R ^ 2 := by ring
      rw [e, Rsq]
      calc ((1 - p) * P1 p a Δ) ^ 2
          ≤ 4 * p ^ 2 * a.leaves * (mu p (Zc a Δ false) * mu p (Zc a Δ true)) := hLit
        _ = (2 * p) ^ 2 * ((a.leaves : ℝ) * (mu p (Zc a Δ false) * mu p (Zc a Δ true))) := by ring
    exact (pow_le_pow_iff_left₀ (mul_nonneg t0.le (P1_nonneg p hp0 hp1 a Δ)) (by positivity)
      (by norm_num)).mp h1
  have hside2 : (1 - p) ^ 2 * side ≤ 4 * p ^ 2 * (Real.sqrt c.leaves * R) := by
    calc (1 - p) ^ 2 * side = (1 - p) * ((1 - p) * side) := by ring
      _ ≤ (1 - p) * (2 * p * Real.sqrt c.leaves * P1 p a Δ) := mul_le_mul_of_nonneg_left hS t0.le
      _ = 2 * p * Real.sqrt c.leaves * ((1 - p) * P1 p a Δ) := by ring
      _ ≤ 2 * p * Real.sqrt c.leaves * (2 * p * R) := mul_le_mul_of_nonneg_left hP1 (by positivity)
      _ = 4 * p ^ 2 * (Real.sqrt c.leaves * R) := by ring
  have hE : (Real.sqrt c.leaves * R) ^ 2
      = (a.leaves : ℝ) * c.leaves * (mu p (Zc a Δ b) * mu p (Zc a Δ (!b))) := by
    rw [mul_pow, Rsq, Real.sq_sqrt (Nat.cast_nonneg _)]
    cases b <;> simp <;> ring
  have hmass' : mu p (Zc a Δ b) + mu p (Zc a Δ (!b)) ≤ mu p Δ := by
    cases b
    · simpa using hmass
    · simpa [add_comm] using hmass
  have key := combine (a.leaves : ℝ) c.leaves s s1 s2 (mu p Δ) (mu p (Zc a Δ b))
    (mu p (Zc a Δ (!b))) (Real.sqrt c.leaves * R) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs1 hs2
    h1s h2s (mu_nonneg p hp0 hp1 _) (mu_nonneg p hp0 hp1 _) hmass' (by positivity) (le_of_eq hE)
    (by
      rcases hcase with ⟨e1, e2, e3, e4, e5⟩ | h
      · left
        refine ⟨by rw [e1]; norm_num, by rw [e2]; norm_num, e3, e4, e5⟩
      · right; exact h)
  have np : 0 ≤ 4 * p ^ 2 := by positivity
  calc (1 - p) ^ 2 * N2 p φ Δ ≤ (1 - p) ^ 2 * (N2 p a Δ + side + N2 p c Z) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 - p) ^ 2 * N2 p a Δ + (1 - p) ^ 2 * side + (1 - p) ^ 2 * N2 p c Z := by ring
    _ ≤ 4 * p ^ 2 * a.leaves * s1 * mu p Δ + 4 * p ^ 2 * (Real.sqrt c.leaves * R)
          + 4 * p ^ 2 * c.leaves * s2 * mu p Z := by linarith
    _ = 4 * p ^ 2 * ((a.leaves : ℝ) * s1 * mu p Δ + Real.sqrt c.leaves * R
          + c.leaves * s2 * mu p (Zc a Δ (!b))) := by ring
    _ ≤ 4 * p ^ 2 * (((a.leaves : ℝ) + c.leaves) * s * mu p Δ) :=
        mul_le_mul_of_nonneg_left key np
    _ = 4 * p ^ 2 * ((a.leaves : ℝ) + c.leaves) * s * mu p Δ := by ring

/-- `sqrt (log₂ L)`. -/
noncomputable def sl (L : ℕ) : ℝ := Real.sqrt (Real.logb 2 L)

theorem sl_nonneg (L : ℕ) : 0 ≤ sl L := Real.sqrt_nonneg _

theorem sl_one : sl (1 : ℕ) = 0 := by
  simp [sl]

theorem sl_two : sl (2 : ℕ) = 1 := by
  simp [sl]

theorem sl_mono (m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) : sl m ≤ sl k := by
  unfold sl
  apply Real.sqrt_le_sqrt
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast hm
  · exact_mod_cast hmk

theorem sl_sq (L : ℕ) (hL : 1 ≤ L) : sl L ^ 2 = Real.logb 2 L := by
  unfold sl
  apply Real.sq_sqrt
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast hL

/-- The calculus of Lemma 6.1, in the form the step needs. -/
theorem sl_gap (L1 L2 : ℕ) (h1 : 1 ≤ L1) (h12 : L1 ≤ L2) (h2 : 2 ≤ L2) :
    1 ≤ 4 * sl L2 * (sl (L1 + L2) - sl L1) := by
  have hx1 : Real.logb 2 (L1 : ℝ) + 1 ≤ Real.logb 2 ((L1 + L2 : ℕ) : ℝ) := by
    have e : Real.logb 2 ((2 : ℝ) * L1) = 1 + Real.logb 2 (L1 : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by
        have : (0 : ℝ) < L1 := by exact_mod_cast h1
        exact this.ne')]
      simp
    have h : Real.logb 2 ((2 : ℝ) * L1) ≤ Real.logb 2 ((L1 + L2 : ℕ) : ℝ) := by
      apply Real.logb_le_logb_of_le (by norm_num)
      · have : (0 : ℝ) < L1 := by exact_mod_cast h1
        linarith
      · have : ((2 * L1 : ℕ) : ℝ) ≤ ((L1 + L2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * L1 ≤ L1 + L2)
        push_cast at this ⊢
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_9
        linarith
    linarith
  have hx2 : Real.logb 2 ((L1 + L2 : ℕ) : ℝ) ≤ 4 * Real.logb 2 (L2 : ℝ) := by
    have e : Real.logb 2 ((L2 : ℝ) ^ 4) = 4 * Real.logb 2 (L2 : ℝ) := by
      rw [Real.logb_pow]; norm_num
    rw [← e]
    apply Real.logb_le_logb_of_le (by norm_num)
    · have : (0 : ℝ) < ((L1 + L2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L1 + L2)
      exact this
    · have hn : L1 + L2 ≤ L2 ^ 4 := by
        have h8 : 2 ^ 3 ≤ L2 ^ 3 := Nat.pow_le_pow_left h2 3
        calc L1 + L2 ≤ L2 * 2 := by omega
          _ ≤ L2 * L2 ^ 3 := Nat.mul_le_mul_left _ (by omega)
          _ = L2 ^ 4 := by ring
      exact_mod_cast hn
  have q := sl_sq (L1 + L2) (by omega)
  have q1 := sl_sq L1 h1
  have q2 := sl_sq L2 (by omega)
  have n := sl_nonneg (L1 + L2)
  have n1 := sl_nonneg L1
  have n2 := sl_nonneg L2
  have m1 : sl L1 ≤ sl (L1 + L2) := sl_mono _ _ h1 (by omega)
  have hs2 : sl (L1 + L2) ≤ 2 * sl L2 := by
    have h : sl (L1 + L2) ^ 2 ≤ (2 * sl L2) ^ 2 := by
      rw [mul_pow, q, q2]; linarith
    exact (pow_le_pow_iff_left₀ n (by positivity) (by norm_num)).mp h
  have f1 : 0 ≤ (2 * sl L2 - sl (L1 + L2)) * (sl (L1 + L2) - sl L1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (sl (L1 + L2) - sl L1)]

/-- The smallness condition of Lemma 6.1: `q ≤ 1 / (2 sqrt (L log₂ L))` with
`q = 2p / (1 - p)`. -/
def Small (p : ℝ) (L : ℕ) : Prop := 4 * p * (Real.sqrt L * sl L) ≤ 1 - p

private theorem wm__gh_jkivilin_f81a9e25_9 : True := trivial

theorem Small.mono {p : ℝ} (hp0 : 0 ≤ p) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (h : Small p k) :
    Small p m := by
  unfold Small at h ⊢
  have a1 : Real.sqrt m ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hmk)
  have a2 := sl_mono m k hm hmk
  have a3 : Real.sqrt m * sl m ≤ Real.sqrt k * sl k :=
    mul_le_mul a1 a2 (sl_nonneg m) (Real.sqrt_nonneg _)
  have : 4 * p * (Real.sqrt m * sl m) ≤ 4 * p * (Real.sqrt k * sl k) :=
    mul_le_mul_of_nonneg_left a3 (by positivity)
  linarith

theorem gate61_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p < 1) (b : Bool)
    (φ a c : DMFormula n) (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x))
    (hs : φ.leaves = a.leaves + c.leaves) (hac : a.leaves ≤ c.leaves)
    (IHa : Small p a.leaves → ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * N2 p a Δ' ≤ 4 * p ^ 2 * a.leaves * sl a.leaves * mu p Δ')
    (IHc : Small p c.leaves → ∀ Δ' : Finset (Fin n → Option Bool), IsFilter Δ' →
      (1 - p) ^ 2 * N2 p c Δ' ≤ 4 * p ^ 2 * c.leaves * sl c.leaves * mu p Δ')
    (hq : Small p φ.leaves) (Δ : Finset (Fin n → Option Bool)) (hΔ : IsFilter Δ) :
    (1 - p) ^ 2 * N2 p φ Δ ≤ 4 * p ^ 2 * φ.leaves * sl φ.leaves * mu p Δ := by
  have la := leaves_pos a
  have lc := leaves_pos c
  have qa : Small p a.leaves := hq.mono hp0 la (by omega)
  have qc : Small p c.leaves := hq.mono hp0 lc (by omega)
  have hcase : (a.leaves = 1 ∧ c.leaves = 1 ∧ sl a.leaves = 0 ∧ sl c.leaves = 0 ∧
      1 ≤ sl (a.leaves + c.leaves)) ∨
      1 ≤ 4 * sl c.leaves * (sl (a.leaves + c.leaves) - sl a.leaves) := by
    by_cases h1 : c.leaves = 1
    · left
      have h2 : a.leaves = 1 := by omega
      rw [h1, h2]
      refine ⟨rfl, rfl, sl_one, sl_one, ?_⟩
      rw [show (1 + 1 : ℕ) = 2 from rfl, sl_two]
    · right
      exact sl_gap _ _ la hac (by omega)
  have := step61 p hp0 hp1 hp b φ a c hφ (sl (a.leaves + c.leaves)) (sl a.leaves) (sl c.leaves)
    (sl_nonneg _) (sl_nonneg _) (sl_mono _ _ la (by omega)) (sl_mono _ _ lc (by omega)) hcase qc
    (IHa qa) (IHc qc) Δ hΔ
  rw [hs]
  push_cast
  exact this

/-- Håstad's Lemma 6.1, for the true size of the restricted function: if
`q = 2p / (1 - p) ≤ 1 / (2 sqrt (L log₂ L))`, then inside any filter the restrictions that leave
a function of size at least 2 have weight at most `q² L sqrt (log₂ L)` times the weight of the
filter. -/
theorem lemma61 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    Small p φ.leaves → ∀ Δ : Finset (Fin n → Option Bool), IsFilter Δ →
      (1 - p) ^ 2 * N2 p φ Δ ≤ 4 * p ^ 2 * φ.leaves * sl φ.leaves * mu p Δ := by
  by_cases hp : p = 1
  · intro _ Δ _
    subst hp
    have := mu_nonneg 1 hp0 hp1 Δ
    have := sl_nonneg φ.leaves
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  have hp' : p < 1 := lt_of_le_of_ne hp1 hp
  induction φ with
  | lit j d =>
    intro _ Δ _
    have z : N2 p (DMFormula.lit j d) Δ = 0 := by
      unfold N2
      apply Finset.sum_eq_zero
      intro ρ _
      have := Lc_rf_le ρ (DMFormula.lit j d)
      simp only [DMFormula.leaves] at this
      rw [ifn (by omega), mul_zero]
    rw [z, mul_zero]
    have := mu_nonneg p hp0 hp1 Δ
    have := sl_nonneg (DMFormula.lit j d).leaves
    positivity
  | and a c ih1 ih2 =>
    intro hq Δ hΔ
    rcases le_total a.leaves c.leaves with h | h
    · exact gate61_le p hp0 hp1 hp' false _ a c (fun x => by simp [DMFormula.eval, bop])
        (by simp [DMFormula.leaves]) h ih1 ih2 hq Δ hΔ
    · exact gate61_le p hp0 hp1 hp' false _ c a
        (fun x => by simp [DMFormula.eval, bop, Bool.and_comm])
        (by simp [DMFormula.leaves, add_comm]) h ih2 ih1 hq Δ hΔ
  | or a c ih1 ih2 =>
    intro hq Δ hΔ
    rcases le_total a.leaves c.leaves with h | h
    · exact gate61_le p hp0 hp1 hp' true _ a c (fun x => by simp [DMFormula.eval, bop])
        (by simp [DMFormula.leaves]) h ih1 ih2 hq Δ hΔ
    · exact gate61_le p hp0 hp1 hp' true _ c a
        (fun x => by simp [DMFormula.eval, bop, Bool.or_comm])
        (by simp [DMFormula.leaves, add_comm]) h ih2 ih1 hq Δ hΔ

theorem univ_filter : IsFilter (Finset.univ : Finset (Fin n → Option Bool)) :=
  fun _ _ _ _ _ => Finset.mem_univ _

theorem mu_univ (p : ℝ) : mu p (Finset.univ : Finset (Fin n → Option Bool)) = 1 := sumW p

/-- Lemma 6.1 without conditioning: the probability that a function of size at least 2 is
left. -/
theorem lemma61_all (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n)
    (hq : Small p φ.leaves) :
    (1 - p) ^ 2 * ∑ ρ : Fin n → Option Bool,
        W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (1 : ℝ) else 0)
      ≤ 4 * p ^ 2 * φ.leaves * sl φ.leaves := by
  have := lemma61 p hp0 hp1 φ hq Finset.univ univ_filter
  rw [mu_univ, mul_one] at this
  exact this

/-! ## Håstad's Lemma 7.4 -/

/-- The leaf reached by the Karchmer-Wigderson game on `φ`, for `x` with value 0 and `y` with
value 1; the leaves are numbered from the left. -/
def kw : DMFormula n → (Fin n → Bool) → (Fin n → Bool) → ℕ
  | DMFormula.lit _ _, _, _ => 0
  | DMFormula.and a c, x, y => if a.eval x = false then kw a x y else a.leaves + kw c x y
  | DMFormula.or a c, x, y => if a.eval y = true then kw a x y else a.leaves + kw c x y

/-- The literal at leaf `j`: its input and its sign. -/
def ll : DMFormula n → ℕ → Fin n × Bool
  | DMFormula.lit i s, _ => (i, s)
  | DMFormula.and a c, j => if j < a.leaves then ll a j else ll c (j - a.leaves)
  | DMFormula.or a c, j => if j < a.leaves then ll a j else ll c (j - a.leaves)

theorem kw_lt (φ : DMFormula n) (x y : Fin n → Bool) : kw φ x y < φ.leaves := by
  induction φ with
  | lit i s => simp [kw, DMFormula.leaves]
  | and a c iha ihc =>
    simp only [kw, DMFormula.leaves]
    split_ifs <;> omega
  | or a c iha ihc =>
    simp only [kw, DMFormula.leaves]
    split_ifs <;> omega

/-- The literal at the leaf reached is 0 on `x` and 1 on `y`. -/
theorem kw_lit (φ : DMFormula n) (x y : Fin n → Bool) (hx : φ.eval x = false)
    (hy : φ.eval y = true) :
    x (ll φ (kw φ x y)).1 = !(ll φ (kw φ x y)).2 ∧ y (ll φ (kw φ x y)).1 = (ll φ (kw φ x y)).2 := by
  induction φ with
  | lit i s =>
    simp only [DMFormula.eval] at hx hy
    simp only [ll]
    cases s <;> simp_all
  | and a c iha ihc =>
    simp only [DMFormula.eval, Bool.and_eq_true] at hy
    simp only [DMFormula.eval] at hx
    by_cases h : a.eval x = false
    · have e : kw (DMFormula.and a c) x y = kw a x y := by simp only [kw]; rw [ifp h]
      have e2 : ll (DMFormula.and a c) (kw a x y) = ll a (kw a x y) := by
        simp only [ll]; rw [ifp (kw_lt a x y)]
      rw [e, e2]
      exact iha h hy.1
    · have hax : a.eval x = true := by simpa using h
      have hc : c.eval x = false := by rw [hax] at hx; simpa using hx
      have e : kw (DMFormula.and a c) x y = a.leaves + kw c x y := by simp only [kw]; rw [ifn h]
      have e2 : ll (DMFormula.and a c) (a.leaves + kw c x y) = ll c (kw c x y) := by
        simp only [ll]; rw [ifn (by omega), Nat.add_sub_cancel_left]
      rw [e, e2]
      exact ihc hc hy.2
  | or a c iha ihc =>
    simp only [DMFormula.eval, Bool.or_eq_false_iff] at hx
    simp only [DMFormula.eval] at hy
    by_cases h : a.eval y = true
    · have e : kw (DMFormula.or a c) x y = kw a x y := by simp only [kw]; rw [ifp h]
      have e2 : ll (DMFormula.or a c) (kw a x y) = ll a (kw a x y) := by
        simp only [ll]; rw [ifp (kw_lt a x y)]
      rw [e, e2]
      exact iha hx.1 h
    · have hay : a.eval y = false := by simpa using h
      have hc : c.eval y = true := by rw [hay] at hy; simpa using hy
      have e : kw (DMFormula.or a c) x y = a.leaves + kw c x y := by simp only [kw]; rw [ifn h]
      have e2 : ll (DMFormula.or a c) (a.leaves + kw c x y) = ll c (kw c x y) := by
        simp only [ll]; rw [ifn (by omega), Nat.add_sub_cancel_left]
      rw [e, e2]
      exact ihc hx.2 hc

/-- The pairs that reach a given leaf form a rectangle. -/
theorem kw_rect (φ : DMFormula n) : ∀ (x x' y y' : Fin n → Bool) (j : ℕ), φ.eval x = false →
    φ.eval x' = false → φ.eval y = true → φ.eval y' = true → kw φ x y = j → kw φ x' y' = j →
    kw φ x y' = j := by
  induction φ with
  | lit i s =>
    intro x x' y y' j _ _ _ _ h1 _
    simp only [kw] at h1 ⊢
    exact h1
  | and a c iha ihc =>
    intro x x' y y' j hx hx' hy hy' h1 h2
    simp only [DMFormula.eval, Bool.and_eq_true] at hy hy'
    simp only [DMFormula.eval] at hx hx'
    simp only [kw] at h1 h2 ⊢
    by_cases e : a.eval x = false <;> by_cases e' : a.eval x' = false
    · rw [ifp e] at h1 ⊢
      rw [ifp e'] at h2
      exact iha x x' y y' j e e' hy.1 hy'.1 h1 h2
    · rw [ifp e] at h1
      rw [ifn e'] at h2
      have := kw_lt a x y
      omega
    · rw [ifn e] at h1
      rw [ifp e'] at h2
      have := kw_lt a x' y'
      omega
    · rw [ifn e] at h1 ⊢
      rw [ifn e'] at h2
      have hax : a.eval x = true := by simpa using e
      have hax' : a.eval x' = true := by simpa using e'
      have hc : c.eval x = false := by rw [hax] at hx; simpa using hx
      have hc' : c.eval x' = false := by rw [hax'] at hx'; simpa using hx'
      have := ihc x x' y y' (kw c x y) hc hc' hy.2 hy'.2 rfl (by omega)
      omega
  | or a c iha ihc =>
    intro x x' y y' j hx hx' hy hy' h1 h2
    simp only [DMFormula.eval, Bool.or_eq_false_iff] at hx hx'
    simp only [DMFormula.eval] at hy hy'
    simp only [kw] at h1 h2 ⊢
    by_cases e : a.eval y = true <;> by_cases e' : a.eval y' = true
    · rw [ifp e] at h1
      rw [ifp e'] at h2 ⊢
      exact iha x x' y y' j hx.1 hx'.1 e e' h1 h2
    · rw [ifp e] at h1
      rw [ifn e'] at h2
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_10
      have := kw_lt a x y
      omega
    · rw [ifn e] at h1
      rw [ifp e'] at h2
      have := kw_lt a x' y'
      omega
    · rw [ifn e] at h1
      rw [ifn e'] at h2 ⊢
      have hay : a.eval y = false := by simpa using e
      have hay' : a.eval y' = false := by simpa using e'
      have hc : c.eval y = true := by rw [hay] at hy; simpa using hy
      have hc' : c.eval y' = true := by rw [hay'] at hy'; simpa using hy'
      have := ihc x x' y y' (kw c x y) hx.2 hx'.2 hc hc' rfl (by omega)
      omega

private theorem wm__gh_jkivilin_f81a9e25_10 : True := trivial

theorem fill_update (ρ : Fin n → Option Bool) (d : Fin n) (v : Bool) :
    fill (Function.update ρ d (some v)) = Function.update (fill ρ) d v := by
  funext j
  by_cases h : j = d
  · subst h; simp [fill]
  · simp [fill, Function.update_of_ne h]

theorem upd_inj (i : Fin n) (v : Bool) (ρ1 ρ2 : Fin n → Option Bool) (n1 : ρ1 i = none)
    (n2 : ρ2 i = none) (h : Function.update ρ1 i (some v) = Function.update ρ2 i (some v)) :
    ρ1 = ρ2 := by
  have e1 : Function.update (Function.update ρ1 i (some v)) i none = ρ1 := by
    rw [Function.update_idem, ← n1, Function.update_eq_self]
  have e2 : Function.update (Function.update ρ2 i (some v)) i none = ρ2 := by
    rw [Function.update_idem, ← n2, Function.update_eq_self]
  rw [← e1, ← e2, h]

theorem W_upd_eq (p : ℝ) (ρ : Fin n → Option Bool) (i : Fin n) (v w : Bool) (h : ρ i = none) :
    W p (Function.update ρ i (some v)) = W p (Function.update ρ i (some w)) := by
  have e1 := st_update ρ i v h
  have e2 := st_update ρ i w h
  unfold W
  rw [show st (Function.update ρ i (some v)) = st (Function.update ρ i (some w)) by omega]

/-- The counting step of Lemmas 7.3 and 7.4. Pieces `T j` of restrictions, each mapped
injectively to a good restriction `κ` and to a partner `ν` of the same weight; whenever two
pieces share a good restriction their partner sets are disjoint. Then the pieces weigh at most
`q²` each beyond the weight of the good set, `q = 2p / (1 - p)`. -/
theorem spill (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ℕ)
    (T : ℕ → Finset (Fin n → Option Bool))
    (κ ν : ℕ → (Fin n → Option Bool) → (Fin n → Option Bool))
    (hκ : ∀ j ∈ J, Set.InjOn (κ j) (T j : Set (Fin n → Option Bool)))
    (hν : ∀ j ∈ J, Set.InjOn (ν j) (T j : Set (Fin n → Option Bool)))
    (hW : ∀ j ∈ J, ∀ ρ ∈ T j, W p ρ * ((1 - p) / 2) = p * W p (κ j ρ))
    (hWν : ∀ j ∈ J, ∀ ρ ∈ T j, W p (ν j ρ) = W p (κ j ρ))
    (G : Finset (Fin n → Option Bool)) (hG : ∀ j ∈ J, ∀ ρ ∈ T j, κ j ρ ∈ G)
    (hrect : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ∀ ρ ∈ T j, ∀ ρ' ∈ T j', κ j ρ = κ j' ρ' →
      Disjoint ((T j).image (ν j)) ((T j').image (ν j'))) :
    ((1 - p) / 2) ^ 2 * ∑ j ∈ J, mu p (T j) ≤ p ^ 2 * J.card + ((1 - p) / 2) ^ 2 * mu p G := by
  classical
  set u : ℝ := (1 - p) / 2 with hu
  have nu : 0 ≤ u := by rw [hu]; linarith
  have gk : ∀ j ∈ J, mu p ((T j).image (κ j)) = ∑ ρ ∈ T j, W p (κ j ρ) := fun j hj => by
    unfold mu
    rw [Finset.sum_image (hκ j hj)]
  have gn : ∀ j ∈ J, mu p ((T j).image (ν j)) = ∑ ρ ∈ T j, W p (κ j ρ) := fun j hj => by
    unfold mu
    rw [Finset.sum_image (hν j hj)]
    exact Finset.sum_congr rfl (fun ρ hρ => hWν j hj ρ hρ)
  have pg : ∀ j ∈ J, p * mu p ((T j).image (κ j)) = u * mu p (T j) := fun j hj => by
    rw [gk j hj]
    unfold mu
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ρ hρ => by rw [← hW j hj ρ hρ]; ring)
  have sub : ∀ j ∈ J, (T j).image (κ j) ⊆ G := by
    intro j hj σ hσ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
    exact hG j hj ρ hρ
  have key : ∑ j ∈ J, mu p ((T j).image (ν j)) * mu p ((T j).image (κ j)) ≤ mu p G := by
    have h1 : ∀ j ∈ J, mu p ((T j).image (κ j))
        = ∑ σ ∈ G, (if σ ∈ (T j).image (κ j) then W p σ else 0) := by
      intro j hj
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (sub j hj)]
      rfl
    calc ∑ j ∈ J, mu p ((T j).image (ν j)) * mu p ((T j).image (κ j))
        = ∑ j ∈ J, ∑ σ ∈ G, (if σ ∈ (T j).image (κ j)
            then mu p ((T j).image (ν j)) * W p σ else 0) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [h1 j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          split_ifs <;> simp
      _ = ∑ σ ∈ G, ∑ j ∈ J, (if σ ∈ (T j).image (κ j)
            then mu p ((T j).image (ν j)) * W p σ else 0) := Finset.sum_comm
      _ ≤ ∑ σ ∈ G, W p σ := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          have e : ∑ j ∈ J, (if σ ∈ (T j).image (κ j)
              then mu p ((T j).image (ν j)) * W p σ else 0)
              = (∑ j ∈ J.filter (fun j => σ ∈ (T j).image (κ j)), mu p ((T j).image (ν j)))
                * W p σ := by
            rw [Finset.sum_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            split_ifs <;> simp
          have hd : ((J.filter (fun j => σ ∈ (T j).image (κ j)) : Finset ℕ) : Set ℕ).PairwiseDisjoint
              (fun j => (T j).image (ν j)) := by
            intro j hj j' hj' hne
            obtain ⟨hjJ, hjK⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
            obtain ⟨hj'J, hj'K⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj')
            obtain ⟨ρ, hρ, e1⟩ := Finset.mem_image.mp hjK
            obtain ⟨ρ', hρ', e2⟩ := Finset.mem_image.mp hj'K
            exact hrect j hjJ j' hj'J hne ρ hρ ρ' hρ' (e1.trans e2.symm)
          have hs : ∑ j ∈ J.filter (fun j => σ ∈ (T j).image (κ j)), mu p ((T j).image (ν j))
              = mu p ((J.filter (fun j => σ ∈ (T j).image (κ j))).biUnion
                (fun j => (T j).image (ν j))) := by
            unfold mu
            rw [Finset.sum_biUnion hd]
          have hle : mu p ((J.filter (fun j => σ ∈ (T j).image (κ j))).biUnion
                (fun j => (T j).image (ν j))) ≤ 1 := by
            rw [← mu_univ p]
            exact mu_mono p hp0 hp1 (Finset.subset_univ _)
          rw [e, hs]
          calc _ ≤ 1 * W p σ := mul_le_mul_of_nonneg_right hle (W_nonneg p hp0 hp1 σ)
            _ = W p σ := one_mul _
      _ = mu p G := rfl
  have per : ∀ j ∈ J, u ^ 2 * mu p (T j)
      ≤ p ^ 2 + u ^ 2 * (mu p ((T j).image (ν j)) * mu p ((T j).image (κ j))) := by
    intro j hj
    have e1 := pg j hj
    have e2 : mu p ((T j).image (ν j)) = mu p ((T j).image (κ j)) := by rw [gn j hj, gk j hj]
    have ng : 0 ≤ mu p ((T j).image (κ j)) := mu_nonneg p hp0 hp1 _
    rw [e2]
    have e3 : u ^ 2 * mu p (T j) = u * p * mu p ((T j).image (κ j)) := by
      rw [sq, mul_assoc, ← e1]; ring
    rw [e3]
    nlinarith [sq_nonneg (p - u * mu p ((T j).image (κ j))), mul_nonneg (mul_nonneg nu hp0) ng]
  calc u ^ 2 * ∑ j ∈ J, mu p (T j) = ∑ j ∈ J, u ^ 2 * mu p (T j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ J, (p ^ 2 + u ^ 2 * (mu p ((T j).image (ν j)) * mu p ((T j).image (κ j)))) :=
        Finset.sum_le_sum per
    _ = p ^ 2 * J.card + u ^ 2 * ∑ j ∈ J, mu p ((T j).image (ν j)) * mu p ((T j).image (κ j)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ p ^ 2 * J.card + u ^ 2 * mu p G := by
        have := mul_le_mul_of_nonneg_left key (sq_nonneg u)
        linarith

/-- `ρ` leaves in `a` a literal on the free input `d`, and giving `d` the value `v` turns `a`
into the constant `b`. -/
def LitAt (b : Bool) (a : DMFormula n) (d : Fin n) (v : Bool) (ρ : Fin n → Option Bool) : Prop :=
  ρ d = none ∧ ∀ x, rf a.eval ρ x = (if x d = v then b else !b)

theorem litAt_eval {b : Bool} {a : DMFormula n} {d : Fin n} {v : Bool} {ρ : Fin n → Option Bool}
    (h : LitAt b a d v ρ) (w : Bool) :
    a.eval (fill (Function.update ρ d (some w))) = (if w = v then b else !b) := by
  have e : a.eval (fill (Function.update ρ d (some w)))
      = rf a.eval (Function.update ρ d (some w)) (fun _ => true) := rfl
  rw [e, rf_update _ _ _ _ h.1]
  show rf a.eval ρ _ = _
  rw [h.2]
  simp

theorem litAt_const {b : Bool} {a : DMFormula n} {d : Fin n} {v : Bool} {ρ : Fin n → Option Bool}
    (h : LitAt b a d v ρ) (x : Fin n → Bool) :
    rf a.eval (Function.update ρ d (some v)) x = b := by
  rw [rf_update _ _ _ _ h.1]
  show rf a.eval ρ _ = b
  rw [h.2]
  simp

/-- The value of the input at leaf `j` that turns `a` into the constant `b`. -/
def kv (b : Bool) (a : DMFormula n) (j : ℕ) : Bool := bif b then (ll a j).2 else !(ll a j).2

/-- Fix the input of leaf `j` so that `a` becomes the constant `b`. -/
def kap (b : Bool) (a : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool) : Fin n → Option Bool :=
  Function.update ρ (ll a j).1 (some (kv b a j))

/-- Fix the input of leaf `j` the other way. -/
def nup (b : Bool) (a : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool) : Fin n → Option Bool :=
  Function.update ρ (ll a j).1 (some (!kv b a j))

open Classical in
/-- The restrictions of case 4 whose two neighbours reach leaf `j` of `a`. -/
noncomputable def Tj (b : Bool) (a c : DMFormula n) (j : ℕ) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter (fun ρ => LitAt b a (ll a j).1 (kv b a j) ρ ∧
    2 ≤ Lc (rf c.eval (kap b a j ρ)) ∧
    kw a (fill (bif b then nup b a j ρ else kap b a j ρ))
      (fill (bif b then kap b a j ρ else nup b a j ρ)) = j)

theorem mem_Tj (b : Bool) (a c : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool) :
    ρ ∈ Tj b a c j ↔ LitAt b a (ll a j).1 (kv b a j) ρ ∧
      2 ≤ Lc (rf c.eval (kap b a j ρ)) ∧
      kw a (fill (bif b then nup b a j ρ else kap b a j ρ))
        (fill (bif b then kap b a j ρ else nup b a j ρ)) = j := by
  unfold Tj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Case 4: `a` is left a literal, and fixing its input so that `a` becomes the constant `b`
(which decides the gate) leaves `c` of size at least 2. -/
noncomputable def Case4 (b : Bool) (a c : DMFormula n) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter (fun ρ => ∃ d v, LitAt b a d v ρ ∧
    2 ≤ Lc (rf c.eval (Function.update ρ d (some v))))

theorem mem_Case4 (b : Bool) (a c : DMFormula n) (ρ : Fin n → Option Bool) :
    ρ ∈ Case4 b a c ↔ ∃ d v, LitAt b a d v ρ ∧
      2 ≤ Lc (rf c.eval (Function.update ρ d (some v))) := by
  unfold Case4
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Case 6: `a` is the constant `b` and `c` has size at least 2 (erased by the gate). -/
noncomputable def Case6 (b : Bool) (a c : DMFormula n) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter (fun σ => (∀ x, rf a.eval σ x = b) ∧ 2 ≤ Lc (rf c.eval σ))

theorem mem_Case6 (b : Bool) (a c : DMFormula n) (σ : Fin n → Option Bool) :
    σ ∈ Case6 b a c ↔ (∀ x, rf a.eval σ x = b) ∧ 2 ≤ Lc (rf c.eval σ) := by
  unfold Case6
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem case4_cover (b : Bool) (a c : DMFormula n) (ρ : Fin n → Option Bool)
    (hρ : ρ ∈ Case4 b a c) : ∃ j, j < a.leaves ∧ ρ ∈ Tj b a c j := by
  obtain ⟨d, v, hL, hc⟩ := (mem_Case4 b a c ρ).mp hρ
  have agree : ∀ i, i ≠ d → ∀ w w' : Bool,
      fill (Function.update ρ d (some w)) i = fill (Function.update ρ d (some w')) i := by
    intro i hi w w'
    rw [fill_update, fill_update, Function.update_of_ne hi, Function.update_of_ne hi]
  have atd : ∀ w : Bool, fill (Function.update ρ d (some w)) d = w := by
    intro w
    rw [fill_update, Function.update_self]
  cases b with
  | false =>
    have ex : a.eval (fill (Function.update ρ d (some v))) = false := by
      rw [litAt_eval hL]; simp
    have ey : a.eval (fill (Function.update ρ d (some (!v)))) = true := by
      rw [litAt_eval hL]; simp
    obtain ⟨j, hj⟩ : ∃ j, j = kw a (fill (Function.update ρ d (some v)))
        (fill (Function.update ρ d (some (!v)))) := ⟨_, rfl⟩
    have hl := kw_lit a _ _ ex ey
    rw [← hj] at hl
    have hd : (ll a j).1 = d := by
      by_contra hne
      have := agree _ hne v (!v)
      rw [hl.1, hl.2] at this
      cases h : (ll a j).2 <;> simp [h] at this
    have hv : kv false a j = v := by
      have h1 := hl.1
      rw [hd, atd] at h1
      show (!(ll a j).2) = v
      rw [h1]
    refine ⟨j, by rw [hj]; exact kw_lt a _ _, (mem_Tj false a c j ρ).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hd, hv]; exact hL
    · show 2 ≤ Lc (rf c.eval (Function.update ρ (ll a j).1 (some (kv false a j))))
      rw [hd, hv]; exact hc
    · show kw a (fill (Function.update ρ (ll a j).1 (some (kv false a j))))
        (fill (Function.update ρ (ll a j).1 (some (!kv false a j)))) = j
      rw [hd, hv]; exact hj.symm
  | true =>
    have ex : a.eval (fill (Function.update ρ d (some (!v)))) = false := by
      rw [litAt_eval hL]; simp
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_11
    have ey : a.eval (fill (Function.update ρ d (some v))) = true := by
      rw [litAt_eval hL]; simp
    obtain ⟨j, hj⟩ : ∃ j, j = kw a (fill (Function.update ρ d (some (!v))))
        (fill (Function.update ρ d (some v))) := ⟨_, rfl⟩
    have hl := kw_lit a _ _ ex ey
    rw [← hj] at hl
    have hd : (ll a j).1 = d := by
      by_contra hne
      have := agree _ hne (!v) v
      rw [hl.1, hl.2] at this
      cases h : (ll a j).2 <;> simp [h] at this
    have hv : kv true a j = v := by
      have h1 := hl.2
      rw [hd, atd] at h1
      show (ll a j).2 = v
      rw [h1]
    refine ⟨j, by rw [hj]; exact kw_lt a _ _, (mem_Tj true a c j ρ).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hd, hv]; exact hL
    · show 2 ≤ Lc (rf c.eval (Function.update ρ (ll a j).1 (some (kv true a j))))
      rw [hd, hv]; exact hc
    · show kw a (fill (Function.update ρ (ll a j).1 (some (!kv true a j))))
        (fill (Function.update ρ (ll a j).1 (some (kv true a j)))) = j
      rw [hd, hv]; exact hj.symm

/-- Håstad's Lemma 7.4, for the true size: `P[case 4] ≤ q² L(a) + P[case 6]`, with
`q = 2p / (1 - p)`. -/
theorem lemma74 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (a c : DMFormula n) :
    ((1 - p) / 2) ^ 2 * mu p (Case4 b a c)
      ≤ p ^ 2 * a.leaves + ((1 - p) / 2) ^ 2 * mu p (Case6 b a c) := by
  classical
  have hκ : ∀ j ∈ Finset.range a.leaves,
      Set.InjOn (kap b a j) (Tj b a c j : Set (Fin n → Option Bool)) := by
    intro j _ ρ1 h1 ρ2 h2 h
    exact upd_inj _ _ ρ1 ρ2 ((mem_Tj b a c j ρ1).mp (Finset.mem_coe.mp h1)).1.1
      ((mem_Tj b a c j ρ2).mp (Finset.mem_coe.mp h2)).1.1 h
  have hν : ∀ j ∈ Finset.range a.leaves,
      Set.InjOn (nup b a j) (Tj b a c j : Set (Fin n → Option Bool)) := by
    intro j _ ρ1 h1 ρ2 h2 h
    exact upd_inj _ _ ρ1 ρ2 ((mem_Tj b a c j ρ1).mp (Finset.mem_coe.mp h1)).1.1
      ((mem_Tj b a c j ρ2).mp (Finset.mem_coe.mp h2)).1.1 h
  have hW : ∀ j ∈ Finset.range a.leaves, ∀ ρ ∈ Tj b a c j,
      W p ρ * ((1 - p) / 2) = p * W p (kap b a j ρ) := by
    intro j _ ρ hρ
    exact W_update p ρ _ _ ((mem_Tj b a c j ρ).mp hρ).1.1
  have hWν : ∀ j ∈ Finset.range a.leaves, ∀ ρ ∈ Tj b a c j,
      W p (nup b a j ρ) = W p (kap b a j ρ) := by
    intro j _ ρ hρ
    exact W_upd_eq p ρ _ _ _ ((mem_Tj b a c j ρ).mp hρ).1.1
  have hG : ∀ j ∈ Finset.range a.leaves, ∀ ρ ∈ Tj b a c j, kap b a j ρ ∈ Case6 b a c := by
    intro j _ ρ hρ
    obtain ⟨hL, hc, _⟩ := (mem_Tj b a c j ρ).mp hρ
    exact (mem_Case6 b a c _).mpr ⟨fun x => litAt_const hL x, hc⟩
  have evk : ∀ j ρ, ρ ∈ Tj b a c j → a.eval (fill (kap b a j ρ)) = b := by
    intro j ρ hρ
    have := litAt_eval ((mem_Tj b a c j ρ).mp hρ).1 (kv b a j)
    rw [ifp rfl] at this
    exact this
  have evn : ∀ j ρ, ρ ∈ Tj b a c j → a.eval (fill (nup b a j ρ)) = !b := by
    intro j ρ hρ
    have := litAt_eval ((mem_Tj b a c j ρ).mp hρ).1 (!kv b a j)
    have hneq : ¬ ((!kv b a j) = kv b a j) := by cases kv b a j <;> simp
    rw [ifn hneq] at this
    exact this
  have hrect : ∀ j ∈ Finset.range a.leaves, ∀ j' ∈ Finset.range a.leaves, j ≠ j' →
      ∀ ρ ∈ Tj b a c j, ∀ ρ' ∈ Tj b a c j', kap b a j ρ = kap b a j' ρ' →
      Disjoint ((Tj b a c j).image (nup b a j)) ((Tj b a c j').image (nup b a j')) := by
    intro j _ j' _ hne ρ hρ ρ' hρ' hκeq
    rw [Finset.disjoint_left]
    intro τ h1 h2
    obtain ⟨ρ1, hρ1, e1⟩ := Finset.mem_image.mp h1
    obtain ⟨ρ2, hρ2, e2⟩ := Finset.mem_image.mp h2
    have k0 := ((mem_Tj b a c j ρ).mp hρ).2.2
    have k1 := ((mem_Tj b a c j ρ1).mp hρ1).2.2
    have k0' := ((mem_Tj b a c j' ρ').mp hρ').2.2
    have k2 := ((mem_Tj b a c j' ρ2).mp hρ2).2.2
    have a0 := evk j ρ hρ
    have a1 := evk j ρ1 hρ1
    have a0' := evk j' ρ' hρ'
    have a2 := evk j' ρ2 hρ2
    have n0 := evn j ρ hρ
    have n1 := evn j ρ1 hρ1
    have n0' := evn j' ρ' hρ'
    have n2 := evn j' ρ2 hρ2
    cases b with
    | false =>
      have r1 : kw a (fill (kap false a j ρ)) (fill (nup false a j ρ1)) = j :=
        kw_rect a _ _ _ _ j a0 a1 n0 n1 k0 k1
      have r2 : kw a (fill (kap false a j' ρ')) (fill (nup false a j' ρ2)) = j' :=
        kw_rect a _ _ _ _ j' a0' a2 n0' n2 k0' k2
      rw [hκeq, e1, ← e2, r2] at r1
      exact hne r1.symm
    | true =>
      have r1 : kw a (fill (nup true a j ρ1)) (fill (kap true a j ρ)) = j :=
        kw_rect a _ _ _ _ j n1 n0 a1 a0 k1 k0
      have r2 : kw a (fill (nup true a j' ρ2)) (fill (kap true a j' ρ')) = j' :=
        kw_rect a _ _ _ _ j' n2 n0' a2 a0' k2 k0'
      rw [hκeq, e1, ← e2, r2] at r1
      exact hne r1.symm
  have S := spill p hp0 hp1 (Finset.range a.leaves) (Tj b a c) (kap b a) (nup b a) hκ hν hW hWν
    (Case6 b a c) hG hrect
  rw [Finset.card_range] at S
  have cov : mu p (Case4 b a c) ≤ ∑ j ∈ Finset.range a.leaves, mu p (Tj b a c j) := by
    unfold mu
    calc ∑ ρ ∈ Case4 b a c, W p ρ
        ≤ ∑ ρ ∈ Case4 b a c, ∑ j ∈ Finset.range a.leaves,
            (if ρ ∈ Tj b a c j then W p ρ else 0) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          obtain ⟨j, hj, hm⟩ := case4_cover b a c ρ hρ
          have nn : ∀ j ∈ Finset.range a.leaves, 0 ≤ (if ρ ∈ Tj b a c j then W p ρ else 0) := by
            intro j _
            split_ifs
            · exact W_nonneg p hp0 hp1 ρ
            · exact le_rfl
          have := Finset.single_le_sum nn (Finset.mem_range.mpr hj)
          rw [ifp hm] at this
          exact this
      _ = ∑ j ∈ Finset.range a.leaves, ∑ ρ ∈ Case4 b a c,
            (if ρ ∈ Tj b a c j then W p ρ else 0) := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range a.leaves, ∑ ρ ∈ Tj b a c j, W p ρ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [Finset.sum_ite_mem]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun ρ _ _ => W_nonneg p hp0 hp1 ρ)
  have := mul_le_mul_of_nonneg_left cov (sq_nonneg ((1 - p) / 2))
  linarith

/-! ## Pieces of the restrictions that leave a literal in `a` -/

/-- The leaf of `a` reached by the two neighbours of `ρ` at leaf `j`. -/
def kwc (b : Bool) (a : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool) : ℕ :=
  kw a (fill (bif b then nup b a j ρ else kap b a j ρ))
    (fill (bif b then kap b a j ρ else nup b a j ρ))

open Classical in
/-- The restrictions that leave in `a` the literal of leaf `j` and whose two neighbours reach
leaf `j`. -/
noncomputable def Uj (b : Bool) (a : DMFormula n) (j : ℕ) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter (fun ρ => LitAt b a (ll a j).1 (kv b a j) ρ ∧ kwc b a j ρ = j)

private theorem wm__gh_jkivilin_f81a9e25_11 : True := trivial

theorem mem_Uj (b : Bool) (a : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool) :
    ρ ∈ Uj b a j ↔ LitAt b a (ll a j).1 (kv b a j) ρ ∧ kwc b a j ρ = j := by
  unfold Uj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem lit_cover (b : Bool) (a : DMFormula n) (d : Fin n) (v : Bool) (ρ : Fin n → Option Bool)
    (hL : LitAt b a d v ρ) :
    ∃ j, j < a.leaves ∧ (ll a j).1 = d ∧ kv b a j = v ∧ ρ ∈ Uj b a j := by
  have agree : ∀ i, i ≠ d → ∀ w w' : Bool,
      fill (Function.update ρ d (some w)) i = fill (Function.update ρ d (some w')) i := by
    intro i hi w w'
    rw [fill_update, fill_update, Function.update_of_ne hi, Function.update_of_ne hi]
  have atd : ∀ w : Bool, fill (Function.update ρ d (some w)) d = w := by
    intro w
    rw [fill_update, Function.update_self]
  cases b with
  | false =>
    have ex : a.eval (fill (Function.update ρ d (some v))) = false := by
      rw [litAt_eval hL]; simp
    have ey : a.eval (fill (Function.update ρ d (some (!v)))) = true := by
      rw [litAt_eval hL]; simp
    obtain ⟨j, hj⟩ : ∃ j, j = kw a (fill (Function.update ρ d (some v)))
        (fill (Function.update ρ d (some (!v)))) := ⟨_, rfl⟩
    have hl := kw_lit a _ _ ex ey
    rw [← hj] at hl
    have hd : (ll a j).1 = d := by
      by_contra hne
      have := agree _ hne v (!v)
      rw [hl.1, hl.2] at this
      cases h : (ll a j).2 <;> simp [h] at this
    have hv : kv false a j = v := by
      have h1 := hl.1
      rw [hd, atd] at h1
      show (!(ll a j).2) = v
      rw [h1]
    refine ⟨j, by rw [hj]; exact kw_lt a _ _, hd, hv, (mem_Uj false a j ρ).mpr ⟨?_, ?_⟩⟩
    · rw [hd, hv]; exact hL
    · show kw a (fill (Function.update ρ (ll a j).1 (some (kv false a j))))
        (fill (Function.update ρ (ll a j).1 (some (!kv false a j)))) = j
      rw [hd, hv]; exact hj.symm
  | true =>
    have ex : a.eval (fill (Function.update ρ d (some (!v)))) = false := by
      rw [litAt_eval hL]; simp
    have ey : a.eval (fill (Function.update ρ d (some v))) = true := by
      rw [litAt_eval hL]; simp
    obtain ⟨j, hj⟩ : ∃ j, j = kw a (fill (Function.update ρ d (some (!v))))
        (fill (Function.update ρ d (some v))) := ⟨_, rfl⟩
    have hl := kw_lit a _ _ ex ey
    rw [← hj] at hl
    have hd : (ll a j).1 = d := by
      by_contra hne
      have := agree _ hne (!v) v
      rw [hl.1, hl.2] at this
      cases h : (ll a j).2 <;> simp [h] at this
    have hv : kv true a j = v := by
      have h1 := hl.2
      rw [hd, atd] at h1
      show (ll a j).2 = v
      rw [h1]
    refine ⟨j, by rw [hj]; exact kw_lt a _ _, hd, hv, (mem_Uj true a j ρ).mpr ⟨?_, ?_⟩⟩
    · rw [hd, hv]; exact hL
    · show kw a (fill (Function.update ρ (ll a j).1 (some (!kv true a j))))
        (fill (Function.update ρ (ll a j).1 (some (kv true a j)))) = j
      rw [hd, hv]; exact hj.symm

theorem U_evk (b : Bool) (a : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool)
    (hρ : ρ ∈ Uj b a j) : a.eval (fill (kap b a j ρ)) = b := by
  have := litAt_eval ((mem_Uj b a j ρ).mp hρ).1 (kv b a j)
  rw [ifp rfl] at this
  exact this

theorem U_evn (b : Bool) (a : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool)
    (hρ : ρ ∈ Uj b a j) : a.eval (fill (nup b a j ρ)) = !b := by
  have := litAt_eval ((mem_Uj b a j ρ).mp hρ).1 (!kv b a j)
  have hneq : ¬ ((!kv b a j) = kv b a j) := by cases kv b a j <;> simp
  rw [ifn hneq] at this
  exact this

/-- Two pieces that share a deciding neighbour have disjoint sets of other neighbours. -/
theorem U_rect (b : Bool) (a : DMFormula n) (j j' : ℕ) (hne : j ≠ j')
    (ρ ρ' : Fin n → Option Bool) (hρ : ρ ∈ Uj b a j) (hρ' : ρ' ∈ Uj b a j')
    (hκeq : kap b a j ρ = kap b a j' ρ') :
    Disjoint ((Uj b a j).image (nup b a j)) ((Uj b a j').image (nup b a j')) := by
  classical
  rw [Finset.disjoint_left]
  intro τ h1 h2
  obtain ⟨ρ1, hρ1, e1⟩ := Finset.mem_image.mp h1
  obtain ⟨ρ2, hρ2, e2⟩ := Finset.mem_image.mp h2
  have k0 := ((mem_Uj b a j ρ).mp hρ).2
  have k1 := ((mem_Uj b a j ρ1).mp hρ1).2
  have k0' := ((mem_Uj b a j' ρ').mp hρ').2
  have k2 := ((mem_Uj b a j' ρ2).mp hρ2).2
  have a0 := U_evk b a j ρ hρ
  have a1 := U_evk b a j ρ1 hρ1
  have a0' := U_evk b a j' ρ' hρ'
  have a2 := U_evk b a j' ρ2 hρ2
  have n0 := U_evn b a j ρ hρ
  have n1 := U_evn b a j ρ1 hρ1
  have n0' := U_evn b a j' ρ' hρ'
  have n2 := U_evn b a j' ρ2 hρ2
  cases b with
  | false =>
    have r1 : kw a (fill (kap false a j ρ)) (fill (nup false a j ρ1)) = j :=
      kw_rect a _ _ _ _ j a0 a1 n0 n1 k0 k1
    have r2 : kw a (fill (kap false a j' ρ')) (fill (nup false a j' ρ2)) = j' :=
      kw_rect a _ _ _ _ j' a0' a2 n0' n2 k0' k2
    rw [hκeq, e1, ← e2, r2] at r1
    exact hne r1.symm
  | true =>
    have r1 : kw a (fill (nup true a j ρ1)) (fill (kap true a j ρ)) = j :=
      kw_rect a _ _ _ _ j n1 n0 a1 a0 k1 k0
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_12
    have r2 : kw a (fill (nup true a j' ρ2)) (fill (kap true a j' ρ')) = j' :=
      kw_rect a _ _ _ _ j' n2 n0' a2 a0' k2 k0'
    rw [hκeq, e1, ← e2, r2] at r1
    exact hne r1.symm

private theorem wm__gh_jkivilin_f81a9e25_12 : True := trivial

theorem fill_fix (ρ : Fin n → Option Bool) (e d : Fin n) (w : Bool) (h : ρ e = none)
    (hde : e ≠ d) :
    fill (Function.update (Function.update ρ e (some true)) d (some w))
      = fill (Function.update ρ d (some w)) := by
  funext i
  by_cases h1 : i = d
  · subst h1; simp [fill]
  · by_cases h2 : i = e
    · subst h2; simp [fill, Function.update_of_ne h1, h]
    · simp [fill, Function.update_of_ne h1, Function.update_of_ne h2]

theorem litAt_fix {b : Bool} {a : DMFormula n} {d : Fin n} {v : Bool} {ρ : Fin n → Option Bool}
    (hL : LitAt b a d v ρ) (e : Fin n) (w : Bool) (he : e ≠ d) (hρe : ρ e = none) :
    LitAt b a d v (Function.update ρ e (some w)) := by
  refine ⟨by rw [Function.update_of_ne (Ne.symm he)]; exact hL.1, fun x => ?_⟩
  rw [rf_update _ _ _ _ hρe]
  show rf a.eval ρ _ = _
  rw [hL.2, Function.update_of_ne (Ne.symm he)]

/-- Fixing another free input at the value 1 stays inside the piece. -/
theorem U_fix (b : Bool) (a : DMFormula n) (j : ℕ) (ρ : Fin n → Option Bool) (e : Fin n)
    (hρ : ρ ∈ Uj b a j) (he : e ≠ (ll a j).1) (hρe : ρ e = none) :
    Function.update ρ e (some true) ∈ Uj b a j := by
  obtain ⟨hL, hk⟩ := (mem_Uj b a j ρ).mp hρ
  refine (mem_Uj b a j _).mpr ⟨litAt_fix hL e true he hρe, ?_⟩
  refine Eq.trans ?_ hk
  cases b with
  | false =>
    show kw a (fill (Function.update (Function.update ρ e (some true)) (ll a j).1
        (some (kv false a j))))
      (fill (Function.update (Function.update ρ e (some true)) (ll a j).1
        (some (!kv false a j))))
      = kw a (fill (Function.update ρ (ll a j).1 (some (kv false a j))))
        (fill (Function.update ρ (ll a j).1 (some (!kv false a j))))
    rw [fill_fix ρ e _ _ hρe he, fill_fix ρ e _ _ hρe he]
  | true =>
    show kw a (fill (Function.update (Function.update ρ e (some true)) (ll a j).1
        (some (!kv true a j))))
      (fill (Function.update (Function.update ρ e (some true)) (ll a j).1
        (some (kv true a j))))
      = kw a (fill (Function.update ρ (ll a j).1 (some (!kv true a j))))
        (fill (Function.update ρ (ll a j).1 (some (kv true a j))))
    rw [fill_fix ρ e _ _ hρe he, fill_fix ρ e _ _ hρe he]

/-- Pieces `K j` inside `G`, each with a partner set `N j`; whenever two pieces meet, their
partner sets are disjoint. Then the products of the weights add up to at most the weight
of `G`. -/
theorem dedupe (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ℕ)
    (K N : ℕ → Finset (Fin n → Option Bool)) (G : Finset (Fin n → Option Bool))
    (hK : ∀ j ∈ J, K j ⊆ G)
    (hd : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ∀ σ, σ ∈ K j → σ ∈ K j' → Disjoint (N j) (N j')) :
    ∑ j ∈ J, mu p (N j) * mu p (K j) ≤ mu p G := by
  classical
  have h1 : ∀ j ∈ J, mu p (K j) = ∑ σ ∈ G, (if σ ∈ K j then W p σ else 0) := by
    intro j hj
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hK j hj)]
    rfl
  calc ∑ j ∈ J, mu p (N j) * mu p (K j)
      = ∑ j ∈ J, ∑ σ ∈ G, (if σ ∈ K j then mu p (N j) * W p σ else 0) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [h1 j hj, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        split_ifs <;> simp
    _ = ∑ σ ∈ G, ∑ j ∈ J, (if σ ∈ K j then mu p (N j) * W p σ else 0) := Finset.sum_comm
    _ ≤ ∑ σ ∈ G, W p σ := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have e : ∑ j ∈ J, (if σ ∈ K j then mu p (N j) * W p σ else 0)
            = (∑ j ∈ J.filter (fun j => σ ∈ K j), mu p (N j)) * W p σ := by
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs <;> simp
        have hdis : ((J.filter (fun j => σ ∈ K j) : Finset ℕ) : Set ℕ).PairwiseDisjoint N := by
          intro j hj j' hj' hne
          obtain ⟨hjJ, hjK⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
          obtain ⟨hj'J, hj'K⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj')
          exact hd j hjJ j' hj'J hne σ hjK hj'K
        have hs : ∑ j ∈ J.filter (fun j => σ ∈ K j), mu p (N j)
            = mu p ((J.filter (fun j => σ ∈ K j)).biUnion N) := by
          unfold mu
          rw [Finset.sum_biUnion hdis]
        have hle : mu p ((J.filter (fun j => σ ∈ K j)).biUnion N) ≤ 1 := by
          rw [← mu_univ p]
          exact mu_mono p hp0 hp1 (Finset.subset_univ _)
        rw [e, hs]
        calc _ ≤ 1 * W p σ := mul_le_mul_of_nonneg_right hle (W_nonneg p hp0 hp1 σ)
          _ = W p σ := one_mul _
    _ = mu p G := rfl

/-! ## Functions of size at most 1 -/

theorem small_struct (g : (Fin n → Bool) → Bool) (r : Res n) (hr : ∀ x, sev r x = g x)
    (h : Lc g ≤ 1) :
    (∃ k : Bool, ∀ x, g x = k) ∨ ∃ i c0, ∀ x, g x = (DMFormula.lit i c0).eval x := by
  rcases Nat.lt_or_ge (Lc g) 1 with h0 | h1
  · left; exact Lc_zero_const g r hr (by omega)
  · right; exact lit_struct g (by omega)

theorem Lc_lit (g : (Fin n → Bool) → Bool) (i : Fin n) (c0 : Bool)
    (hg : ∀ x, g x = (DMFormula.lit i c0).eval x) : Lc g = 1 := by
  have h1 := Lc_le_cost g (Sum.inr (DMFormula.lit i c0)) (fun x => (hg x).symm)
  simp only [cost, DMFormula.leaves] at h1
  have h0 : Lc g ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Lc_zero_const g (Sum.inr (DMFormula.lit i c0)) (fun x => (hg x).symm) h0
    have x1 := hk (fun _ => true)
    have x2 := hk (fun _ => false)
    rw [hg] at x1 x2
    cases c0 <;> cases k <;> simp [DMFormula.eval] at x1 x2
  omega

/-- A function that is the constant `b` once `s` is 1 and once `t` is 1, but is not the
constant `b`, has size at least 2. -/
theorem two_forced (g : (Fin n → Bool) → Bool) (r : Res n) (hr : ∀ x, sev r x = g x)
    (s t : Fin n) (hst : s ≠ t) (b : Bool) (hs : ∀ x, g (Function.update x s true) = b)
    (ht : ∀ x, g (Function.update x t true) = b) (hn : ¬ ∀ x, g x = b) : 2 ≤ Lc g := by
  by_contra hlt
  rcases small_struct g r hr (by omega) with ⟨k, hk⟩ | ⟨i, c0, hi⟩
  · have := hs (fun _ => true)
    rw [hk] at this
    exact hn (fun x => by rw [hk, this])
  · have key : ∀ w, w ≠ i → (∀ x, g (Function.update x w true) = b) → False := by
      intro w hw h
      have x1 := h (fun _ => true)
      have x2 := h (fun _ => false)
      rw [hi] at x1 x2
      simp only [DMFormula.eval, Function.update_of_ne (Ne.symm hw)] at x1 x2
      cases c0 <;> cases b <;> simp at x1 x2
    by_cases e1 : s = i
    · exact key t (by rw [← e1]; exact Ne.symm hst) ht
    · exact key s e1 hs

/-- A function that is a literal on `s` once `t` is 1, and a literal on `t` once `s` is 1, has
size at least 2. -/
theorem two_dep (g : (Fin n → Bool) → Bool) (r : Res n) (hr : ∀ x, sev r x = g x)
    (s t : Fin n) (hst : s ≠ t) (cs ct : Bool)
    (hs : ∀ x, g (Function.update x t true) = (DMFormula.lit s cs).eval x)
    (ht : ∀ x, g (Function.update x s true) = (DMFormula.lit t ct).eval x) : 2 ≤ Lc g := by
  by_contra hlt
  rcases small_struct g r hr (by omega) with ⟨k, hk⟩ | ⟨i, c0, hi⟩
  · have x1 := hs (fun _ => true)
    have x2 := hs (fun _ => false)
    rw [hk] at x1 x2
    cases cs <;> cases k <;> simp [DMFormula.eval] at x1 x2
  · have key : ∀ (w w' : Fin n) (cw : Bool),
        (∀ x, g (Function.update x w' true) = (DMFormula.lit w cw).eval x) → i = w := by
      intro w w' cw h
      by_contra hne
      have x1 := h (fun _ => true)
      have x2 := h (Function.update (fun _ => true) w false)
      rw [hi] at x1 x2
      simp only [DMFormula.eval] at x1 x2
      have e1 : (Function.update (fun _ => true) w' true : Fin n → Bool) i = true := by
        by_cases h : i = w' <;> simp [h]
      have e2 : (Function.update (Function.update (fun _ => true) w false) w' true :
          Fin n → Bool) i = true := by
        by_cases h : i = w' <;> simp [h, hne]
      rw [e1] at x1
      rw [e2] at x2
      cases c0 <;> cases cw <;> simp at x1 x2
    exact hst ((key s t cs hs).symm.trans (key t s ct ht))

theorem eval_indep (φ : DMFormula n) (d : Fin n) (h : occ d φ = 0) (x : Fin n → Bool)
    (w : Bool) : φ.eval (Function.update x d w) = φ.eval x := by
  induction φ with
  | lit j c =>
    have hj : j ≠ d := by
      intro e
      simp [occ, e] at h
    simp [DMFormula.eval, Function.update_of_ne hj]
  | and a c iha ihc =>
    simp only [occ] at h
    simp only [DMFormula.eval]
    rw [iha (by omega), ihc (by omega)]
  | or a c iha ihc =>
    simp only [occ] at h
    simp only [DMFormula.eval]
    rw [iha (by omega), ihc (by omega)]

/-- Fixing an input that the function depends on loses at least one leaf. -/
theorem dep_drop (g : (Fin n → Bool) → Bool) (r : Res n) (hr : ∀ x, sev r x = g x) (d : Fin n)
    (hdep : ∃ x w, g (Function.update x d w) ≠ g x) (w : Bool) :
    Lc (fun x => g (Function.update x d w)) + 1 ≤ Lc g := by
  rcases Lc_mem g r hr with ⟨_, k, hk⟩ | ⟨φ, hl, he⟩
  · exfalso
    obtain ⟨x, w', hne⟩ := hdep
    exact hne (by rw [hk, hk])
  · have hocc : 1 ≤ occ d φ := by
      by_contra h
      obtain ⟨x, w', hne⟩ := hdep
      exact hne (by rw [← he, ← he]; exact eval_indep φ d (by omega) x w')
    have h1 := Lc_le_cost (fun x => g (Function.update x d w)) (res d w φ)
      (fun x => by rw [sev_res, he])
    have h2 := cost_res d w φ
    omega

/-! ## Lemma 7.3: both parts are left literals -/

/-- `c` is left a literal on the free input `k`. -/
def CL (c : DMFormula n) (ρ : Fin n → Option Bool) (k : Fin n) : Prop :=
  ρ k = none ∧ ∃ s : Bool, ∀ x, rf c.eval ρ x = (DMFormula.lit k s).eval x

theorem cl_fix (c : DMFormula n) (ρ : Fin n → Option Bool) (k d : Fin n) (v : Bool)
    (h : CL c ρ k) (hkd : k ≠ d) (hd : ρ d = none) :
    ∃ sg : Bool, ∀ x, rf c.eval (Function.update ρ d (some v)) x = (DMFormula.lit k sg).eval x := by
  obtain ⟨_, sg, hsg⟩ := h
  refine ⟨sg, fun x => ?_⟩
  rw [rf_update _ _ _ _ hd]
  show rf c.eval ρ _ = _
  rw [hsg]
  simp [DMFormula.eval, Function.update_of_ne hkd]

open Classical in
/-- The part of the piece `Uj` where `c` is left a literal on another input. -/
noncomputable def S3j (b : Bool) (a c : DMFormula n) (j : ℕ) : Finset (Fin n → Option Bool) :=
  (Uj b a j).filter (fun ρ => ∃ e, e ≠ (ll a j).1 ∧ CL c ρ e)

open Classical in
/-- The critical inputs of `τ`: fixed at 1, and freeing one gives a restriction of the piece
that leaves `c` a literal on it. -/
noncomputable def crit (b : Bool) (a c : DMFormula n) (j : ℕ) (τ : Fin n → Option Bool) :
    Finset (Fin n) :=
  Finset.univ.filter (fun k => k ≠ (ll a j).1 ∧ τ k = some true ∧
    Function.update τ k none ∈ Uj b a j ∧ CL c (Function.update τ k none) k)

theorem mem_crit (b : Bool) (a c : DMFormula n) (j : ℕ) (τ : Fin n → Option Bool) (k : Fin n) :
    k ∈ crit b a c j τ ↔ k ≠ (ll a j).1 ∧ τ k = some true ∧
      Function.update τ k none ∈ Uj b a j ∧ CL c (Function.update τ k none) k := by
  unfold crit
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem upd_fix_free (ρ : Fin n → Option Bool) (e : Fin n) (w : Bool) (h : ρ e = none) :
    Function.update (Function.update ρ e (some w)) e none = ρ := by
  rw [Function.update_idem, ← h, Function.update_eq_self]

theorem upd_free_fix (τ : Fin n → Option Bool) (k : Fin n) (w : Bool) (h : τ k = some w) :
    Function.update (Function.update τ k none) k (some w) = τ := by
  rw [Function.update_idem, ← h, Function.update_eq_self]

theorem W_free (p : ℝ) (τ : Fin n → Option Bool) (k : Fin n) (w : Bool) (h : τ k = some w) :
    W p (Function.update τ k none) * ((1 - p) / 2) = p * W p τ := by
  have := W_update p (Function.update τ k none) k w (by simp)
  rwa [upd_free_fix τ k w h] at this

/-- The weight of `S3j` against the critical inputs. -/
theorem s3_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (a c : DMFormula n) (j : ℕ) :
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_13
    mu p (S3j b a c j) * ((1 - p) / 2)
      ≤ p * ∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) * W p τ := by
  classical
  set A : Fin n → Finset (Fin n → Option Bool) := fun k =>
    (S3j b a c j).filter (fun ρ => k ≠ (ll a j).1 ∧ CL c ρ k) with hA
  have step1 : ∀ ρ ∈ S3j b a c j, W p ρ * ((1 - p) / 2)
      ≤ ∑ k : Fin n, (if ρ ∈ A k then p * W p (Function.update ρ k (some true)) else 0) := by
    intro ρ hρ
    obtain ⟨e, he, hc⟩ := (Finset.mem_filter.mp hρ).2
    have nn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (if ρ ∈ A k then p * W p (Function.update ρ k (some true)) else 0) := by
      intro k _
      split_ifs
      · exact mul_nonneg hp0 (W_nonneg p hp0 hp1 _)
      · exact le_rfl
    have h1 := Finset.single_le_sum nn (Finset.mem_univ e)
    have hm : ρ ∈ A e := Finset.mem_filter.mpr ⟨hρ, he, hc⟩
    rw [ifp hm] at h1
    rw [W_update p ρ e true hc.1]
    exact h1
  have step2 : ∀ k : Fin n, ∑ ρ ∈ A k, W p (Function.update ρ k (some true))
      ≤ ∑ τ ∈ Uj b a j, (if k ∈ crit b a c j τ then W p τ else 0) := by
    intro k
    have inj : Set.InjOn (fun ρ : Fin n → Option Bool => Function.update ρ k (some true))
        (A k : Set (Fin n → Option Bool)) := by
      intro ρ1 h1 ρ2 h2 h
      exact upd_inj k true ρ1 ρ2 (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.2.1
        (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.2.1 h
    rw [← Finset.sum_image inj, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro τ hτ
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hτ
      obtain ⟨hρS, hk, hc⟩ := Finset.mem_filter.mp hρ
      have hρU := (Finset.mem_filter.mp hρS).1
      refine Finset.mem_filter.mpr ⟨U_fix b a j ρ k hρU hk hc.1, (mem_crit b a c j _ k).mpr
        ⟨hk, by simp, ?_, ?_⟩⟩
      · rw [upd_fix_free ρ k true hc.1]; exact hρU
      · rw [upd_fix_free ρ k true hc.1]; exact hc
    · intro τ _ _
      exact W_nonneg p hp0 hp1 τ
  calc mu p (S3j b a c j) * ((1 - p) / 2)
      = ∑ ρ ∈ S3j b a c j, W p ρ * ((1 - p) / 2) := by unfold mu; rw [Finset.sum_mul]
    _ ≤ ∑ ρ ∈ S3j b a c j, ∑ k : Fin n,
          (if ρ ∈ A k then p * W p (Function.update ρ k (some true)) else 0) :=
        Finset.sum_le_sum step1
    _ = ∑ k : Fin n, ∑ ρ ∈ S3j b a c j,
          (if ρ ∈ A k then p * W p (Function.update ρ k (some true)) else 0) := Finset.sum_comm
    _ = ∑ k : Fin n, p * ∑ ρ ∈ A k, W p (Function.update ρ k (some true)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
          Finset.mul_sum]
    _ ≤ ∑ k : Fin n, p * ∑ τ ∈ Uj b a j, (if k ∈ crit b a c j τ then W p τ else 0) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (step2 k) hp0)
    _ = p * ∑ τ ∈ Uj b a j, ∑ k : Fin n, (if k ∈ crit b a c j τ then W p τ else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = p * ∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) * W p τ := by
        congr 1
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- Free the critical inputs `s` and `t` and fix the input `d` of the literal of `a`. -/
def sig (d : Fin n) (v : Bool) (τ : Fin n → Option Bool) (s t : Fin n) : Fin n → Option Bool :=
  Function.update (Function.update (Function.update τ s none) t none) d (some v)

private theorem wm__gh_jkivilin_f81a9e25_13 : True := trivial

theorem sig_s (d : Fin n) (v : Bool) (τ : Fin n → Option Bool) (s t : Fin n) (hst : s ≠ t)
    (hsd : s ≠ d) : sig d v τ s t s = none := by
  simp [sig, hst, hsd]

theorem sig_t (d : Fin n) (v : Bool) (τ : Fin n → Option Bool) (s t : Fin n)
    (htd : t ≠ d) : sig d v τ s t t = none := by
  simp [sig, htd]

theorem sig_fix_s (d : Fin n) (v : Bool) (τ : Fin n → Option Bool) (s t : Fin n)
    (hs : τ s = some true) (hst : s ≠ t) (hsd : s ≠ d) :
    Function.update (sig d v τ s t) s (some true)
      = Function.update (Function.update τ t none) d (some v) := by
  funext i
  simp only [sig, Function.update_apply]
  split_ifs <;> simp_all

theorem sig_fix_t (d : Fin n) (v : Bool) (τ : Fin n → Option Bool) (s t : Fin n)
    (ht : τ t = some true) (hst : s ≠ t) (htd : t ≠ d) :
    Function.update (sig d v τ s t) t (some true)
      = Function.update (Function.update τ s none) d (some v) := by
  funext i
  simp only [sig, Function.update_apply]
  split_ifs <;> simp_all

theorem sig_recover (d : Fin n) (v : Bool) (τ : Fin n → Option Bool) (s t : Fin n)
    (hs : τ s = some true) (ht : τ t = some true) (hd : τ d = none) :
    Function.update (Function.update (Function.update (sig d v τ s t) s (some true)) t
      (some true)) d none = τ := by
  funext i
  simp only [sig, Function.update_apply]
  split_ifs <;> simp_all

/-- In the created restriction, the two freed inputs are exactly the free inputs whose fixing
at 1 leaves `c` a literal. -/
theorem det (b : Bool) (a c : DMFormula n) (j : ℕ) (τ : Fin n → Option Bool) (s t : Fin n)
    (hs : s ∈ crit b a c j τ) (ht : t ∈ crit b a c j τ) (hst : s ≠ t) (k : Fin n)
    (hk : sig (ll a j).1 (kv b a j) τ s t k = none) :
    Lc (rf c.eval (Function.update (sig (ll a j).1 (kv b a j) τ s t) k (some true))) = 1
      ↔ k = s ∨ k = t := by
  obtain ⟨hsd, hτs, hUs, hCs⟩ := (mem_crit b a c j τ s).mp hs
  obtain ⟨htd, hτt, hUt, hCt⟩ := (mem_crit b a c j τ t).mp ht
  have hds : (Function.update τ s none) (ll a j).1 = none := ((mem_Uj b a j _).mp hUs).1.1
  have hdt : (Function.update τ t none) (ll a j).1 = none := ((mem_Uj b a j _).mp hUt).1.1
  have Fs := sig_fix_s (ll a j).1 (kv b a j) τ s t hτs hst hsd
  have Ft := sig_fix_t (ll a j).1 (kv b a j) τ s t hτt hst htd
  obtain ⟨gs, hgs⟩ := cl_fix c _ s (ll a j).1 (kv b a j) hCs hsd hds
  obtain ⟨gt, hgt⟩ := cl_fix c _ t (ll a j).1 (kv b a j) hCt htd hdt
  constructor
  · intro h1
    by_contra hne
    push Not at hne
    have h2 := two_dep (rf c.eval (Function.update (sig (ll a j).1 (kv b a j) τ s t) k (some true)))
      (rs _ c) (sev_rs _ c) s t hst gs gt
      (fun x => by
        rw [rf_update _ _ _ _ hk]
        show rf c.eval (sig (ll a j).1 (kv b a j) τ s t)
          (Function.update (Function.update x t true) k true) = _
        rw [Function.update_comm (Ne.symm hne.2)]
        have e := congrFun (rf_update c.eval _ t true (sig_t (ll a j).1 (kv b a j) τ s t htd))
          (Function.update x k true)
        rw [← e, Ft, hgs]
        simp [DMFormula.eval, Function.update_of_ne (Ne.symm hne.1)])
      (fun x => by
        rw [rf_update _ _ _ _ hk]
        show rf c.eval (sig (ll a j).1 (kv b a j) τ s t)
          (Function.update (Function.update x s true) k true) = _
        rw [Function.update_comm (Ne.symm hne.1)]
        have e := congrFun (rf_update c.eval _ s true
          (sig_s (ll a j).1 (kv b a j) τ s t hst hsd)) (Function.update x k true)
        rw [← e, Fs, hgt]
        simp [DMFormula.eval, Function.update_of_ne (Ne.symm hne.2)])
    omega
  · rintro (h | h)
    · rw [h, Fs]; exact Lc_lit _ t gt hgt
    · rw [h, Ft]; exact Lc_lit _ s gs hgs

/-- The restrictions that leave `a` of size at least 2. -/
noncomputable def Big (a : DMFormula n) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter (fun σ => 2 ≤ Lc (rf a.eval σ))

/-- A created restriction is in case 6 or leaves `a` of size at least 2. -/
theorem sig_good (b : Bool) (a c : DMFormula n) (j : ℕ) (τ : Fin n → Option Bool) (s t : Fin n)
    (hs : s ∈ crit b a c j τ) (ht : t ∈ crit b a c j τ) (hst : s ≠ t) :
    sig (ll a j).1 (kv b a j) τ s t ∈ Case6 b a c ∪ Big a := by
  obtain ⟨hsd, hτs, hUs, hCs⟩ := (mem_crit b a c j τ s).mp hs
  obtain ⟨htd, hτt, hUt, hCt⟩ := (mem_crit b a c j τ t).mp ht
  have hLs := ((mem_Uj b a j _).mp hUs).1
  have hLt := ((mem_Uj b a j _).mp hUt).1
  have Fs := sig_fix_s (ll a j).1 (kv b a j) τ s t hτs hst hsd
  have Ft := sig_fix_t (ll a j).1 (kv b a j) τ s t hτt hst htd
  have Ss := sig_s (ll a j).1 (kv b a j) τ s t hst hsd
  have St := sig_t (ll a j).1 (kv b a j) τ s t htd
  obtain ⟨gs, hgs⟩ := cl_fix c _ s (ll a j).1 (kv b a j) hCs hsd hLs.1
  obtain ⟨gt, hgt⟩ := cl_fix c _ t (ll a j).1 (kv b a j) hCt htd hLt.1
  have hc2 : 2 ≤ Lc (rf c.eval (sig (ll a j).1 (kv b a j) τ s t)) :=
    two_dep _ (rs _ c) (sev_rs _ c) s t hst gs gt
      (fun x => by
        have e := congrFun (rf_update c.eval _ t true St) x
        rw [← e, Ft, hgs])
      (fun x => by
        have e := congrFun (rf_update c.eval _ s true Ss) x
        rw [← e, Fs, hgt])
  by_cases hall : ∀ x, rf a.eval (sig (ll a j).1 (kv b a j) τ s t) x = b
  · exact Finset.mem_union_left _ ((mem_Case6 b a c _).mpr ⟨hall, hc2⟩)
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact two_forced _ (rs _ a) (sev_rs _ a) s t hst b
      (fun x => by
        have e := congrFun (rf_update a.eval _ s true Ss) x
        rw [← e, Fs]
        exact litAt_const hLt x)
      (fun x => by
        have e := congrFun (rf_update a.eval _ t true St) x
        rw [← e, Ft]
        exact litAt_const hLs x)
      hall

/-- The created restriction determines the restriction and the pair it came from. -/
theorem sig_inj (b : Bool) (a c : DMFormula n) (j : ℕ) (τ τ' : Fin n → Option Bool)
    (s t s' t' : Fin n) (hs : s ∈ crit b a c j τ) (ht : t ∈ crit b a c j τ) (hst : s < t)
    (hs' : s' ∈ crit b a c j τ') (ht' : t' ∈ crit b a c j τ') (hst' : s' < t')
    (h : sig (ll a j).1 (kv b a j) τ s t = sig (ll a j).1 (kv b a j) τ' s' t') :
    τ = τ' ∧ s = s' ∧ t = t' := by
  obtain ⟨hsd, hτs, hUs, _⟩ := (mem_crit b a c j τ s).mp hs
  obtain ⟨htd, hτt, _, _⟩ := (mem_crit b a c j τ t).mp ht
  obtain ⟨hsd', hτs', hUs', _⟩ := (mem_crit b a c j τ' s').mp hs'
  obtain ⟨htd', hτt', _, _⟩ := (mem_crit b a c j τ' t').mp ht'
  have ne : s ≠ t := ne_of_lt hst
  have ne' : s' ≠ t' := ne_of_lt hst'
  have d1 := det b a c j τ s t hs ht ne
  have d2 := det b a c j τ' s' t' hs' ht' ne'
  have Ss := sig_s (ll a j).1 (kv b a j) τ s t ne hsd
  have St := sig_t (ll a j).1 (kv b a j) τ s t htd
  have Ss' := sig_s (ll a j).1 (kv b a j) τ' s' t' ne' hsd'
  have St' := sig_t (ll a j).1 (kv b a j) τ' s' t' htd'
  have a1 : s = s' ∨ s = t' := by
    have := (d1 s Ss).mpr (Or.inl rfl)
    rw [h] at this
    exact (d2 s (by rw [← h]; exact Ss)).mp this
  have a2 : t = s' ∨ t = t' := by
    have := (d1 t St).mpr (Or.inr rfl)
    rw [h] at this
    exact (d2 t (by rw [← h]; exact St)).mp this
  have es : s = s' := by
    rcases a1 with e | e
    · exact e
    · rcases a2 with e2 | e2
      · exfalso
        rw [e, e2] at hst
        exact absurd hst (not_lt.mpr (le_of_lt hst'))
      · exfalso
        exact ne (e.trans e2.symm)
  have et : t = t' := by
    rcases a2 with e | e
    · exfalso
      exact ne (es.trans e.symm)
    · exact e
  refine ⟨?_, es, et⟩
  have hτd : τ (ll a j).1 = none := by
    have := ((mem_Uj b a j _).mp hUs).1.1
    rwa [Function.update_of_ne (Ne.symm hsd)] at this
  have hτd' : τ' (ll a j).1 = none := by
    have := ((mem_Uj b a j _).mp hUs').1.1
    rwa [Function.update_of_ne (Ne.symm hsd')] at this
  have r1 := sig_recover (ll a j).1 (kv b a j) τ s t hτs hτt hτd
  have r2 := sig_recover (ll a j).1 (kv b a j) τ' s' t' hτs' hτt' hτd'
  rw [← r1, ← r2, h, es, et]

theorem pairs_card (A : Finset (Fin n)) :
    2 * ((A ×ˢ A).filter (fun q => q.1 < q.2)).card + A.card = A.card * A.card := by
  classical
  have h1 : ((A ×ˢ A).filter (fun q => q.2 < q.1)).card
      = ((A ×ˢ A).filter (fun q => q.1 < q.2)).card := by
    apply Finset.card_bij (fun q _ => (q.2, q.1))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro q1 _ q2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_product]; exact
        ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have h2 : ((A ×ˢ A).filter (fun q => q.1 = q.2)).card = A.card := by
    have e : (A ×ˢ A).filter (fun q => q.1 = q.2) = A.image (fun x => (x, x)) := by
      ext q
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_14
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨q.1, h1, Prod.ext rfl h3⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨hx, hx⟩, rfl⟩
    rw [e, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.injEq _ _ _ _ ▸ h).1)]
  have h3 : (A ×ˢ A).card = ((A ×ˢ A).filter (fun q => q.1 < q.2)).card
      + ((A ×ˢ A).filter (fun q => q.2 < q.1)).card
      + ((A ×ˢ A).filter (fun q => q.1 = q.2)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · simp [h, not_lt.mpr (le_of_lt h), ne_of_lt h]
    · simp [h]
    · simp [h, not_lt.mpr (le_of_lt h), (ne_of_lt h).symm]
  rw [Finset.card_product] at h3
  omega

open Classical in
/-- The pairs of critical inputs of `τ`, in increasing order. -/
noncomputable def Pr2 (b : Bool) (a c : DMFormula n) (j : ℕ) (τ : Fin n → Option Bool) :
    Finset (Fin n × Fin n) :=
  ((crit b a c j τ) ×ˢ (crit b a c j τ)).filter (fun q => q.1 < q.2)

private theorem wm__gh_jkivilin_f81a9e25_14 : True := trivial

theorem mem_Pr2 (b : Bool) (a c : DMFormula n) (j : ℕ) (τ : Fin n → Option Bool)
    (q : Fin n × Fin n) :
    q ∈ Pr2 b a c j τ ↔ (q.1 ∈ crit b a c j τ ∧ q.2 ∈ crit b a c j τ) ∧ q.1 < q.2 := by
  unfold Pr2
  simp only [Finset.mem_filter, Finset.mem_product]

open Classical in
/-- The restrictions created at leaf `j`. -/
noncomputable def Crj (b : Bool) (a c : DMFormula n) (j : ℕ) : Finset (Fin n → Option Bool) :=
  (Uj b a j).biUnion (fun τ => (Pr2 b a c j τ).image
    (fun q => sig (ll a j).1 (kv b a j) τ q.1 q.2))

theorem mem_Crj (b : Bool) (a c : DMFormula n) (j : ℕ) (σ : Fin n → Option Bool) :
    σ ∈ Crj b a c j ↔ ∃ τ ∈ Uj b a j, ∃ q ∈ Pr2 b a c j τ,
      sig (ll a j).1 (kv b a j) τ q.1 q.2 = σ := by
  unfold Crj
  simp only [Finset.mem_biUnion, Finset.mem_image]

theorem mu_Crj (p : ℝ) (b : Bool) (a c : DMFormula n) (j : ℕ) :
    mu p (Crj b a c j) = ∑ τ ∈ Uj b a j, ∑ q ∈ Pr2 b a c j τ,
      W p (sig (ll a j).1 (kv b a j) τ q.1 q.2) := by
  classical
  have hdisj : ((Uj b a j : Finset (Fin n → Option Bool)) : Set (Fin n → Option Bool)).PairwiseDisjoint
      (fun τ => (Pr2 b a c j τ).image (fun q => sig (ll a j).1 (kv b a j) τ q.1 q.2)) := by
    intro τ _ τ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    obtain ⟨q, hq, e1⟩ := Finset.mem_image.mp h1
    obtain ⟨q', hq', e2⟩ := Finset.mem_image.mp h2
    obtain ⟨⟨hq1, hq2⟩, hlt⟩ := (mem_Pr2 b a c j τ q).mp hq
    obtain ⟨⟨hq1', hq2'⟩, hlt'⟩ := (mem_Pr2 b a c j τ' q').mp hq'
    exact hne (sig_inj b a c j τ τ' q.1 q.2 q'.1 q'.2 hq1 hq2 hlt hq1' hq2' hlt'
      (e1.trans e2.symm)).1
  unfold mu Crj
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Finset.sum_image]
  intro q hq q' hq' e
  obtain ⟨⟨hq1, hq2⟩, hlt⟩ := (mem_Pr2 b a c j τ q).mp hq
  obtain ⟨⟨hq1', hq2'⟩, hlt'⟩ := (mem_Pr2 b a c j τ q').mp hq'
  have := sig_inj b a c j τ τ q.1 q.2 q'.1 q'.2 hq1 hq2 hlt hq1' hq2' hlt' e
  exact Prod.ext this.2.1 this.2.2

theorem W_sig (p : ℝ) (hp : 0 < p) (b : Bool) (a c : DMFormula n) (j : ℕ)
    (τ : Fin n → Option Bool) (s t : Fin n) (hs : s ∈ crit b a c j τ) (ht : t ∈ crit b a c j τ)
    (hst : s ≠ t) :
    W p (sig (ll a j).1 (kv b a j) τ s t) * ((1 - p) / 2) = p * W p τ := by
  obtain ⟨hsd, hτs, hUs, _⟩ := (mem_crit b a c j τ s).mp hs
  obtain ⟨htd, hτt, _, _⟩ := (mem_crit b a c j τ t).mp ht
  have e1 := W_free p τ s true hτs
  have h1 : (Function.update τ s none) t = some true := by
    rw [Function.update_of_ne (Ne.symm hst)]; exact hτt
  have e2 := W_free p (Function.update τ s none) t true h1
  have hd : (Function.update (Function.update τ s none) t none) (ll a j).1 = none := by
    rw [Function.update_of_ne (Ne.symm htd)]
    exact ((mem_Uj b a j _).mp hUs).1.1
  have e3 := W_update p (Function.update (Function.update τ s none) t none) (ll a j).1
    (kv b a j) hd
  have e4 : W p (sig (ll a j).1 (kv b a j) τ s t)
      = W p (Function.update (Function.update (Function.update τ s none) t none) (ll a j).1
        (some (kv b a j))) := rfl
  rw [e4]
  apply mul_left_cancel₀ (ne_of_gt hp)
  calc p * (W p (Function.update (Function.update (Function.update τ s none) t none) (ll a j).1
        (some (kv b a j))) * ((1 - p) / 2))
      = (W p (Function.update (Function.update τ s none) t none) * ((1 - p) / 2))
          * ((1 - p) / 2) := by rw [e3]; ring
    _ = p * (W p (Function.update τ s none) * ((1 - p) / 2)) := by rw [e2]; ring
    _ = p * (p * W p τ) := by rw [e1]

theorem cr_weight (p : ℝ) (hp : 0 < p) (b : Bool) (a c : DMFormula n) (j : ℕ) :
    mu p (Crj b a c j) * ((1 - p) / 2)
      = p * ∑ τ ∈ Uj b a j, ((Pr2 b a c j τ).card : ℝ) * W p τ := by
  rw [mu_Crj, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Finset.sum_mul]
  have : ∀ q ∈ Pr2 b a c j τ,
      W p (sig (ll a j).1 (kv b a j) τ q.1 q.2) * ((1 - p) / 2) = p * W p τ := by
    intro q hq
    obtain ⟨⟨hq1, hq2⟩, hlt⟩ := (mem_Pr2 b a c j τ q).mp hq
    exact W_sig p hp b a c j τ q.1 q.2 hq1 hq2 (ne_of_lt hlt)
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  ring

theorem arith73 (u p m t nn A D cr : ℝ) (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hA : 0 ≤ A)
    (hm : m * u ≤ p * A) (hn : p * nn = u * t) (hn1 : nn ≤ 1) (hCS : A ^ 2 ≤ D * t)
    (hcr : 2 * (cr * u) = p * (D - A)) :
    u ^ 2 * m ≤ 25 / 16 * p ^ 2 + 1 / 2 * u ^ 2 * (nn * cr) := by
  have e1 : 2 * (u ^ 2 * (nn * cr)) = u ^ 2 * (t * (D - A)) := by
    have h1 : 2 * (u ^ 2 * (nn * cr)) = u * nn * (2 * (cr * u)) := by ring
    rw [h1, hcr]
    have h2 : u * nn * (p * (D - A)) = u * (p * nn) * (D - A) := by ring
    rw [h2, hn]
    ring
  have e2 : u ^ 2 * A ^ 2 ≤ u ^ 2 * (D * t) := mul_le_mul_of_nonneg_left hCS (sq_nonneg u)
  have e3 : u * t ≤ p := by
    rw [← hn]
    nlinarith
  have e4 : u * (u * t) * A ≤ u * p * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 hu) hA
  have e5 : u * (m * u) ≤ u * (p * A) := mul_le_mul_of_nonneg_left hm hu
  nlinarith [sq_nonneg (u * A / 2 - 5 / 4 * p)]

/-- One leaf of Lemma 7.3. -/
theorem piece73 (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (b : Bool) (a c : DMFormula n) (j : ℕ) :
    ((1 - p) / 2) ^ 2 * mu p (S3j b a c j)
      ≤ 25 / 16 * p ^ 2 + 1 / 2 * ((1 - p) / 2) ^ 2 *
        (mu p ((Uj b a j).image (nup b a j)) * mu p (Crj b a c j)) := by
  classical
  have hp0 : 0 ≤ p := hp.le
  have hu : 0 ≤ (1 - p) / 2 := by linarith
  have hA : 0 ≤ ∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) * W p τ :=
    Finset.sum_nonneg (fun τ _ => mul_nonneg (Nat.cast_nonneg _) (W_nonneg p hp0 hp1 τ))
  have hm := s3_le p hp0 hp1 b a c j
  have hn : p * mu p ((Uj b a j).image (nup b a j)) = (1 - p) / 2 * mu p (Uj b a j) := by
    have inj : Set.InjOn (nup b a j) (Uj b a j : Set (Fin n → Option Bool)) := by
      intro ρ1 h1 ρ2 h2 h
      exact upd_inj _ _ ρ1 ρ2 ((mem_Uj b a j ρ1).mp (Finset.mem_coe.mp h1)).1.1
        ((mem_Uj b a j ρ2).mp (Finset.mem_coe.mp h2)).1.1 h
    unfold mu
    rw [Finset.sum_image inj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    have := W_update p ρ (ll a j).1 (!kv b a j) ((mem_Uj b a j ρ).mp hρ).1.1
    show p * W p (Function.update ρ (ll a j).1 (some (!kv b a j))) = _
    rw [← this]; ring
  have hn1 : mu p ((Uj b a j).image (nup b a j)) ≤ 1 := by
    rw [← mu_univ p]
    exact mu_mono p hp0 hp1 (Finset.subset_univ _)
  have hCS : (∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) * W p τ) ^ 2
      ≤ (∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) ^ 2 * W p τ) * mu p (Uj b a j) := by
    unfold mu
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro τ _
      exact mul_nonneg (sq_nonneg _) (W_nonneg p hp0 hp1 τ)
    · intro τ _
      exact W_nonneg p hp0 hp1 τ
    · intro τ _
      exact le_of_eq (by ring)
  have hcr : 2 * (mu p (Crj b a c j) * ((1 - p) / 2))
      = p * ((∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) ^ 2 * W p τ)
        - ∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) * W p τ) := by
    rw [cr_weight p hp]
    have : ∀ τ ∈ Uj b a j, 2 * (((Pr2 b a c j τ).card : ℝ) * W p τ)
        = ((crit b a c j τ).card : ℝ) ^ 2 * W p τ - ((crit b a c j τ).card : ℝ) * W p τ := by
      intro τ _
      have h := pairs_card (crit b a c j τ)
      have h' : (2 : ℝ) * ((Pr2 b a c j τ).card : ℝ) + ((crit b a c j τ).card : ℝ)
          = ((crit b a c j τ).card : ℝ) * ((crit b a c j τ).card : ℝ) := by
        unfold Pr2
        exact_mod_cast h
      have h'' : (2 : ℝ) * ((Pr2 b a c j τ).card : ℝ)
          = ((crit b a c j τ).card : ℝ) ^ 2 - ((crit b a c j τ).card : ℝ) := by
        rw [sq]; linarith
      calc 2 * (((Pr2 b a c j τ).card : ℝ) * W p τ)
          = (2 * ((Pr2 b a c j τ).card : ℝ)) * W p τ := by ring
        _ = _ := by rw [h'']; ring
    have e : 2 * ∑ τ ∈ Uj b a j, ((Pr2 b a c j τ).card : ℝ) * W p τ
        = (∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) ^ 2 * W p τ)
          - ∑ τ ∈ Uj b a j, ((crit b a c j τ).card : ℝ) * W p τ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl this
    rw [← e]
    ring
  exact arith73 _ p _ _ _ _ _ _ hu hp0 hA hm hn hn1 hCS hcr

/-- Two leaves that create the same restriction have disjoint partner sets. -/
theorem cr_meet (b : Bool) (a c : DMFormula n) (j j' : ℕ) (hne : j ≠ j')
    (σ : Fin n → Option Bool) (h1 : σ ∈ Crj b a c j) (h2 : σ ∈ Crj b a c j') :
    Disjoint ((Uj b a j).image (nup b a j)) ((Uj b a j').image (nup b a j')) := by
  obtain ⟨τ, _, q, hq, e1⟩ := (mem_Crj b a c j σ).mp h1
  obtain ⟨τ', _, q', hq', e2⟩ := (mem_Crj b a c j' σ).mp h2
  obtain ⟨⟨hs, ht⟩, hlt⟩ := (mem_Pr2 b a c j τ q).mp hq
  obtain ⟨⟨hs', ht'⟩, hlt'⟩ := (mem_Pr2 b a c j' τ' q').mp hq'
  have ne : q.1 ≠ q.2 := ne_of_lt hlt
  have ne' : q'.1 ≠ q'.2 := ne_of_lt hlt'
  obtain ⟨hsd, hτs, _, _⟩ := (mem_crit b a c j τ q.1).mp hs
  obtain ⟨htd, hτt, hUt, _⟩ := (mem_crit b a c j τ q.2).mp ht
  obtain ⟨hsd', hτs', hUs', _⟩ := (mem_crit b a c j' τ' q'.1).mp hs'
  obtain ⟨htd', hτt', hUt', _⟩ := (mem_crit b a c j' τ' q'.2).mp ht'
  have Ss := sig_s (ll a j).1 (kv b a j) τ q.1 q.2 ne hsd
  have d1 := (det b a c j τ q.1 q.2 hs ht ne q.1 Ss).mpr (Or.inl rfl)
  rw [e1, ← e2] at d1
  have Ss2 : sig (ll a j').1 (kv b a j') τ' q'.1 q'.2 q.1 = none := by
    rw [e2, ← e1]; exact Ss
  have Fs := sig_fix_s (ll a j).1 (kv b a j) τ q.1 q.2 hτs ne hsd
  rcases (det b a c j' τ' q'.1 q'.2 hs' ht' ne' q.1 Ss2).mp d1 with e | e
  · have Fs' := sig_fix_s (ll a j').1 (kv b a j') τ' q'.1 q'.2 hτs' ne' hsd'
    have key : kap b a j (Function.update τ q.2 none)
        = kap b a j' (Function.update τ' q'.2 none) :=
      calc kap b a j (Function.update τ q.2 none)
          = Function.update (sig (ll a j).1 (kv b a j) τ q.1 q.2) q.1 (some true) := Fs.symm
        _ = Function.update σ q.1 (some true) := by rw [e1]
        _ = Function.update (sig (ll a j').1 (kv b a j') τ' q'.1 q'.2) q'.1 (some true) := by
            rw [e2, e]
        _ = kap b a j' (Function.update τ' q'.2 none) := Fs'
    exact U_rect b a j j' hne _ _ hUt hUt' key
  · have Ft' := sig_fix_t (ll a j').1 (kv b a j') τ' q'.1 q'.2 hτt' ne' htd'
    have key : kap b a j (Function.update τ q.2 none)
        = kap b a j' (Function.update τ' q'.1 none) :=
      calc kap b a j (Function.update τ q.2 none)
          = Function.update (sig (ll a j).1 (kv b a j) τ q.1 q.2) q.1 (some true) := Fs.symm
        _ = Function.update σ q.1 (some true) := by rw [e1]
        _ = Function.update (sig (ll a j').1 (kv b a j') τ' q'.1 q'.2) q'.2 (some true) := by
            rw [e2, e]
        _ = kap b a j' (Function.update τ' q'.1 none) := Ft'
    exact U_rect b a j j' hne _ _ hUt hUs' key

open Classical in
/-- Case 3: `a` is left a literal and `c` is left a literal on another input. -/
noncomputable def Case3 (b : Bool) (a c : DMFormula n) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter (fun ρ => ∃ d v e, LitAt b a d v ρ ∧ e ≠ d ∧ CL c ρ e)

theorem mem_Case3 (b : Bool) (a c : DMFormula n) (ρ : Fin n → Option Bool) :
    ρ ∈ Case3 b a c ↔ ∃ d v e, LitAt b a d v ρ ∧ e ≠ d ∧ CL c ρ e := by
  unfold Case3
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mu_union_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : Finset (Fin n → Option Bool)) :
    mu p (A ∪ B) ≤ mu p A + mu p B := by
  classical
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun ρ => W p ρ)
  have := mu_nonneg p hp0 hp1 (A ∩ B)
  unfold mu at this ⊢
  linarith
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_15

/-- Lemma 7.3, for the true size and every `p`:
`P[case 3] ≤ (25/16) q² L(a) + ½ P[case 6] + ½ P[a keeps size ≥ 2]`, `q = 2p / (1 - p)`. -/
theorem lemma73 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (a c : DMFormula n) :
    ((1 - p) / 2) ^ 2 * mu p (Case3 b a c)
      ≤ 25 / 16 * p ^ 2 * a.leaves
        + 1 / 2 * ((1 - p) / 2) ^ 2 * (mu p (Case6 b a c) + mu p (Big a)) := by
  classical
  have n6 := mu_nonneg p hp0 hp1 (Case6 b a c)
  have nB := mu_nonneg p hp0 hp1 (Big a)
  have nL : (0 : ℝ) ≤ a.leaves := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hp0 with h0 | hpos
  · have z : mu p (Case3 b a c) = 0 := by
      unfold mu
      apply Finset.sum_eq_zero
      intro ρ hρ
      obtain ⟨d, v, e, hL, _, _⟩ := (mem_Case3 b a c ρ).mp hρ
      have := W_update p ρ d true hL.1
      rw [← h0] at this ⊢
      simp at this
      linarith
    rw [z, mul_zero]
    positivity
  have cov : mu p (Case3 b a c) ≤ ∑ j ∈ Finset.range a.leaves, mu p (S3j b a c j) := by
    unfold mu
    calc ∑ ρ ∈ Case3 b a c, W p ρ
        ≤ ∑ ρ ∈ Case3 b a c, ∑ j ∈ Finset.range a.leaves,
            (if ρ ∈ S3j b a c j then W p ρ else 0) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          obtain ⟨d, v, e, hL, hed, hc⟩ := (mem_Case3 b a c ρ).mp hρ
          obtain ⟨j, hj, hd, _, hU⟩ := lit_cover b a d v ρ hL
          have hm : ρ ∈ S3j b a c j :=
            Finset.mem_filter.mpr ⟨hU, e, by rw [hd]; exact hed, hc⟩
          have nn : ∀ j ∈ Finset.range a.leaves, 0 ≤ (if ρ ∈ S3j b a c j then W p ρ else 0) := by
            intro j _
            split_ifs
            · exact W_nonneg p hp0 hp1 ρ
            · exact le_rfl
          have := Finset.single_le_sum nn (Finset.mem_range.mpr hj)
          rw [ifp hm] at this
          exact this
      _ = ∑ j ∈ Finset.range a.leaves, ∑ ρ ∈ Case3 b a c,
            (if ρ ∈ S3j b a c j then W p ρ else 0) := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range a.leaves, ∑ ρ ∈ S3j b a c j, W p ρ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [Finset.sum_ite_mem]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun ρ _ _ => W_nonneg p hp0 hp1 ρ)
  have ded := dedupe p hp0 hp1 (Finset.range a.leaves) (Crj b a c)
    (fun j => (Uj b a j).image (nup b a j)) (Case6 b a c ∪ Big a)
    (fun j _ σ hσ => by
      obtain ⟨τ, _, q, hq, e⟩ := (mem_Crj b a c j σ).mp hσ
      obtain ⟨⟨hs, ht⟩, hlt⟩ := (mem_Pr2 b a c j τ q).mp hq
      rw [← e]
      exact sig_good b a c j τ q.1 q.2 hs ht (ne_of_lt hlt))
    (fun j _ j' _ hne σ h1 h2 => cr_meet b a c j j' hne σ h1 h2)
  have hG := mu_union_le p hp0 hp1 (Case6 b a c) (Big a)
  have hsq : 0 ≤ ((1 - p) / 2) ^ 2 := sq_nonneg _
  have pieces : ((1 - p) / 2) ^ 2 * ∑ j ∈ Finset.range a.leaves, mu p (S3j b a c j)
      ≤ 25 / 16 * p ^ 2 * a.leaves + 1 / 2 * ((1 - p) / 2) ^ 2 *
        ∑ j ∈ Finset.range a.leaves,
          mu p ((Uj b a j).image (nup b a j)) * mu p (Crj b a c j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j ∈ Finset.range a.leaves, ((1 - p) / 2) ^ 2 * mu p (S3j b a c j)
        ≤ ∑ j ∈ Finset.range a.leaves, (25 / 16 * p ^ 2 + 1 / 2 * ((1 - p) / 2) ^ 2 *
            (mu p ((Uj b a j).image (nup b a j)) * mu p (Crj b a c j))) :=
          Finset.sum_le_sum (fun j _ => piece73 p hpos hp1 b a c j)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have h1 := mul_le_mul_of_nonneg_left cov hsq
  have h2 : 1 / 2 * ((1 - p) / 2) ^ 2 * ∑ j ∈ Finset.range a.leaves,
        mu p ((Uj b a j).image (nup b a j)) * mu p (Crj b a c j)
      ≤ 1 / 2 * ((1 - p) / 2) ^ 2 * (mu p (Case6 b a c) + mu p (Big a)) :=
    mul_le_mul_of_nonneg_left (ded.trans hG) (by positivity)
  linarith

/-! ## Lemma 7.2: the accounting at a gate -/

theorem mem_Big (a : DMFormula n) (ρ : Fin n → Option Bool) :
    ρ ∈ Big a ↔ 2 ≤ Lc (rf a.eval ρ) := by
  unfold Big
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The size counted from 2 on, at a gate: the two parts, plus 2 in case 3, plus 1 in case 4,
plus 1 when `a` keeps size at least 2, minus 2 in case 6. -/
theorem point72 (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x)) (ρ : Fin n → Option Bool) :
    (if 2 ≤ Lc (rf φ.eval ρ) then Lc (rf φ.eval ρ) else 0)
        + 2 * (if ρ ∈ Case6 b a c then 1 else 0)
      ≤ (if 2 ≤ Lc (rf a.eval ρ) then Lc (rf a.eval ρ) else 0)
        + (if 2 ≤ Lc (rf c.eval ρ) then Lc (rf c.eval ρ) else 0)
        + 2 * (if ρ ∈ Case3 b a c then 1 else 0) + (if ρ ∈ Case4 b a c then 1 else 0)
        + (if ρ ∈ Big a then 1 else 0) := by
  classical
  have eL : Lc (rf φ.eval ρ) = Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) :=
    Lc_congr _ _ (fun x => hφ _)
  obtain ⟨hB1, hB2, hB3⟩ := Lc_bop b (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x))
    (rf a.eval ρ) (rf c.eval ρ) (rs ρ a) (rs ρ c) (sev_rs ρ a) (sev_rs ρ c) (fun x => rfl)
  rw [eL]
  generalize hLφ : Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) = Lφ at hB1 hB2 hB3 ⊢
  have m6 := mem_Case6 b a c ρ
  have mB := mem_Big a ρ
  by_cases hA2 : 2 ≤ Lc (rf a.eval ρ)
  · have h6 : ρ ∉ Case6 b a c := fun h => by
      have := Lc_const _ b (m6.mp h).1
      omega
    rw [ifn h6, ifp (mB.mpr hA2), ifp hA2]
    split_ifs <;> omega
  · have hnB : ρ ∉ Big a := fun h => hA2 (mB.mp h)
    rw [ifn hA2, ifn hnB]
    by_cases hA1 : Lc (rf a.eval ρ) = 1
    · obtain ⟨d, cc, hd, hg⟩ := lit_data a.eval ρ hA1
      have hL : LitAt b a d (if cc then b else !b) ρ := ⟨hd, fun x => by
        rw [hg]
        cases cc <;> cases b <;> cases hx : x d <;> simp [DMFormula.eval, hx]⟩
      have h6 : ρ ∉ Case6 b a c := fun h => by
        have := Lc_const _ b (m6.mp h).1
        omega
      rw [ifn h6]
      generalize hv : (if cc then b else !b) = v at hL
      by_cases hC2 : 2 ≤ Lc (rf c.eval ρ)
      · rw [ifp hC2]
        have hφ' : Lφ ≤ 1 + Lc (rf c.eval (Function.update ρ d (some (!v)))) := by
          have hB' := Lc_bop b (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) (rf a.eval ρ)
            (rf c.eval (Function.update ρ d (some (!v)))) (rs ρ a) (rs _ c) (sev_rs ρ a)
            (sev_rs _ c) (fun x => by
              rw [rf_update _ _ _ _ hd]
              show bop b (rf a.eval ρ x) (rf c.eval ρ x)
                = bop b (rf a.eval ρ x) (rf c.eval ρ (Function.update x d (!v)))
              rw [hL.2 x]
              by_cases hx : x d = v
              · rw [ifp hx]; cases b <;> simp [bop]
              · rw [ifn hx]
                have hxv : x d = !v := by
                  cases h1 : x d <;> cases h2 : v <;> simp_all
                have : Function.update x d (!v) = x := by
                  rw [← hxv, Function.update_eq_self]
                rw [this])
          rw [hLφ, hA1] at hB'
          exact hB'.1
        have hres : Lc (rf c.eval (Function.update ρ d (some (!v)))) ≤ Lc (rf c.eval ρ) := by
          rw [rf_update _ _ _ _ hd]
          exact Lc_res_le _ (rs ρ c) (sev_rs ρ c) d (!v)
        by_cases h4 : ρ ∈ Case4 b a c
        · rw [ifp h4]
          split_ifs <;> omega
        · rw [ifn h4]
          have hsmall : ¬ 2 ≤ Lc (rf c.eval (Function.update ρ d (some v))) :=
            fun h => h4 ((mem_Case4 b a c ρ).mpr ⟨d, v, hL, h⟩)
          have hdep : ∃ x w, rf c.eval ρ (Function.update x d w) ≠ rf c.eval ρ x := by
            by_contra hno
            push Not at hno
            have : Lc (rf c.eval (Function.update ρ d (some v))) = Lc (rf c.eval ρ) := by
              rw [rf_update _ _ _ _ hd]
              exact Lc_congr _ _ (fun x => hno x v)
            omega
          have hdrop := dep_drop (rf c.eval ρ) (rs ρ c) (sev_rs ρ c) d hdep (!v)
          rw [← rf_update _ _ _ _ hd] at hdrop
          split_ifs <;> omega
      · rw [ifn hC2]
        have h4 : ρ ∉ Case4 b a c := by
          intro h
          obtain ⟨d', v', hL', h2⟩ := (mem_Case4 b a c ρ).mp h
          have : Lc (rf c.eval (Function.update ρ d' (some v'))) ≤ Lc (rf c.eval ρ) := by
            rw [rf_update _ _ _ _ hL'.1]
            exact Lc_res_le _ (rs ρ c) (sev_rs ρ c) d' v'
          omega
        rw [ifn h4]
        by_cases hC1 : Lc (rf c.eval ρ) = 1
        · obtain ⟨e, ce, he, hge⟩ := lit_data c.eval ρ hC1
          by_cases hed : e = d
          · have hun := Lc_unary (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) d
              (fun w => bop b (if cc then w else !w) (if ce then w else !w)) (fun x => by
                show bop b (rf a.eval ρ x) (rf c.eval ρ x) = _
                rw [hg, hge, hed]
                simp [DMFormula.eval])
            rw [hLφ] at hun
            split_ifs <;> omega
          · have h3 : ρ ∈ Case3 b a c :=
              (mem_Case3 b a c ρ).mpr ⟨d, v, e, hL, hed, he, ce, hge⟩
            rw [ifp h3]
            split_ifs <;> omega
        · have hC0 : Lc (rf c.eval ρ) = 0 := by omega
          have := hB3 hC0
          split_ifs <;> omega
    · have hA0 : Lc (rf a.eval ρ) = 0 := by omega
      obtain ⟨k, hk⟩ := Lc_zero_const _ (rs ρ a) (sev_rs ρ a) hA0
      have h1 := hB2 hA0
      by_cases hkb : k = b
      · have hz : Lφ = 0 := by
          rw [← hLφ]
          exact Lc_const _ b (fun x => by
            show bop b (rf a.eval ρ x) (rf c.eval ρ x) = b
            rw [hk, hkb]; cases b <;> simp [bop])
        by_cases h6 : ρ ∈ Case6 b a c
        · have := (m6.mp h6).2
          rw [ifp h6, ifp this]
          split_ifs <;> omega
        · rw [ifn h6]
          split_ifs <;> omega
      · have h6 : ρ ∉ Case6 b a c := fun h => hkb (by
          rw [← hk (fun _ => true)]; exact (m6.mp h).1 _)
        rw [ifn h6]
        split_ifs <;> omega

private theorem wm__gh_jkivilin_f81a9e25_15 : True := trivial

theorem mu_one (p : ℝ) (S : Finset (Fin n → Option Bool)) :
    mu p S = ∑ ρ : Fin n → Option Bool, W p ρ * (if ρ ∈ S then (1 : ℝ) else 0) := by
  rw [← mu_ind p S]
  exact Finset.sum_congr rfl (fun ρ _ => by split_ifs <;> simp)

/-- The accounting, summed over the restrictions. -/
theorem gate_sum (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x)) :
    M2 p φ Finset.univ + 2 * mu p (Case6 b a c)
      ≤ M2 p a Finset.univ + M2 p c Finset.univ + 2 * mu p (Case3 b a c) + mu p (Case4 b a c)
        + mu p (Big a) := by
  classical
  have key : ∀ ρ : Fin n → Option Bool,
      W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (Lc (rf φ.eval ρ) : ℝ) else 0)
        + 2 * (W p ρ * (if ρ ∈ Case6 b a c then (1 : ℝ) else 0))
      ≤ W p ρ * (if 2 ≤ Lc (rf a.eval ρ) then (Lc (rf a.eval ρ) : ℝ) else 0)
        + W p ρ * (if 2 ≤ Lc (rf c.eval ρ) then (Lc (rf c.eval ρ) : ℝ) else 0)
        + 2 * (W p ρ * (if ρ ∈ Case3 b a c then (1 : ℝ) else 0))
        + W p ρ * (if ρ ∈ Case4 b a c then (1 : ℝ) else 0)
        + W p ρ * (if ρ ∈ Big a then (1 : ℝ) else 0) := by
    intro ρ
    have w := W_nonneg p hp0 hp1 ρ
    have hN : (if 2 ≤ Lc (rf φ.eval ρ) then (Lc (rf φ.eval ρ) : ℝ) else 0)
          + 2 * (if ρ ∈ Case6 b a c then (1 : ℝ) else 0)
        ≤ (if 2 ≤ Lc (rf a.eval ρ) then (Lc (rf a.eval ρ) : ℝ) else 0)
          + (if 2 ≤ Lc (rf c.eval ρ) then (Lc (rf c.eval ρ) : ℝ) else 0)
          + 2 * (if ρ ∈ Case3 b a c then (1 : ℝ) else 0)
          + (if ρ ∈ Case4 b a c then (1 : ℝ) else 0)
          + (if ρ ∈ Big a then (1 : ℝ) else 0) := by
      exact_mod_cast point72 b φ a c hφ ρ
    have := mul_le_mul_of_nonneg_left hN w
    linarith
  have s := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => key ρ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s
  rw [mu_one p (Case6 b a c), mu_one p (Case3 b a c), mu_one p (Case4 b a c), mu_one p (Big a)]
  unfold M2
  exact s

theorem mu_Big (p : ℝ) (a : DMFormula n) :
    mu p (Big a) = ∑ ρ : Fin n → Option Bool,
      W p ρ * (if 2 ≤ Lc (rf a.eval ρ) then (1 : ℝ) else 0) := by
  rw [mu_one]
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  by_cases h : 2 ≤ Lc (rf a.eval ρ)
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_16
  · rw [ifp h, ifp ((mem_Big a ρ).mpr h)]
  · rw [ifn h, ifn (fun h' => h ((mem_Big a ρ).mp h'))]

/-- The gate step when Lemma 6.1 applies to the part `a`. -/
theorem gate_good (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x)) (hS : Small p a.leaves) :
    ((1 - p) / 2) ^ 2 * M2 p φ Finset.univ
      ≤ ((1 - p) / 2) ^ 2 * M2 p a Finset.univ + ((1 - p) / 2) ^ 2 * M2 p c Finset.univ
        + p ^ 2 * a.leaves * (33 / 8 + 2 * sl a.leaves) := by
  have g := mul_le_mul_of_nonneg_left (gate_sum p hp0 hp1 b φ a c hφ) (sq_nonneg ((1 - p) / 2))
  have h3 := lemma73 p hp0 hp1 b a c
  have h4 := lemma74 p hp0 hp1 b a c
  have h6 := lemma61_all p hp0 hp1 a hS
  rw [← mu_Big] at h6
  have e : (1 - p) ^ 2 = 4 * ((1 - p) / 2) ^ 2 := by ring
  rw [e] at h6
  generalize ((1 - p) / 2) ^ 2 = U at g h3 h4 h6 ⊢
  linarith

/-- The gate step with nothing assumed: at most 2 more. -/
theorem gate_triv (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x)) :
    M2 p φ Finset.univ ≤ M2 p a Finset.univ + M2 p c Finset.univ + 2 := by
  have key : ∀ ρ : Fin n → Option Bool,
      W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (Lc (rf φ.eval ρ) : ℝ) else 0)
      ≤ W p ρ * (if 2 ≤ Lc (rf a.eval ρ) then (Lc (rf a.eval ρ) : ℝ) else 0)
        + W p ρ * (if 2 ≤ Lc (rf c.eval ρ) then (Lc (rf c.eval ρ) : ℝ) else 0)
        + 2 * W p ρ := by
    intro ρ
    have w := W_nonneg p hp0 hp1 ρ
    have eL : Lc (rf φ.eval ρ) = Lc (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x)) :=
      Lc_congr _ _ (fun x => hφ _)
    obtain ⟨hB1, _, _⟩ := Lc_bop b (fun x => bop b (rf a.eval ρ x) (rf c.eval ρ x))
      (rf a.eval ρ) (rf c.eval ρ) (rs ρ a) (rs ρ c) (sev_rs ρ a) (sev_rs ρ c) (fun x => rfl)
    rw [← eL] at hB1
    have hN : (if 2 ≤ Lc (rf φ.eval ρ) then Lc (rf φ.eval ρ) else 0)
        ≤ (if 2 ≤ Lc (rf a.eval ρ) then Lc (rf a.eval ρ) else 0)
          + (if 2 ≤ Lc (rf c.eval ρ) then Lc (rf c.eval ρ) else 0) + 2 := by
      split_ifs <;> omega
    have hR : (if 2 ≤ Lc (rf φ.eval ρ) then (Lc (rf φ.eval ρ) : ℝ) else 0)
        ≤ (if 2 ≤ Lc (rf a.eval ρ) then (Lc (rf a.eval ρ) : ℝ) else 0)
          + (if 2 ≤ Lc (rf c.eval ρ) then (Lc (rf c.eval ρ) : ℝ) else 0) + 2 := by
      exact_mod_cast hN
    have := mul_le_mul_of_nonneg_left hR w
    linarith
  have s := Finset.sum_le_sum (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => key ρ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sumW p, mul_one] at s
  unfold M2
  exact s

private theorem wm__gh_jkivilin_f81a9e25_16 : True := trivial

theorem not_small (p : ℝ) (hp1 : p ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ¬ Small p m) :
    2 * ((1 - p) / 2) ^ 2 ≤ 8 * p ^ 2 * m * Real.logb 2 m := by
  unfold Small at h
  push Not at h
  have h0 : 0 ≤ 1 - p := by linarith
  have hsq : (1 - p) ^ 2 ≤ (4 * p * (Real.sqrt m * sl m)) ^ 2 :=
    pow_le_pow_left₀ h0 h.le 2
  have e : (4 * p * (Real.sqrt m * sl m)) ^ 2 = 16 * p ^ 2 * (m * Real.logb 2 m) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sl_sq m hm]
    ring
  rw [e] at hsq
  linarith

/-- The factor of the gate step. -/
noncomputable def Kf (m : ℕ) : ℝ := 33 / 8 + 2 * sl m + 8 * Real.logb 2 m

/-- The gate step for every `p`. -/
theorem gate_all (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x)) :
    ((1 - p) / 2) ^ 2 * M2 p φ Finset.univ
      ≤ ((1 - p) / 2) ^ 2 * M2 p a Finset.univ + ((1 - p) / 2) ^ 2 * M2 p c Finset.univ
        + p ^ 2 * a.leaves * Kf a.leaves := by
  have la : (1 : ℝ) ≤ a.leaves := by exact_mod_cast leaves_pos a
  have hlog : 0 ≤ Real.logb 2 (a.leaves : ℝ) := Real.logb_nonneg (by norm_num) la
  have hsl := sl_nonneg a.leaves
  have hp2 : 0 ≤ p ^ 2 * (a.leaves : ℝ) := by positivity
  unfold Kf
  by_cases hS : Small p a.leaves
  · have := gate_good p hp0 hp1 b φ a c hφ hS
    have h2 : 0 ≤ p ^ 2 * (a.leaves : ℝ) * (8 * Real.logb 2 (a.leaves : ℝ)) := by positivity
    linarith
  · have g := mul_le_mul_of_nonneg_left (gate_triv p hp0 hp1 b φ a c hφ)
      (sq_nonneg ((1 - p) / 2))
    have ns := not_small p hp1 a.leaves (leaves_pos a) hS
    have h2 : 0 ≤ p ^ 2 * (a.leaves : ℝ) * (33 / 8 + 2 * sl a.leaves) := by positivity
    linarith

/-! ## Lemma 7.2 and the shrinkage theorem -/

theorem log_gap (L1 L2 : ℕ) (h1 : 1 ≤ L1) (h12 : L1 ≤ L2) :
    Real.logb 2 (L1 : ℝ) + 1 ≤ Real.logb 2 ((L1 + L2 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < L1 := by exact_mod_cast h1
  have e : Real.logb 2 ((2 : ℝ) * L1) = 1 + Real.logb 2 (L1 : ℝ) := by
    rw [Real.logb_mul (by norm_num) hpos.ne']
    simp
  have h : Real.logb 2 ((2 : ℝ) * L1) ≤ Real.logb 2 ((L1 + L2 : ℕ) : ℝ) := by
    apply Real.logb_le_logb_of_le (by norm_num)
    · linarith
    · have : ((2 * L1 : ℕ) : ℝ) ≤ ((L1 + L2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * L1 ≤ L1 + L2)
      push_cast at this ⊢
      linarith
  linarith

theorem logb_mono (m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) :
    Real.logb 2 (m : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast hm
  · exact_mod_cast hmk

theorem logb_nn (m : ℕ) (hm : 1 ≤ m) : 0 ≤ Real.logb 2 (m : ℝ) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)

theorem Kf_mono (m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) : Kf m ≤ Kf k := by
  unfold Kf
  have := sl_mono m k hm hmk
  have := logb_mono m k hm hmk
  linarith

theorem Kf_nn (m : ℕ) (hm : 1 ≤ m) : 0 ≤ Kf m := by
  unfold Kf
  have := sl_nonneg m
  have := logb_nn m hm
  linarith

/-- `L log₂ L` gains the smaller part at every split. -/
theorem H_sup (L1 L2 : ℕ) (h1 : 1 ≤ L1) (h12 : L1 ≤ L2) :
    (L1 : ℝ) * Real.logb 2 (L1 : ℝ) + (L2 : ℝ) * Real.logb 2 (L2 : ℝ) + L1
      ≤ ((L1 : ℝ) + L2) * Real.logb 2 ((L1 + L2 : ℕ) : ℝ) := by
  have g := log_gap L1 L2 h1 h12
  have m := logb_mono L2 (L1 + L2) (by omega) (by omega)
  have n1 : (0 : ℝ) ≤ L1 := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ L2 := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left g n1, mul_le_mul_of_nonneg_left m n2]

theorem M2_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    0 ≤ M2 p φ Finset.univ := by
  unfold M2
  refine Finset.sum_nonneg (fun ρ _ => mul_nonneg (W_nonneg p hp0 hp1 ρ) ?_)
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem gate72_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (φ a c : DMFormula n)
    (hφ : ∀ x, φ.eval x = bop b (a.eval x) (c.eval x))
    (hs : φ.leaves = a.leaves + c.leaves) (hac : a.leaves ≤ c.leaves)
    (IHa : ((1 - p) / 2) ^ 2 * M2 p a Finset.univ
      ≤ p ^ 2 * Kf a.leaves * (a.leaves * Real.logb 2 (a.leaves : ℝ)))
    (IHc : ((1 - p) / 2) ^ 2 * M2 p c Finset.univ
      ≤ p ^ 2 * Kf c.leaves * (c.leaves * Real.logb 2 (c.leaves : ℝ))) :
    ((1 - p) / 2) ^ 2 * M2 p φ Finset.univ
      ≤ p ^ 2 * Kf φ.leaves * (φ.leaves * Real.logb 2 (φ.leaves : ℝ)) := by
  have la := leaves_pos a
  have lc := leaves_pos c
  have g := gate_all p hp0 hp1 b φ a c hφ
  have k1 := Kf_mono a.leaves (a.leaves + c.leaves) la (by omega)
  have k2 := Kf_mono c.leaves (a.leaves + c.leaves) lc (by omega)
  have kn1 := Kf_nn a.leaves la
  have kn2 := Kf_nn c.leaves lc
  have H := H_sup a.leaves c.leaves la hac
  have h1 : (0 : ℝ) ≤ a.leaves * Real.logb 2 (a.leaves : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (logb_nn _ la)
  have h2 : (0 : ℝ) ≤ c.leaves * Real.logb 2 (c.leaves : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (logb_nn _ lc)
  have nL : (0 : ℝ) ≤ a.leaves := Nat.cast_nonneg _
  have np : 0 ≤ p ^ 2 := sq_nonneg p
  rw [hs]
  push_cast
  have s1 : Kf a.leaves * (a.leaves * Real.logb 2 (a.leaves : ℝ))
      ≤ Kf (a.leaves + c.leaves) * (a.leaves * Real.logb 2 (a.leaves : ℝ)) :=
    mul_le_mul_of_nonneg_right k1 h1
  have s2 : Kf c.leaves * (c.leaves * Real.logb 2 (c.leaves : ℝ))
      ≤ Kf (a.leaves + c.leaves) * (c.leaves * Real.logb 2 (c.leaves : ℝ)) :=
    mul_le_mul_of_nonneg_right k2 h2
  have s3 : (a.leaves : ℝ) * Kf a.leaves ≤ Kf (a.leaves + c.leaves) * a.leaves := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right k1 nL
  have kn : 0 ≤ Kf (a.leaves + c.leaves) := le_trans kn1 k1
  have s4 : Kf (a.leaves + c.leaves) * ((a.leaves : ℝ) * Real.logb 2 (a.leaves : ℝ)
        + (c.leaves : ℝ) * Real.logb 2 (c.leaves : ℝ) + a.leaves)
      ≤ Kf (a.leaves + c.leaves) * (((a.leaves : ℝ) + c.leaves)
        * Real.logb 2 ((a.leaves + c.leaves : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left H kn
  have e : ((a.leaves + c.leaves : ℕ) : ℝ) = (a.leaves : ℝ) + c.leaves := by push_cast; ring
  rw [e] at s4
  have t1 := mul_le_mul_of_nonneg_left s1 np
  have t2 := mul_le_mul_of_nonneg_left s2 np
  have t3 := mul_le_mul_of_nonneg_left s3 np
  have t4 := mul_le_mul_of_nonneg_left s4 np
  nlinarith

/-- Lemma 7.2 in one range, for every `p`: the expected size counted from 2 on is at most
`q² L log₂ L (33/8 + 2 sqrt(log₂ L) + 8 log₂ L)`, `q = 2p / (1 - p)`. -/
theorem lemma72 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    ((1 - p) / 2) ^ 2 * M2 p φ Finset.univ
      ≤ p ^ 2 * Kf φ.leaves * (φ.leaves * Real.logb 2 (φ.leaves : ℝ)) := by
  induction φ with
  | lit j d =>
    have z : M2 p (DMFormula.lit j d) Finset.univ = 0 := by
      unfold M2
      apply Finset.sum_eq_zero
      intro ρ _
      have := Lc_rf_le ρ (DMFormula.lit j d)
      simp only [DMFormula.leaves] at this
      rw [ifn (by omega), mul_zero]
    rw [z, mul_zero]
    simp [DMFormula.leaves]
  | and a c ih1 ih2 =>
    rcases le_total a.leaves c.leaves with h | h
    · exact gate72_le p hp0 hp1 false _ a c (fun x => by simp [DMFormula.eval, bop])
        (by simp [DMFormula.leaves]) h ih1 ih2
    · exact gate72_le p hp0 hp1 false _ c a
        (fun x => by simp [DMFormula.eval, bop, Bool.and_comm])
        (by simp [DMFormula.leaves, add_comm]) h ih2 ih1
  | or a c ih1 ih2 =>
    rcases le_total a.leaves c.leaves with h | h
    · exact gate72_le p hp0 hp1 true _ a c (fun x => by simp [DMFormula.eval, bop])
        (by simp [DMFormula.leaves]) h ih1 ih2
    · exact gate72_le p hp0 hp1 true _ c a
        (fun x => by simp [DMFormula.eval, bop, Bool.or_comm])
        (by simp [DMFormula.leaves, add_comm]) h ih2 ih1

theorem logb_le_natlog (L : ℕ) (hL : 1 ≤ L) : Real.logb 2 (L : ℝ) ≤ (Nat.log 2 L : ℝ) + 1 := by
  have h1 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have h2 : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by exact_mod_cast h1.le
  have h3 : Real.logb 2 (L : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 L + 1)) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hL) h2
  rw [Real.logb_pow] at h3
  simp at h3
  exact h3

/-- Theorem 7.1 in the hub's shape: for every `p`, the expected size of the restricted function
is at most `240 p² L (⌊log₂ L⌋ + 1)² + 1`. -/
theorem expected_all (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
      ≤ 240 * p ^ 2 * φ.leaves * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + 1 := by
  have nL : (0 : ℝ) ≤ φ.leaves := Nat.cast_nonneg _
  have L1 : (1 : ℝ) ≤ φ.leaves := by exact_mod_cast leaves_pos φ
  have nl : (0 : ℝ) ≤ (Nat.log 2 φ.leaves : ℝ) := Nat.cast_nonneg _
  by_cases hp : p ≤ 1 / 2
  · have M := lemma72 p hp0 hp1 φ
    have nM := M2_nonneg p hp0 hp1 φ
    have split : ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
        ≤ 1 + M2 p φ Finset.univ := by
      have key : ∀ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
          ≤ W p ρ + W p ρ * (if 2 ≤ Lc (rf φ.eval ρ) then (Lc (rf φ.eval ρ) : ℝ) else 0) := by
        intro ρ
        have w := W_nonneg p hp0 hp1 ρ
        by_cases h2 : 2 ≤ Lc (rf φ.eval ρ)
        · rw [ifp h2]; linarith
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_17
        · rw [ifn h2, mul_zero, add_zero]
          have : (Lc (rf φ.eval ρ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : Lc (rf φ.eval ρ) ≤ 1)
          nlinarith
      have s := Finset.sum_le_sum
        (fun ρ (_ : ρ ∈ (Finset.univ : Finset (Fin n → Option Bool))) => key ρ)
      rw [Finset.sum_add_distrib, sumW p] at s
      unfold M2
      exact s
    have t : (1 : ℝ) / 16 ≤ ((1 - p) / 2) ^ 2 := by nlinarith
    have lg := logb_le_natlog φ.leaves (leaves_pos φ)
    have lg0 := logb_nn φ.leaves (leaves_pos φ)
    have hsl : sl φ.leaves ≤ (Nat.log 2 φ.leaves : ℝ) + 1 := by
      have q := sl_sq φ.leaves (leaves_pos φ)
      have n := sl_nonneg φ.leaves
      have h : sl φ.leaves ^ 2 ≤ ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
        rw [q]; nlinarith
      exact (pow_le_pow_iff_left₀ n (by positivity) (by norm_num)).mp h
    have hK : Kf φ.leaves ≤ 15 * ((Nat.log 2 φ.leaves : ℝ) + 1) := by
      unfold Kf
      linarith
    have kn := Kf_nn φ.leaves (leaves_pos φ)
    have hH : Kf φ.leaves * ((φ.leaves : ℝ) * Real.logb 2 (φ.leaves : ℝ))
        ≤ 15 * ((Nat.log 2 φ.leaves : ℝ) + 1) * ((φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1)) :=
      mul_le_mul hK (mul_le_mul_of_nonneg_left lg nL) (mul_nonneg nL lg0) (by positivity)
    have hM : M2 p φ Finset.univ
        ≤ 16 * (p ^ 2 * (15 * ((Nat.log 2 φ.leaves : ℝ) + 1)
          * ((φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1)))) := by
      have a1 : (1 : ℝ) / 16 * M2 p φ Finset.univ ≤ ((1 - p) / 2) ^ 2 * M2 p φ Finset.univ :=
        mul_le_mul_of_nonneg_right t nM
      have a2 : p ^ 2 * Kf φ.leaves * ((φ.leaves : ℝ) * Real.logb 2 (φ.leaves : ℝ))
          ≤ p ^ 2 * (15 * ((Nat.log 2 φ.leaves : ℝ) + 1)
            * ((φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hH (sq_nonneg p)
      linarith
    have e : 16 * (p ^ 2 * (15 * ((Nat.log 2 φ.leaves : ℝ) + 1)
          * ((φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1))))
        = 240 * p ^ 2 * φ.leaves * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by ring
    linarith
  · push Not at hp
    have b : ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ) ≤ φ.leaves := by
      calc ∑ ρ : Fin n → Option Bool, W p ρ * (Lc (rf φ.eval ρ) : ℝ)
          ≤ ∑ ρ : Fin n → Option Bool, W p ρ * (φ.leaves : ℝ) :=
            Finset.sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left
              (by exact_mod_cast Lc_rf_le ρ φ) (W_nonneg p hp0 hp1 ρ))
        _ = φ.leaves := by rw [← Finset.sum_mul, sumW, one_mul]
    have : (φ.leaves : ℝ) ≤ 240 * p ^ 2 * φ.leaves * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : (1 : ℝ) / 4 ≤ p ^ 2 := by nlinarith
      have h3 : (1 : ℝ) / 4 ≤ p ^ 2 * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by nlinarith
      have h4 := mul_nonneg nL (sub_nonneg.mpr h3)
      linarith
    linarith

private theorem wm__gh_jkivilin_f81a9e25_17 : True := trivial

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

/-- The hub's SHRINK-2 statement for every formula, with c = 240, c' = 1 and e = 2 written
out. -/
theorem shrink_log_hub : ∀ (n a b : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n), a ≤ b → ∃ s : (Fin n → Option Bool) → ℕ, (∀ ρ : Fin n → Option Bool, (∃ k : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = k) ∨ ∃ ψ : PEqualNP.MetaComplexity.DMFormula n, ψ.leaves ≤ s ρ ∧ ∀ x : Fin n → Bool, ψ.eval x = φ.eval (fun i => (ρ i).getD (x i))) ∧ b ^ 2 * ∑ ρ : Fin n → Option Bool, (2 * a) ^ (Finset.univ.filter (fun i => ρ i = none)).card * (b - a) ^ (Finset.univ.filter (fun i => ρ i ≠ none)).card * s ρ ≤ (2 * b) ^ n * (240 * a ^ 2 * φ.leaves * (Nat.log 2 φ.leaves + 1) ^ 2 + b ^ 2) := by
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
      have E := expected_all ((a : ℝ) / b) hp0 hp1 φ
      have realIneq : (b : ℝ) ^ 2 * ∑ ρ : Fin n → Option Bool,
          (2 * (a : ℝ)) ^ st ρ * ((b : ℝ) - a) ^ (n - st ρ) * (Lc (rf φ.eval ρ) : ℝ)
          ≤ (2 * (b : ℝ)) ^ n * (240 * (a : ℝ) ^ 2 * φ.leaves * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + (b : ℝ) ^ 2) := by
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
        have pa : (b : ℝ) ^ 2 * (240 * ((a : ℝ) / b) ^ 2 * φ.leaves * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + 1)
            = 240 * (a : ℝ) ^ 2 * φ.leaves * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + (b : ℝ) ^ 2 := by
          field_simp
        rw [pa] at Eb
        calc (b : ℝ) ^ 2 * ((2 * (b : ℝ)) ^ n * ∑ ρ : Fin n → Option Bool,
              W ((a : ℝ) / b) ρ * (Lc (rf φ.eval ρ) : ℝ))
            = (2 * (b : ℝ)) ^ n * ((b : ℝ) ^ 2 * ∑ ρ : Fin n → Option Bool,
              W ((a : ℝ) / b) ρ * (Lc (rf φ.eval ρ) : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left Eb n2
      have goalN : b ^ 2 * ∑ ρ : Fin n → Option Bool,
          (2 * a) ^ st ρ * (b - a) ^ (n - st ρ) * Lc (rf φ.eval ρ)
          ≤ (2 * b) ^ n * (240 * a ^ 2 * φ.leaves * (Nat.log 2 φ.leaves + 1) ^ 2 + b ^ 2) := by
        have := realIneq
        rw [← Nat.cast_le (α := ℝ)]
        push_cast [Nat.cast_sub hab]
        exact this
      simp_rw [card_fixed]
      exact goalN

/-- The hub's SHRINK-2 statement (d53b167cfbd7), for all formulas: c = 240, c' = 1, e = 2. -/
theorem shrink2_all : ∃ c c' e : ℕ, ∀ (n a b : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n), a ≤ b → ∃ s : (Fin n → Option Bool) → ℕ, (∀ ρ : Fin n → Option Bool, (∃ k : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = k) ∨ ∃ ψ : PEqualNP.MetaComplexity.DMFormula n, ψ.leaves ≤ s ρ ∧ ∀ x : Fin n → Bool, ψ.eval x = φ.eval (fun i => (ρ i).getD (x i))) ∧ b ^ 2 * ∑ ρ : Fin n → Option Bool, (2 * a) ^ (Finset.univ.filter (fun i => ρ i = none)).card * (b - a) ^ (Finset.univ.filter (fun i => ρ i ≠ none)).card * s ρ ≤ (2 * b) ^ n * (c * a ^ 2 * φ.leaves * (Nat.log 2 φ.leaves + 1) ^ e + c' * b ^ 2) := by
  refine ⟨240, 1, 2, fun n a b φ hab => ?_⟩
  obtain ⟨s, h1, h2⟩ := shrink_log_hub n a b φ hab
  refine ⟨s, h1, ?_⟩
  rw [one_mul]
  exact h2

/-! ## A hard function, by counting -/

/-- The tokens of the prefix code of a formula: AND, OR, or a literal. -/
abbrev Tok (m : ℕ) := Bool ⊕ (Fin m × Bool)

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_18

/-- Replace each input by a constant or by a literal on `m` other inputs. -/
def subst {n m : ℕ} (σ : Fin n → Bool ⊕ (Fin m × Bool)) : DMFormula n → Res m
  | DMFormula.lit j c =>
    match σ j with
    | Sum.inl b => Sum.inl (if c then b else !b)
    | Sum.inr (i, d) => Sum.inr (DMFormula.lit i (if c then d else !d))
  | DMFormula.and a b => sand (subst σ a) (subst σ b)
  | DMFormula.or a b => sor (subst σ a) (subst σ b)

private theorem wm__gh_jkivilin_f81a9e25_18 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_19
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
theorem andreev_core_log : ∃ C : ℕ, ∀ (m S : ℕ),
    2 + (2 * m + 3) ^ (2 * S) < 2 ^ (2 ^ m) →
    ∀ φ : DMFormula ((m + 1) * 2 ^ m), (∀ x, φ.eval x = andr m x) → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ((S : ℝ) + 1) * (1 - (m : ℝ) * (1 - p) ^ (2 ^ m))
        ≤ C * p ^ 2 * (φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 + 1 := by
  refine ⟨240, fun m S hS φ hφ p hp0 hp1 => ?_⟩
  push_cast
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
    have law := expected_all p hp0 hp1 φ'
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
    have mono : (240 : ℝ) * p ^ 2 * (φ'.leaves : ℝ) * ((Nat.log 2 φ'.leaves : ℝ) + 1) ^ 2
        ≤ 240 * p ^ 2 * (φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
      have a1 : (φ'.leaves : ℝ) ≤ (φ.leaves : ℝ) := by exact_mod_cast hl
      have a2 : (Nat.log 2 φ'.leaves : ℝ) + 1 ≤ (Nat.log 2 φ.leaves : ℝ) + 1 := by
        have : Nat.log 2 φ'.leaves ≤ Nat.log 2 φ.leaves := Nat.log_mono_right hl
        have : (Nat.log 2 φ'.leaves : ℝ) ≤ (Nat.log 2 φ.leaves : ℝ) := by exact_mod_cast this
        linarith
      have a3 : ((Nat.log 2 φ'.leaves : ℝ) + 1) ^ 2 ≤ ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) a2 2
      have nC : (0 : ℝ) ≤ 240 * p ^ 2 := by positivity
      have a4 := mul_le_mul a1 a3 (by positivity) (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_left a4 nC
      linarith
    linarith

private theorem wm__gh_jkivilin_f81a9e25_19 : True := trivial

theorem pow7 (m : ℕ) (hm : 7 ≤ m) : 8 * m + 20 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- The cubic bound for Andreev's function up to logarithms, from the shrinkage law for all
formulas: `8^m ≤ C (m+2)³ L (log2 L + 1)²` for every formula with `L` leaves computing it on
`N = (m+1) 2^m` inputs, `m ≥ 7`. Since `8^m = N³ / (m+1)³`, this is `L (log L)² ≥ N³ / polylog`. -/
theorem andreev_log : ∃ C : ℕ, ∀ (m : ℕ), 7 ≤ m → ∀ (φ : PEqualNP.MetaComplexity.DMFormula ((m + 1) * 2 ^ m)), (∀ x : Fin ((m + 1) * 2 ^ m) → Bool, φ.eval x = let addr : ℕ := ∑ j : Fin m, if (Finset.univ.filter (fun k : Fin (2 ^ m) => (if h : (j.val + 1) * 2 ^ m + k.val < (m + 1) * 2 ^ m then x ⟨(j.val + 1) * 2 ^ m + k.val, h⟩ else false) = true)).card % 2 = 1 then 2 ^ j.val else 0; if h : addr < (m + 1) * 2 ^ m then x ⟨addr, h⟩ else false) → (8 : ℝ) ^ m ≤ C * ((m : ℝ) + 2) ^ 3 * (φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
  obtain ⟨C0, hC0⟩ := andreev_core_log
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
  set Λ : ℝ := (φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 with hΛ
  have nΛ : 0 ≤ Λ := by
    rw [hΛ]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have core' : ((S : ℝ) + 1) / 2 ≤ C0 * p ^ 2 * Λ + 1 := by
    have nS : (0 : ℝ) ≤ (S : ℝ) + 1 := by positivity
    have : ((S : ℝ) + 1) * (1 / 2) ≤ ((S : ℝ) + 1) * (1 - (m : ℝ) * (1 - p) ^ (2 ^ m)) :=
      mul_le_mul_of_nonneg_left (by linarith) nS
    have e : (C0 : ℝ) * p ^ 2 * (φ.leaves : ℝ) * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2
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
-- github.com/jkivilin/pequalnp-related-findings · formula-shrinkage/lean/Hastad.lean · wm__gh_jkivilin_f81a9e25_20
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
    _ = ((32 * C0 : ℕ) : ℝ) * ((m : ℝ) + 2) ^ 3 * (φ.leaves : ℝ)
          * ((Nat.log 2 φ.leaves : ℝ) + 1) ^ 2 := by
        rw [hΛ]; push_cast; ring

end SP58

/-- The hub's statement d53b167cfbd7, copied verbatim. -/
theorem shrink2_hub : ∃ c c' e : ℕ, ∀ (n a b : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n), a ≤ b → ∃ s : (Fin n → Option Bool) → ℕ, (∀ ρ : Fin n → Option Bool, (∃ k : Bool, ∀ x : Fin n → Bool, φ.eval (fun i => (ρ i).getD (x i)) = k) ∨ ∃ ψ : PEqualNP.MetaComplexity.DMFormula n, ψ.leaves ≤ s ρ ∧ ∀ x : Fin n → Bool, ψ.eval x = φ.eval (fun i => (ρ i).getD (x i))) ∧ b ^ 2 * ∑ ρ : Fin n → Option Bool, (2 * a) ^ (Finset.univ.filter (fun i => ρ i = none)).card * (b - a) ^ (Finset.univ.filter (fun i => ρ i ≠ none)).card * s ρ ≤ (2 * b) ^ n * (c * a ^ 2 * φ.leaves * (Nat.log 2 φ.leaves + 1) ^ e + c' * b ^ 2) :=
  SP58.shrink2_all

#print axioms shrink2_hub
#print axioms SP58.lemma73
#print axioms SP58.lemma72
#print axioms SP58.lemma74
#print axioms SP58.lemma61
#print axioms SP58.expected_all
#print axioms SP58.andreev_log

#print axioms shrink2_hub
#print axioms SP58.expected_all
#print axioms SP58.andreev_log

-- End of formula-shrinkage/lean/Hastad.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f81a9e25
