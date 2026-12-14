import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.CircuitLowerBounds

-- ===== SP312 part MainResults =====
/-!
The definitions of `MainResults.lean` of github.com/anthropics/formal-math, folder `eth/` (Apache 2.0,
Copyright (c) 2026 Anthropic, PBC), copied from the repository file as fetched on 2026-12-14; its comments are
omitted here, the code is unchanged. `MainResults.MainTheorem` is used below only as a hypothesis.
-/

namespace MainResults

open Turing
open scoped NNReal ENNReal

abbrev Lit (n : ℕ) : Type := Fin n × Bool

abbrev CNF (n : ℕ) : Type := List (List (Lit n))

def IsKCNF (k : ℕ) {n : ℕ} (φ : CNF n) : Prop := (∀ C ∈ φ, C.length ≤ k) ∧ φ.Nodup

def slot {n : ℕ} : Option (Lit n) → ℕ
  | none => 0
  | some l => 2 * l.1.val + 1 + l.2.toNat

def Satisfiable {n : ℕ} (φ : CNF n) : Prop := ∃ a : Fin n → Bool, ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2

def encClauses (k : ℕ) {n : ℕ} (φ : CNF n) : List Bool :=
  List.replicate n true ++ false :: φ.flatMap fun C => (List.range k).flatMap fun j =>
    (List.range (Nat.log2 (2 * n) + 1)).map (slot C[j]?).testBit

def DecidesKSat (k : ℕ) (M : TM2ComputableAux Bool Bool) (t : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (φ : CNF n), IsKCNF k φ → ∃ b : Bool, (b = true ↔ Satisfiable φ) ∧
    Nonempty (TM2OutputsInTime M.tm ((encClauses k φ).map M.inputAlphabet.invFun)
      (some ([b].map M.outputAlphabet.invFun)) (t n))

def InTime (k : ℕ) (δ : ℝ≥0) : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (c : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    DecidesKSat k M fun n => ⌊(c : ℝ) * (2 : ℝ) ^ ((δ : ℝ) * n)⌋₊

noncomputable def s (k : ℕ) : ℝ≥0∞ := ⨅ (δ : ℝ≥0) (_ : InTime k δ), (δ : ℝ≥0∞)

def ETH : Prop := 0 < s 3

def ETHIsFalse : Prop := ¬ ETH

def AllOccur {n : ℕ} (φ : CNF n) : Prop := ∀ i : Fin n, ∃ C ∈ φ, ∃ l ∈ C, l.1 = i

def numSat {n : ℕ} (φ : CNF n) : ℕ :=
  (Finset.univ.filter fun a : Fin n → Bool => ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2).card

def binary (n c : ℕ) : List Bool := (List.range (n + 1)).map c.testBit

def encInput (k : ℕ) {n : ℕ} (φ : CNF n) : List Bool :=
  List.replicate k true ++ false :: encClauses k φ

noncomputable def lg (x : ℝ) : ℝ := Real.logb 2 x

noncomputable def expM (k m : ℕ) : ℝ := (k : ℝ) * m / Real.sqrt (lg m)

noncomputable def expN (k n : ℕ) : ℝ := (k : ℝ) ^ 2 * n * lg (lg n) / Real.sqrt (lg n)

noncomputable def timeMin (C k m n : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ ((C : ℝ) * min (expM k m) (expN k n))⌋₊

def CountsWithin (M : TM2ComputableAux Bool Bool) (k : ℕ) {n : ℕ} (φ : CNF n) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm ((encInput k φ).map M.inputAlphabet.invFun)
    (some ((binary n (numSat φ)).map M.outputAlphabet.invFun)) t)

def MainTheorem : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ (k n : ℕ) (φ : CNF n), 1 ≤ k → IsKCNF k φ → 2 ≤ φ.length → 4 ≤ n → AllOccur φ →
      CountsWithin M k φ (timeMin C k φ.length n)

end MainResults

-- ===== SP312 part Census =====
/-
  census_ec9782f7518a.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
-/

/-! Single-file form of the SP271 modules needed for hub card ec9782f7518a (uniform census verifier).
Modules, in order: Run, Compose, ComposeRun, FilterMap, TwoPass, First, FirstRun, FirstPoly, Iter, IterRun, IterMeasure, Transducer, Pairing, Mul, LenLE, Reverse, ConstList, PT, Bits, Split, Scan, Table, Census, CensusCard.
The machine modules (Run ... ConstList) are copied from pequalnp-proofs main, lean/PEqualNP/Library/Machines (Apache-2.0),
with the namespace renamed; PT, Bits, Split, Scan, Table, Census, CensusCard are new. -/

-- ===== module Run =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/Run.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Running machines: generic facts

Helper module (proofs only, no statement may use it).

* iterating the step function from `none` stays at `none`;
* a step-by-step simulation carries a run of one machine to a run of another;
* a stack grows by at most a constant per step (`maxPush`), so the output of a machine is at
  most the input length plus a constant times the number of steps;
* the initial and the final configuration written with `Function.update`;
* a polynomial with natural coefficients is monotone.
-/

namespace SP271.Machines

open Turing

theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- If every step of `f` is matched by a step of `g` through `emb`, a run of `f` is matched by a
run of `g` of the same length. -/
theorem simulate {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h : ∀ c c', f c = some c' → g (emb c) = some (emb c')) :
    ∀ (n : ℕ) (a b : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have e : flip bind f (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind f (some a) = some c := hfa
      have e' : flip bind g (some (emb a)) = some (emb c) := h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab

section pushes

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of pushes one run of a statement can make. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by have := le_max_right (pushes q₁) (pushes q₂); omega)
    · exact (ih₁ v S).trans (by have := le_max_left (pushes q₁) (pushes q₂); omega)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]

end pushes

/-- The largest number of pushes one step of a machine can make. -/
noncomputable def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => pushes (tm.m l)

theorem step_length (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    refine (stepAux_length _ _ _ _).trans ?_
    have : pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l => pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this

theorem run_length (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (a b : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step tm.m a with
    | none =>
      have e : flip bind (TM2.step tm.m) (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega

theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end SP271.Machines

-- ===== module Compose =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/Compose.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Running one machine after another

Helper module (proofs only, no statement may use it).

Given machines `M1` and `M2` and a map `φ` from the output alphabet of `M1` to the input alphabet
of `M2`, `comp M1 M2 φ d` keeps the stacks of both machines side by side, plus one temporary
stack. It runs `M1`; where `M1` would halt it moves the output stack of `M1` onto the temporary
stack (which reverses it) and from there onto the input stack of `M2` (which restores the order),
translating each symbol by `φ`; then it runs `M2`.

A push needs a total function from the internal state to the symbol pushed, so the transfer
needs some symbol `d` of the input alphabet of `M2` as a default that is never actually written.
When that alphabet is empty there is nothing to move and the transfer is a single jump.
-/

namespace SP271.Machines

open Turing

section update

variable {ι : Type} [DecidableEq ι] {β : ι → Type}

theorem update3_fst (E : ∀ i, β i) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z := by
  rw [Function.update_comm hac.symm, Function.update_comm hab.symm, Function.update_idem]

theorem update3_snd (E : ∀ i, β i) {a b c : ι} (hbc : b ≠ c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z := by
  rw [Function.update_comm hbc.symm, Function.update_idem]

end update

variable (M1 M2 : FinTM2)

/-- The stacks: one temporary stack, the stacks of `M1`, the stacks of `M2`. -/
abbrev CK : Type := Option (M1.K ⊕ M2.K)

/-- The stack alphabets. The temporary stack holds input symbols of `M2`. -/
@[reducible] def CΓ : CK M1 M2 → Type
  | none => M2.Γ M2.k₀
  | some (Sum.inl k) => M1.Γ k
  | some (Sum.inr k) => M2.Γ k

/-- The labels: those of `M1`, those of `M2`, and the two transfer loops. -/
abbrev CΛ : Type := M1.Λ ⊕ M2.Λ ⊕ Bool

/-- The internal state: that of `M1`, that of `M2`, and one symbol in transit. -/
abbrev Cσ : Type := M1.σ × M2.σ × Option (M2.Γ M2.k₀)

variable {M1 M2}

/-- A statement of `M1` inside the composite. Halting becomes a jump to the transfer. -/
def tr1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

/-- A statement of `M2` inside the composite. -/
def tr2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

variable (M1 M2)

/-- First transfer loop: output stack of `M1` to the temporary stack. -/
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o => (s.1, s.2.1, o.map φ))
      (.branch (fun s => s.2.2.isSome)
        (.push none (fun s => s.2.2.getD d) (.goto fun _ => Sum.inr (Sum.inr false)))
        (.goto fun _ => Sum.inr (Sum.inr true)))

/-- Second transfer loop: the temporary stack to the input stack of `M2`. -/
def tB : Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))

/-- The program of the composite. -/
def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l => tr1 (M1.m l)
  | Sum.inr (Sum.inl l) => tr2 (M2.m l)
  | Sum.inr (Sum.inr false) => tA M1 M2 φ d
  | Sum.inr (Sum.inr true) => tB M1 M2 d

/-- The composite machine. -/
def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) : FinTM2 :=
  haveI := M1.kFin
  haveI := M2.kFin
  haveI := M1.ΛFin
  haveI := M2.ΛFin
  haveI := M1.σFin
  haveI := M2.σFin
  haveI := M2.Γk₀Fin
  { K := CK M1 M2
    k₀ := some (Sum.inl M1.k₀)
    k₁ := some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main := Sum.inl M1.main
    σ := Cσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := prog M1 M2 φ d }

variable {M1 M2}

/-- The stacks of `M1` inside the composite, everything else empty. -/
def embStk1 (S : ∀ k, List (M1.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []

/-- The stacks of `M2` inside the composite, everything else empty. -/
def embStk2 (S : ∀ k, List (M2.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl _) => []
  | some (Sum.inr k) => S k


theorem embStk1_update (S : ∀ k, List (M1.Γ k)) (k : M1.K) (x : List (M1.Γ k)) :
    (embStk1 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk1 S) (some (Sum.inl k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

theorem embStk2_update (S : ∀ k, List (M2.Γ k)) (k : M2.K) (x : List (M2.Γ k)) :
    (embStk2 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk2 S) (some (Sum.inr k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]

theorem embStk1_nil :
    (embStk1 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl

theorem embStk2_nil :
    (embStk2 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl

/-- A configuration of `M1` inside the composite; a halted `M1` stands at the transfer. -/
def emb1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, w), embStk1 c.stk⟩

/-- A configuration of `M2` inside the composite. -/
def emb2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (u, c.var, b), embStk2 c.stk⟩

theorem sim1 (w : M2.σ × Option (M2.Γ M2.k₀)) (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ)
    (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v, w) : Cσ M1 M2) (embStk1 S) = emb1 w (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk1_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk1_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem sim2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ)
    (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u, v, b) : Cσ M1 M2) (embStk2 S) = emb2 u b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk2_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk2_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))

theorem step1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h : TM2.step M1.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c) = some (emb1 w c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)

theorem step2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h : TM2.step M2.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c) = some (emb2 u b c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)

/-- The stacks during the transfer: output of `M1`, temporary, input of `M2`. -/
def st (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) : ∀ k, List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u

theorem st_fst (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) = l := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]

theorem st_snd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) none = t := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_self]

theorem st_thd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) = u := by
  unfold st
  rw [Function.update_self]

theorem st_set_fst (l l' : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l' = st l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _

theorem st_set_snd (l : List (M1.Γ M1.k₁)) (t t' u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) none t' = st l t' u :=
  update3_snd _ (by simp) _ _ _ _

theorem st_set_thd (l : List (M1.Γ M1.k₁)) (t u u' : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u' = st l t u' :=
  Function.update_idem _ _ _

theorem st_start (l : List (M1.Γ M1.k₁)) :
    (st l [] [] : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l := by
  unfold st
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]

theorem st_end (u : List (M2.Γ M2.k₀)) :
    (st [] [] u : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u := by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]

end SP271.Machines

-- ===== module ComposeRun =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/ComposeRun.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# The composite machine computes the composition in polynomial time

Helper module (proofs only, no statement may use it). The run of `comp M1 M2 φ d` is the run of
`M1`, then the two transfer loops, then the run of `M2`. The output of `M1` is no longer than the
input plus `maxPush M1` per step, which keeps the whole run polynomial.
-/

namespace SP271.Machines

open Turing

variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)

/-- Configurations of the composite. -/
abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)


theorem stepA_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M1.Γ M1.k₁) (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
    Option.getD_some]
  rw [st_set_fst, st_snd, st_set_snd]

theorem stepA_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] t u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false]
  rw [st_set_fst]

theorem stepB_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M2.Γ M2.k₀) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
  rw [st_set_snd, st_thd, st_set_thd]

theorem stepB_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] [] u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] u⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]

theorem loopA (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (u : List (M2.Γ M2.k₀)) :
    ∀ (l : List (M1.Γ M1.k₁)) (t : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length + 1]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st l t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] ((l.map φ).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact stepA_nil φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ :=
      stepA_cons φ dd v1 v2 b x l t u
    rw [e, ih]
    simp

theorem loopB (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (t u : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length + 1]
          (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] (t.reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact stepB_nil φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ :=
      stepB_cons φ dd v1 v2 b x t u
    rw [e, ih]
    simp

/-- The transfer: from a halted `M1` to a fresh `M2`, in at most `2 * length + 2` steps. -/
theorem transfer (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (v1 : M1.σ) (v2 : M2.σ) (o : List (M1.Γ M1.k₁)) :
    ∃ n, n ≤ 2 * o.length + 2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, none),
            Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none),
          Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩ := by
  cases d with
  | none =>
    have := hd rfl
    have ho : o = [] := by
      cases o with
      | nil => rfl
      | cons x _ => exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1, by omega, ?_⟩
    show some _ = some _
    simp only [prog, tA, TM2.stepAux, List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl, Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse ++ []).length + 1 + (o.length + 1), by simp; omega, ?_⟩
    rw [Function.iterate_add_apply, ← st_start, loopA, loopB, ← st_end]
    simp

theorem emb1_init (d : Option (M2.Γ M2.k₀)) (i : List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState, none) (initList M1 i) = initList (comp M1 M2 φ d) i := by
  rw [initList_eq]
  refine Eq.trans ?_ (initList_eq (comp M1 M2 φ d) i).symm
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl

theorem emb1_halt (w : M2.σ × Option (M2.Γ M2.k₀)) (o : List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)), (M1.initialState, w),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2) := by
  rw [haltList_eq]
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl

theorem emb2_init (u : M1.σ) (i : List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)), (u, M2.initialState, none),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2) := by
  rw [initList_eq]
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

theorem emb2_halt (d : Option (M2.Γ M2.k₀)) (o : List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o) = haltList (comp M1 M2 φ d) o := by
  rw [haltList_eq]
  refine Eq.trans ?_ (haltList_eq (comp M1 M2 φ d) o).symm
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

/-- The run of the composite, with its length. -/
theorem comp_run (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (i : List (M1.Γ M1.k₀)) (o1 : List (M1.Γ M1.k₁)) (o2 : List (M2.Γ M2.k₁)) (s1 s2 : ℕ)
    (h1 : (flip bind (TM2.step M1.m))^[s1] (some (initList M1 i)) = some (haltList M1 o1))
    (h2 : (flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n, n ≤ s1 + (2 * o1.length + 2) + s2 ∧ o1.length ≤ i.length + maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2) := by
  have p1 := simulate (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState, none)) (step1 φ d _) s1 _ _ h1
  rw [emb1_init φ d, emb1_halt] at p1
  obtain ⟨nt, hnt, pt⟩ := transfer φ d hd M1.initialState M2.initialState o1
  have p2 := simulate (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [emb2_init, emb2_halt φ d] at p2
  refine ⟨s2 + (nt + s1), by omega, ?_, ?_⟩
  · have := run_length M1 M1.k₁ s1 _ _ h1
    rw [haltList_eq, initList_eq] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h : M1.k₁ = M1.k₀
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; simp
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, p1, pt, p2]
    rfl

/-- Polynomial-time computable functions compose. -/
theorem comp_polyTime {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1 : TM2ComputableInPolyTime ea eb f)
    (c2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a => g (f a))) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time)
  have key : ∀ a, ∃ n, n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    have r1 := c1.outputsFun a
    have r2 := c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul : maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time := Nat.mul_le_mul_left _ b1
    have b3 : Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length + maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time := eval_mono _ (by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩

end SP271.Machines

-- ===== module FilterMap =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/FilterMap.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# A machine that maps and filters its input symbol by symbol

Helper module (proofs only, no statement may use it).

For `φ : Γ₀ → Option Γ₁` the machine `fm φ d` turns the input `l` into `l.filterMap φ`. It moves
the input onto a temporary stack (which reverses it), then moves the temporary stack to the
output, writing `φ x` for each symbol `x` when it is defined. It takes `2 * length + 2` steps.

Used for: negating an answer bit, and the first component of a pair.

A push needs a total function from the internal state to the symbol pushed, so the machine takes
a default output symbol `d` that is never actually written. With no output symbol at all
(`d = none`) nothing is ever written.
-/

namespace SP271.Machines

open Turing

variable {Γ₀ Γ₁ : Type}

/-- Stack alphabets: input (`some false`), temporary (`none`), output (`some true`). -/
@[reducible] def FΓ (Γ₀ Γ₁ : Type) : Option Bool → Type
  | some false => Γ₀
  | none => Option Γ₀
  | some true => Γ₁

/-- The program: label `false` empties the input, label `true` writes the output. -/
def fmProg (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push none (fun s => s) (.goto fun _ => false))
        (.goto fun _ => true))
  | true =>
    .pop none (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.branch (fun s => (s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s => (s.bind φ).getD dd) (.goto fun _ => true)
            | none => .goto fun _ => true)
          (.goto fun _ => true))
        .halt)

/-- The machine. -/
def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := Option Bool
  k₀ := some false
  k₁ := some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main := false
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := fmProg φ d

/-- The stacks: input, temporary, output. -/
def fst3 (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some false) l) none t) (some true) u


theorem fst3_fst (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some false) = l := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]

theorem fst3_snd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u none = t := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_self]

theorem fst3_thd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some true) = u := by
  unfold fst3
  rw [Function.update_self]

theorem fst3_set_fst (l l' : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) (some false) l' = fst3 l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _

theorem fst3_set_snd (l : List Γ₀) (t t' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) none t' = fst3 l t' u :=
  update3_snd _ (by simp) _ _ _ _

theorem fst3_set_thd (l : List Γ₀) (t : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (fst3 l t u) (some true) u' = fst3 l t u' :=
  Function.update_idem _ _ _

theorem fst3_start (l : List Γ₀) :
    (fst3 l [] [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some false) l := by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]

theorem fst3_end (u : List Γ₁) :
    (fst3 [] [] u : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some true) u := by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]

/-- Configurations of the machine. -/
abbrev FCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)

variable (φ : Γ₀ → Option Γ₁) (d : Option Γ₁)

theorem fmA_cons (b : Option Γ₀) (x : Γ₀) (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some false, some x, fst3 l (some x :: t) u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
  rw [fst3_set_fst, fst3_snd, fst3_set_snd]

theorem fmA_nil (b : Option Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 [] t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, none, fst3 [] t u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [fst3_set_fst]

theorem fmB_cons (hd : d = none → ∀ x, φ x = none) (b : Option Γ₀) (x : Γ₀)
    (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] (some x :: t) u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, some x, fst3 [] t ((φ x).toList ++ u)⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_cons, List.tail_cons, Option.join_some, Option.isSome_some,
    Bool.cond_true, Option.bind_some]
  rw [fst3_set_snd]
  cases hφ : φ x with
  | none => simp
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some, Bool.cond_true, TM2.stepAux,
        Option.toList_some, List.singleton_append]
      rw [fst3_thd, fst3_set_thd]
      simp [hφ]

theorem fmB_nil (b : Option Γ₀) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] [] u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨none, none, fst3 [] [] u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none,
    Bool.cond_false]
  rw [fst3_set_snd]

theorem fmLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Option Γ₀)) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length + 1]
          (some (⟨some false, b, fst3 l t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, none, fst3 [] (l.reverse.map some ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact fmA_nil φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some false, some x, fst3 l (some x :: t) u⟩ := fmA_cons φ d b x l t u
    rw [e, ih]
    simp

theorem fmLoopB (hd : d = none → ∀ x, φ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length + 1]
          (some (⟨some true, b, fst3 [] (t.map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨none, none, fst3 [] [] ((t.filterMap φ).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact fmB_nil φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some true, b, fst3 [] ((x :: t).map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, some x, fst3 [] (t.map some) ((φ x).toList ++ u)⟩ :=
      fmB_cons φ d hd b x (t.map some) u
    rw [e, ih]
    cases hφ : φ x <;> simp [hφ]

theorem fm_run [Fintype Γ₀] (hd : d = none → ∀ x, φ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
        (some (initList (fm φ d) l)) = some (haltList (fm φ d) (l.filterMap φ)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some c)) (initList_eq (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some (⟨some false, none, Function.update (fun _ => []) (some false) l⟩ : FCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) (some true) (l.filterMap φ)⟩ : FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply, ← fst3_start, fmLoopA, ← fst3_end]
  have := fmLoopB φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this

/-- A function whose encoded output is the encoded input mapped and filtered symbol by symbol is
computable in linear time. -/
theorem filterMap_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : d = none → ∀ x, φ x = none := by
    intro hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := fm φ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := fm_run φ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (fmProg φ d)))^[(ea a).length + 1 +
            ((ea a).length + 1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

end SP271.Machines

-- ===== module TwoPass =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/TwoPass.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# A machine that reads its input twice, mapping and filtering it symbol by symbol

Helper module (proofs only, no statement may use it).

For `φ₁ φ₂ : Γ₀ → Option Γ₁` the machine `tp φ₁ φ₂ d` turns the input `l` into
`l.filterMap φ₁ ++ l.filterMap φ₂`. It has five stacks: input, three temporary stacks, output.

* Loop `a` moves the input onto the first temporary stack (which reverses it).
* Loop `b` moves the first temporary stack onto the second one, writing `φ₂ x` on the output for
  each symbol `x` when it is defined. The second temporary stack is again in the original order.
* Loop `c` moves the second temporary stack onto the third one (reversed again).
* Loop `e` empties the third temporary stack, writing `φ₁ x` on the output when it is defined.

It takes `4 * length + 4` steps.

Used for: duplicating a string into a pair, and swapping the components of a pair.

A push needs a total function from the internal state to the symbol pushed, so the machine takes
a default output symbol `d` that is never actually written. With no output symbol at all
(`d = none`) nothing is ever written.
-/

namespace SP271.Machines

open Turing

/-- The five stacks: input, three temporary stacks, output. -/
inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq


instance : Fintype TPK :=
  Fintype.ofList [.inp, .t1, .t2, .t3, .out] (fun x => by cases x <;> simp)

/-- The four loops. -/
inductive TPL : Type
  | a | b | c | e
  deriving DecidableEq

instance : Fintype TPL :=
  Fintype.ofList [.a, .b, .c, .e] (fun x => by cases x <;> simp)

variable {Γ₀ Γ₁ : Type}

/-- Stack alphabets. -/
@[reducible] def TPΓ (Γ₀ Γ₁ : Type) : TPK → Type
  | .inp => Γ₀
  | .t1 => Option Γ₀
  | .t2 => Option Γ₀
  | .t3 => Option Γ₀
  | .out => Γ₁

/-- Write `φ s` on the output when it is defined, then go to `lbl`. -/
def tpWrite (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) (lbl : TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s => (s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s => (s.bind φ).getD dd) (.goto fun _ => lbl)
      | none => .goto fun _ => lbl)
    (.goto fun _ => lbl)

/-- The program. -/
def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .t1 (fun s => s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t2 (fun s => s) (tpWrite φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t3 (fun s => s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (tpWrite φ₁ d .e)
        .halt)

/-- The machine. -/
def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := tpProg φ₁ φ₂ d

/-- The stacks. -/
def st5 (l : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (TPΓ Γ₀ Γ₁ k)
  | .inp => l
  | .t1 => a
  | .t2 => b
  | .t3 => c
  | .out => u

theorem st5_set_inp (l l' : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .inp l' = st5 l' a b c u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_t1 (l : List Γ₀) (a a' b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t1 a' = st5 l a' b c u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_t2 (l : List Γ₀) (a b b' c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t2 b' = st5 l a b' c u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_t3 (l : List Γ₀) (a b c c' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t3 c' = st5 l a b c' u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_out (l : List Γ₀) (a b c : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (st5 l a b c u) .out u' = st5 l a b c u' := by
  funext k; cases k <;> simp [st5]

theorem st5_start (l : List Γ₀) :
    (st5 l [] [] [] [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .inp l := by
  funext k; cases k <;> simp [st5]

theorem st5_end (u : List Γ₁) :
    (st5 [] [] [] [] u : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .out u := by
  funext k; cases k <;> simp [st5]

/-- Configurations of the machine. -/
abbrev TPCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)

variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁)

theorem tpA_cons (s : Option Γ₀) (x : Γ₀) (l : List Γ₀) (a b c : List (Option Γ₀))
    (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]

theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]

theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] (some x :: a) b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, some x, st5 [] a (some x :: b) c ((φ₂ x).toList ++ u)⟩ := by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2,
        st5_set_out, hφ]

theorem tpB_nil (s : Option Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] [] b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, none, st5 [] [] b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t1]

theorem tpC_cons (s : Option Γ₀) (x : Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] (some x :: b) c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, some x, st5 [] [] b (some x :: c) u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2, st5_set_t3]

theorem tpC_nil (s : Option Γ₀) (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] [] c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, none, st5 [] [] [] c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2]

theorem tpE_cons (hd : d = none → ∀ x, φ₁ x = none) (s : Option Γ₀) (x : Γ₀)
    (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] (some x :: c) u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, some x, st5 [] [] [] c ((φ₁ x).toList ++ u)⟩ := by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, st5_set_out, hφ]

theorem tpE_nil (s : Option Γ₀) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] [] u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨none, none, st5 [] [] [] [] u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t3]

theorem tpLoopA (b c : List (Option Γ₀)) (u : List Γ₁) :
    ∀ (l : List Γ₀) (a : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
          (some (⟨some .a, s, st5 l a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, none, st5 [] (l.reverse.map some ++ a) b c u⟩ := by
  intro l
  induction l with
  | nil => intro a s; exact tpA_nil φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := tpA_cons φ₁ φ₂ d s x l a b c u
    rw [e, ih]
    simp

theorem tpLoopB (hd : d = none → ∀ x, φ₂ x = none) (c : List (Option Γ₀)) :
    ∀ (t : List Γ₀) (b : List (Option Γ₀)) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .b, s, st5 [] (t.map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, none,
          st5 [] [] (t.reverse.map some ++ b) c ((t.filterMap φ₂).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro b u s; exact tpB_nil φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b, s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]

theorem tpLoopC (u : List Γ₁) :
    ∀ (t : List Γ₀) (c : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .c, s, st5 [] [] (t.map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, none, st5 [] [] [] (t.reverse.map some ++ c) u⟩ := by
  intro t
  induction t with
  | nil => intro c s; exact tpC_nil φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c, s, st5 [] [] ((x :: t).map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, some x, st5 [] [] (t.map some) (some x :: c) u⟩ :=
      tpC_cons φ₁ φ₂ d s x (t.map some) c u
    rw [e, ih]
    simp

theorem tpLoopE (hd : d = none → ∀ x, φ₁ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .e, s, st5 [] [] [] (t.map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨none, none, st5 [] [] [] [] ((t.filterMap φ₁).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact tpE_nil φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e, s, st5 [] [] [] ((x :: t).map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, some x, st5 [] [] [] (t.map some) ((φ₁ x).toList ++ u)⟩ :=
      tpE_cons φ₁ φ₂ d hd s x (t.map some) u
    rw [e, ih]
    cases hφ : φ₁ x <;> simp [hφ]


theorem tp_run [Fintype Γ₀] (hd₁ : d = none → ∀ x, φ₁ x = none)
    (hd₂ : d = none → ∀ x, φ₂ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
        (l.length + 1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 +
    (l.length + 1) + (l.length + 1) + (l.length + 1)]
    (some c)) (initList_eq (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (haltList_eq (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
      (l.length + 1)]
    (some (⟨some .a, none, Function.update (fun _ => []) .inp l⟩ : TPCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) .out
      (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)
  have hA : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .a, none, st5 l [] [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ := by
    simpa using tpLoopA φ₁ φ₂ d [] [] [] l [] none
  have hB : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ := by
    have := tpLoopB φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ := by
    simpa using tpLoopC φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none, none, st5 [] [] [] [] (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ := by
    have := tpLoopE φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    ← st5_start, hA, hB, hC, hE, st5_end]

/-- A function whose encoded output is the encoded input mapped and filtered symbol by symbol
twice, the two results one after the other, is computable in linear time. -/
theorem twoPass_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := tp φ₁ φ₂ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1) + ((ea a).length + 1) +
          ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length + 1 +
            ((ea a).length + 1) + ((ea a).length + 1) + ((ea a).length + 1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

end SP271.Machines

-- ===== module First =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/First.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Running a machine on the first component of a pair

Helper module (proofs only, no statement may use it).

For a machine `M` computing `f` on binary strings, `firstM M e₀ e₁` computes
`(x, w) ↦ (f x, w)` on the pair encoding. It has the stacks of `M` and four more: the input `I`,
a store `W` for the second component, a temporary stack `T` and the output `O`.

1. `l1`: empty `I`; first components go to `T`, second components to `W` (both reversed).
2. `l2`: move `T` to the input stack of `M` (order restored).
3. run `M`, whose statements never touch the four extra stacks.
4. `l3`: move `W` to `O`, tagged as second components (order restored).
5. `l4`: move the output of `M` to `T`. `l5`: move `T` to `O`, tagged as first components.
-/

namespace SP271.Machines

open Turing

/-- The four extra stacks. -/
inductive FX
  | I | W | T | O
  deriving DecidableEq

instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.T, FX.O] (fun x => by cases x <;> simp)

/-- The five extra labels. -/
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq

instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)

variable (M : FinTM2)

/-- Stack alphabets of the composite. -/
@[reducible] def FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => Bool ⊕ Bool
  | Sum.inr FX.W => Bool
  | Sum.inr FX.T => Bool
  | Sum.inr FX.O => Bool ⊕ Bool

/-- Labels of the composite. -/
abbrev FstΛ : Type := M.Λ ⊕ FL

/-- Internal state of the composite: that of `M` and one symbol in transit. -/
abbrev Fstσ : Type := M.σ × Option (Bool ⊕ Bool)

/-- The bit carried by a symbol in transit. -/
def bit : Option (Bool ⊕ Bool) → Bool
  | none => false
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b

/-- Whether the symbol in transit is a first component. -/
def isFst : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false

variable {M}

/-- A statement of `M` inside the composite. Halting becomes a jump to `l3`. -/
def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)

variable (M)

/-- The program of the composite. -/
def firstProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l => trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (bit s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (bit s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)

/-- The composite machine. -/
def firstM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := firstProg M e₀ e₁ }

variable {M}

/-- All stacks of the composite: those of `M`, then `I`, `W`, `T`, `O`. -/
def fstk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) : ∀ k, List (FstΓ M k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.T => t
  | Sum.inr FX.O => o

section fstk

variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))

theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x = fstk (Function.update S k x) i w t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl

theorem fstk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i' = fstk S i' w t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl


theorem fstk_set_W (w' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w' = fstk S i w' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_T (t' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t' = fstk S i w t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_O (o' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o' = fstk S i w t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end fstk

/-- Configurations of the composite. -/
abbrev FCfg1 (M : FinTM2) : Type := TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)

/-- A configuration of `M` inside the composite; a halted `M` stands at `l3`. -/
def embF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w t o⟩

theorem simF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF q) ((v, b) : Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem stepF (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) (b : Option (Bool ⊕ Bool))
    (i : List (Bool ⊕ Bool)) (w t : List Bool) (o : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M e₀ e₁) (embF b i w t o c) = some (embF b i w t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)

end SP271.Machines

-- ===== module FirstRun =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/FirstRun.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# The run of the first-component machine

Helper module (proofs only, no statement may use it). Five loops and the run of `M` in between,
then the time bound: the output of `M` is at most the input plus `maxPush M` per step.
-/

namespace SP271.Machines

open Turing

theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k : M.K) : fstk S i w t o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w t o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w t o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_T : fstk S i w t o (Sum.inr FX.T) = t := rfl
@[simp] theorem fstk_O : fstk S i w t o (Sum.inr FX.O) = o := rfl
end fstk

variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List Bool) (o : List (Bool ⊕ Bool))

/-! ### `l1`: split the input -/

theorem f1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_T, isFst, bit]

theorem f1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]

theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]

theorem loop1 : ∀ (i : List (Bool ⊕ Bool)) (w t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]

/-! ### `l2`: load the input stack of `M` -/

theorem f2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f2_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop2 : ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := f2_cons e₀ e₁ v S w o b a t
    rw [e, ih]; simp

/-! ### `l3`: the second component goes to the output -/

theorem f3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (w : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, bit]

theorem f3_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]

theorem loop3 : ∀ (w : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w [] o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w
    rw [e, ih]; simp

/-! ### `l4`: the output of `M` goes to the temporary stack -/

theorem f4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f4_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]

theorem loop4 : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := f4_cons e₀ e₁ v S o b y m t
    rw [e, ih]; simp

/-! ### `l5`: the first component goes to the output -/

theorem f5_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_O, bit]


theorem f5_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨none, (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop5 : ∀ (t : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] t o⟩ : FCfg1 M)) =
      some ⟨none, (v, none), fstk S [] [] [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a t
    rw [e, ih]; simp

end SP271.Machines

-- ===== module FirstPoly =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/FirstPoly.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Running a polynomial-time function on the first component of a pair is polynomial time

Helper module (proofs only, no statement may use it).
-/

namespace SP271.Machines

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

theorem fstk_nil : (fstk (fun _ => []) [] [] [] [] : ∀ k, List (FstΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl

theorem fstk_nil_I (i : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) i [] [] [] : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [fstk_nil])

theorem fstk_nil_O (o : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) [] [] [] o : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [fstk_nil])

theorem embF_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (l : List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w t o⟩ : FCfg1 M) := by
  rw [initList_eq]; rfl

theorem embF_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (m : List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w t o⟩ : FCfg1 M) := by
  rw [haltList_eq]; rfl

theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem encodePair_left (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]

theorem encodePair_right (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]

theorem encodePair_length (x w : List Bool) :
    (encodePair (x, w)).length = x.length + w.length := by
  simp [encodePair]

/-- The run of the composite on a pair. -/
theorem first_run (x w0 : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(encodePair (x, w0)).length + 1]
      (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] (encodePair (x, w0)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M e₀ e₁)))^[
      (encodePair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M e₀ e₁) (encodePair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] []⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M e₀ e₁) (encodePair (m.map e₁, w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [encodePair_length, List.length_reverse, List.length_map]
  omega

/-- If `f` is polynomial-time computable on binary strings then so is `(x, w) ↦ (f x, w)` on the
pair encoding. -/
theorem first_polyTime (f : List Bool → List Bool)
    (c : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (f p.1, p.2))) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1, p.2))) := by
    rintro ⟨x, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps, (c.outputsFun x).steps_le_m, (c.outputsFun x).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run e₀ e₁ x w _ s h
    have hm : (List.map c.outputAlphabet.invFun (f x)).map e₁ = f x := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, encodePair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1, p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩

end SP271.Machines

-- ===== module Iter =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/Iter.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Bounded iteration of a machine: the machine

Helper module (proofs only, no statement may use it).

For a machine `M` computing `g` on binary strings, `iterM M e₀ d₀ e₁` computes
`(y, u) ↦ g^[|u|] y` on the pair encoding. It has the stacks of `M` and four more: the input `I`,
a counter `C` holding one symbol per symbol of `u`, a temporary stack `T` and the output `O`.

1. `l1`: empty `I`; first components go to `T` (reversed), second components to `C`.
2. `l2`: move `T` to the input stack of `M` (order restored), then go to `l3`.
3. `l3`: pop `C`. If a symbol was there, run `M` from its first label; otherwise go to `l5`.
4. `l4` (where a halted `M` lands): move the output of `M` to `T`, then go to `l2`.
5. `l5`: move the input stack of `M` to `T`. `l6`: move `T` to `O` and halt.

A halted `M` has every stack empty except its output and is back in its initial state, so after
`l4` and `l2` it stands exactly as at its start on the new input.
-/

namespace SP271.Machines.Iter

open Turing

/-- The four extra stacks. -/
inductive IX
  | I | C | T | O
  deriving DecidableEq


instance : Fintype IX :=
  Fintype.ofList [IX.I, IX.C, IX.T, IX.O] (fun x => by cases x <;> simp)

/-- The six extra labels. -/
inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq

instance : Fintype IL :=
  Fintype.ofList [IL.l1, IL.l2, IL.l3, IL.l4, IL.l5, IL.l6] (fun x => by cases x <;> simp)

variable (M : FinTM2)

/-- Stack alphabets of the composite. -/
@[reducible] def ItΓ : M.K ⊕ IX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr IX.I => Bool ⊕ Bool
  | Sum.inr IX.C => Bool
  | Sum.inr IX.T => Bool
  | Sum.inr IX.O => Bool

/-- Labels of the composite. -/
abbrev ItΛ : Type := M.Λ ⊕ IL

/-- Internal state of the composite: that of `M` and one symbol in transit. -/
abbrev Itσ : Type := M.σ × Option (Bool ⊕ Bool)

variable {M}

/-- A statement of `M` inside the composite. Halting becomes a jump to `l4`. -/
def trI : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr IL.l4)

variable (M)

/-- The program of the composite. -/
def iterProg (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l => trI (M.m l)
  | Sum.inr IL.l1 =>
    .pop (Sum.inr IX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1))
          (.push (Sum.inr IX.C) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1)))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l2 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr IL.l2))
        (.goto fun _ => Sum.inr IL.l3))
  | Sum.inr IL.l3 =>
    .pop (Sum.inr IX.C) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.goto fun _ => Sum.inl M.main)
        (.goto fun _ => Sum.inr IL.l5))
  | Sum.inr IL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l4))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o => (s.1, o.map fun y => Sum.inl (d₀ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l5))
        (.goto fun _ => Sum.inr IL.l6))
  | Sum.inr IL.l6 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.O) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l6))
        .halt)

/-- The composite machine. -/
def iterM (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ IX
    k₀ := Sum.inr IX.I
    k₁ := Sum.inr IX.O
    Γ := ItΓ M
    Λ := ItΛ M
    main := Sum.inr IL.l1
    σ := Itσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := iterProg M e₀ d₀ e₁ }

variable {M}

/-- All stacks of the composite: those of `M`, then `I`, `C`, `T`, `O`. -/
def istk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    ∀ k, List (ItΓ M k)
  | Sum.inl k => S k
  | Sum.inr IX.I => i
  | Sum.inr IX.C => cn
  | Sum.inr IX.T => t
  | Sum.inr IX.O => o

section istk

variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)

@[simp] theorem istk_M (k : M.K) : istk S i cn t o (Sum.inl k) = S k := rfl
@[simp] theorem istk_I : istk S i cn t o (Sum.inr IX.I) = i := rfl
@[simp] theorem istk_C : istk S i cn t o (Sum.inr IX.C) = cn := rfl
@[simp] theorem istk_T : istk S i cn t o (Sum.inr IX.T) = t := rfl
@[simp] theorem istk_O : istk S i cn t o (Sum.inr IX.O) = o := rfl

theorem istk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x = istk (Function.update S k x) i cn t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl

theorem istk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr IX.I) i' = istk S i' cn t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_C (cn' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.C) cn' = istk S i cn' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_T (t' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.T) t' = istk S i cn t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_O (o' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.O) o' = istk S i cn t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end istk

/-- Configurations of the composite. -/
abbrev ICfg (M : FinTM2) : Type := TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)

/-- A configuration of `M` inside the composite; a halted `M` stands at `l4`. -/
def embI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) : ICfg M :=
  ⟨some (c.l.elim (Sum.inr IL.l4) Sum.inl), (c.var, b), istk c.stk i cn t o⟩

theorem simI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trI q) ((v, b) : Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← istk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← istk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem stepI (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
    (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (iterProg M e₀ d₀ e₁) (embI b i cn t o c) = some (embI b i cn t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)

theorem embI_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (l : List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₀ l) i cn t o⟩ : ICfg M) := by
  rw [initList_eq]; rfl

theorem embI_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (m : List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr IL.l4), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₁ m) i cn t o⟩ : ICfg M) := by
  rw [haltList_eq]; rfl

theorem istk_nil : (istk (fun _ => []) [] [] [] [] : ∀ k, List (ItΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl

theorem istk_nil_I (i : List (Bool ⊕ Bool)) :
    (istk (fun _ => []) i [] [] [] : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.I) i :=
  (istk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [istk_nil])

theorem istk_nil_O (o : List Bool) :
    (istk (fun _ => []) [] [] [] o : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.O) o :=
  (istk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [istk_nil])

end SP271.Machines.Iter

-- ===== module IterRun =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/IterRun.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Bounded iteration of a polynomial-time function is polynomial time

Helper module (proofs only, no statement may use it). The loops of the iteration machine, the
main loop by induction on the counter, and the time bound: each round costs one run of the
iterated machine on a string of bounded length plus two linear transfers.
-/

namespace SP271.Machines.Iter

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)

local notation "stp" => flip bind (TM2.step (iterProg M e₀ d₀ e₁))

variable (v : M.σ) (S : ∀ k, List (M.Γ k))

/-! ### `l1`: split the input -/

theorem i1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_T, isFst, bit]


theorem i1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_C, isFst, bit]

theorem i1_nil (b : Option (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S [] cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk S [] cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I]

theorem iloop1 (o : List Bool) :
    ∀ (i : List (Bool ⊕ Bool)) (cn t : List Bool) (b : Option (Bool ⊕ Bool)),
    (stp)^[i.length + 1]
        (some (⟨some (Sum.inr IL.l1), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk S [] ((i.filterMap Sum.getRight?).reverse ++ cn)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro cn t b; exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : stp
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : stp
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]

/-! ### `l2`: load the input stack of `M` -/

theorem i2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i2_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l3), (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]

theorem iloop2 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (stp)^[t.length + 1]
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l3), (v, none),
        istk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) i cn [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      i2_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp

/-! ### `l3`: the head of the main loop -/

theorem i3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i (a :: cn) t o⟩ : ICfg M) =
      some ⟨some (Sum.inl M.main), (v, some (Sum.inl a)), istk S i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]

theorem i3_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i [] t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, none), istk S i [] t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]

/-! ### `l4`: the output of `M` goes to the temporary stack -/

theorem i4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i4_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]

theorem iloop4 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (stp)^[m.length + 1]
        (some (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr IL.l4), (v, b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      i4_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp

/-! ### `l5`: the final value leaves the input stack of `M` -/

theorem i5_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₀) (m : List (M.Γ M.k₀))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i5_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, none), istk (Function.update S M.k₀ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]

theorem iloop5 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₀)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (stp)^[m.length + 1]
        (some (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l6), (v, none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr IL.l5), (v, b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      i5_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp

/-! ### `l6`: the final value goes to the output -/

theorem i6_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_O, bit]

theorem i6_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨none, (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]

theorem iloop6 (i : List (Bool ⊕ Bool)) (cn : List Bool) :
    ∀ (t o : List Bool) (b : Option (Bool ⊕ Bool)),
    (stp)^[t.length + 1]
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨none, (v, none), istk S i cn [] (t.reverse ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ :=
      i6_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp

/-! ### The main loop -/

theorem update_nil_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] :=
  Function.update_eq_self k (fun _ => [] : ∀ k, List (M.Γ k))

/-- From the head of the main loop with `z` on the input stack of `M` and the counter `cn`, the
composite halts with `g^[cn.length] z` on its output. -/
theorem main_loop (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)), z.length + k * cn.length ≤ L →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        (stp)^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : (stp)^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    simp only [List.length_reverse, List.length_map, List.length_nil] at hL ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hgz : (g z).length ≤ z.length + k := hk z
    have hkk : k * (cn.length + 1) = k * cn.length + k := Nat.mul_succ _ _
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : (stp)^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (by omega)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega

/-- The run of the composite on a pair. -/
theorem iter_run (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : y.length + k * u.length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      (stp)^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : (stp)^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => (stp)^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop e₀ d₀ e₁ g k p hk hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : (stp)^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega

/-- Bounded iteration: if `g` is polynomial-time computable on binary strings and lengthens its
input by at most `k` symbols, then `(y, u) ↦ g^[|u|] y` is polynomial-time computable on the
pair encoding. -/
theorem iter_polyTime (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (k : ℕ) (hk : ∀ y : List Bool, (g y).length ≤ y.length + k) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ := Polynomial.X + Polynomial.C k * Polynomial.X
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hku : k * u.length ≤ k * (y.length + u.length) := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨n, hn, hr⟩ := iter_run e₀ d₀ e₁ g k c.time hk hd hrun y u
      (y.length + u.length + k * (y.length + u.length)) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    have hmul : u.length * (Polynomial.eval (y.length + u.length + k * (y.length + u.length))
          c.time + 2 * (y.length + u.length + k * (y.length + u.length)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          (y.length + u.length + k * (y.length + u.length)) c.time +
            2 * (y.length + u.length + k * (y.length + u.length)) + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    generalize k * (y.length + u.length) = B at hmul ⊢
    omega
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩

end SP271.Machines.Iter

-- ===== module IterMeasure =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/IterMeasure.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Bounded iteration with a growth measure

Helper module (proofs only, no statement may use it). A variant of the bounded iteration
theorem in which the growth of the iterated function at each application is bounded by a
measure that the function does not increase and that is at most linear in the length. The main
loop and the run are proved again under the hypothesis that all the iterates have bounded
length.
-/

namespace SP271.Machines.Iter

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)

local notation "stp" => flip bind (TM2.step (iterProg M e₀ d₀ e₁))

/-- From the head of the main loop with `z` on the input stack of `M` and the counter `cn`, the
composite halts with `g^[cn.length] z` on its output, when all the iterates have length at most `L`. -/
theorem main_loop_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length, (g^[j] z).length ≤ L) →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        (stp)^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : (stp)^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    simp only [List.length_reverse, List.length_map, List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    have hgz : (g z).length ≤ L := hL 1 (by omega)
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : (stp)^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (fun j hj => by
      have := hL (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega

/-- The run of the composite on a pair, when all the iterates have length at most `L`. -/
theorem iter_run_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : ∀ j ≤ u.length, (g^[j] y).length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      (stp)^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : (stp)^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => (stp)^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop_bdd e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : (stp)^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega

/-- The iterates grow by at most the measure at each application. -/
theorem iterate_length_measure (g : List Bool → List Bool) (m : List Bool → ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y) (y : List Bool) :
    ∀ j : ℕ, m (g^[j] y) ≤ m y ∧ (g^[j] y).length ≤ y.length + j * m y := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    have h1 := hm (g^[j] y)
    have h2 := hg (g^[j] y)
    obtain ⟨i1, i2⟩ := ih
    generalize j * m y = A at i2 ⊢
    exact ⟨by omega, by omega⟩


theorem measure_arith (A B L V y u : ℕ) (hLV : L ≤ V) (hAB : A ≤ B) :
    A + 2 * L + 2 * y + u + 5 ≤ B + 2 * V + 3 * (y + u) + 5 := by
  omega

/-- Bounded iteration with a growth measure: if `g` is polynomial-time computable on binary
strings and lengthens its input by at most `m`, where `g` does not increase `m` and `m` is at
most linear in the length, then `(y, u) ↦ g^[|u|] y` is polynomial-time computable on the pair
encoding. -/
theorem iter_polyTime_measure (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y)
    (ha : ∀ y : List Bool, m y ≤ a * y.length + a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ :=
    Polynomial.X + Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C a)
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hL : ∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length + u.length * (a * y.length + a) := by
      intro j hj
      have h1 := (iterate_length_measure g m hm hg y j).2
      have h2 : j * m y ≤ u.length * (a * y.length + a) := Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n, hn, hr⟩ := iter_run_bdd e₀ d₀ e₁ g c.time hd hrun y u
      (y.length + u.length * (a * y.length + a)) hL
    have hLV : y.length + u.length * (a * y.length + a) ≤
        (y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp := eval_mono c.time hLV
    have hmul : u.length * (Polynomial.eval (y.length + u.length * (a * y.length + a)) c.time +
          2 * (y.length + u.length * (a * y.length + a)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          ((y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a))
            c.time +
            2 * ((y.length + u.length) +
              (y.length + u.length) * (a * (y.length + u.length) + a)) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    exact measure_arith _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩


end SP271.Machines.Iter

-- ===== module Transducer =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/Transducer.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# A machine that runs a finite-state transducer over its input

Helper module (proofs only, no statement may use it).

A finite-state transducer reads the input from the first symbol on, keeps a state from a finite
set, and for each symbol read writes at most one output symbol (`fstRun`) or at most two
(`fstRun2`); at the end of the input it may write one more symbol depending on the final state.

The machine `trM` has three stacks: input, temporary, output. Loop A pops the input and pushes
on the temporary stack the pair (transducer state, symbol read) while updating the transducer
state, which is kept in the internal state of the machine; at the end of the input it pushes the
pair (final state, no symbol) and resets the internal state. The temporary stack now holds the
trace of the transducer, last step on top. Loop B pops the trace and writes the output of each
step on the output stack, which restores the original order. It takes `2 * length + 3` steps.

A push needs a total function from the internal state to the symbol pushed, so the machine takes
a default output symbol `d` that is never actually written. With no output symbol at all
(`d = none`) nothing is ever written.
-/

namespace SP271.Machines

open Turing

/-- The output of a finite-state transducer: in state `q` reading `a` it moves to `(δ q a).1`
and writes `(δ q a).2` if any; at the end of the input it writes `fin q` if any. -/
def fstRun {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l

/-- The output of a finite-state transducer that may write two symbols per step: in state `q`
reading `a` it moves to `(δ q a).1` and writes `(δ q a).2.1` if any, then `(δ q a).2.2` if any;
at the end of the input it writes `fin q` if any. -/
def fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.1.toList ++ (δ q a).2.2.toList ++ fstRun2 δ fin (δ q a).1 l

theorem fstRun_eq_fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁)
    (q : Q) (l : List Γ₀) :
    fstRun δ fin q l = fstRun2 (fun q a => ((δ q a).1, (δ q a).2, none)) fin q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [fstRun, fstRun2, ih]

/-- The three stacks: input, temporary, output. -/
inductive TrK : Type
  | inp | tmp | out
  deriving DecidableEq

instance : Fintype TrK :=
  Fintype.ofList [.inp, .tmp, .out] (fun x => by cases x <;> simp)

variable {Γ₀ Γ₁ Q : Type}

/-- Stack alphabets: the temporary stack holds pairs (transducer state, symbol read if any). -/
@[reducible] def TrΓ (Γ₀ Γ₁ Q : Type) : TrK → Type
  | .inp => Γ₀
  | .tmp => Q × Option Γ₀
  | .out => Γ₁

/-- The internal state: transducer state, symbol read, whether the last pop found a symbol. -/
abbrev TrS (Γ₀ Q : Type) : Type := Q × Option Γ₀ × Bool

/-- First symbol written at a step of the trace. -/
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q

/-- Second symbol written at a step of the trace. -/
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
  | (_, none) => none

/-- Everything written at a step of the trace. -/
def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁)
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList

/-- The trace of the transducer: the state before each step with the symbol read, then the final
state. -/
def trTrace (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q → List Γ₀ → List (Q × Option Γ₀)
  | q, [] => [(q, none)]
  | q, a :: l => (q, some a) :: trTrace δ (δ q a).1 l

theorem trTrace_length (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q : Q) (l : List Γ₀) :
    (trTrace δ q l).length = l.length + 1 := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [trTrace, ih]

theorem trTrace_out (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q : Q)
    (l : List Γ₀) : (trTrace δ q l).flatMap (trOut δ fin) = fstRun2 δ fin q l := by
  induction l generalizing q with
  | nil => simp [trTrace, trOut, trO1, trO2, fstRun2]
  | cons a l ih => simp [trTrace, trOut, trO1, trO2, fstRun2, ih]

/-- Write `o s` on the output when it is defined, then continue with `next`. -/
def trWrite (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s => (o s).isSome)
    (match d with
      | some dd => .push .out (fun s => (o s).getD dd) next
      | none => next)
    next

/-- The program: label `false` reads the input and records the trace, label `true` writes the
output. -/
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
    (d : Option Γ₁) : Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o => (s.1, o, o.isSome))
      (.branch (fun s => s.2.2)
        (.push .tmp (fun s => (s.1, s.2.1))
          (.load (fun s => (match s.2.1 with
              | some a => (δ s.1 a).1
              | none => s.1, none, false))
            (.goto fun _ => false)))
        (.push .tmp (fun s => (s.1, none))
          (.load (fun _ => (q₀, none, false)) (.goto fun _ => true))))
  | true =>
    .pop .tmp (fun _ o => match o with
        | some e => (e.1, e.2, true)
        | none => (q₀, none, false))
      (.branch (fun s => s.2.2)
        (trWrite (fun s => trO2 δ (s.1, s.2.1)) d
          (trWrite (fun s => trO1 δ fin (s.1, s.2.1)) d (.goto fun _ => true)))
        .halt)

/-- The machine. -/
def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin : Q → Option Γ₁) (q₀ : Q) (d : Option Γ₁) : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main := false
  σ := TrS Γ₀ Q
  initialState := (q₀, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := trProg δ fin q₀ d

/-- The stacks: input, temporary, output. -/
def trSt (l : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)
  | .inp => l
  | .tmp => t
  | .out => u


theorem trSt_set_inp (l l' : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .inp l' = trSt l' t u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_tmp (l : List Γ₀) (t t' : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .tmp t' = trSt l t' u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_out (l : List Γ₀) (t : List (Q × Option Γ₀)) (u u' : List Γ₁) :
    Function.update (trSt l t u) .out u' = trSt l t u' := by
  funext k; cases k <;> simp [trSt]

theorem trSt_start (l : List Γ₀) :
    (trSt l [] [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .inp l := by
  funext k; cases k <;> simp [trSt]

theorem trSt_end (u : List Γ₁) :
    (trSt [] [] u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .out u := by
  funext k; cases k <;> simp [trSt]

/-- Configurations of the machine. -/
abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)

theorem trWrite_stepAux (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁) (hd : ∀ _ : Γ₁, d ≠ none)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s : TrS Γ₀ Q) (l : List Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.stepAux (trWrite o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList ++ u)) := by
  cases ho : o s with
  | none => cases d <;> simp [trWrite, TM2.stepAux, ho]
  | some y =>
    cases d with
    | none => exact absurd rfl (hd y)
    | some dd => simp [trWrite, TM2.stepAux, ho, trSt, trSt_set_out]

variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
  (d : Option Γ₁)

theorem trA_cons (s : TrS Γ₀ Q) (a : Γ₀) (l : List Γ₀) (t : List (Q × Option Γ₀))
    (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]

theorem trA_nil (s : TrS Γ₀ Q) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (q₀, none, false), trSt [] ((s.1, none) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]

theorem trB_cons (hd : ∀ _ : Γ₁, d ≠ none) (s : TrS Γ₀ Q) (e : Q × Option Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ := by
  simp only [TM2.step, trProg, TM2.stepAux]
  have e1 : (trSt [] (e :: t) u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .tmp = e :: t := rfl
  rw [e1]
  simp only [List.head?_cons, List.tail_cons, Bool.cond_true]
  rw [trSt_set_tmp, trWrite_stepAux _ _ hd, trWrite_stepAux _ _ hd]
  simp [TM2.stepAux, trOut]

theorem trB_nil (s : TrS Γ₀ Q) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] [] u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨none, (q₀, none, false), trSt [] [] u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_tmp]

theorem trLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Q × Option Γ₀)) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
          (some (⟨some false, s, trSt l t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (q₀, none, false), trSt [] ((trTrace δ s.1 l).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t s; exact trA_nil δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ :=
      trA_cons δ fin q₀ d s a l t u
    rw [e, ih]
    simp [trTrace]

theorem trLoopB (hd : ∀ _ : Γ₁, d ≠ none) :
    ∀ (t : List (Q × Option Γ₀)) (u : List Γ₁) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length + 1]
          (some (⟨some true, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none, (q₀, none, false), trSt [] [] (t.reverse.flatMap (trOut δ fin) ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact trB_nil δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e' : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ :=
      trB_cons δ fin q₀ d hd s e t u
    rw [e', ih]
    simp [List.flatMap_append]

theorem trM_run [Fintype Γ₀] [Fintype Q] (hd : ∀ _ : Γ₁, d ≠ none) (l : List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 +
    (l.length + 1)] (some c)) (initList_eq (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
    (some (⟨some false, (q₀, none, false), Function.update (fun _ => []) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none, (q₀, none, false), Function.update (fun _ => []) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
      (some (⟨some false, (q₀, none, false), trSt l [] []⟩ : TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ := by
    have := trLoopA δ fin q₀ d [] l [] (q₀, none, false)
    rw [List.append_nil] at this
    exact this
  have hB : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1]
      (some (⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none, (q₀, none, false), trSt [] [] (fstRun2 δ fin q₀ l)⟩ := by
    have := trLoopB δ fin q₀ d hd (trTrace δ q₀ l).reverse [] (q₀, none, false)
    rw [List.length_reverse, trTrace_length, List.reverse_reverse, trTrace_out,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply, ← trSt_start, hA, hB, trSt_end]

/-- A function whose encoded output is produced from the encoded input by a finite-state
transducer writing at most two symbols per step is computable in linear time. -/
theorem fst2_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  exact ⟨{
    tm := trM δ fin q₀ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := trM_run δ fin q₀ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1 + 1 + ((ea a).length + 1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

/-- A function whose encoded output is produced from the encoded input by a finite-state
transducer (at most one output symbol per input symbol, plus at most one at the end) is
computable in linear time. -/
theorem fst_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin : Q → Option βΓ) (q₀ : Q)
    (h : ∀ a, eb (f a) = fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a => ((δ q a).1, (δ q a).2, none)) fin q₀
    (fun a => (h a).trans (fstRun_eq_fstRun2 δ fin q₀ (ea a)))

end SP271.Machines

-- ===== module Pairing =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/Pairing.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# Pairing combinators for polynomial-time computable functions

Helper module (proofs only, no statement may use it).

Small closure properties of `PEqualNP.Library.ComputableInPolyTime` on binary strings and on
pairs of binary strings written with `PEqualNP.Library.encodePair`: composition, swapping,
duplication, the two projections, concatenation, acting on one component, and pairing two
functions. They are all obtained from the machines built in the neighbouring modules.
-/

namespace SP271.Machines

open PEqualNP.Library

private theorem filterMap_map_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

private theorem filterMap_map_none {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a, φ (h a) = none) (l : List α) : (l.map h).filterMap φ = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

/-- Composition of polynomial-time computable functions. -/
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := hf
  obtain ⟨c2⟩ := hg
  exact comp_polyTime ea eb ec f g c1 c2

/-- Swapping the two components of a pair. -/
theorem cpt_swap :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.2, p.1)) := by
  refine twoPass_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ Sum.inl (fun _ => rfl) w,
    filterMap_map_some Sum.inl _ Sum.inr (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp

/-- Duplicating a string. -/
theorem cpt_dup :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (x, x)) := by
  refine twoPass_polyTime _ _ _
    (fun b : Bool => some (Sum.inl b)) (fun b : Bool => some (Sum.inr b)) ?_
  intro x
  have h1 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) x
  have h2 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
    Sum.inr (fun _ => rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair, h1, h2]

/-- The first projection. -/
theorem cpt_fst :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp

/-- The second projection. -/
theorem cpt_snd :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp

/-- Concatenating the two components of a pair. -/
theorem cpt_append :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp

/-- Acting on the first component of a pair. -/
theorem cpt_first {f : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (f p.1, p.2)) := by
  obtain ⟨c⟩ := hf
  exact first_polyTime f c

/-- Acting on the second component of a pair. -/
theorem cpt_second {g : List Bool → List Bool}
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.1, g p.2)) :=
  cpt_comp (cpt_comp cpt_swap (cpt_first hg)) cpt_swap

/-- Pairing two functions of the same string. -/
theorem cpt_pair {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (f x, g x)) :=
  cpt_comp (cpt_comp cpt_dup (cpt_second hg)) (cpt_first hf)

/-- The identity on strings. -/
theorem cpt_id :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => x) := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => some b) ?_
  intro x
  have h := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some b) (fun b => b)
    (fun _ => rfl) x
  simp only [List.map_id'] at h
  exact h.symm

end SP271.Machines

-- ===== module Mul =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/Mul.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# A machine that multiplies two lengths

Helper module (proofs only, no statement may use it).

Given a pair of strings `(x, w)` on its input stack, the machine writes `|x| * |w|` copies of
`true` on its output stack. It has five stacks: the input `I`, two counters `A` and `B`, a
temporary stack `C` and the output `O`.

* Label `split`: empty the input, one symbol on `A` for each symbol of `x`, one symbol on `B` for
  each symbol of `w`.
* Label `outer`: pop one symbol of `A`; when `A` is empty go to `clean`.
* Label `copy`: move `B` to `C`, writing one `true` on the output per symbol.
* Label `back`: move `C` back to `B`, then return to `outer`.
* Label `clean`: erase `B`, then halt.

It takes `|x| * (2 * |w| + 3) + |x| + 2 * |w| + 3` steps, which is at most
`2 * n ^ 2 + 5 * n + 3` for `n = |x| + |w|`.
-/

namespace SP271.Machines

open PEqualNP.Library

open Turing

/-- The stacks of the multiplication machine. -/
inductive MulK
  | I | A | B | C | O
  deriving DecidableEq


instance : Fintype MulK :=
  Fintype.ofList [.I, .A, .B, .C, .O] (fun x => by cases x <;> simp)

/-- The labels of the multiplication machine. -/
inductive MulL
  | split | outer | copy | back | clean
  deriving DecidableEq

instance : Fintype MulL :=
  Fintype.ofList [.split, .outer, .copy, .back, .clean] (fun x => by cases x <;> simp)

/-- Stack alphabets: the input holds an encoded pair, every other stack holds bits. -/
@[reducible] def MulΓ : MulK → Type
  | .I => Bool ⊕ Bool
  | .A => Bool
  | .B => Bool
  | .C => Bool
  | .O => Bool

/-- The program. -/
def mulProg : MulL → TM2.Stmt MulΓ MulL (Option Bool)
  | .split =>
    .pop .I (fun _ o => o.map Sum.isLeft)
      (.branch (fun s => s.isSome)
        (.branch (fun s => s == some true)
          (.push .A (fun _ => true) (.goto fun _ => .split))
          (.push .B (fun _ => true) (.goto fun _ => .split)))
        (.goto fun _ => .outer))
  | .outer =>
    .pop .A (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .copy)
        (.goto fun _ => .clean))
  | .copy =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .C (fun _ => true) (.push .O (fun _ => true) (.goto fun _ => .copy)))
        (.goto fun _ => .back))
  | .back =>
    .pop .C (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .B (fun _ => true) (.goto fun _ => .back))
        (.goto fun _ => .outer))
  | .clean =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .clean)
        .halt)

/-- The machine. -/
def mulTM : FinTM2 where
  K := MulK
  k₀ := .I
  k₁ := .O
  Γ := MulΓ
  Λ := MulL
  main := .split
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := mulProg

/-- All five stacks. -/
def mstk (i : List (Bool ⊕ Bool)) (a b c o : List Bool) : ∀ k, List (MulΓ k)
  | .I => i
  | .A => a
  | .B => b
  | .C => c
  | .O => o

@[simp] theorem mstk_I (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .I = i := rfl
@[simp] theorem mstk_A (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .A = a := rfl
@[simp] theorem mstk_B (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .B = b := rfl
@[simp] theorem mstk_C (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .C = c := rfl
@[simp] theorem mstk_O (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .O = o := rfl

@[simp] theorem mstk_set_I (i i' : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    Function.update (mstk i a b c o) .I i' = mstk i' a b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_A (i : List (Bool ⊕ Bool)) (a a' b c o : List Bool) :
    Function.update (mstk i a b c o) .A a' = mstk i a' b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_B (i : List (Bool ⊕ Bool)) (a b b' c o : List Bool) :
    Function.update (mstk i a b c o) .B b' = mstk i a b' c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_C (i : List (Bool ⊕ Bool)) (a b c c' o : List Bool) :
    Function.update (mstk i a b c o) .C c' = mstk i a b c' o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_O (i : List (Bool ⊕ Bool)) (a b c o o' : List Bool) :
    Function.update (mstk i a b c o) .O o' = mstk i a b c o' := by
  funext k; cases k <;> simp [mstk]

theorem mstk_start (i : List (Bool ⊕ Bool)) :
    mstk i [] [] [] [] = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .I i := by
  funext k; cases k <;> simp [mstk]

theorem mstk_end (o : List Bool) :
    mstk [] [] [] [] o = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .O o := by
  funext k; cases k <;> simp [mstk]

/-- Configurations of the machine. -/
abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)

/-- One step of the machine on an optional configuration. -/
abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)

/-! ### Single steps -/

theorem split_inl (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inl y :: i) a b c o⟩) =
      some ⟨some .split, some true, mstk i (true :: a) b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]


theorem split_inr (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inr y :: i) a b c o⟩) =
      some ⟨some .split, some false, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem split_nil (s : Option Bool) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk [] a b c o⟩) =
      some ⟨some .outer, none, mstk [] a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem outer_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i (y :: a) b c o⟩) =
      some ⟨some .copy, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem outer_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i [] b c o⟩) =
      some ⟨some .clean, none, mstk i [] b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem copy_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .copy, some y, mstk i a b (true :: c) (true :: o)⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem copy_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a [] c o⟩) =
      some ⟨some .back, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem back_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b (y :: c) o⟩) =
      some ⟨some .back, some y, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem back_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a b o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b [] o⟩) =
      some ⟨some .outer, none, mstk i a b [] o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem clean_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .clean, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem clean_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a [] c o⟩) =
      some ⟨none, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

/-! ### Loops -/

/-- A stack of `n` copies of `true`. -/
abbrev rep (n : ℕ) : List Bool := List.replicate n true

theorem rep_succ (n : ℕ) : true :: rep n = rep (n + 1) := rfl

theorem splitLoopW (a : List Bool) :
    ∀ (w : List Bool) (b : ℕ) (s : Option Bool),
      mulStep^[w.length + 1] (some ⟨some .split, s, mstk (w.map Sum.inr) a (rep b) [] []⟩) =
        some ⟨some .outer, none, mstk [] a (rep (w.length + b)) [] []⟩ := by
  intro w
  induction w with
  | nil => intro b s; simpa using split_nil s a (rep b) [] []
  | cons y w ih =>
    intro b s
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, split_inr, rep_succ, ih]
    rw [show w.length + (b + 1) = w.length + 1 + b from by omega]

theorem splitLoopX (w : List Bool) :
    ∀ (x : List Bool) (a : ℕ) (s : Option Bool),
      mulStep^[x.length + (w.length + 1)]
          (some ⟨some .split, s, mstk (x.map Sum.inl ++ w.map Sum.inr) (rep a) [] [] []⟩) =
        some ⟨some .outer, none, mstk [] (rep (x.length + a)) (rep w.length) [] []⟩ := by
  intro x
  induction x with
  | nil =>
    intro a s
    simpa using splitLoopW (rep a) w 0 s
  | cons y x ih =>
    intro a s
    rw [List.length_cons, show x.length + 1 + (w.length + 1) = (x.length + (w.length + 1)) + 1
      from by omega, Function.iterate_succ_apply, List.map_cons, List.cons_append, split_inl,
      rep_succ, ih]
    rw [show x.length + (a + 1) = x.length + 1 + a from by omega]

theorem copyLoop (a : List Bool) :
    ∀ (b c o : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .copy, s, mstk [] a (rep b) (rep c) (rep o)⟩) =
        some ⟨some .back, none, mstk [] a [] (rep (b + c)) (rep (b + o))⟩ := by
  intro b
  induction b with
  | zero => intro c o s; simpa using copy_nil s [] a (rep c) (rep o)
  | succ b ih =>
    intro c o s
    rw [Function.iterate_succ_apply, ← rep_succ b, copy_cons, rep_succ, rep_succ, ih]
    rw [show b + (c + 1) = b + 1 + c from by omega, show b + (o + 1) = b + 1 + o from by omega]

theorem backLoop (a o : List Bool) :
    ∀ (c b : ℕ) (s : Option Bool),
      mulStep^[c + 1] (some ⟨some .back, s, mstk [] a (rep b) (rep c) o⟩) =
        some ⟨some .outer, none, mstk [] a (rep (c + b)) [] o⟩ := by
  intro c
  induction c with
  | zero => intro b s; simpa using back_nil s [] a (rep b) o
  | succ c ih =>
    intro b s
    rw [Function.iterate_succ_apply, ← rep_succ c, back_cons, rep_succ, ih]
    rw [show c + (b + 1) = c + 1 + b from by omega]

theorem outerLoop (b : ℕ) :
    ∀ (a o : ℕ) (s : Option Bool),
      mulStep^[a * (2 * b + 3) + 1] (some ⟨some .outer, s, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .clean, none, mstk [] [] (rep b) [] (rep (a * b + o))⟩ := by
  intro a
  induction a with
  | zero => intro o s; simpa using outer_nil s [] (rep b) [] (rep o)
  | succ a ih =>
    intro o s
    rw [show (a + 1) * (2 * b + 3) + 1 = (a * (2 * b + 3) + 1) + ((b + 1) + ((b + 1) + 1))
      from by ring, Function.iterate_add_apply mulStep (a * (2 * b + 3) + 1),
      Function.iterate_add_apply mulStep (b + 1) ((b + 1) + 1),
      Function.iterate_succ_apply mulStep (b + 1), ← rep_succ a, outer_cons]
    have h1 : mulStep^[b + 1]
        (some ⟨some .copy, some true, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩ :=
      copyLoop (rep a) b 0 o (some true)
    rw [h1]
    have h2 : mulStep^[b + 1]
        (some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩) =
        some ⟨some .outer, none, mstk [] (rep a) (rep b) [] (rep (b + o))⟩ :=
      backLoop (rep a) (rep (b + o)) b 0 none
    rw [h2, ih]
    rw [show a * b + (b + o) = (a + 1) * b + o from by ring]

theorem cleanLoop (o : List Bool) :
    ∀ (b : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .clean, s, mstk [] [] (rep b) [] o⟩) =
        some ⟨none, none, mstk [] [] [] [] o⟩ := by
  intro b
  induction b with
  | zero => intro s; simpa using clean_nil s [] [] [] o
  | succ b ih =>
    intro s
    rw [Function.iterate_succ_apply, ← rep_succ b, clean_cons, ih]

/-- The number of steps of the machine on the pair `(x, w)`. -/
def mulSteps (x w : ℕ) : ℕ := (w + 1) + ((x * (2 * w + 3) + 1) + (x + (w + 1)))

theorem mul_run (x w : List Bool) :
    (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
        (some (initList mulTM (x.map Sum.inl ++ w.map Sum.inr))) =
      some (haltList mulTM (rep (x.length * w.length))) := by
  refine (congrArg (fun c => (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
    (some c)) (initList_eq mulTM _)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq mulTM _)).symm)
  show mulStep^[mulSteps x.length w.length]
    (some (⟨some .split, none, Function.update (fun _ => []) .I
      (x.map Sum.inl ++ w.map Sum.inr)⟩ : MulCfg)) =
    some (⟨none, none, Function.update (fun _ => []) .O (rep (x.length * w.length))⟩ : MulCfg)
  rw [← mstk_start, ← mstk_end, mulSteps, Function.iterate_add_apply mulStep (w.length + 1),
    Function.iterate_add_apply mulStep (x.length * (2 * w.length + 3) + 1)]
  have h1 : mulStep^[x.length + (w.length + 1)]
      (some ⟨some .split, none, mstk (x.map Sum.inl ++ w.map Sum.inr) [] [] [] []⟩) =
      some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩ :=
    splitLoopX w x 0 none
  rw [h1]
  have h2 : mulStep^[x.length * (2 * w.length + 3) + 1]
      (some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩) =
      some ⟨some .clean, none, mstk [] [] (rep w.length) [] (rep (x.length * w.length))⟩ :=
    outerLoop w.length x.length 0 none
  rw [h2, cleanLoop]

/-- The product of the lengths of a pair of strings, written in unary, is computable in
quadratic time. -/
theorem mul_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => List.replicate (p.1.length * p.2.length) true)) := by
  exact ⟨{
    tm := mulTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p =>
      { steps := mulSteps p.1.length p.2.length
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := mul_run p.1 p.2
          exact (congrArg (fun l => (flip bind (TM2.step mulProg))^[mulSteps p.1.length
            p.2.length] (some (initList mulTM l))) (hm _ (encodePair p))).trans
            (this.trans (congrArg (fun l => some (haltList mulTM l)) (hm Bool _).symm))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow, encodePair, List.length_append,
            List.length_map, mulSteps]
          nlinarith [Nat.zero_le (p.1.length * p.1.length),
            Nat.zero_le (p.2.length * p.2.length), Nat.zero_le (p.1.length * p.2.length)] } }⟩

end SP271.Machines

-- ===== module LenLE =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/LenLE.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# A machine that decides whether the second string of a pair is no longer than the first

Helper module (proofs only, no statement may use it). It lives in its own namespace `LenCmp`, so
that it can be imported together with the multiplication machine. Four stacks: the input (tagged bits), two
unary counters and the output (one bit). The first loop moves the input onto the counters, one
mark per symbol of the first and of the second component. The second loop pops one mark from each
counter until one of them is empty: if the second counter is empty the answer is true, otherwise
the answer is false. An erasing loop then empties the other counter, writes the answer and halts.
On an input of length `n` it halts after at most `2 * n + 3` steps.
-/

namespace SP271.Machines.LenCmp

open Turing

/-- Stack alphabets: input, first counter, second counter, output. -/
@[reducible] def LΓ : Bool × Bool → Type
  | (false, false) => Bool ⊕ Bool
  | (false, true) => Unit
  | (true, false) => Unit
  | (true, true) => Bool

/-- Labels: split the input, compare the counters, erase the first or the second counter. -/
inductive LL : Type
  | split
  | cmp
  | eraseA
  | eraseB
  deriving DecidableEq


instance : Fintype LL :=
  Fintype.ofList [LL.split, LL.cmp, LL.eraseA, LL.eraseB] (fun x => by cases x <;> simp)

/-- The program. -/
def lenProg : LL → TM2.Stmt LΓ LL (Bool × Bool)
  | .split =>
    .pop (false, false) (fun _ o => (o.isSome, (o.map Sum.isRight).getD false))
      (.branch (fun s => s.1)
        (.branch (fun s => s.2)
          (.push (true, false) (fun _ => ()) (.goto fun _ => .split))
          (.push (false, true) (fun _ => ()) (.goto fun _ => .split)))
        (.goto fun _ => .cmp))
  | .cmp =>
    .pop (false, true) (fun s o => (o.isSome, s.2))
      (.pop (true, false) (fun s o => (s.1, o.isSome))
        (.branch (fun s => s.2)
          (.branch (fun s => s.1)
            (.goto fun _ => .cmp)
            (.load (fun _ => (false, false)) (.goto fun _ => .eraseB)))
          (.load (fun _ => (false, false)) (.goto fun _ => .eraseA))))
  | .eraseA =>
    .pop (false, true) (fun s o => (o.isSome, s.2))
      (.branch (fun s => s.1)
        (.goto fun _ => .eraseA)
        (.push (true, true) (fun _ => true) (.load (fun _ => (false, false)) .halt)))
  | .eraseB =>
    .pop (true, false) (fun s o => (o.isSome, s.2))
      (.branch (fun s => s.1)
        (.goto fun _ => .eraseB)
        (.push (true, true) (fun _ => false) (.load (fun _ => (false, false)) .halt)))

/-- The machine. -/
def lenM : FinTM2 where
  K := Bool × Bool
  k₀ := (false, false)
  k₁ := (true, true)
  Γ := LΓ
  Λ := LL
  main := .split
  σ := Bool × Bool
  initialState := (false, false)
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := lenProg

/-- The stacks: input, the two counters (as numbers), output. -/
def lst (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) : ∀ k, List (LΓ k)
  | (false, false) => l
  | (false, true) => List.replicate a ()
  | (true, false) => List.replicate b ()
  | (true, true) => o

theorem lst_in (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (false, false) = l := rfl

theorem lst_a (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (false, true) = List.replicate a () := rfl

theorem lst_b (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (true, false) = List.replicate b () := rfl

theorem lst_out (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (true, true) = o := rfl

theorem lst_set_in (l l' : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (false, false) l' = lst l' a b o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]

theorem lst_set_a (l : List (Bool ⊕ Bool)) (a a' b : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (false, true) (List.replicate a' ()) = lst l a' b o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]

theorem lst_set_b (l : List (Bool ⊕ Bool)) (a b b' : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (true, false) (List.replicate b' ()) = lst l a b' o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]

theorem lst_set_b0 (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (true, false) [] = lst l a 0 o :=
  lst_set_b l a b 0 o

theorem lst_set_out (l : List (Bool ⊕ Bool)) (a b : ℕ) (o o' : List Bool) :
    Function.update (lst l a b o) (true, true) o' = lst l a b o' := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]

theorem lst_start (l : List (Bool ⊕ Bool)) :
    lst l 0 0 [] = Function.update (fun _ => [] : ∀ k, List (LΓ k)) (false, false) l := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]

theorem lst_end (o : List Bool) :
    lst [] 0 0 o = Function.update (fun _ => [] : ∀ k, List (LΓ k)) (true, true) o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]

/-- Configurations of the machine. -/
abbrev LCfg : Type := TM2.Cfg LΓ LL (Bool × Bool)

/-- The step function on optional configurations. -/
abbrev lenStep : Option LCfg → Option LCfg := flip bind (TM2.step lenProg)

theorem split_inl (s : Bool × Bool) (x : Bool) (l : List (Bool ⊕ Bool)) (a b : ℕ)
    (o : List Bool) :
    TM2.step lenProg (⟨some .split, s, lst (Sum.inl x :: l) a b o⟩ : LCfg) =
      some ⟨some .split, (true, false), lst l (a + 1) b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Option.map_some,
    Sum.isRight_inl, Option.getD_some, Bool.cond_true, Bool.cond_false]
  rw [lst_set_in, lst_a, ← List.replicate_succ, lst_set_a]

theorem split_inr (s : Bool × Bool) (x : Bool) (l : List (Bool ⊕ Bool)) (a b : ℕ)
    (o : List Bool) :
    TM2.step lenProg (⟨some .split, s, lst (Sum.inr x :: l) a b o⟩ : LCfg) =
      some ⟨some .split, (true, true), lst l a (b + 1) o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Option.map_some,
    Sum.isRight_inr, Option.getD_some, Bool.cond_true]
  rw [lst_set_in, lst_b, ← List.replicate_succ, lst_set_b]

theorem split_nil (s : Bool × Bool) (a b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .split, s, lst [] a b o⟩ : LCfg) =
      some ⟨some .cmp, (false, false), lst [] a b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Option.map_none,
    Option.getD_none, Bool.cond_false]
  rw [lst_set_in]

theorem cmp_ss (s : Bool × Bool) (a b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .cmp, s, lst [] (a + 1) (b + 1) o⟩ : LCfg) =
      some ⟨some .cmp, (true, true), lst [] a b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
  rw [lst_set_a, lst_b]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true]
  rw [lst_set_b]

theorem cmp_b0 (s : Bool × Bool) (a : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .cmp, s, lst [] a 0 o⟩ : LCfg) =
      some ⟨some .eraseA, (false, false), lst [] (a - 1) 0 o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a, List.tail_replicate, lst_set_a, lst_b]
  simp only [List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
    Bool.cond_false]
  rw [lst_set_b0]

theorem cmp_a0 (s : Bool × Bool) (b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .cmp, s, lst [] 0 (b + 1) o⟩ : LCfg) =
      some ⟨some .eraseB, (false, false), lst [] 0 b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a, List.tail_replicate, lst_set_a, lst_b]
  simp only [List.replicate_zero, List.replicate_succ, List.head?_nil, List.head?_cons,
    List.tail_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true]
  rw [lst_set_b]

theorem eraseA_s (s : Bool × Bool) (a : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseA, s, lst [] (a + 1) 0 o⟩ : LCfg) =
      some ⟨some .eraseA, (true, s.2), lst [] a 0 o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true]
  rw [lst_set_a]

theorem eraseA_0 (s : Bool × Bool) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseA, s, lst [] 0 0 o⟩ : LCfg) =
      some ⟨none, (false, false), lst [] 0 0 (true :: o)⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a, List.tail_replicate, lst_set_a]
  simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false]
  rw [lst_out, lst_set_out]

theorem eraseB_s (s : Bool × Bool) (b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseB, s, lst [] 0 (b + 1) o⟩ : LCfg) =
      some ⟨some .eraseB, (true, s.2), lst [] 0 b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_b]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true]
  rw [lst_set_b]

theorem eraseB_0 (s : Bool × Bool) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseB, s, lst [] 0 0 o⟩ : LCfg) =
      some ⟨none, (false, false), lst [] 0 0 (false :: o)⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_b, List.tail_replicate, lst_set_b]
  simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false]
  rw [lst_out, lst_set_out]

theorem splitLoop :
    ∀ (l : List (Bool ⊕ Bool)) (a b : ℕ) (s : Bool × Bool),
      lenStep^[l.length + 1] (some (⟨some .split, s, lst l a b []⟩ : LCfg)) =
        some ⟨some .cmp, (false, false),
          lst [] (a + l.countP Sum.isLeft) (b + l.countP Sum.isRight) []⟩ := by
  intro l
  induction l with
  | nil => intro a b s; exact split_nil s a b []
  | cons x l ih =>
    intro a b s
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl x =>
      have e : lenStep (some (⟨some .split, s, lst (Sum.inl x :: l) a b []⟩ : LCfg)) =
          some ⟨some .split, (true, false), lst l (a + 1) b []⟩ := split_inl s x l a b []
      have h1 : a + 1 + l.countP Sum.isLeft =
          a + (Sum.inl x :: l : List (Bool ⊕ Bool)).countP Sum.isLeft := by
        rw [List.countP_cons_of_pos (by rfl)]; omega
      have h2 : l.countP Sum.isRight =
          (Sum.inl x :: l : List (Bool ⊕ Bool)).countP Sum.isRight := by
        rw [List.countP_cons_of_neg (by simp)]
      rw [e, ih, h1, h2]
    | inr x =>
      have e : lenStep (some (⟨some .split, s, lst (Sum.inr x :: l) a b []⟩ : LCfg)) =
          some ⟨some .split, (true, true), lst l a (b + 1) []⟩ := split_inr s x l a b []
      have h1 : b + 1 + l.countP Sum.isRight =
          b + (Sum.inr x :: l : List (Bool ⊕ Bool)).countP Sum.isRight := by
        rw [List.countP_cons_of_pos (by rfl)]; omega
      have h2 : l.countP Sum.isLeft =
          (Sum.inr x :: l : List (Bool ⊕ Bool)).countP Sum.isLeft := by
        rw [List.countP_cons_of_neg (by simp)]
      rw [e, ih, h1, h2]

theorem cmpLoopT :
    ∀ (b c : ℕ) (s : Bool × Bool),
      lenStep^[b + 1] (some (⟨some .cmp, s, lst [] (b + c) b []⟩ : LCfg)) =
        some ⟨some .eraseA, (false, false), lst [] (c - 1) 0 []⟩ := by
  intro b
  induction b with
  | zero =>
    intro c s
    rw [Nat.zero_add c]
    exact cmp_b0 s c []
  | succ b ih =>
    intro c s
    rw [Function.iterate_succ_apply]
    have hbc : b + 1 + c = b + c + 1 := by omega
    have e : lenStep (some (⟨some .cmp, s, lst [] (b + 1 + c) (b + 1) []⟩ : LCfg)) =
        some ⟨some .cmp, (true, true), lst [] (b + c) b []⟩ := by
      rw [hbc]; exact cmp_ss s (b + c) b []
    rw [e, ih]

theorem cmpLoopF :
    ∀ (a d : ℕ) (s : Bool × Bool),
      lenStep^[a + 1] (some (⟨some .cmp, s, lst [] a (a + 1 + d) []⟩ : LCfg)) =
        some ⟨some .eraseB, (false, false), lst [] 0 d []⟩ := by
  intro a
  induction a with
  | zero =>
    intro d s
    have h : 0 + 1 + d = d + 1 := by omega
    rw [h]
    exact cmp_a0 s d []
  | succ a ih =>
    intro d s
    rw [Function.iterate_succ_apply]
    have had : a + 1 + 1 + d = a + 1 + d + 1 := by omega
    have e : lenStep (some (⟨some .cmp, s, lst [] (a + 1) (a + 1 + 1 + d) []⟩ : LCfg)) =
        some ⟨some .cmp, (true, true), lst [] a (a + 1 + d) []⟩ := by
      rw [had]; exact cmp_ss s a (a + 1 + d) []
    rw [e, ih]


theorem eraseALoop :
    ∀ (n : ℕ) (s : Bool × Bool),
      lenStep^[n + 1] (some (⟨some .eraseA, s, lst [] n 0 []⟩ : LCfg)) =
        some ⟨none, (false, false), lst [] 0 0 [true]⟩ := by
  intro n
  induction n with
  | zero => intro s; exact eraseA_0 s []
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply]
    have e : lenStep (some (⟨some .eraseA, s, lst [] (n + 1) 0 []⟩ : LCfg)) =
        some ⟨some .eraseA, (true, s.2), lst [] n 0 []⟩ := eraseA_s s n []
    rw [e, ih]

theorem eraseBLoop :
    ∀ (n : ℕ) (s : Bool × Bool),
      lenStep^[n + 1] (some (⟨some .eraseB, s, lst [] 0 n []⟩ : LCfg)) =
        some ⟨none, (false, false), lst [] 0 0 [false]⟩ := by
  intro n
  induction n with
  | zero => intro s; exact eraseB_0 s []
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply]
    have e : lenStep (some (⟨some .eraseB, s, lst [] 0 (n + 1) []⟩ : LCfg)) =
        some ⟨some .eraseB, (true, s.2), lst [] 0 n []⟩ := eraseB_s s n []
    rw [e, ih]

theorem len_run (l : List (Bool ⊕ Bool)) (a b : ℕ) (ha : l.countP Sum.isLeft = a)
    (hb : l.countP Sum.isRight = b) (hab : a + b ≤ l.length) :
    ∃ n, n ≤ 2 * l.length + 3 ∧
      lenStep^[n] (some (initList lenM l)) = some (haltList lenM [decide (b ≤ a)]) := by
  have hs := splitLoop l 0 0 (false, false)
  rw [Nat.zero_add, Nat.zero_add, ha, hb] at hs
  have key : ∀ n : ℕ,
      lenStep^[n] (some (⟨some .split, (false, false), lst l 0 0 []⟩ : LCfg)) =
        some (⟨none, (false, false), lst [] 0 0 [decide (b ≤ a)]⟩ : LCfg) →
      lenStep^[n] (some (initList lenM l)) = some (haltList lenM [decide (b ≤ a)]) := by
    intro n h
    refine (congrArg (fun c => lenStep^[n] (some c)) (initList_eq lenM l)).trans
      (Eq.trans ?_ (congrArg some (haltList_eq lenM [decide (b ≤ a)])).symm)
    show lenStep^[n]
      (some (⟨some .split, (false, false), Function.update (fun _ => []) (false, false) l⟩ :
        LCfg)) =
      some (⟨none, (false, false),
        Function.update (fun _ => []) (true, true) [decide (b ≤ a)]⟩ : LCfg)
    rw [← lst_start, ← lst_end]
    exact h
  by_cases h : b ≤ a
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨(c - 1 + 1) + ((b + 1) + (l.length + 1)), by omega, key _ ?_⟩
    have hd : decide (b ≤ b + c) = true := by simp
    rw [Function.iterate_add_apply _ (c - 1 + 1) _, Function.iterate_add_apply _ (b + 1) _, hs,
      cmpLoopT, eraseALoop, hd]
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
    refine ⟨(d + 1) + ((a + 1) + (l.length + 1)), by omega, key _ ?_⟩
    have hd : decide (a + 1 + d ≤ a) = false := decide_eq_false h
    rw [Function.iterate_add_apply _ (d + 1) _, Function.iterate_add_apply _ (a + 1) _, hs,
      cmpLoopF, eraseBLoop, hd]

theorem countP_isLeft_encodePair (p : List Bool × List Bool) :
    (PEqualNP.Library.encodePair p).countP Sum.isLeft = p.1.length := by
  have h1 : ∀ l : List Bool, (l.map Sum.inl : List (Bool ⊕ Bool)).countP Sum.isLeft =
      l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_pos (by rfl), ih, List.length_cons]
  have h2 : ∀ l : List Bool, (l.map Sum.inr : List (Bool ⊕ Bool)).countP Sum.isLeft = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_neg (by simp), ih]
  unfold PEqualNP.Library.encodePair
  rw [List.countP_append, h1, h2, Nat.add_zero]

theorem countP_isRight_encodePair (p : List Bool × List Bool) :
    (PEqualNP.Library.encodePair p).countP Sum.isRight = p.2.length := by
  have h1 : ∀ l : List Bool, (l.map Sum.inr : List (Bool ⊕ Bool)).countP Sum.isRight =
      l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_pos (by rfl), ih, List.length_cons]
  have h2 : ∀ l : List Bool, (l.map Sum.inl : List (Bool ⊕ Bool)).countP Sum.isRight = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_neg (by simp), ih]
  unfold PEqualNP.Library.encodePair
  rw [List.countP_append, h1, h2, Nat.zero_add]

theorem lenLE_run (p : List Bool × List Bool) :
    ∃ n, n ≤ 2 * (PEqualNP.Library.encodePair p).length + 3 ∧
      lenStep^[n] (some (initList lenM (PEqualNP.Library.encodePair p))) =
        some (haltList lenM [decide (p.2.length ≤ p.1.length)]) :=
  len_run (PEqualNP.Library.encodePair p) p.1.length p.2.length
    (countP_isLeft_encodePair p) (countP_isRight_encodePair p)
    (by simp [PEqualNP.Library.encodePair])

/-- Whether the second component of a pair is no longer than the first is decidable in at most
`2 * n + 3` steps. -/
theorem lenLE_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      Computability.encodeBool
      (fun p : List Bool × List Bool => decide (p.2.length ≤ p.1.length))) :=
  ⟨{
    tm := lenM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p =>
      { steps := Classical.choose (lenLE_run p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have hout : [decide (p.2.length ≤ p.1.length)] =
              List.map (Equiv.refl Bool).invFun
                (Computability.encodeBool (decide (p.2.length ≤ p.1.length))) := by
            rw [hm]
            rfl
          exact (congrArg (fun x => lenStep^[Classical.choose (lenLE_run p)]
            (some (initList lenM x))) (hm _ (PEqualNP.Library.encodePair p))).trans
            ((Classical.choose_spec (lenLE_run p)).2.trans
              (congrArg (fun x => some (haltList lenM x)) hout))
        steps_le_m := by
          have h := (Classical.choose_spec (lenLE_run p)).1
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          exact h } }⟩

end SP271.Machines.LenCmp

-- ===== module Reverse =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/Reverse.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# A machine that reverses its input

Helper module (proofs only, no statement may use it).

Two stacks of bits, the input (`false`) and the output (`true`), and one label. The single
labelled statement pops the input; if a symbol was there it pushes it on the output and loops,
otherwise it halts. The input stack has the first symbol on top, so the output stack ends with
the last symbol on top: the reversal. On an input of length `n` it halts after `n + 1` steps.
The internal state holds the symbol in transit and is `none` between steps.
-/

namespace SP271.Machines.Rev

open Turing

/-- The program: move one symbol from the input to the output, or halt. -/
def prog : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | () =>
    .pop false (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push true (fun s => s.getD false) (.load (fun _ => none) (.goto fun _ => ())))
        .halt)

/-- The machine. -/
def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := prog

/-- Configurations of the machine. -/
abbrev RCfg : Type := TM2.Cfg (fun _ : Bool => Bool) Unit (Option Bool)

/-- The two stacks: input `l`, output `u`. -/
def st (l u : List Bool) : Bool → List Bool := fun k => cond k u l

theorem st_start (l : List Bool) :
    st l [] = Function.update (fun _ => ([] : List Bool)) false l := by
  funext k; cases k <;> simp [st]

theorem st_end (u : List Bool) :
    st [] u = Function.update (fun _ => ([] : List Bool)) true u := by
  funext k; cases k <;> simp [st]

theorem step_cons (x : Bool) (l u : List Bool) :
    TM2.step prog (⟨some (), none, st (x :: l) u⟩ : RCfg) =
      some ⟨some (), none, st l (x :: u)⟩ := by
  simp only [TM2.step, prog, TM2.stepAux]
  simp only [st, Bool.cond_false, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
    Option.getD_some, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> simp [st]

theorem step_nil (u : List Bool) :
    TM2.step prog (⟨some (), none, st [] u⟩ : RCfg) = some ⟨none, none, st [] u⟩ := by
  simp only [TM2.step, prog, TM2.stepAux]
  simp only [st, Bool.cond_false, List.head?_nil, List.tail_nil, Option.isSome_none,
    Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> simp [st]

theorem loop : ∀ (l u : List Bool),
    (flip bind (TM2.step prog))^[l.length + 1] (some (⟨some (), none, st l u⟩ : RCfg)) =
      some ⟨none, none, st [] (l.reverse ++ u)⟩ := by
  intro l
  induction l with
  | nil => intro u; exact step_nil u
  | cons x l ih =>
    intro u
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step prog) (some (⟨some (), none, st (x :: l) u⟩ : RCfg)) =
        some ⟨some (), none, st l (x :: u)⟩ := step_cons x l u
    rw [e, ih]
    simp

theorem run (l : List Bool) :
    (flip bind (TM2.step prog))^[l.length + 1] (some (initList tm l)) =
      some (haltList tm l.reverse) := by
  refine (congrArg (fun c => (flip bind (TM2.step prog))^[l.length + 1] (some c))
    (initList_eq tm l)).trans (Eq.trans ?_ (congrArg some (haltList_eq tm l.reverse)).symm)
  show (flip bind (TM2.step prog))^[l.length + 1]
    (some (⟨some (), none, Function.update (fun _ => []) false l⟩ : RCfg)) =
    some (⟨none, none, Function.update (fun _ => []) true l.reverse⟩ : RCfg)
  rw [← st_start, loop, ← st_end]
  simp

/-- Reversal of binary strings is computable in `n + 1` steps. -/
noncomputable def reverseComputable :
    TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => x.reverse) where
  tm := tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := a.length + 1
      evals_in_steps := by
        have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
        exact (congrArg (fun l => (flip bind (TM2.step prog))^[a.length + 1]
          (some (initList tm l))) (hm a)).trans
          ((run a).trans (congrArg (fun l => some (haltList tm l)) (hm a.reverse).symm))
      steps_le_m := by simp }

end SP271.Machines.Rev

-- ===== module ConstList =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/ConstList.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# A machine that erases its input and writes a fixed string

Helper module (proofs only, no statement may use it). One stack of bits, used for both input and
output. The single labelled statement pops one symbol; if there was one it loops, otherwise it
pushes the whole fixed string (last symbol first) and halts. On an input of length `n` it halts
after `n + 1` steps.
-/

namespace SP271.Machines

open Turing

/-- Push the symbols of a list one after the other, then halt. -/
def pushList : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _ => a) (pushList l)

/-- The program: erase the input, then write `l`. -/
def constListProg (l : List Bool) : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit Bool :=
  fun _ => .pop () (fun _ o => o.isSome)
    (.branch (fun s => s)
      (.load (fun _ => false) (.goto fun _ => ()))
      (pushList l.reverse))

/-- The machine. -/
def constList (l : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := constListProg l

/-- Configurations of the machine. -/
abbrev CLCfg : Type := TM2.Cfg (fun _ : Unit => Bool) Unit Bool


theorem update_unit (S T : List Bool) :
    Function.update (fun _ : Unit => S) () T = fun _ => T := by
  funext k
  simp

theorem pushList_stepAux (l : List Bool) (v : Bool) (S : List Bool) :
    TM2.stepAux (pushList l) v (fun _ : Unit => S) =
      (⟨none, v, fun _ => l.reverse ++ S⟩ : CLCfg) := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [pushList, TM2.stepAux]
    rw [update_unit, ih]
    simp

theorem constList_cons (l : List Bool) (x : Bool) (a : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => x :: a⟩ : CLCfg) =
      some ⟨some (), false, fun _ => a⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp

theorem constList_nil (l : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => []⟩ : CLCfg) =
      some ⟨none, false, fun _ => l⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
  rw [pushList_stepAux]
  simp

theorem constList_loop (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (⟨some (), false, fun _ => a⟩ : CLCfg)) =
      some ⟨none, false, fun _ => l⟩ := by
  induction a with
  | nil => exact constList_nil l
  | cons x a ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (constListProg l))
        (some (⟨some (), false, fun _ => x :: a⟩ : CLCfg)) =
        some ⟨some (), false, fun _ => a⟩ := constList_cons l x a
    rw [e, ih]

theorem constList_run (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (initList (constList l) a)) = some (haltList (constList l) l) := by
  refine (congrArg (fun c => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some c)) (initList_eq (constList l) a)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (constList l) l)).symm)
  show (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some (⟨some (), false, Function.update (fun _ => []) () a⟩ : CLCfg)) =
    some (⟨none, false, Function.update (fun _ => []) () l⟩ : CLCfg)
  rw [update_unit, update_unit]
  exact constList_loop l a

/-- The constant function to a fixed binary string is computable in `n + 1` steps. -/
theorem constList_polyTime (l : List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun _ : List Bool => l)) :=
  ⟨{
    tm := constList l
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun a =>
      { steps := a.length + 1
        evals_in_steps := by
          have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
          exact (congrArg (fun x => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
            (some (initList (constList l) x))) (hm a)).trans
            ((constList_run l a).trans
              (congrArg (fun x => some (haltList (constList l) x)) (hm l).symm))
        steps_le_m := by simp } }⟩

end SP271.Machines

-- ===== module PT =====

/-!
# Polynomial-time string functions: a small algebra

`PT f` says that `f : List Bool → List Bool` is computable in polynomial time in the sense of
`PEqualNP.Library.ComputableInPolyTime` (strings encoded as themselves). Pairs of strings are coded as
strings by `pr`, so that every construction stays inside one type. The closure lemmas (`PT.comp`, `PT.pair`,
`PT.fst`, `PT.snd`, `PT.ite`, `PT.iter`, `PT.of_fst`) let a decision procedure be written as an ordinary
function and shown polynomial-time without touching a machine.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

/-- Polynomial-time computable string functions. -/
def PT (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f

/-- The pair code: each bit of `x` preceded by `true`, then `false`, then `y` as it is. -/
def pr (x y : List Bool) : List Bool := x.flatMap (fun b => [true, b]) ++ false :: y

/-- First component of a coded pair (total). -/
def fstS : List Bool → List Bool
  | true :: b :: l => b :: fstS l
  | _ => []

/-- Second component of a coded pair (total). -/
def sndS : List Bool → List Bool
  | true :: _ :: l => sndS l
  | false :: l => l
  | _ => []

@[simp] theorem fstS_pr (x y : List Bool) : fstS (pr x y) = x := by
  induction x with
  | nil => simp [pr, fstS]
  | cons b x ih => simpa [pr, fstS] using ih

@[simp] theorem sndS_pr (x y : List Bool) : sndS (pr x y) = y := by
  induction x with
  | nil => simp [pr, sndS]
  | cons b x ih => simpa [pr, sndS] using ih

theorem pr_length (x y : List Bool) : (pr x y).length = 2 * x.length + 1 + y.length := by
  induction x with
  | nil => simp [pr]; omega
  | cons b x ih => simp [pr] at ih ⊢; omega

theorem fstS_length (z : List Bool) : 2 * (fstS z).length ≤ z.length := by
  induction z using fstS.induct with
  | case1 b l ih => simp [fstS]; omega
  | case2 z h => rw [fstS]; · simp
                 · exact h

theorem sndS_length (z : List Bool) : (sndS z).length ≤ z.length := by
  induction z using sndS.induct with
  | case1 b l ih => simp [sndS]; omega
  | case2 l => simp [sndS]
  | case3 z h1 h2 => rw [sndS]; · simp
                     · exact h1
                     · exact h2

/-! ## The two bridges between `pr` and `encodePair` -/

inductive UQ : Type
  | mark | bit | rest
  deriving DecidableEq

instance : Fintype UQ := Fintype.ofList [.mark, .bit, .rest] (fun x => by cases x <;> simp)

def uδ : UQ → Bool → UQ × Option (Bool ⊕ Bool)
  | .mark, true => (.bit, none)
  | .mark, false => (.rest, none)
  | .bit, b => (.mark, some (Sum.inl b))
  | .rest, b => (.rest, some (Sum.inr b))

theorem u_rest (l : List Bool) :
    fstRun uδ (fun _ => none) UQ.rest l = l.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, uδ, ih]

theorem u_mark (z : List Bool) :
    fstRun uδ (fun _ => none) UQ.mark z = encodePair (fstS z, sndS z) := by
  induction z using fstS.induct with
  | case1 b l ih =>
    simp only [fstRun, uδ, fstS, sndS, encodePair, List.map_cons, Option.toList] at ih ⊢
    simpa using ih
  | case2 z h =>
    match z, h with
    | [], _ => rfl
    | [true], _ => rfl
    | false :: l, _ => simp [fstRun, uδ, u_rest, fstS, sndS, encodePair]
    | true :: b :: l, h => exact absurd rfl (h b l)

/-- Unpairing: from the string code to the two-letter pair encoding. -/
theorem cpt_unpair :
    ComputableInPolyTime (fun x : List Bool => x) encodePair
      (fun z : List Bool => (fstS z, sndS z)) :=
  fst_polyTime _ _ _ uδ (fun _ => none) UQ.mark (fun z => (u_mark z).symm)

def pδ : Bool → (Bool ⊕ Bool) → Bool × Option Bool × Option Bool
  | false, Sum.inl b => (false, some true, some b)
  | false, Sum.inr b => (true, some false, some b)
  | true, Sum.inl b => (true, some b, none)
  | true, Sum.inr b => (true, some b, none)

def pfin : Bool → Option Bool
  | false => some false
  | true => none

theorem p_true (y : List Bool) : fstRun2 pδ pfin true (y.map Sum.inr) = y := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [fstRun2, pδ, ih]


theorem p_false (x y : List Bool) :
    fstRun2 pδ pfin false (encodePair (x, y)) = pr x y := by
  induction x with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => simp [encodePair, fstRun2, pδ, p_true, pr]
  | cons b x ih =>
    simp only [encodePair, List.map_cons, List.cons_append, fstRun2, pδ, pr, List.flatMap_cons] at ih ⊢
    simpa using ih

/-- Pairing: from the two-letter pair encoding to the string code. -/
theorem cpt_mkpair :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pr p.1 p.2) :=
  fst2_polyTime _ _ _ pδ pfin false (fun p => (p_false p.1 p.2).symm)

/-! ## Closure lemmas -/

theorem PT.comp {f g : List Bool → List Bool} (hg : PT g) (hf : PT f) : PT (fun z => g (f z)) :=
  cpt_comp hf hg

theorem PT.id : PT (fun z => z) := cpt_id

theorem PT.const (l : List Bool) : PT (fun _ => l) := constList_polyTime l

theorem PT.reverse : PT (fun z => z.reverse) := ⟨Rev.reverseComputable⟩

theorem PT.congr {f g : List Bool → List Bool} (hf : PT f) (h : ∀ z, f z = g z) : PT g := by
  have : f = g := funext h
  rwa [← this]

theorem PT.pair {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => pr (f z) (g z)) :=
  cpt_comp (cpt_pair hf hg) cpt_mkpair

theorem PT.fst : PT fstS :=
  show PT (fun z => (fstS z, sndS z).1) from cpt_comp cpt_unpair cpt_fst

theorem PT.snd : PT sndS :=
  show PT (fun z => (fstS z, sndS z).2) from cpt_comp cpt_unpair cpt_snd

/-- A function of a pair, polynomial-time on the two-letter encoding, read on the string code. -/
theorem PT.of_pair {H : List Bool × List Bool → List Bool}
    (h : ComputableInPolyTime encodePair (fun x : List Bool => x) H) :
    PT (fun z => H (fstS z, sndS z)) :=
  cpt_comp cpt_unpair h

/-- A function of two polynomial-time arguments. -/
theorem PT.of_pair₂ {H : List Bool × List Bool → List Bool}
    (h : ComputableInPolyTime encodePair (fun x : List Bool => x) H)
    {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) : PT (fun z => H (f z, g z)) :=
  cpt_comp (cpt_pair hf hg) h

theorem PT.append {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => f z ++ g z) :=
  PT.of_pair₂ cpt_append hf hg

/-- A Boolean answer as a one-letter string. -/
theorem cpt_of_bool {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun x : List Bool => x) (fun a => [f a]) := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

/-- A finite-state transducer on bits. -/
theorem PT.of_fst {Q : Type} [Fintype Q] (δ : Q → Bool → Q × Option Bool) (fin : Q → Option Bool)
    (q₀ : Q) : PT (fun z => fstRun δ fin q₀ z) :=
  fst_polyTime _ _ _ δ fin q₀ (fun _ => rfl)

/-- A finite-state transducer on bits writing up to two bits per step. -/
theorem PT.of_fst2 {Q : Type} [Fintype Q] (δ : Q → Bool → Q × Option Bool × Option Bool)
    (fin : Q → Option Bool) (q₀ : Q) : PT (fun z => fstRun2 δ fin q₀ z) :=
  fst2_polyTime _ _ _ δ fin q₀ (fun _ => rfl)

/-- Bounded iteration: `g` applied `|sndS z|` times to `fstS z`, when `g` lengthens its argument by at most a
measure that `g` does not increase and that is at most linear in the length. -/
theorem PT.iter {g : List Bool → List Bool} (hg : PT g) (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y, m (g y) ≤ m y) (hlen : ∀ y, (g y).length ≤ y.length + m y)
    (ha : ∀ y, m y ≤ a * y.length + a) :
    PT (fun z => g^[(sndS z).length] (fstS z)) := by
  obtain ⟨c⟩ := hg
  exact PT.of_pair (H := fun p => g^[p.2.length] p.1)
    (Iter.iter_polyTime_measure g c m a hm hlen ha)

/-- Iteration of a function that never lengthens its argument. -/
theorem PT.iter_le {g : List Bool → List Bool} (hg : PT g) (hlen : ∀ y, (g y).length ≤ y.length) :
    PT (fun z => g^[(sndS z).length] (fstS z)) :=
  PT.iter hg (fun _ => 0) 0 (fun _ => le_rfl) (fun y => by simpa using hlen y) (fun _ => by simp)

/-- Iteration with polynomial-time start value and counter. -/
theorem PT.iter₂ {g s u : List Bool → List Bool} (hg : PT g) (hlen : ∀ y, (g y).length ≤ y.length)
    (hs : PT s) (hu : PT u) : PT (fun z => g^[(u z).length] (s z)) :=
  ((PT.iter_le hg hlen).comp (PT.pair hs hu)).congr (fun z => by simp)

end SP271


-- ===== module Bits =====

/-!
# Basic polynomial-time string functions

Head, tail, emptiness, bitwise maps, a fixed-width binary counter (least significant bit first) with
increment, zero test and saturating decrement, length comparison, unary products, and the conditional `PT.ite`.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

theorem fst_decomp (z : List Bool) : 2 * (fstS z).length + (sndS z).length ≤ z.length := by
  induction z using fstS.induct with
  | case1 b l ih => simp [fstS, sndS]; omega
  | case2 z h =>
    match z, h with
    | [], _ => simp [fstS, sndS]
    | [true], _ => simp [fstS, sndS]
    | false :: l, _ => simp [fstS, sndS]
    | true :: b :: l, h => exact absurd rfl (h b l)

/-- Iteration of a function that lengthens its argument by at most a constant. -/
theorem PT.iter_const {g s u : List Bool → List Bool} (hg : PT g) (C : ℕ)
    (hlen : ∀ y, (g y).length ≤ y.length + C) (hs : PT s) (hu : PT u) :
    PT (fun z => g^[(u z).length] (s z)) :=
  ((PT.iter hg (fun _ => C) C (fun _ => le_rfl) hlen (fun y => Nat.le_add_left _ _)).comp
    (PT.pair hs hu)).congr (fun z => by simp)

/-! ## One-state and two-state maps -/

/-- Bitwise map. -/
theorem PT.map (φ : Bool → Bool) : PT (fun z => z.map φ) := by
  refine (PT.of_fst (Q := Unit) (fun _ b => ((), some (φ b))) (fun _ => none) ()).congr ?_
  intro z
  induction z with
  | nil => rfl
  | cons b z ih => simp [fstRun, ih]

theorem PT.tail : PT List.tail := by
  refine (PT.of_fst (Q := Bool) (fun q b => (true, if q then some b else none)) (fun _ => none)
    false).congr ?_
  have h : ∀ l : List Bool, fstRun (fun (q : Bool) (b : Bool) => (true, if q then some b else none))
      (fun _ => none) true l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  cases z with
  | nil => rfl
  | cons b z => simp [fstRun, h]

/-- First bit (`false` for the empty string), as a one-bit string. -/
theorem PT.head : PT (fun z => [z.headD false]) := by
  refine (PT.of_fst (Q := Option Bool) (fun q b => (some (q.getD b), none))
    (fun q => some (q.getD false)) none).congr ?_
  have h : ∀ (a : Bool) (l : List Bool), fstRun (fun (q : Option Bool) (b : Bool) =>
      (some (q.getD b), (none : Option Bool))) (fun q => some (q.getD false)) (some a) l = [a] := by
    intro a l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  cases z with
  | nil => rfl
  | cons b z => simp [fstRun, h]

/-- Emptiness test. -/
theorem PT.isEmpty : PT (fun z => [z.isEmpty]) := by
  refine (PT.of_fst (Q := Bool) (fun _ _ => (false, none)) (fun q => some q) true).congr ?_
  have h : ∀ l : List Bool, fstRun (fun (_ : Bool) (_ : Bool) => (false, (none : Option Bool)))
      (fun q => some q) false l = [false] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  cases z with
  | nil => rfl
  | cons b z => simp [fstRun, h]

/-! ## Conditional -/

/-- `maskS [b, u...]`: `u` if `b`, else empty. -/
def maskS : List Bool → List Bool
  | true :: u => u
  | _ => []

theorem PT.mask : PT maskS := by
  refine (PT.of_fst (Q := Option Bool) (fun q b => match q with
      | none => (some b, none)
      | some true => (some true, some b)
      | some false => (some false, none)) (fun _ => none) none).congr ?_
  have ht : ∀ l : List Bool, fstRun (fun (q : Option Bool) (b : Bool) => match q with
      | none => (some b, (none : Option Bool))
      | some true => (some true, some b)
      | some false => (some false, none)) (fun _ => none) (some true) l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  have hf : ∀ l : List Bool, fstRun (fun (q : Option Bool) (b : Bool) => match q with
      | none => (some b, (none : Option Bool))
      | some true => (some true, some b)
      | some false => (some false, none)) (fun _ => none) (some false) l = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  match z with
  | [] => rfl
  | true :: u => simp [fstRun, ht, maskS]
  | false :: u => simp [fstRun, hf, maskS]

/-- Conditional: both branches are computed, one is kept. -/
theorem PT.ite {b : List Bool → Bool} {f g : List Bool → List Bool} (hb : PT (fun z => [b z]))
    (hf : PT f) (hg : PT g) : PT (fun z => if b z = true then f z else g z) := by
  have h1 : PT (fun z => maskS ([b z] ++ f z)) := PT.mask.comp (PT.append hb hf)
  have h2 : PT (fun z => maskS ([b z].map (fun x => !x) ++ g z)) :=
    PT.mask.comp (PT.append ((PT.map (fun x => !x)).comp hb) hg)
  refine (PT.append h1 h2).congr ?_
  intro z
  cases hbz : b z <;> simp [maskS]

/-- Conjunction of two one-bit answers. -/
theorem PT.and {b c : List Bool → Bool} (hb : PT (fun z => [b z])) (hc : PT (fun z => [c z])) :
    PT (fun z => [b z && c z]) :=
  (PT.ite hb hc (PT.const [false])).congr (fun z => by cases b z <;> simp)

theorem PT.not {b : List Bool → Bool} (hb : PT (fun z => [b z])) : PT (fun z => [!b z]) :=
  ((PT.map (fun x => !x)).comp hb).congr (fun z => by simp)

/-! ## Fixed-width binary counter, least significant bit first -/

/-- The number written by a bit string, least significant bit first. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * val l

/-- Increment modulo `2 ^ length`. -/
def incS : List Bool → List Bool
  | [] => []
  | false :: l => true :: l
  | true :: l => false :: incS l

/-- All bits are `false`. -/
def isZeroS (l : List Bool) : Bool := l.all (fun b => !b)

/-- Decrement, `0` staying `0`. -/
def decS : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => if isZeroS l then false :: l else true :: decS l

@[simp] theorem incS_length (l : List Bool) : (incS l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [incS, ih]

@[simp] theorem decS_length (l : List Bool) : (decS l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · by_cases h : isZeroS l = true <;> simp [decS, h, ih]
    · simp [decS]


theorem val_lt (l : List Bool) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons b l ih => cases b <;> simp [val, pow_succ] <;> omega

theorem isZeroS_iff (l : List Bool) : isZeroS l = true ↔ val l = 0 := by
  induction l with
  | nil => simp [isZeroS, val]
  | cons b l ih =>
    cases b
    · simp only [isZeroS, List.all_cons, Bool.not_false, Bool.true_and, val] at ih ⊢
      rw [ih]; simp
    · simp [isZeroS, val]

theorem val_incS (l : List Bool) : val (incS l) = (val l + 1) % 2 ^ l.length := by
  induction l with
  | nil => simp [incS, val]
  | cons b l ih =>
    have hl := val_lt l
    cases b
    · simp only [incS, val, List.length_cons, pow_succ]
      rw [Nat.mod_eq_of_lt (by simp; omega)]
      simp; omega
    · simp only [incS, val, List.length_cons, pow_succ, ih]
      have h2 : (1 + 2 * val l + 1) = 2 * (val l + 1) := by ring
      simp only [Bool.false_eq_true, if_false, if_true, zero_add]
      rw [h2, Nat.mul_comm (2 ^ l.length) 2, Nat.mul_mod_mul_left]

theorem val_decS (l : List Bool) : val (decS l) = val l - 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · by_cases h : isZeroS l = true
      · have := (isZeroS_iff l).mp h
        simp [decS, h, val, this]
      · have h0 : val l ≠ 0 := fun h' => h ((isZeroS_iff l).mpr h')
        rw [decS, if_neg h]
        simp only [val, ih]
        simp; omega
    · simp [decS, val]

theorem PT.incS : PT SP271.incS := by
  refine (PT.of_fst (Q := Bool) (fun q b => if q then (b, some (!b)) else (false, some b))
    (fun _ => none) true).congr ?_
  have hf : ∀ l : List Bool, fstRun (fun (q : Bool) (b : Bool) =>
      if q then (b, some (!b)) else (false, some b)) (fun _ => none) false l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [fstRun, ih]
  intro z
  induction z with
  | nil => rfl
  | cons b z ih => cases b <;> simp [fstRun, hf, SP271.incS] <;> simpa using ih

theorem PT.isZeroS : PT (fun z => [SP271.isZeroS z]) := by
  refine (PT.of_fst (Q := Bool) (fun q b => (q && !b, none)) (fun q => some q) true).congr ?_
  have h : ∀ (q : Bool) (l : List Bool), fstRun (fun (q : Bool) (b : Bool) =>
      (q && !b, (none : Option Bool))) (fun q => some q) q l = [q && SP271.isZeroS l] := by
    intro q l
    induction l generalizing q with
    | nil => simp [fstRun, SP271.isZeroS]
    | cons b l ih => simp [fstRun, ih, SP271.isZeroS, Bool.and_assoc]
  intro z
  simpa using h true z

/-- Decrement of a nonzero counter by a transducer: borrow until the first `true`. -/
def decRaw : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: decRaw l

theorem decS_eq (l : List Bool) : decS l = if isZeroS l = true then l else decRaw l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · by_cases h : isZeroS l = true
      · simp [decS, h, isZeroS] at *
        simp [h]
      · have h' : isZeroS (false :: l) = isZeroS l := by simp [isZeroS]
        rw [h', if_neg h]
        simp only [decS, h, decRaw]
        rw [ih, if_neg h]
        simp
    · simp [decS, decRaw, isZeroS]

theorem PT.decS : PT SP271.decS := by
  have hraw : PT decRaw := by
    refine (PT.of_fst (Q := Bool) (fun q b => if q then (!b, some (!b)) else (false, some b))
      (fun _ => none) true).congr ?_
    have hf : ∀ l : List Bool, fstRun (fun (q : Bool) (b : Bool) =>
        if q then (!b, some (!b)) else (false, some b)) (fun _ => none) false l = l := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [fstRun, ih]
    intro z
    induction z with
    | nil => rfl
    | cons b z ih => cases b <;> simp [fstRun, hf, decRaw] <;> simpa using ih
  exact (PT.ite PT.isZeroS PT.id hraw).congr (fun z => (decS_eq z).symm)

/-! ## Lengths -/

/-- Length comparison of two polynomial-time strings. -/
theorem PT.lenLE {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => [decide ((g z).length ≤ (f z).length)]) :=
  PT.of_pair₂ (H := fun p => [decide (p.2.length ≤ p.1.length)]) (cpt_of_bool LenCmp.lenLE_polyTime) hf hg

/-- Unary product of two lengths. -/
theorem PT.mul {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => List.replicate ((f z).length * (g z).length) true) :=
  PT.of_pair₂ (H := fun p => List.replicate (p.1.length * p.2.length) true) mul_polyTime hf hg

/-- Unary power of a length, for a fixed exponent. -/
theorem PT.pow {f : List Bool → List Bool} (hf : PT f) (k : ℕ) :
    PT (fun z => List.replicate ((f z).length ^ k) true) := by
  induction k with
  | zero => simpa using PT.const [true]
  | succ k ih => exact (PT.mul ih hf).congr (fun z => by simp [pow_succ])

end SP271


-- ===== module Split =====

/-!
# Splitting a string at a power of two, with a binary counter

`splitPow m w` walks along `w` with an `m`-bit counter and stops when the counter wraps, that is after
`2 ^ m` bits. It reports whether the wrap was reached, the rest of `w`, and the bits passed (reversed).
No unary copy of `2 ^ m` is ever written, so the function is polynomial-time in `|w|` whatever `m` is.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

/-- The loop, recursively: counter `y`, remaining input, bits passed so far (reversed). -/
def sp : List Bool → List Bool → List Bool → Bool × List Bool × List Bool
  | _, [], A => (false, [], A)
  | y, b :: W, A => if isZeroS (incS y) = true then (true, W, b :: A) else sp (incS y) W (b :: A)

/-- One step of the loop on the string code `pr [done] (pr y (pr W A))`. -/
def step1 (z : List Bool) : List Bool :=
  if (fstS z).headD false = true then z
  else if (fstS (sndS (sndS z))).isEmpty = true then z
  else pr [isZeroS (incS (fstS (sndS z)))] (pr (incS (fstS (sndS z)))
    (pr (fstS (sndS (sndS z))).tail
      ([(fstS (sndS (sndS z))).headD false] ++ sndS (sndS (sndS z)))))

theorem PT.step1 : PT SP271.step1 := by
  have hy : PT (fun z => fstS (sndS z)) := PT.fst.comp PT.snd
  have hW : PT (fun z => fstS (sndS (sndS z))) := PT.fst.comp (PT.snd.comp PT.snd)
  have hA : PT (fun z => sndS (sndS (sndS z))) := PT.snd.comp (PT.snd.comp PT.snd)
  have h1 : PT (fun z => [(fstS z).headD false]) := PT.head.comp PT.fst
  have h2 : PT (fun z => [(fstS (sndS (sndS z))).isEmpty]) := PT.isEmpty.comp hW
  have h3 : PT (fun z => [SP271.isZeroS (SP271.incS (fstS (sndS z)))]) :=
    PT.isZeroS.comp (PT.incS.comp hy)
  have h4 : PT (fun z => [(fstS (sndS (sndS z))).headD false]) := PT.head.comp hW
  exact PT.ite h1 PT.id (PT.ite h2 PT.id (PT.pair h3 (PT.pair (PT.incS.comp hy)
    (PT.pair (PT.tail.comp hW) (PT.append h4 hA)))))

theorem step1_length (z : List Bool) : (step1 z).length ≤ z.length + 4 := by
  unfold step1
  split_ifs with h1 h2
  · omega
  · omega
  · have d1 := fst_decomp z
    have d2 := fst_decomp (sndS z)
    have d3 := fst_decomp (sndS (sndS z))
    have hne : (fstS (sndS (sndS z))).length ≠ 0 := by
      intro h0
      exact h2 (by simpa using List.length_eq_zero_iff.mp h0)
    simp only [pr_length, List.length_cons, List.length_nil, List.length_append, incS_length,
      List.length_tail]
    omega

theorem step1_done (y W A : List Bool) :
    step1 (pr [true] (pr y (pr W A))) = pr [true] (pr y (pr W A)) := by
  simp [step1]

theorem step1_nil (d : Bool) (y A : List Bool) :
    step1 (pr [d] (pr y (pr [] A))) = pr [d] (pr y (pr [] A)) := by
  simp [step1]

theorem step1_cons (y W A : List Bool) (b : Bool) :
    step1 (pr [false] (pr y (pr (b :: W) A))) =
      pr [isZeroS (incS y)] (pr (incS y) (pr W (b :: A))) := by
  simp [step1]

/-- The iterated step computes `sp`. -/
theorem step1_iter : ∀ (W y A : List Bool) (k : ℕ), W.length ≤ k →
    ∃ y', step1^[k] (pr [false] (pr y (pr W A))) =
      pr [(sp y W A).1] (pr y' (pr (sp y W A).2.1 (sp y W A).2.2))
  | [], y, A, k, _ => ⟨y, by
      rw [Function.iterate_fixed (step1_nil false y A)]; rfl⟩
  | b :: W, y, A, 0, h => by simp at h
  | b :: W, y, A, k + 1, h => by
      rw [Function.iterate_succ_apply, step1_cons]
      by_cases hz : isZeroS (incS y) = true
      · refine ⟨incS y, ?_⟩
        rw [hz, Function.iterate_fixed (step1_done _ _ _)]
        simp [sp, hz]
      · obtain ⟨y', hy'⟩ := step1_iter W (incS y) (b :: A) k (by simpa using h)
        refine ⟨y', ?_⟩
        have hz' : isZeroS (incS y) = false := by simpa using hz
        rw [hz', hy']
        simp [sp, hz']

/-- What `sp` returns: with `r = 2 ^ |y| - val y` steps to the wrap. -/
theorem sp_spec : ∀ (W y A : List Bool),
    (2 ^ y.length - val y ≤ W.length →
      sp y W A = (true, W.drop (2 ^ y.length - val y), (W.take (2 ^ y.length - val y)).reverse ++ A)) ∧
    (W.length < 2 ^ y.length - val y → sp y W A = (false, [], W.reverse ++ A))
  | [], y, A => by
      have := val_lt y
      constructor
      · intro h; simp at h; omega
      · intro _; simp [sp]
  | b :: W, y, A => by
      have hlt := val_lt y
      have hv := val_incS y
      obtain ⟨ih1, ih2⟩ := sp_spec W (incS y) (b :: A)
      rw [incS_length] at ih1 ih2
      by_cases hz : isZeroS (incS y) = true
      · have h0 := (isZeroS_iff _).mp hz
        rw [h0] at hv
        have hr : 2 ^ y.length - val y = 1 := by
          by_contra hne
          have : val y + 1 < 2 ^ y.length := by omega
          rw [Nat.mod_eq_of_lt this] at hv
          omega
        constructor
        · intro _; simp [sp, hz, hr]
        · intro h; simp at h; omega
      · have h0 : val (incS y) ≠ 0 := fun h' => hz ((isZeroS_iff _).mpr h')
        have hne : val y + 1 < 2 ^ y.length := by
          by_contra hge
          have : val y + 1 = 2 ^ y.length := by omega
          rw [this, Nat.mod_self] at hv
          exact h0 hv
        rw [Nat.mod_eq_of_lt hne] at hv
        have hr : 2 ^ y.length - val y = (2 ^ y.length - val (incS y)) + 1 := by omega
        constructor
        · intro h
          have h' : 2 ^ y.length - val (incS y) ≤ W.length := by simp at h; omega
          rw [sp, if_neg hz, ih1 h', hr]
          simp
        · intro h
          have h' : W.length < 2 ^ y.length - val (incS y) := by simp at h; omega
          rw [sp, if_neg hz, ih2 h']
          simp


theorem val_replicate_false (m : ℕ) : val (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, val, ih]

/-- Split at `2 ^ m`: `(reached, rest, passed reversed)`. -/
def splitPow (m : ℕ) (w : List Bool) : Bool × List Bool × List Bool :=
  sp (List.replicate m false) w []

theorem splitPow_ge (m : ℕ) (w : List Bool) (h : 2 ^ m ≤ w.length) :
    splitPow m w = (true, w.drop (2 ^ m), (w.take (2 ^ m)).reverse) := by
  have := (sp_spec w (List.replicate m false) []).1
  simp only [List.length_replicate, val_replicate_false, Nat.sub_zero, List.append_nil] at this
  exact this h

theorem splitPow_lt (m : ℕ) (w : List Bool) (h : w.length < 2 ^ m) :
    splitPow m w = (false, [], w.reverse) := by
  have := (sp_spec w (List.replicate m false) []).2
  simp only [List.length_replicate, val_replicate_false, Nat.sub_zero, List.append_nil] at this
  exact this h

/-- The split as a polynomial-time string function: `z ↦ pr [reached] (pr _ (pr rest passed))`, the counter
width being `|c z|` and the string split `w z`. -/
theorem PT.split {c w : List Bool → List Bool} (hc : PT c) (hw : PT w) :
    PT (fun z => SP271.step1^[(w z).length]
      (pr [false] (pr ((c z).map (fun _ => false)) (pr (w z) [])))) :=
  PT.iter_const PT.step1 4 step1_length
    (PT.pair (PT.const [false]) (PT.pair ((PT.map (fun _ => false)).comp hc)
      (PT.pair hw (PT.const [])))) hw

theorem split_run (c w : List Bool) :
    ∃ y', step1^[w.length] (pr [false] (pr (c.map (fun _ => false)) (pr w []))) =
      pr [(splitPow c.length w).1] (pr y' (pr (splitPow c.length w).2.1 (splitPow c.length w).2.2)) := by
  have h : c.map (fun _ => false) = List.replicate c.length false := by
    induction c with
    | nil => rfl
    | cons b c ih => simp [List.replicate_succ, ih]
  rw [h]
  exact step1_iter w _ [] w.length le_rfl

end SP271


-- ===== module Scan =====

/-!
# Scanning a table with one witness slot per row, a black-box decider run on each positive row

State: remaining table bits `T`, remaining slots `Sl` (nested `pr` code: `pr w₀ (pr w₁ ...)`), the row index
`y` as a fixed-width binary counter, a down-counter `c`, an `ok` flag and a length bound `Bd`.
A row with bit `true` passes when its slot holds a word no longer than `Bd` that the decider `fR` accepts
together with the row index; each such row decrements `c`.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

variable (fR : List Bool × List Bool → Bool)

/-- The check made on one row. -/
def chk (Bd : List Bool) (b : Bool) (y w0 : List Bool) : Bool :=
  !b || (decide (w0.length ≤ Bd.length) && fR (y, w0))

/-- The scan, recursively: `(all rows passed, final counter)`. -/
def run2 (Bd : List Bool) : List Bool → List Bool → List Bool → List Bool → Bool × List Bool
  | [], _, _, c => (true, c)
  | b :: T, Sl, y, c =>
    (chk fR Bd b y (fstS Sl) &&
      (run2 Bd T (sndS Sl) (incS y) (if b = true then decS c else c)).1,
     (run2 Bd T (sndS Sl) (incS y) (if b = true then decS c else c)).2)

/-- The state code. -/
def enc2 (T Sl y c : List Bool) (ok : Bool) (Bd : List Bool) : List Bool :=
  pr T (pr Sl (pr y (pr c (pr [ok] Bd))))

/-- One step of the scan on the state code. -/
def step2 (z : List Bool) : List Bool :=
  if (fstS z).isEmpty = true then z
  else pr (fstS z).tail (pr (sndS (fstS (sndS z))) (pr (incS (fstS (sndS (sndS z))))
    (pr (if (fstS z).headD false = true then decS (fstS (sndS (sndS (sndS z))))
          else fstS (sndS (sndS (sndS z))))
      (pr [(fstS (sndS (sndS (sndS (sndS z))))).headD false &&
            chk fR (sndS (sndS (sndS (sndS (sndS z))))) ((fstS z).headD false)
              (fstS (sndS (sndS z))) (fstS (fstS (sndS z)))]
        (sndS (sndS (sndS (sndS (sndS z)))))))))

theorem PT.step2 (hR : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    PT (SP271.step2 fR) := by
  have hT : PT (fun z => fstS z) := PT.fst
  have hSl : PT (fun z => fstS (sndS z)) := PT.fst.comp PT.snd
  have hy : PT (fun z => fstS (sndS (sndS z))) := PT.fst.comp (PT.snd.comp PT.snd)
  have hr3 : PT (fun z => sndS (sndS (sndS z))) := PT.snd.comp (PT.snd.comp PT.snd)
  have hc : PT (fun z => fstS (sndS (sndS (sndS z)))) := PT.fst.comp hr3
  have hr4 : PT (fun z => sndS (sndS (sndS (sndS z)))) := PT.snd.comp hr3
  have hok : PT (fun z => fstS (sndS (sndS (sndS (sndS z))))) := PT.fst.comp hr4
  have hBd : PT (fun z => sndS (sndS (sndS (sndS (sndS z))))) := PT.snd.comp hr4
  have hw0 : PT (fun z => fstS (fstS (sndS z))) := PT.fst.comp hSl
  have hhd : PT (fun z => [(fstS z).headD false]) := PT.head.comp hT
  have hemp : PT (fun z => [(fstS z).isEmpty]) := PT.isEmpty.comp hT
  have hokb : PT (fun z => [(fstS (sndS (sndS (sndS (sndS z))))).headD false]) := PT.head.comp hok
  have hL : PT (fun z => [decide ((fstS (fstS (sndS z))).length ≤
      (sndS (sndS (sndS (sndS (sndS z))))).length)]) := PT.lenLE hBd hw0
  have hF : PT (fun z => [fR (fstS (sndS (sndS z)), fstS (fstS (sndS z)))]) :=
    PT.of_pair₂ (H := fun p => [fR p]) (cpt_of_bool hR) hy hw0
  have hchk : PT (fun z => [chk fR (sndS (sndS (sndS (sndS (sndS z))))) ((fstS z).headD false)
      (fstS (sndS (sndS z))) (fstS (fstS (sndS z)))]) := by
    refine (PT.ite hhd (PT.and hL hF) (PT.const [true])).congr ?_
    intro z
    cases h : (fstS z).headD false <;> simp [chk]
  have hc' : PT (fun z => if (fstS z).headD false = true then SP271.decS (fstS (sndS (sndS (sndS z))))
      else fstS (sndS (sndS (sndS z)))) := PT.ite hhd (PT.decS.comp hc) hc
  exact PT.ite hemp PT.id (PT.pair (PT.tail.comp hT) (PT.pair (PT.snd.comp hSl)
    (PT.pair (PT.incS.comp hy) (PT.pair hc' (PT.pair (PT.and hokb hchk) hBd)))))

theorem step2_length (z : List Bool) : (step2 fR z).length ≤ z.length + 5 := by
  unfold step2
  split_ifs with h1 h2
  · omega
  · have d1 := fst_decomp z
    have d2 := fst_decomp (sndS z)
    have d3 := fst_decomp (sndS (sndS z))
    have d4 := fst_decomp (sndS (sndS (sndS z)))
    have d5 := fst_decomp (sndS (sndS (sndS (sndS z))))
    have d6 := sndS_length (fstS (sndS z))
    have hne : (fstS z).length ≠ 0 := by
      intro h0
      exact h1 (by simpa using List.length_eq_zero_iff.mp h0)
    simp only [pr_length, List.length_cons, List.length_nil, incS_length, decS_length,
      List.length_tail]
    omega
  · have d1 := fst_decomp z
    have d2 := fst_decomp (sndS z)
    have d3 := fst_decomp (sndS (sndS z))
    have d4 := fst_decomp (sndS (sndS (sndS z)))
    have d5 := fst_decomp (sndS (sndS (sndS (sndS z))))
    have d6 := sndS_length (fstS (sndS z))
    have hne : (fstS z).length ≠ 0 := by
      intro h0
      exact h1 (by simpa using List.length_eq_zero_iff.mp h0)
    simp only [pr_length, List.length_cons, List.length_nil, incS_length,
      List.length_tail]
    omega

theorem step2_nil (Sl y c : List Bool) (ok : Bool) (Bd : List Bool) :
    step2 fR (enc2 [] Sl y c ok Bd) = enc2 [] Sl y c ok Bd := by
  simp [step2, enc2]

theorem step2_cons (b : Bool) (T Sl y c : List Bool) (ok : Bool) (Bd : List Bool) :
    step2 fR (enc2 (b :: T) Sl y c ok Bd) =
      enc2 T (sndS Sl) (incS y) (if b = true then decS c else c)
        (ok && chk fR Bd b y (fstS Sl)) Bd := by
  simp [step2, enc2]

/-- The iterated step computes `run2`. -/
theorem step2_iter (Bd : List Bool) : ∀ (T Sl y c : List Bool) (ok : Bool),
    ∃ Sl' y', (step2 fR)^[T.length] (enc2 T Sl y c ok Bd) =
      enc2 [] Sl' y' (run2 fR Bd T Sl y c).2 (ok && (run2 fR Bd T Sl y c).1) Bd
  | [], Sl, y, c, ok => ⟨Sl, y, by simp [run2]⟩
  | b :: T, Sl, y, c, ok => by
      obtain ⟨Sl', y', h⟩ := step2_iter Bd T (sndS Sl) (incS y) (if b = true then decS c else c)
        (ok && chk fR Bd b y (fstS Sl))
      refine ⟨Sl', y', ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply, step2_cons, h]
      simp [run2, Bool.and_assoc]

/-- The final counter. -/
theorem run2_val (Bd : List Bool) : ∀ (T Sl y c : List Bool),
    val (run2 fR Bd T Sl y c).2 = val c - T.count true
  | [], _, _, c => by simp [run2]
  | b :: T, Sl, y, c => by
      rw [run2, run2_val Bd T]
      cases b
      · simp
      · simp [val_decS]; omega

/-- Soundness of the scan: every positive row has an accepted word within the bound. -/
theorem run2_sound (Bd : List Bool) : ∀ (T Sl y c : List Bool),
    (run2 fR Bd T Sl y c).1 = true → ∀ (i : ℕ) (hi : i < T.length), T[i] = true →
      ∃ w0 : List Bool, w0.length ≤ Bd.length ∧ fR (incS^[i] y, w0) = true
  | [], _, _, _ => fun _ i hi => by simp at hi
  | b :: T, Sl, y, c => by
      intro h i hi hb
      rw [run2] at h
      simp only [Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hb
        refine ⟨fstS Sl, ?_⟩
        have := h.1
        simp only [chk, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
        simpa using this
      | succ i =>
        simp only [List.getElem_cons_succ] at hb
        have := run2_sound Bd T (sndS Sl) (incS y) _ h.2 i (by simpa using hi) hb
        simpa [Function.iterate_succ_apply] using this

/-- Completeness of the scan: with good words in the slots, every row passes. -/
theorem run2_complete (Bd : List Bool) : ∀ (T : List Bool) (ws : List (List Bool)) (y c : List Bool),
    ws.length = T.length →
    (∀ (i : ℕ) (h1 : i < T.length) (h2 : i < ws.length), T[i] = true →
      ws[i].length ≤ Bd.length ∧ fR (incS^[i] y, ws[i]) = true) →
    (run2 fR Bd T (ws.foldr pr []) y c).1 = true
  | [], _, _, _ => fun _ _ => by simp [run2]
  | b :: T, [], _, _ => fun h _ => by simp at h
  | b :: T, w0 :: ws, y, c => by
      intro hlen h
      rw [run2]
      simp only [List.foldr_cons, fstS_pr, sndS_pr, Bool.and_eq_true]
      constructor
      · cases hb : b
        · simp [chk]
        · have := h 0 (by simp) (by simp) (by simpa using hb)
          simpa [chk] using this
      · refine run2_complete Bd T ws (incS y) _ (by simpa using hlen) ?_
        intro i h1 h2 hb
        have := h (i + 1) (by simpa using h1) (by simpa using h2) (by simpa using hb)
        simpa [Function.iterate_succ_apply] using this

end SP271


-- ===== module Table =====

/-!
# Row indices of a truth table as binary counters

`tableIndex y` (of `PEqualNP.Defs.MetaComplexity`) is the value of `List.ofFn y` read least significant bit
first; the row counter of the scan reaches `List.ofFn y` after `tableIndex y` increments from zero; and the
rows with a `true` entry are counted by `List.count`.
-/

namespace SP271

open PEqualNP.MetaComplexity


theorem val_ofFn : ∀ (n : ℕ) (y : Fin n → Bool), val (List.ofFn y) = tableIndex y
  | 0, y => by simp [val, tableIndex]
  | n + 1, y => by
      rw [List.ofFn_succ, val, val_ofFn n (fun i => y i.succ)]
      unfold tableIndex
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : y i.succ = true <;> simp [h, pow_succ, Nat.mul_comm]

theorem val_inj : ∀ a b : List Bool, a.length = b.length → val a = val b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hv => by
      have hl : a.length = b.length := by simpa using h
      simp only [val] at hv
      have h2 : val a = val b := by cases x <;> cases y <;> simp at hv <;> omega
      have h1 : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
      rw [h1, val_inj a b hl h2]

theorem incS_iter (y : List Bool) (i : ℕ) :
    (incS^[i] y).length = y.length ∧ val (incS^[i] y) = (val y + i) % 2 ^ y.length := by
  induction i with
  | zero => exact ⟨rfl, by simp [Nat.mod_eq_of_lt (val_lt y)]⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [incS_length, ih.1], ?_⟩
    rw [val_incS, ih.1, ih.2, Nat.mod_add_mod]
    rfl

theorem tableIndex_lt {n : ℕ} (y : Fin n → Bool) : tableIndex y < 2 ^ n := by
  have := val_lt (List.ofFn y)
  rwa [val_ofFn, List.length_ofFn] at this

/-- The row counter, started at zero, reaches the row `y` after `tableIndex y` increments. -/
theorem incS_iter_tableIndex {n : ℕ} (y : Fin n → Bool) :
    incS^[tableIndex y] (List.replicate n false) = List.ofFn y := by
  obtain ⟨h1, h2⟩ := incS_iter (List.replicate n false) (tableIndex y)
  refine val_inj _ _ (by simp [h1]) ?_
  rw [h2, val_ofFn]
  have hz : ∀ m : ℕ, val (List.replicate m false) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, val, ih]
  rw [hz n, List.length_replicate, Nat.zero_add, Nat.mod_eq_of_lt (tableIndex_lt y)]

theorem tableIndex_injective (n : ℕ) : Function.Injective (tableIndex (n := n)) := by
  intro y y' h
  have : List.ofFn y = List.ofFn y' := val_inj _ _ (by simp) (by rw [val_ofFn, val_ofFn, h])
  exact List.ofFn_injective this

theorem image_tableIndex (n : ℕ) :
    (Finset.univ : Finset (Fin n → Bool)).image tableIndex = Finset.range (2 ^ n) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (tableIndex_lt y)
  · rw [Finset.card_image_of_injective _ (tableIndex_injective n)]
    simp

theorem count_eq_sum : ∀ T : List Bool,
    T.count true = ∑ i ∈ Finset.range T.length, if T.getD i false = true then 1 else 0
  | [] => by simp
  | b :: T => by
      rw [List.length_cons, Finset.sum_range_succ', List.count_cons, count_eq_sum T]
      simp

/-- The number of rows with a `true` entry. -/
theorem card_rows (n : ℕ) (T : List Bool) (hT : T.length = 2 ^ n) :
    (Finset.univ.filter fun y : Fin n → Bool => T.getD (tableIndex y) false = true).card =
      T.count true := by
  rw [count_eq_sum, hT, ← image_tableIndex n,
    Finset.sum_image (fun a _ b _ h => tableIndex_injective n h), Finset.card_filter]

/-- Every number below `2 ^ m` is written by some string of `m` bits. -/
theorem exists_val : ∀ (m v : ℕ), v < 2 ^ m → ∃ l : List Bool, l.length = m ∧ val l = v
  | 0, v, h => ⟨[], rfl, by simp at h; simp [val, h]⟩
  | m + 1, v, h => by
      obtain ⟨l, hl, hv⟩ := exists_val m (v / 2) (by rw [pow_succ] at h; omega)
      refine ⟨decide (v % 2 = 1) :: l, by simp [hl], ?_⟩
      simp only [val, hv, decide_eq_true_eq]
      split_ifs <;> omega

end SP271


-- ===== module Census =====

/-!
# The census decider

Input `pr x w`. With `n = |x| - 1`: split `w` at `2 ^ n` into a table and a slot area; scan the table with the
row counter starting at zero, the down-counter starting at `x`, and the length bound
`min (2 ^ (n ^ k)) |w| + k`. Accept when the split succeeded, every positive row passed and the
down-counter reached zero.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

variable (fR : List Bool × List Bool → Bool) (k : ℕ)

/-- The first split: counter width `|x| - 1`. -/
def S1f (z : List Bool) : List Bool :=
  step1^[(sndS z).length] (pr [false] (pr ((fstS z).tail.map (fun _ => false)) (pr (sndS z) [])))

/-- The second split: counter width `(|x| - 1) ^ k`. -/
def S2f (z : List Bool) : List Bool :=
  step1^[(sndS z).length] (pr [false]
    (pr ((List.replicate ((fstS z).tail.length ^ k) true).map (fun _ => false)) (pr (sndS z) [])))

/-- The table. -/
def Tf (z : List Bool) : List Bool := (sndS (sndS (sndS (S1f z)))).reverse

/-- The length bound, in unary. -/
def Bdf (z : List Bool) : List Bool := sndS (sndS (sndS (S2f k z))) ++ List.replicate k true

/-- The scan. -/
def S3f (z : List Bool) : List Bool :=
  (step2 fR)^[(Tf z).length] (enc2 (Tf z) (fstS (sndS (sndS (S1f z))))
    ((fstS z).tail.map (fun _ => false)) (fstS z) true (Bdf k z))

/-- The decision on the string code. -/
def cdecS (z : List Bool) : Bool :=
  (fstS (S1f z)).headD false &&
    ((fstS (sndS (sndS (sndS (sndS (S3f fR k z)))))).headD false &&
      isZeroS (fstS (sndS (sndS (sndS (S3f fR k z))))))

theorem PT.cdecS (hR : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    PT (fun z => [SP271.cdecS fR k z]) := by
  have hx : PT (fun z => fstS z) := PT.fst
  have hw : PT (fun z => sndS z) := PT.snd
  have hS1 : PT S1f := PT.split (PT.tail.comp hx) hw
  have hS2 : PT (S2f k) := PT.split (PT.pow (PT.tail.comp hx) k) hw
  have hT : PT Tf := PT.reverse.comp (PT.snd.comp (PT.snd.comp (PT.snd.comp hS1)))
  have hBd : PT (Bdf k) :=
    PT.append (PT.snd.comp (PT.snd.comp (PT.snd.comp hS2))) (PT.const (List.replicate k true))
  have hSl : PT (fun z => fstS (sndS (sndS (S1f z)))) := PT.fst.comp (PT.snd.comp (PT.snd.comp hS1))
  have hz : PT (fun z => (fstS z).tail.map (fun _ => false)) :=
    (PT.map (fun _ => false)).comp (PT.tail.comp hx)
  have hinit : PT (fun z => enc2 (Tf z) (fstS (sndS (sndS (S1f z))))
      ((fstS z).tail.map (fun _ => false)) (fstS z) true (Bdf k z)) :=
    PT.pair hT (PT.pair hSl (PT.pair hz (PT.pair hx (PT.pair (PT.const [true]) hBd))))
  have hS3 : PT (S3f fR k) := PT.iter_const (PT.step2 fR hR) 5 (step2_length fR) hinit hT
  have hr3 : PT (fun z => sndS (sndS (sndS (S3f fR k z)))) :=
    PT.snd.comp (PT.snd.comp (PT.snd.comp hS3))
  exact PT.and (PT.head.comp (PT.fst.comp hS1))
    (PT.and (PT.head.comp (PT.fst.comp (PT.snd.comp hr3))) (PT.isZeroS.comp (PT.fst.comp hr3)))

/-- The length bound used by the scan. -/
def bdOf (n : ℕ) (w : List Bool) : List Bool :=
  (splitPow (n ^ k) w).2.2 ++ List.replicate k true

theorem bdOf_length (n : ℕ) (w : List Bool) :
    (bdOf k n w).length = min (2 ^ (n ^ k)) w.length + k := by
  unfold bdOf
  by_cases h : 2 ^ (n ^ k) ≤ w.length
  · rw [splitPow_ge _ _ h]; simp [h]
  · rw [splitPow_lt _ _ (by omega)]; simp; omega

/-- What the decision means. -/
theorem cdecS_iff (x w : List Bool) :
    cdecS fR k (pr x w) = true ↔ 2 ^ x.tail.length ≤ w.length ∧
      (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length)) (w.drop (2 ^ x.tail.length))
        (x.tail.map (fun _ => false)) x).1 = true ∧
      isZeroS (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length))
        (w.drop (2 ^ x.tail.length)) (x.tail.map (fun _ => false)) x).2 = true := by
  obtain ⟨y1, h1⟩ := split_run x.tail w
  obtain ⟨y2, h2⟩ := split_run (List.replicate (x.tail.length ^ k) true) w
  simp only [List.length_replicate] at h2
  have e1 : S1f (pr x w) = pr [(splitPow x.tail.length w).1]
      (pr y1 (pr (splitPow x.tail.length w).2.1 (splitPow x.tail.length w).2.2)) := by
    simp only [S1f, fstS_pr, sndS_pr]
    exact h1
  have e2 : Bdf k (pr x w) = bdOf k x.tail.length w := by
    simp only [Bdf, S2f, fstS_pr, sndS_pr, bdOf]
    rw [h2]
    simp
  by_cases hge : 2 ^ x.tail.length ≤ w.length
  · have hs := splitPow_ge _ _ hge
    rw [hs] at e1
    have eT : Tf (pr x w) = w.take (2 ^ x.tail.length) := by simp [Tf, e1]
    obtain ⟨Sl', y', h3⟩ := step2_iter fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length))
      (w.drop (2 ^ x.tail.length)) (x.tail.map (fun _ => false)) x true
    have e3 : S3f fR k (pr x w) = enc2 [] Sl' y'
        (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length)) (w.drop (2 ^ x.tail.length))
          (x.tail.map (fun _ => false)) x).2
        (true && (run2 fR (bdOf k x.tail.length w) (w.take (2 ^ x.tail.length))
          (w.drop (2 ^ x.tail.length)) (x.tail.map (fun _ => false)) x).1)
        (bdOf k x.tail.length w) := by
      simp only [S3f, eT, e1, e2, fstS_pr, sndS_pr]
      exact h3
    simp only [cdecS, e1, e3, enc2, fstS_pr, sndS_pr, List.headD_cons, Bool.true_and,
      Bool.and_eq_true]
    simp
    intro _ _
    simpa using hge
  · have hs := splitPow_lt _ _ (Nat.lt_of_not_ge hge)
    rw [hs] at e1
    simp [cdecS, e1]
    intro h
    exact absurd (by simpa using h) hge

/-- The census relation. -/
def Rc : Set (List Bool × List Bool) := {p | cdecS fR k (pr p.1 p.2) = true}

/-- The census relation is decidable in polynomial time when the underlying decider is. -/
theorem Rc_polyTime (hR : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    DecidableInPolyTime encodePair (Rc fR k) := by
  refine ⟨fun p => cdecS fR k (pr p.1 p.2), fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := cpt_comp cpt_mkpair (PT.cdecS fR k hR)
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

end SP271


-- ===== module CensusCard =====

/-!
# The uniform census verifier (hub card ec9782f7518a), proved outright

For every `L` in NEXP the census relation `Rc` is decidable in polynomial time; for the census `x` that writes
`|S|` there is a passing transcript within the size bound; and every passing transcript starts with the exact
membership table of `L` at length `n`.
-/

namespace SP271

open PEqualNP.Library PEqualNP.MetaComplexity

theorem map_false (l : List Bool) : l.map (fun _ => false) = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.replicate_succ, ih]

variable (fR : List Bool × List Bool → Bool) (k : ℕ)

/-- Soundness: with the true count in `x`, a passing transcript starts with the membership table. -/
theorem census_sound (L : Language Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ fR (x, w) = true)
    (n : ℕ) (S : Finset (Fin n → Bool)) (hS : ∀ y, y ∈ S ↔ List.ofFn y ∈ L)
    (x w : List Bool) (hx : x.length = n + 1) (hc : val x = S.card) (hR : (x, w) ∈ Rc fR k) :
    2 ^ n ≤ w.length ∧ ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
      ∀ y, tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U := by
  have hn : x.tail.length = n := by simp [hx]
  obtain ⟨h1, h2, h3⟩ := (cdecS_iff fR k x w).mp hR
  rw [map_false, hn] at h2 h3
  rw [hn] at h1
  have hTlen : (w.take (2 ^ n)).length = 2 ^ n := by simp [h1]
  refine ⟨h1, Finset.univ.filter (fun y => (w.take (2 ^ n)).getD (tableIndex y) false = true),
    ?_, ?_, ?_⟩
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    have hi : tableIndex y < (w.take (2 ^ n)).length := by rw [hTlen]; exact tableIndex_lt y
    have hb : (w.take (2 ^ n))[tableIndex y] = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hy'
      simpa using hy'
    obtain ⟨w0, hw0, hf⟩ := run2_sound fR _ _ _ _ _ h2 (tableIndex y) hi hb
    rw [incS_iter_tableIndex] at hf
    rw [hS, hL]
    refine ⟨w0, ?_, hf⟩
    rw [bdOf_length] at hw0
    rw [List.length_ofFn]
    have := min_le_left (2 ^ (n ^ k)) w.length
    omega
  · have hv := run2_val fR (bdOf k n w) (w.take (2 ^ n)) (w.drop (2 ^ n))
      (List.replicate n false) x
    rw [(isZeroS_iff _).mp h3] at hv
    rw [card_rows n _ hTlen, ← hc]
    omega
  · intro y
    simp [tableFun]


theorem foldr_pr_length_le (B : ℕ) : ∀ ws : List (List Bool), (∀ u ∈ ws, u.length ≤ B) →
    (ws.foldr pr []).length ≤ ws.length * (2 * B + 1)
  | [], _ => by simp
  | u :: ws, h => by
      have h1 := h u (by simp)
      have h2 := foldr_pr_length_le B ws (fun v hv => h v (by simp [hv]))
      simp only [List.foldr_cons, pr_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem getElem_length_le_foldr : ∀ (ws : List (List Bool)) (i : ℕ) (h : i < ws.length),
    ws[i].length ≤ (ws.foldr pr []).length
  | [], i, h => by simp at h
  | u :: ws, 0, _ => by simp [pr_length]; omega
  | u :: ws, i + 1, h => by
      have := getElem_length_le_foldr ws i (by simpa using h)
      simp only [List.getElem_cons_succ, List.foldr_cons, pr_length]
      omega

theorem mul_ge_add (Q P : ℕ) (hQ : 1 ≤ Q) (hP : 1 ≤ P) : Q + P ≤ Q * P + 1 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hQ
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hP
  nlinarith [Nat.zero_le (q * p)]

theorem size_arith (n k : ℕ) (hn : 2 ≤ n) :
    2 ^ n + 2 ^ n * (2 * (2 ^ (n ^ k) + k) + 1) ≤ 2 ^ ((n + 1) ^ (k + 2)) + (k + 2) := by
  have hE1 : k < n ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn k)
  have hE2 : n ^ k < 2 ^ (n ^ k) := Nat.lt_two_pow_self
  have h1 : 1 + (2 * (2 ^ (n ^ k) + k) + 1) ≤ 4 * 2 ^ (n ^ k) := by omega
  have h2 : 2 ^ n + 2 ^ n * (2 * (2 ^ (n ^ k) + k) + 1) ≤ 2 ^ (n + (n ^ k + 2)) := by
    calc 2 ^ n + 2 ^ n * (2 * (2 ^ (n ^ k) + k) + 1)
        = 2 ^ n * (1 + (2 * (2 ^ (n ^ k) + k) + 1)) := by ring
      _ ≤ 2 ^ n * (4 * 2 ^ (n ^ k)) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (n + (n ^ k + 2)) := by rw [pow_add, pow_add]; ring
  have h3 : n + (n ^ k + 2) ≤ (n + 1) ^ (k + 2) := by
    have a1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have a2 : (n + 1) ^ (k + 2) = (n + 1) ^ k * ((n + 1) * (n + 1)) := by ring
    have a3 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
    have a4 : n + 4 ≤ (n + 1) * (n + 1) := by nlinarith
    have a5 := mul_ge_add ((n + 1) ^ k) ((n + 1) * (n + 1)) (by omega) (by omega)
    rw [a2]
    omega
  have h4 : 2 ^ (n + (n ^ k + 2)) ≤ 2 ^ ((n + 1) ^ (k + 2)) := Nat.pow_le_pow_right (by omega) h3
  omega

/-- Completeness: the true census has a passing transcript within the size bound. -/
theorem census_complete (L : Language Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ fR (x, w) = true)
    (n : ℕ) (hn : 2 ≤ n) (S : Finset (Fin n → Bool)) (hS : ∀ y, y ∈ S ↔ List.ofFn y ∈ L) :
    ∃ x : List Bool, x.length = n + 1 ∧ val x = S.card ∧
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ (k + 2)) + (k + 2) ∧ (x, w) ∈ Rc fR k := by
  classical
  have hcard : S.card < 2 ^ (n + 1) := by
    have h := Finset.card_le_univ S
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    rw [pow_succ]
    have : 0 < 2 ^ n := Nat.pos_of_ne_zero (by simp)
    omega
  obtain ⟨x, hx, hv⟩ := exists_val (n + 1) S.card hcard
  have hrow : ∀ i : ℕ, (incS^[i] (List.replicate n false)).length = n := fun i => by
    simpa using (incS_iter (List.replicate n false) i).1
  let T : List Bool :=
    (List.range (2 ^ n)).map (fun i => decide (incS^[i] (List.replicate n false) ∈ L))
  let ws : List (List Bool) := (List.range (2 ^ n)).map (fun i =>
    if h : incS^[i] (List.replicate n false) ∈ L then Classical.choose ((hL _).mp h) else [])
  have hTlen : T.length = 2 ^ n := by simp [T]
  have hwslen : ws.length = 2 ^ n := by simp [ws]
  have hws : ∀ u ∈ ws, u.length ≤ 2 ^ (n ^ k) + k := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    by_cases h : incS^[i] (List.replicate n false) ∈ L
    · rw [dif_pos h]
      exact (Classical.choose_spec ((hL _).mp h)).1.trans (le_of_eq (by rw [hrow i]))
    · rw [dif_neg h]; simp
  have hn' : x.tail.length = n := by simp [hx]
  refine ⟨x, hx, hv, T ++ ws.foldr pr [], ?_, ?_⟩
  · have h1 := foldr_pr_length_le (2 ^ (n ^ k) + k) ws hws
    have h2 := size_arith n k hn
    rw [List.length_append, hTlen, hx]
    rw [hwslen] at h1
    omega
  · show cdecS fR k (pr x (T ++ ws.foldr pr [])) = true
    rw [cdecS_iff, map_false, hn', List.take_left' hTlen, List.drop_left' hTlen]
    have hrun : (run2 fR (bdOf k n (T ++ ws.foldr pr [])) T (ws.foldr pr [])
        (List.replicate n false) x).1 = true := by
      refine run2_complete fR _ T ws _ x (by rw [hwslen, hTlen]) ?_
      intro i h1 h2 hb
      have hi : i < 2 ^ n := by rwa [hTlen] at h1
      have hmem : incS^[i] (List.replicate n false) ∈ L := by
        simpa [T] using hb
      have hwi : ws[i] = Classical.choose ((hL _).mp hmem) := by
        simp [ws, hmem]
      have hspec := Classical.choose_spec ((hL _).mp hmem)
      have h5 : (Classical.choose ((hL _).mp hmem)).length ≤ 2 ^ (n ^ k) + k :=
        hspec.1.trans (le_of_eq (by rw [hrow i]))
      rw [hwi]
      refine ⟨?_, hspec.2⟩
      rw [bdOf_length]
      have h3 := getElem_length_le_foldr ws i h2
      rw [hwi] at h3
      have h4 : (ws.foldr pr []).length ≤ (T ++ ws.foldr pr []).length := by simp
      rcases le_total (2 ^ (n ^ k)) (T ++ ws.foldr pr []).length with h6 | h6
      · rw [min_eq_left h6]; exact h5
      · rw [min_eq_right h6]; omega
    refine ⟨by rw [List.length_append, hTlen]; omega, hrun, ?_⟩
    rw [isZeroS_iff, run2_val]
    have hU : (Finset.univ.filter fun y : Fin n → Bool => T.getD (tableIndex y) false = true) = S := by
      ext y
      have hi : tableIndex y < T.length := by rw [hTlen]; exact tableIndex_lt y
      rw [Finset.mem_filter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hS]
      simp [T, incS_iter_tableIndex]
    have hcnt := card_rows n T hTlen
    rw [hU] at hcnt
    omega

/-- **The statement of card ec9782f7518a.** -/
theorem census_card :
    ∀ L : Language Bool, L ∈ PEqualNP.Library.NEXP →
    ∃ (R : Set (List Bool × List Bool)) (a : ℕ),
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R ∧
    ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool),
          (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
          ∃ x : List Bool, x.length = n+1 ∧
          (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x,w) ∈ R) ∧
          ∀ w : List Bool, (x,w) ∈ R → 2 ^ n ≤ w.length ∧
            ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
              ∀ y, PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U := by
  intro L hL
  obtain ⟨R0, k, ⟨f, hf, hcpt⟩, hchar⟩ := hL
  have hL' : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ f (x, w) = true := by
    intro x
    rw [hchar]
    simp only [hf]
  refine ⟨Rc f k, k + 2, Rc_polyTime f k hcpt, ?_⟩
  intro n hn S hS
  obtain ⟨x, hx, hv, w, hw, hR⟩ := census_complete f k L hL' n hn S hS
  exact ⟨x, hx, ⟨w, hw, hR⟩, fun w' hR' => census_sound f k L hL' n S hS x w' hx hv hR'⟩

end SP271

-- ===== SP312 part Tseitin =====
/-!
# A gate list and its gate-by-gate CNF have the same count

For a circuit `C` (hub definition) whose gates read at most two wires, on `r` inputs, `tseitin_count` gives a CNF
on `r + C.size` variables (one per wire), with at most `4 * C.size + 1` clauses of width at most 3, whose
satisfying assignments are in bijection with the accepting inputs of `C`.
-/

namespace SP311

open PEqualNP.CircuitLowerBounds

/-- A clause: literals `(variable, wanted value)`. -/
abbrev Clause := List (ℕ × Bool)

/-- `a` satisfies every clause. -/
def SatN (a : ℕ → Bool) (φ : List Clause) : Prop := ∀ cl ∈ φ, ∃ l ∈ cl, a l.1 = l.2

instance (a : ℕ → Bool) (φ : List Clause) : Decidable (SatN a φ) := by unfold SatN; infer_instance

theorem satN_append (a : ℕ → Bool) (φ ψ : List Clause) : SatN a (φ ++ ψ) ↔ SatN a φ ∧ SatN a ψ := by
  unfold SatN
  constructor
  · intro h
    exact ⟨fun cl hc => h cl (List.mem_append_left _ hc), fun cl hc => h cl (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ cl hc
    rcases List.mem_append.mp hc with h | h
    · exact h1 cl h
    · exact h2 cl h

/-- All Boolean lists of length `k`. -/
def allL : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allL k).flatMap fun t => [false :: t, true :: t]

theorem mem_allL : ∀ (k : ℕ) (t : List Bool), t ∈ allL k ↔ t.length = k := by
  intro k
  induction k with
  | zero => intro t; simp [allL]
  | succ k ih =>
    intro t
    simp only [allL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨s, hs, rfl | rfl⟩ <;> simp [(ih s).mp hs]
    · intro ht
      match t, ht with
      | b :: s, ht =>
        refine ⟨s, (ih s).mpr (by simpa using ht), ?_⟩
        cases b <;> simp

theorem length_allL : ∀ k : ℕ, (allL k).length = 2 ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allL, List.length_flatMap, List.length_cons, List.length_nil]
    simp [ih, pow_succ]

/-- The clause forbidding the values `bs` on the variables `vs`. -/
def forbid (vs : List ℕ) (bs : List Bool) : Clause := vs.zip (bs.map (!·))

theorem sat_forbid (a : ℕ → Bool) : ∀ (vs : List ℕ) (bs : List Bool), vs.length = bs.length →
    ((∃ l ∈ forbid vs bs, a l.1 = l.2) ↔ vs.map a ≠ bs) := by
  intro vs
  induction vs with
  | nil => intro bs h; cases bs <;> simp_all [forbid]
  | cons v vs ih =>
    intro bs h
    match bs, h with
    | b :: bs, h =>
      have h' : vs.length = bs.length := by simpa using h
      have := ih bs h'
      simp only [forbid, List.map_cons, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp] at this ⊢
      rw [this]
      constructor
      · rintro (h1 | h1)
        · intro h2
          have : a v = b := by simpa using congrArg List.head? h2
          rw [this] at h1
          cases b <;> simp at h1
        · intro h2
          exact h1 (by simpa using congrArg List.tail h2)
      · intro h1
        by_cases hv : a v = b
        · right
          intro h2
          exact h1 (by rw [hv, h2])
        · left
          cases hb : b <;> cases ha : a v <;> simp_all

/-- Values for the wires a gate reads: `none` is a wire that does not exist yet (reads `false`). -/
def fill : List (Option ℕ) → List Bool → List Bool
  | [], _ => []
  | none :: s, bs => false :: fill s bs
  | some _ :: s, b :: bs => b :: fill s bs
  | some _ :: s, [] => false :: fill s []

theorem fill_spec (a : ℕ → Bool) : ∀ s : List (Option ℕ),
    fill s ((s.filterMap id).map a) = s.map fun o => o.elim false a := by
  intro s
  induction s with
  | nil => rfl
  | cons o s ih =>
    cases o with
    | none => simpa [fill] using ih
    | some i => simpa [fill] using ih

/-- The wires a gate at position `off` reads. -/
def srcs (off : ℕ) (g : Gate) : List (Option ℕ) := g.inputs.map fun i => if i < off then some i else none

/-- One step of `Circuit.wires`. -/
def wstep (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem pre_getD (a : ℕ → Bool) (off i : ℕ) :
    ((List.range off).map a).getD i false = (if i < off then some i else none).elim false a := by
  by_cases h : i < off
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, if_pos h]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), if_neg h]
    rfl

theorem gate_val (a : ℕ → Bool) (off : ℕ) (g : Gate) :
    (g.inputs.map fun i => ((List.range off).map a).getD i false) = (srcs off g).map fun o => o.elim false a := by
  unfold srcs
  rw [List.map_map]
  exact List.map_congr_left fun i _ => pre_getD a off i

/-- The clauses of the gate at position `off`. -/
def gateClauses (off : ℕ) (g : Gate) : List Clause :=
  (allL ((srcs off g).filterMap id).length).map fun t =>
    forbid (off :: (srcs off g).filterMap id) ((!(g.op.eval (fill (srcs off g) t))) :: t)

theorem sat_gate (a : ℕ → Bool) (off : ℕ) (g : Gate) :
    SatN a (gateClauses off g) ↔
      a off = g.op.eval (g.inputs.map fun i => ((List.range off).map a).getD i false) := by
  rw [gate_val, ← fill_spec]
  unfold SatN gateClauses
  constructor
  · intro h
    have h1 := h _ (List.mem_map.mpr ⟨((srcs off g).filterMap id).map a, (mem_allL _ _).mpr (by simp), rfl⟩)
    rw [sat_forbid a _ _ (by simp)] at h1
    by_contra hne
    apply h1
    simp only [List.map_cons]
    congr 1
    cases h2 : a off <;> cases h3 : g.op.eval (fill (srcs off g) (((srcs off g).filterMap id).map a)) <;> simp_all
  · intro h cl hcl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hcl
    rw [sat_forbid a _ _ (by simp [(mem_allL _ _).mp ht])]
    intro heq
    simp only [List.map_cons, List.cons.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    rw [← h2, ← h] at h1
    cases h3 : a off <;> rw [h3] at h1 <;> exact absurd h1 (by decide)

/-- The clauses of a gate list starting at position `off`. -/
def cls : List Gate → ℕ → List Clause
  | [], _ => []
  | g :: gs, off => gateClauses off g ++ cls gs (off + 1)

theorem wstep_length (w : List Bool) (g : Gate) : (wstep w g).length = w.length + 1 := by
  unfold wstep; rw [List.length_append]; rfl

theorem wstep_getD (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (wstep w g).getD i false = w.getD i false := by
  unfold wstep
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wstep_last (w : List Bool) (g : Gate) :
    (wstep w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  unfold wstep
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

theorem foldl_getD : ∀ (gs : List Gate) (L : List Bool) (i : ℕ), i < L.length →
    (gs.foldl wstep L).getD i false = L.getD i false := by
  intro gs
  induction gs with
  | nil => intro L i _; rfl
  | cons g gs ih =>
    intro L i hi
    rw [List.foldl_cons, ih _ i (by rw [wstep_length]; omega), wstep_getD _ _ _ hi]

theorem foldl_length : ∀ (gs : List Gate) (L : List Bool), (gs.foldl wstep L).length = L.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih => intro L; rw [List.foldl_cons, ih, wstep_length, List.length_cons]; omega

theorem range_map_succ (a : ℕ → Bool) (off : ℕ) : (List.range (off + 1)).map a = (List.range off).map a ++ [a off] := by
  rw [List.range_succ, List.map_append]; rfl

theorem sat_cls (a : ℕ → Bool) : ∀ (gs : List Gate) (off : ℕ),
    SatN a (cls gs off) ↔ gs.foldl wstep ((List.range off).map a) = (List.range (off + gs.length)).map a := by
  intro gs
  induction gs with
  | nil => intro off; simp [cls, SatN]
  | cons g gs ih =>
    intro off
    rw [cls, satN_append, sat_gate, ih, List.foldl_cons, List.length_cons]
    have hlen : off + (gs.length + 1) = off + 1 + gs.length := by omega
    rw [hlen]
    constructor
    · rintro ⟨h1, h2⟩
      have : wstep ((List.range off).map a) g = (List.range (off + 1)).map a := by
        rw [range_map_succ, wstep, ← h1]
      rw [this]; exact h2
    · intro h
      have hv : a off = g.op.eval (g.inputs.map fun i => ((List.range off).map a).getD i false) := by
        have h3 : (List.foldl wstep (wstep ((List.range off).map a) g) gs).getD off false =
            ((List.range (off + 1 + gs.length)).map a).getD off false := by rw [h]
        have hl : ((List.range off).map a).length = off := by simp
        rw [foldl_getD _ _ off (by rw [wstep_length, hl]; omega)] at h3
        have h4 := wstep_last ((List.range off).map a) g
        rw [hl] at h4
        rw [h4, pre_getD, if_pos (by omega)] at h3
        exact h3.symm
      refine ⟨hv, ?_⟩
      have : wstep ((List.range off).map a) g = (List.range (off + 1)).map a := by
        rw [range_map_succ, wstep, ← hv]
      rw [← this]; exact h

/-! ### Sizes -/

theorem srcs_filter_length (off : ℕ) (g : Gate) : ((srcs off g).filterMap id).length ≤ g.inputs.length := by
  refine (List.length_filterMap_le _ _).trans ?_
  simp [srcs]

theorem srcs_mem (off : ℕ) (g : Gate) (v : ℕ) (hv : v ∈ (srcs off g).filterMap id) : v < off := by
  obtain ⟨o, ho, hov⟩ := List.mem_filterMap.mp hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
  by_cases h : i < off
  · simp [h] at hov; omega
  · simp [h] at hov

theorem gateClauses_length (off : ℕ) (g : Gate) (hg : g.inputs.length ≤ 2) : (gateClauses off g).length ≤ 4 := by
  unfold gateClauses
  rw [List.length_map, length_allL]
  have := srcs_filter_length off g
  calc 2 ^ ((srcs off g).filterMap id).length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 := by norm_num

theorem gateClauses_shape (off : ℕ) (g : Gate) (hg : g.inputs.length ≤ 2) :
    ∀ cl ∈ gateClauses off g, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < off + 1 := by
  intro cl hcl
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hcl
  have h1 := srcs_filter_length off g
  refine ⟨?_, ?_⟩
  · unfold forbid
    rw [List.length_zip, List.length_cons]
    omega
  · intro l hl
    have hmem : l.1 ∈ off :: (srcs off g).filterMap id := by
      unfold forbid at hl
      exact (List.of_mem_zip hl).1
    rcases List.mem_cons.mp hmem with h | h
    · omega
    · have := srcs_mem off g _ h; omega

theorem cls_length : ∀ (gs : List Gate) (off : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    (cls gs off).length ≤ 4 * gs.length := by
  intro gs
  induction gs with
  | nil => intro off _; simp [cls]
  | cons g gs ih =>
    intro off h
    have h1 := gateClauses_length off g (h g (List.mem_cons_self ..))
    have h2 := ih (off + 1) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [cls, List.length_append, List.length_cons]
    omega

theorem cls_shape : ∀ (gs : List Gate) (off : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∀ cl ∈ cls gs off, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < off + gs.length := by
  intro gs
  induction gs with
  | nil => intro off _ cl hcl; simp [cls] at hcl
  | cons g gs ih =>
    intro off h cl hcl
    rcases List.mem_append.mp hcl with h1 | h1
    · obtain ⟨a1, a2⟩ := gateClauses_shape off g (h g (List.mem_cons_self ..)) cl h1
      exact ⟨a1, fun l hl => by have := a2 l hl; simp only [List.length_cons]; omega⟩
    · obtain ⟨a1, a2⟩ := ih (off + 1) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) cl h1
      exact ⟨a1, fun l hl => by have := a2 l hl; simp only [List.length_cons]; omega⟩

/-! ### The whole formula -/

/-- The output clause. -/
def outClause (N out : ℕ) : Clause := if out < N then [(out, true)] else []

theorem sat_out (a : ℕ → Bool) (N out : ℕ) :
    SatN a [outClause N out] ↔ ((List.range N).map a).getD out false = true := by
  unfold SatN outClause
  rw [pre_getD]
  by_cases h : out < N <;> simp [h]

/-- One tautology per variable, so that every variable occurs. -/
def tauts (N : ℕ) : List Clause := (List.range N).map fun v => [(v, true), (v, false)]

theorem sat_tauts (a : ℕ → Bool) (N : ℕ) : SatN a (tauts N) := by
  intro cl hcl
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hcl
  cases h : a v
  · exact ⟨(v, false), by simp, h⟩
  · exact ⟨(v, true), by simp, h⟩

/-- The formula of a circuit on `r` inputs. -/
def formula (C : Circuit) (r : ℕ) : List Clause :=
  (cls C.gates r ++ [outClause (r + C.size) C.output] ++ tauts (r + C.size)).dedup

/-- An assignment on `Fin N` as a function on the naturals. -/
def ext {N : ℕ} (a : Fin N → Bool) : ℕ → Bool := fun i => if h : i < N then a ⟨i, h⟩ else false

theorem ext_range {N : ℕ} (a : Fin N → Bool) : (List.range N).map (ext a) = List.ofFn a := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < N := by simpa using h1
    simp [ext, hi]

theorem ext_range_pre {r g : ℕ} (a : Fin (r + g) → Bool) :
    (List.range r).map (ext a) = List.ofFn fun i : Fin r => a (Fin.castAdd g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < r := by simpa using h1
    have hi' : i < r + g := by omega
    simp [ext, hi']

theorem sat_formula (C : Circuit) (r : ℕ) (a : Fin (r + C.size) → Bool) :
    SatN (ext a) (formula C r) ↔
      C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a ∧
      C.eval (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = true := by
  have hd : SatN (ext a) (formula C r) ↔
      SatN (ext a) (cls C.gates r ++ [outClause (r + C.size) C.output] ++ tauts (r + C.size)) := by
    unfold SatN formula
    simp only [List.mem_dedup]
  rw [hd, satN_append, satN_append, sat_cls, sat_out, ext_range_pre]
  have hsz : r + C.gates.length = r + C.size := rfl
  rw [hsz, ext_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval
    rw [show C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a from h1]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, sat_tauts _ _⟩
    unfold Circuit.eval at h2
    rw [h1] at h2
    exact h2

/-- **Count identity.** -/
theorem tseitin_count (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) :
    ∃ φ : List (List (ℕ × Bool)), φ.Nodup ∧ φ.length ≤ 4 * C.size + 1 + (r + C.size) ∧
      (∀ cl ∈ φ, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < r + C.size) ∧
      (∀ v < r + C.size, ∃ cl ∈ φ, ∃ l ∈ cl, l.1 = v) ∧
      Fintype.card {a : Fin (r + C.size) → Bool //
          ∀ cl ∈ φ, ∃ l ∈ cl, ∃ h : l.1 < r + C.size, a ⟨l.1, h⟩ = l.2} =
        Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} := by
  classical
  have hshape : ∀ cl ∈ formula C r, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < r + C.size := by
    intro cl hcl
    unfold formula at hcl
    rw [List.mem_dedup, List.mem_append, List.mem_append] at hcl
    rcases hcl with (h | h) | h
    · exact cls_shape C.gates r hC cl h
    · have : cl = outClause (r + C.size) C.output := by simpa using h
      rw [this]
      unfold outClause
      split_ifs with ho
      · exact ⟨by simp, fun l hl => by have : l = (C.output, true) := by simpa using hl
                                       rw [this]; exact ho⟩
      · exact ⟨by simp, fun l hl => by simp at hl⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      refine ⟨by simp, fun l hl => ?_⟩
      have hv' := List.mem_range.mp hv
      have : l = (v, true) ∨ l = (v, false) := by simpa using hl
      rcases this with rfl | rfl <;> exact hv'
  refine ⟨formula C r, List.nodup_dedup _, ?_, hshape, ?_, ?_⟩
  · unfold formula
    refine (List.dedup_sublist _).length_le.trans ?_
    have := cls_length C.gates r hC
    simp only [List.length_append, List.length_cons, List.length_nil, tauts, List.length_map,
      List.length_range]
    have hs : C.gates.length = C.size := rfl
    omega
  · intro v hv
    refine ⟨[(v, true), (v, false)], ?_, (v, true), by simp, rfl⟩
    unfold formula
    rw [List.mem_dedup]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
  · have hsat : ∀ a : Fin (r + C.size) → Bool,
        (∀ cl ∈ formula C r, ∃ l ∈ cl, ∃ h : l.1 < r + C.size, a ⟨l.1, h⟩ = l.2) ↔
          SatN (ext a) (formula C r) := by
      intro a
      unfold SatN
      refine forall₂_congr fun cl hcl => ?_
      constructor
      · rintro ⟨l, hl, h, he⟩
        exact ⟨l, hl, by simp [ext, h, he]⟩
      · rintro ⟨l, hl, he⟩
        have h := (hshape cl hcl).2 l hl
        exact ⟨l, hl, h, by simpa [ext, h] using he⟩
    refine Fintype.card_congr (Equiv.symm (Equiv.ofBijective
      (fun x : {x : Fin r → Bool // C.eval (List.ofFn x) = true} =>
        (⟨fun i => (C.wires (List.ofFn x.1)).getD i.val false, ?_⟩ :
          {a : Fin (r + C.size) → Bool //
            ∀ cl ∈ formula C r, ∃ l ∈ cl, ∃ h : l.1 < r + C.size, a ⟨l.1, h⟩ = l.2})) ⟨?_, ?_⟩))
    · -- the wire assignment satisfies the formula
      refine (hsat (fun i : Fin (r + C.size) => (C.wires (List.ofFn x.1)).getD i.val false)).mpr ?_
      rw [sat_formula]
      have hpre : (fun i : Fin r => (C.wires (List.ofFn x.1)).getD (Fin.castAdd C.size i).val false) = x.1 := by
        funext i
        show (C.gates.foldl wstep (List.ofFn x.1)).getD i.val false = x.1 i
        rw [foldl_getD _ _ _ (by simp)]
        simp [List.getD_eq_getElem?_getD]
      rw [hpre]
      refine ⟨?_, x.2⟩
      apply List.ext_getElem
      · show (C.gates.foldl wstep (List.ofFn x.1)).length = _
        rw [foldl_length]; simp; rfl
      · intro i h1 h2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    · -- injective
      intro x x' hxx
      have h := congrArg Subtype.val hxx
      apply Subtype.ext
      funext i
      have hi := congrFun h (Fin.castAdd C.size i)
      have e : ∀ y : Fin r → Bool, (C.wires (List.ofFn y)).getD (Fin.castAdd C.size i).val false = y i := by
        intro y
        show (C.gates.foldl wstep (List.ofFn y)).getD i.val false = y i
        rw [foldl_getD _ _ _ (by simp)]
        simp [List.getD_eq_getElem?_getD]
      simp only at hi
      rw [e x.1, e x'.1] at hi
      exact hi
    · -- surjective
      rintro ⟨a, ha⟩
      obtain ⟨h1, h2⟩ := (sat_formula C r a).mp ((hsat a).mp ha)
      refine ⟨⟨fun i : Fin r => a (Fin.castAdd C.size i), h2⟩, ?_⟩
      apply Subtype.ext
      funext i
      show (C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i))).getD i.val false = a i
      rw [h1]
      simp [List.getD_eq_getElem?_getD]

/-! ### Variables in `Fin n`, every variable occurring, clause count independent of the number of inputs -/

/-- The semantic count: assignments that are the wire values of an accepting input. -/
theorem card_sem (C : Circuit) (r : ℕ) :
    Fintype.card {a : Fin (r + C.size) → Bool //
        C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a ∧
        C.eval (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = true} =
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} := by
  classical
  have e : ∀ (y : Fin r → Bool) (i : Fin r),
      (C.wires (List.ofFn y)).getD (Fin.castAdd C.size i).val false = y i := by
    intro y i
    show (C.gates.foldl wstep (List.ofFn y)).getD i.val false = y i
    rw [foldl_getD _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD]
  refine Fintype.card_congr (Equiv.symm (Equiv.ofBijective
    (fun x : {x : Fin r → Bool // C.eval (List.ofFn x) = true} =>
      (⟨fun i => (C.wires (List.ofFn x.1)).getD i.val false, ?_⟩ :
        {a : Fin (r + C.size) → Bool //
          C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a ∧
          C.eval (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = true})) ⟨?_, ?_⟩))
  · have hpre : (fun i : Fin r => (C.wires (List.ofFn x.1)).getD (Fin.castAdd C.size i).val false) = x.1 :=
      funext fun i => e x.1 i
    rw [hpre]
    refine ⟨?_, x.2⟩
    apply List.ext_getElem
    · show (C.gates.foldl wstep (List.ofFn x.1)).length = _
      rw [foldl_length]; simp; rfl
    · intro i h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  · intro x x' hxx
    have h := congrArg Subtype.val hxx
    apply Subtype.ext
    funext i
    have hi := congrFun h (Fin.castAdd C.size i)
    simp only at hi
    rw [e x.1, e x'.1] at hi
    exact hi
  · rintro ⟨a, h1, h2⟩
    refine ⟨⟨fun i : Fin r => a (Fin.castAdd C.size i), h2⟩, ?_⟩
    apply Subtype.ext
    funext i
    show (C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i))).getD i.val false = a i
    rw [h1]
    simp [List.getD_eq_getElem?_getD]

/-- The formula without the tautologies. -/
def core (C : Circuit) (r : ℕ) : List Clause :=
  (cls C.gates r ++ [outClause (r + C.size) C.output]).dedup

theorem sat_core (C : Circuit) (r : ℕ) (a : Fin (r + C.size) → Bool) :
    SatN (ext a) (core C r) ↔
      C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a ∧
      C.eval (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = true := by
  have hd : SatN (ext a) (core C r) ↔
      SatN (ext a) (cls C.gates r ++ [outClause (r + C.size) C.output]) := by
    unfold SatN core
    simp only [List.mem_dedup]
  rw [hd, satN_append, sat_cls, sat_out, ext_range_pre]
  have hsz : r + C.gates.length = r + C.size := rfl
  rw [hsz, ext_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval
    rw [show C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a from h1]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval at h2
    rw [h1] at h2
    exact h2

theorem core_shape (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) :
    ∀ cl ∈ core C r, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < r + C.size := by
  intro cl hcl
  unfold core at hcl
  rw [List.mem_dedup, List.mem_append] at hcl
  rcases hcl with h | h
  · exact cls_shape C.gates r hC cl h
  · have : cl = outClause (r + C.size) C.output := by simpa using h
    rw [this]
    unfold outClause
    split_ifs with ho
    · exact ⟨by simp, fun l hl => by have : l = (C.output, true) := by simpa using hl
                                     rw [this]; exact ho⟩
    · exact ⟨by simp, fun l hl => by simp at hl⟩

theorem core_length (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) :
    (core C r).length ≤ 4 * C.size + 1 := by
  unfold core
  refine (List.dedup_sublist _).length_le.trans ?_
  have := cls_length C.gates r hC
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hs : C.gates.length = C.size := rfl
  omega

/-- **Renaming the occurring variables.** A clause list over variables below `N` becomes a clause list over
`Fin n'`, `n'` the number of variables that occur, with every variable occurring; the count over `Fin N`
is `2^(N - n')` times the count over `Fin n'`. -/
theorem rename_count (N : ℕ) (ψ : List Clause) (hb : ∀ cl ∈ ψ, ∀ l ∈ cl, l.1 < N) :
    ∃ (n' : ℕ) (φ : List (List (Fin n' × Bool))), n' ≤ N ∧ φ.Nodup ∧ φ.length ≤ ψ.length ∧
      (∀ cl ∈ φ, ∃ cl0 ∈ ψ, cl.length = cl0.length) ∧
      (∀ i : Fin n', ∃ cl ∈ φ, ∃ l ∈ cl, l.1 = i) ∧
      Fintype.card {a : Fin N → Bool // SatN (ext a) ψ} =
        2 ^ (N - n') * (Finset.univ.filter fun b : Fin n' → Bool => ∀ cl ∈ φ, ∃ l ∈ cl, b l.1 = l.2).card := by
  classical
  let U : Finset (Fin N) := Finset.univ.filter fun v => ∃ cl ∈ ψ, ∃ l ∈ cl, l.1 = v.val
  let eU : {v // v ∈ U} ≃ Fin U.card := U.equivFin
  have hmem : ∀ (cl : Clause) (hcl : cl ∈ ψ) (l : ℕ × Bool) (hl : l ∈ cl),
      (⟨l.1, hb cl hcl l hl⟩ : Fin N) ∈ U := by
    intro cl hcl l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cl, hcl, l, hl, rfl⟩
  let ren : (cl : Clause) → cl ∈ ψ → List (Fin U.card × Bool) := fun cl hcl =>
    cl.attach.map fun l => (eU ⟨⟨l.1.1, hb cl hcl l.1 l.2⟩, hmem cl hcl l.1 l.2⟩, l.1.2)
  let φ0 : List (List (Fin U.card × Bool)) := ψ.attach.map fun cl => ren cl.1 cl.2
  refine ⟨U.card, φ0.dedup, ?_, List.nodup_dedup _, ?_, ?_, ?_, ?_⟩
  · calc U.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := by simp
  · refine (List.dedup_sublist _).length_le.trans ?_
    simp [φ0]
  · intro cl hcl
    rw [List.mem_dedup] at hcl
    obtain ⟨cl0, -, rfl⟩ := List.mem_map.mp hcl
    exact ⟨cl0.1, cl0.2, by simp [ren]⟩
  · intro i
    obtain ⟨cl, hcl, l, hl, hv⟩ := (Finset.mem_filter.mp (eU.symm i).2).2
    refine ⟨ren cl hcl, List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩),
      (eU ⟨⟨l.1, hb cl hcl l hl⟩, hmem cl hcl l hl⟩, l.2),
      List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    show eU ⟨⟨l.1, hb cl hcl l hl⟩, hmem cl hcl l hl⟩ = i
    have : (⟨⟨l.1, hb cl hcl l hl⟩, hmem cl hcl l hl⟩ : {v // v ∈ U}) = eU.symm i :=
      Subtype.ext (Fin.ext hv)
    rw [this, Equiv.apply_symm_apply]
  · -- the count
    let E : (Fin N → Bool) ≃ (Fin U.card → Bool) × ({v : Fin N // ¬ v ∈ U} → Bool) :=
      (Equiv.piEquivPiSubtypeProd (fun v : Fin N => v ∈ U) (fun _ => Bool)).trans
        (Equiv.prodCongr (Equiv.arrowCongr eU (Equiv.refl Bool)) (Equiv.refl _))
    have hE : ∀ (a : Fin N → Bool) (u : {v // v ∈ U}), (E a).1 (eU u) = a u.1 := by
      intro a u
      simp [E, Equiv.arrowCongr]
    have hsat : ∀ a : Fin N → Bool,
        SatN (ext a) ψ ↔ ∀ cl ∈ φ0.dedup, ∃ l ∈ cl, (E a).1 l.1 = l.2 := by
      intro a
      unfold SatN
      constructor
      · intro h cl hcl
        rw [List.mem_dedup] at hcl
        obtain ⟨cl0, -, rfl⟩ := List.mem_map.mp hcl
        obtain ⟨l, hl, he⟩ := h cl0.1 cl0.2
        refine ⟨(eU ⟨⟨l.1, hb cl0.1 cl0.2 l hl⟩, hmem cl0.1 cl0.2 l hl⟩, l.2),
          List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        show (E a).1 (eU _) = l.2
        rw [hE]
        simpa [ext, hb cl0.1 cl0.2 l hl] using he
      · intro h cl hcl
        obtain ⟨l', hl', he⟩ := h (ren cl hcl)
          (List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩))
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl'
        refine ⟨l.1, l.2, ?_⟩
        have he' : (E a).1 (eU ⟨⟨l.1.1, hb cl hcl l.1 l.2⟩, hmem cl hcl l.1 l.2⟩) = l.1.2 := he
        rw [hE] at he'
        simpa [ext, hb cl hcl l.1 l.2] using he'
    have h1 : Fintype.card {a : Fin N → Bool // SatN (ext a) ψ} =
        Fintype.card {p : (Fin U.card → Bool) × ({v : Fin N // ¬ v ∈ U} → Bool) //
          ∀ cl ∈ φ0.dedup, ∃ l ∈ cl, p.1 l.1 = l.2} :=
      Fintype.card_congr (E.subtypeEquiv (fun a => hsat a))
    have h2 : Fintype.card {p : (Fin U.card → Bool) × ({v : Fin N // ¬ v ∈ U} → Bool) //
          ∀ cl ∈ φ0.dedup, ∃ l ∈ cl, p.1 l.1 = l.2} =
        Fintype.card ({b : Fin U.card → Bool // ∀ cl ∈ φ0.dedup, ∃ l ∈ cl, b l.1 = l.2} ×
          ({v : Fin N // ¬ v ∈ U} → Bool)) :=
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun b : Fin U.card → Bool => ∀ cl ∈ φ0.dedup, ∃ l ∈ cl, b l.1 = l.2))
    have h3 : Fintype.card ({v : Fin N // ¬ v ∈ U} → Bool) = 2 ^ (N - U.card) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
      congr 2
      simp
    rw [h1, h2, Fintype.card_prod, h3, Fintype.card_subtype, Nat.mul_comm]

/-- **Count identity with variables in `Fin n`**, in the form of the hypotheses of a `#k`-SAT counting
theorem: clauses of width at most 3, none repeated, every variable occurring, at most `4 * C.size + 1` clauses
whatever the number `r` of inputs. -/
theorem tseitin_fin (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) :
    ∃ (n' : ℕ) (φ : List (List (Fin n' × Bool))), n' ≤ r + C.size ∧ φ.Nodup ∧
      φ.length ≤ 4 * C.size + 1 ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
      (∀ i : Fin n', ∃ cl ∈ φ, ∃ l ∈ cl, l.1 = i) ∧
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} =
        2 ^ (r + C.size - n') *
          (Finset.univ.filter fun b : Fin n' → Bool => ∀ cl ∈ φ, ∃ l ∈ cl, b l.1 = l.2).card := by
  obtain ⟨n', φ, h1, h2, h3, h4, h5, h6⟩ :=
    rename_count (r + C.size) (core C r) (fun cl hcl l hl => (core_shape C hC r cl hcl).2 l hl)
  refine ⟨n', φ, h1, h2, h3.trans (core_length C hC r), ?_, h5, ?_⟩
  · intro cl hcl
    obtain ⟨cl0, hcl0, he⟩ := h4 cl hcl
    rw [he]; exact (core_shape C hC r cl0 hcl0).1
  · rw [← h6, ← card_sem C r]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun a => sat_core C r a))).symm

end SP311

-- ===== SP312 part Formula =====
/-!
# The formula of a regular circuit (own definitions; no outside file is imported)

A circuit on `r` inputs is *regular* if every gate reads exactly two wires that exist before it, every input
is read by some gate, and the output wire exists. For such a circuit the gate-by-gate formula (four clauses of
three literals per gate, and one clause for the output) has no repeated clause, every variable occurs, and its
number of satisfying assignments is the number of accepting inputs.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311

/-- Every gate of the list, placed from position `off` on, reads exactly two earlier wires. -/
def RegL : List Gate → ℕ → Prop
  | [], _ => True
  | g :: gs, off => (∃ i1 i2, g.inputs = [i1, i2] ∧ i1 < off ∧ i2 < off) ∧ RegL gs (off + 1)

/-- A regular circuit on `r` inputs. -/
def Reg (C : Circuit) (r : ℕ) : Prop :=
  RegL C.gates r ∧ (∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) ∧ C.output < r + C.size

/-- The clause of the gate at `off` for the input values `a`, `b`. -/
def cl4 (off : ℕ) (op : GateOp) (i1 i2 : ℕ) (a b : Bool) : Clause :=
  [(off, op.eval [a, b]), (i1, !a), (i2, !b)]

theorem gate_explicit (off : ℕ) (g : Gate) (i1 i2 : ℕ) (hg : g.inputs = [i1, i2]) (h1 : i1 < off)
    (h2 : i2 < off) :
    gateClauses off g = [cl4 off g.op i1 i2 false false, cl4 off g.op i1 i2 true false,
      cl4 off g.op i1 i2 false true, cl4 off g.op i1 i2 true true] := by
  unfold gateClauses srcs
  rw [hg]
  simp [h1, h2, allL, forbid, fill, cl4]

/-- The variable of the first literal. -/
def hv (cl : Clause) : ℕ := (cl.headD (0, false)).1

theorem cls_facts : ∀ (gs : List Gate) (off : ℕ), RegL gs off →
    (cls gs off).length = 4 * gs.length ∧ (cls gs off).Nodup ∧
    (∀ cl ∈ cls gs off, cl.length = 3 ∧ off ≤ hv cl ∧ ∀ l ∈ cl, l.1 < off + gs.length) ∧
    (∀ j < gs.length, ∃ cl ∈ cls gs off, ∃ l ∈ cl, l.1 = off + j) ∧
    (∀ g ∈ gs, ∀ v ∈ g.inputs, ∃ cl ∈ cls gs off, ∃ l ∈ cl, l.1 = v) := by
  intro gs
  induction gs with
  | nil => intro off _; simp [cls]
  | cons g gs ih =>
    intro off h
    obtain ⟨⟨i1, i2, hg, h1, h2⟩, hrest⟩ := h
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (off + 1) hrest
    have he := gate_explicit off g i1 i2 hg h1 h2
    have hmem : ∀ cl ∈ gateClauses off g, cl.length = 3 ∧ hv cl = off ∧ ∀ l ∈ cl, l.1 < off + 1 := by
      intro cl hcl
      rw [he] at hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, rfl, fun l hl => ?_⟩ <;>
        simp only [cl4, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;> simp <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [cls, List.length_append, a1, he, List.length_cons, List.length_nil]; omega
    · simp only [cls]
      rw [List.nodup_append]
      refine ⟨?_, a2, ?_⟩
      · rw [he]
        simp [cl4]
      · intro x hx y hy hxy
        have b1 := (hmem x hx).2.1
        have b2 := (a3 y hy).2.1
        rw [hxy] at b1
        omega
    · intro cl hcl
      simp only [cls, List.mem_append] at hcl
      rcases hcl with h | h
      · obtain ⟨c1, c2, c3⟩ := hmem cl h
        exact ⟨c1, by omega, fun l hl => by have := c3 l hl; simp only [List.length_cons]; omega⟩
      · obtain ⟨c1, c2, c3⟩ := a3 cl h
        exact ⟨c1, by omega, fun l hl => by have := c3 l hl; simp only [List.length_cons]; omega⟩
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · refine ⟨cl4 off g.op i1 i2 false false, ?_, (off, g.op.eval [false, false]), by simp [cl4], rfl⟩
        simp only [cls, List.mem_append]
        left; rw [he]; simp
      · obtain ⟨cl, hcl, l, hl, hv'⟩ := a4 (j - 1) (by simp only [List.length_cons] at hj; omega)
        refine ⟨cl, ?_, l, hl, by omega⟩
        simp only [cls, List.mem_append]; right; exact hcl
    · intro g' hg' v hv'
      rcases List.mem_cons.mp hg' with rfl | hg''
      · rw [hg] at hv'
        have hv2 : v = i1 ∨ v = i2 := by simpa using hv'
        rcases hv2 with rfl | rfl
        · refine ⟨cl4 off g'.op v i2 false false, ?_, (v, !false), by simp [cl4], rfl⟩
          simp only [cls, List.mem_append]
          left; rw [he]; simp
        · refine ⟨cl4 off g'.op i1 v false false, ?_, (v, !false), by simp [cl4], rfl⟩
          simp only [cls, List.mem_append]
          left; rw [he]; simp
      · obtain ⟨cl, hcl, l, hl, hlv⟩ := a5 g' hg'' v hv'
        refine ⟨cl, ?_, l, hl, hlv⟩
        simp only [cls, List.mem_append]; right; exact hcl

/-- The formula of a circuit on `r` inputs, with variables as natural numbers. -/
def psi (C : Circuit) (r : ℕ) : List Clause := cls C.gates r ++ [[(C.output, true), (C.output, true)]]

theorem sat_psi (C : Circuit) (r : ℕ) (hout : C.output < r + C.size) (a : Fin (r + C.size) → Bool) :
    SatN (ext a) (psi C r) ↔
      C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a ∧
      C.eval (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = true := by
  have ho : SatN (ext a) [[(C.output, true), (C.output, true)]] ↔
      ((List.range (r + C.size)).map (ext a)).getD C.output false = true := by
    rw [pre_getD, if_pos hout]
    unfold SatN
    simp
  unfold psi
  rw [satN_append, sat_cls, ho, ext_range_pre]
  have hsz : r + C.gates.length = r + C.size := rfl
  rw [hsz, ext_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval
    rw [show C.wires (List.ofFn fun i : Fin r => a (Fin.castAdd C.size i)) = List.ofFn a from h1]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    unfold Circuit.eval at h2
    rw [h1] at h2
    exact h2

theorem psi_facts (C : Circuit) (r : ℕ) (h : Reg C r) :
    (psi C r).length = 4 * C.size + 1 ∧ (psi C r).Nodup ∧
    (∀ cl ∈ psi C r, cl.length ≤ 3 ∧ ∀ l ∈ cl, l.1 < r + C.size) ∧
    (∀ v < r + C.size, ∃ cl ∈ psi C r, ∃ l ∈ cl, l.1 = v) := by
  obtain ⟨hreg, hin, hout⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := cls_facts C.gates r hreg
  have hs : C.gates.length = C.size := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [psi, List.length_append, a1, List.length_cons, List.length_nil, hs]
  · unfold psi
    rw [List.nodup_append]
    refine ⟨a2, by simp, ?_⟩
    intro x hx y hy hxy
    have := (a3 x hx).1
    have hy' : y = [(C.output, true), (C.output, true)] := by simpa using hy
    rw [hxy, hy'] at this
    simp at this
  · intro cl hcl
    simp only [psi, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with h | rfl
    · obtain ⟨c1, -, c3⟩ := a3 cl h
      exact ⟨by omega, fun l hl => by have := c3 l hl; rw [hs] at this; exact this⟩
    · refine ⟨by simp, fun l hl => ?_⟩
      have : l = (C.output, true) := by simpa using hl
      rw [this]; exact hout
  · intro v hv'
    by_cases hvr : v < r
    · obtain ⟨g, hg, hvg⟩ := hin v hvr
      obtain ⟨cl, hcl, l, hl, hlv⟩ := a5 g hg v hvg
      exact ⟨cl, by simp only [psi, List.mem_append]; left; exact hcl, l, hl, hlv⟩
    · obtain ⟨cl, hcl, l, hl, hlv⟩ := a4 (v - r) (by rw [hs]; omega)
      exact ⟨cl, by simp only [psi, List.mem_append]; left; exact hcl, l, hl, by omega⟩

end SP312

-- ===== SP312 part Write =====
/-!
# Stage B, part 1: the function that writes the input word of the formula, and that it is polynomial-time

The circuit word is `pr N (pr W (pr r (pr out records)))`: `N` wires in unary, the field width `W` in unary,
the number `r` of inputs and the output index as `W`-bit numbers (lowest bit first), then per gate four
truth-table bits and two `W`-bit wire indices. `Tf` writes `1110`, `1^N 0`, then per gate four clauses of three
slots of `W + 1` bits, then the output clause.
-/

namespace SP312

open PEqualNP.Library SP271 SP271.Machines

/-! ### String functions from the 307 project (copied) -/

theorem tail_iter (m : ℕ) (l : List Bool) : List.tail^[m] l = l.drop m := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, ← List.drop_one, List.drop_drop, Nat.add_comm]

theorem PT_drop {fy fu : List Bool → List Bool} (hy : PT fy) (hu : PT fu) :
    PT (fun z => (fy z).drop (fu z).length) :=
  (PT.iter₂ PT.tail (fun y => by simp) hy hu).congr (fun z => tail_iter _ _)

theorem take_eq (m : ℕ) (y : List Bool) : (y.reverse.drop (y.drop m).length).reverse = y.take m := by
  rw [List.drop_reverse, List.reverse_reverse, List.length_drop]
  by_cases h : m ≤ y.length
  · congr 1; omega
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem PT_take {fy fu : List Bool → List Bool} (hy : PT fy) (hu : PT fu) :
    PT (fun z => (fy z).take (fu z).length) :=
  (PT.reverse.comp (PT_drop (PT.reverse.comp hy) (PT_drop hy hu))).congr (fun z => take_eq _ _)

theorem PT_dropC {fy : List Bool → List Bool} (hy : PT fy) (k : ℕ) : PT (fun z => (fy z).drop k) :=
  (PT_drop hy (PT.const (List.replicate k true))).congr (fun z => by simp)

theorem PT_takeC {fy : List Bool → List Bool} (hy : PT fy) (k : ℕ) : PT (fun z => (fy z).take k) :=
  (PT_take hy (PT.const (List.replicate k true))).congr (fun z => by simp)

/-! ### Slots -/

/-- The `W + 1` bits of the slot number of a literal on the variable with `W`-bit index `v`:
`2 v + 2` for a positive literal, `2 v + 1` for a negative one, lowest bit first. -/
def slotB (v : List Bool) (b : Bool) : List Bool := if b = true then false :: incS v else true :: v

theorem PT_slotT {fv : List Bool → List Bool} (hv : PT fv) : PT (fun z => slotB (fv z) true) :=
  (PT.append (PT.const [false]) (PT.incS.comp hv)).congr (fun z => by simp [slotB])

theorem PT_slotF {fv : List Bool → List Bool} (hv : PT fv) : PT (fun z => slotB (fv z) false) :=
  (PT.append (PT.const [true]) hv).congr (fun z => by simp [slotB])

theorem PT_slot {fv : List Bool → List Bool} {b : List Bool → Bool} (hv : PT fv)
    (hb : PT (fun z => [b z])) : PT (fun z => slotB (fv z) (b z)) :=
  (PT.ite hb (PT_slotT hv) (PT_slotF hv)).congr (fun z => by cases h : b z <;> simp [slotB, h])

theorem slotB_length (v : List Bool) (b : Bool) : (slotB v b).length = v.length + 1 := by
  unfold slotB; split_ifs <;> simp

/-- The bits of the four clauses of one gate. -/
def gateBits (tt cnt i1 i2 : List Bool) : List Bool :=
  slotB cnt (tt.getD 0 false) ++ slotB i1 true ++ slotB i2 true ++
  (slotB cnt (tt.getD 1 false) ++ slotB i1 false ++ slotB i2 true) ++
  (slotB cnt (tt.getD 2 false) ++ slotB i1 true ++ slotB i2 false) ++
  (slotB cnt (tt.getD 3 false) ++ slotB i1 false ++ slotB i2 false)

theorem gateBits_length (tt cnt i1 i2 : List Bool) :
    (gateBits tt cnt i1 i2).length = 4 * (cnt.length + 1) + 4 * (i1.length + 1) + 4 * (i2.length + 1) := by
  simp only [gateBits, List.length_append, slotB_length]; omega

theorem headD_drop (l : List Bool) (i : ℕ) : (l.drop i).headD false = l.getD i false := by
  simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

theorem PT_gateBits {ft fc f1 f2 : List Bool → List Bool} (ht : PT ft) (hc : PT fc) (h1 : PT f1)
    (h2 : PT f2) : PT (fun z => gateBits (ft z) (fc z) (f1 z) (f2 z)) := by
  have hb : ∀ i : ℕ, PT (fun z => [(ft z).getD i false]) := fun i =>
    (PT.head.comp (PT_dropC ht i)).congr (fun z => by rw [headD_drop])
  exact PT.append (PT.append (PT.append
    (PT.append (PT.append (PT_slot hc (hb 0)) (PT_slotT h1)) (PT_slotT h2))
    (PT.append (PT.append (PT_slot hc (hb 1)) (PT_slotF h1)) (PT_slotT h2)))
    (PT.append (PT.append (PT_slot hc (hb 2)) (PT_slotT h1)) (PT_slotF h2)))
    (PT.append (PT.append (PT_slot hc (hb 3)) (PT_slotF h1)) (PT_slotF h2))

/-! ### The loop over the gates -/

def sW (s : List Bool) : List Bool := fstS s
def sC (s : List Bool) : List Bool := fstS (sndS s)
def sR (s : List Bool) : List Bool := fstS (sndS (sndS s))
def sA (s : List Bool) : List Bool := sndS (sndS (sndS s))

theorem PT_sW : PT sW := PT.fst
theorem PT_sC : PT sC := PT.fst.comp PT.snd
theorem PT_sR : PT sR := PT.fst.comp (PT.snd.comp PT.snd)
theorem PT_sA : PT sA := PT.snd.comp (PT.snd.comp PT.snd)

/-- The next state when a gate record is present. -/
def stepBody (s : List Bool) : List Bool :=
  pr (sW s) (pr (incS (sC s)) (pr ((((sR s).drop 4).drop (sW s).length).drop (sW s).length)
    (sA s ++ gateBits ((sR s).take 4) (sC s) (((sR s).drop 4).take (sW s).length)
      ((((sR s).drop 4).drop (sW s).length).take (sW s).length))))

/-- One step: consume one gate record, if any. -/
def stepG (s : List Bool) : List Bool := if (sR s).isEmpty = true then s else stepBody s

theorem PT_stepBody : PT stepBody := by
  have hd4 := PT_dropC PT_sR 4
  have hdw := PT_drop hd4 PT_sW
  exact PT.pair PT_sW (PT.pair (PT.incS.comp PT_sC) (PT.pair (PT_drop hdw PT_sW)
    (PT.append PT_sA (PT_gateBits (PT_takeC PT_sR 4) PT_sC (PT_take hd4 PT_sW) (PT_take hdw PT_sW)))))

theorem PT_stepG : PT stepG :=
  PT.ite (b := fun s => (sR s).isEmpty) (PT.isEmpty.comp PT_sR) PT.id PT_stepBody

/-- The growth measure of the loop. -/
def mG (s : List Bool) : ℕ := 4 * ((sC s).length + 1) + 8 * ((sW s).length + 1) + 3

theorem sW_stepG (s : List Bool) : sW (stepG s) = sW s := by
  unfold stepG; split_ifs
  · rfl
  · simp [stepBody, sW]

theorem sC_stepG_length (s : List Bool) : (sC (stepG s)).length = (sC s).length := by
  unfold stepG; split_ifs
  · rfl
  · simp [stepBody, sC]

theorem mG_stepG (s : List Bool) : mG (stepG s) ≤ mG s := by
  unfold mG; rw [sW_stepG, sC_stepG_length]

theorem stepG_length (s : List Bool) : (stepG s).length ≤ s.length + mG s := by
  unfold stepG
  split_ifs
  · omega
  · have d1 := fst_decomp s
    have d2 := fst_decomp (sndS s)
    have d3 := fst_decomp (sndS (sndS s))
    unfold stepBody mG
    rw [pr_length, pr_length, pr_length, List.length_append, gateBits_length, incS_length]
    simp only [List.length_drop, List.length_take, sW, sC, sR, sA] at *
    omega

theorem mG_le (s : List Bool) : mG s ≤ 12 * s.length + 15 := by
  have d1 := fst_decomp s
  have d2 := fst_decomp (sndS s)
  unfold mG sC sW
  omega

/-- **The writer.** -/
def Tf (u : List Bool) : List Bool :=
  [true, true, true, false] ++ fstS u ++ [false] ++
    sA (stepG^[(fstS u).length] (pr (fstS (sndS u)) (pr (fstS (sndS (sndS u)))
      (pr (sndS (sndS (sndS (sndS u)))) [])))) ++
    (slotB (fstS (sndS (sndS (sndS u)))) true ++ slotB (fstS (sndS (sndS (sndS u)))) true ++
      ((fstS (sndS u)).map (fun _ => false) ++ [false]))

theorem PT_Tf : PT Tf := by
  have hN : PT (fun u => fstS u) := PT.fst
  have hW : PT (fun u => fstS (sndS u)) := PT.fst.comp PT.snd
  have hr : PT (fun u => fstS (sndS (sndS u))) := PT.fst.comp (PT.snd.comp PT.snd)
  have ho : PT (fun u => fstS (sndS (sndS (sndS u)))) := PT.fst.comp (PT.snd.comp (PT.snd.comp PT.snd))
  have hrec : PT (fun u => sndS (sndS (sndS (sndS u)))) :=
    PT.snd.comp (PT.snd.comp (PT.snd.comp PT.snd))
  have hinit : PT (fun u => pr (fstS (sndS u)) (pr (fstS (sndS (sndS u)))
      (pr (sndS (sndS (sndS (sndS u)))) []))) :=
    PT.pair hW (PT.pair hr (PT.pair hrec (PT.const [])))
  have hloop : PT (fun u => stepG^[(fstS u).length] (pr (fstS (sndS u)) (pr (fstS (sndS (sndS u)))
      (pr (sndS (sndS (sndS (sndS u)))) [])))) :=
    ((PT.iter PT_stepG mG 15 mG_stepG stepG_length (fun y => by have := mG_le y; omega)).comp
      (PT.pair hinit hN)).congr (fun z => by simp)
  exact PT.append (PT.append (PT.append (PT.append (PT.const [true, true, true, false]) hN)
    (PT.const [false])) (PT_sA.comp hloop))
    (PT.append (PT.append (PT_slotT ho) (PT_slotT ho))
      (PT.append ((PT.map (fun _ => false)).comp hW) (PT.const [false])))

end SP312

-- ===== SP312 part Correct =====
/-!
# Stage B, part 2: the writer produces the word of the formula

Own definitions only: `encN` is the clause part of the input word for clauses over natural-number variables,
`encC` the circuit word. `Tf_encC`: for a regular circuit, `Tf (encC C r)` is `1110`, `1^N 0`, and the clause
bits of `psi C r` with fields of `log2 (2 N) + 1` bits.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311 SP271

/-- `w` bits of `x`, lowest first. -/
def bitsW (w x : ℕ) : List Bool := (List.range w).map x.testBit

theorem bitsW_length (w x : ℕ) : (bitsW w x).length = w := by simp [bitsW]

theorem bitsW_succ (w x : ℕ) : bitsW (w + 1) x = x.testBit 0 :: bitsW w (x / 2) := by
  unfold bitsW
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.testBit_succ]

theorem val_bitsW : ∀ (w x : ℕ), val (bitsW w x) = x % 2 ^ w := by
  intro w
  induction w with
  | zero => intro x; simp [bitsW, val, Nat.mod_one]
  | succ w ih =>
    intro x
    rw [bitsW_succ, val, ih, pow_succ', Nat.mod_mul, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem incS_bitsW (w x : ℕ) (h : x + 1 < 2 ^ w) : incS (bitsW w x) = bitsW w (x + 1) := by
  refine val_inj _ _ (by simp [bitsW_length]) ?_
  rw [val_incS, val_bitsW, val_bitsW, bitsW_length, Nat.mod_eq_of_lt (by omega : x < 2 ^ w),
    Nat.mod_eq_of_lt h]

theorem bitsW_zero (w : ℕ) : bitsW w 0 = List.replicate w false := by
  unfold bitsW
  rw [List.eq_replicate_iff]
  exact ⟨by simp, fun b hb => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb; simp⟩

/-- The slot number of a literal: 0 for none, `2 v + 1` for a negative and `2 v + 2` for a positive one. -/
def slotN : Option (ℕ × Bool) → ℕ
  | none => 0
  | some l => 2 * l.1 + 1 + l.2.toNat

theorem slotB_spec (w v : ℕ) (b : Bool) (h : v + 1 < 2 ^ w) :
    slotB (bitsW w v) b = bitsW (w + 1) (slotN (some (v, b))) := by
  cases b with
  | false =>
    have e : slotN (some (v, false)) = 2 * v + 1 := by simp [slotN]
    rw [e, bitsW_succ]
    have h1 : (2 * v + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    have h2 : (2 * v + 1) / 2 = v := by omega
    simp [slotB, h1, h2]
  | true =>
    have e : slotN (some (v, true)) = 2 * v + 2 := by simp [slotN]
    rw [e, bitsW_succ]
    have h1 : (2 * v + 2).testBit 0 = false := by simp [Nat.testBit_zero]
    have h2 : (2 * v + 2) / 2 = v + 1 := by omega
    simp [slotB, h1, h2, incS_bitsW w v h]

/-- The clause part of the input word: per clause `k` fields of `W` bits. -/
def encN (k W : ℕ) (ψ : List Clause) : List Bool :=
  ψ.flatMap fun C => (List.range k).flatMap fun j => bitsW W (slotN C[j]?)

theorem encN_append (k W : ℕ) (ψ ψ' : List Clause) : encN k W (ψ ++ ψ') = encN k W ψ ++ encN k W ψ' := by
  simp [encN]

theorem encN_three (W : ℕ) (l0 l1 l2 : ℕ × Bool) :
    encN 3 W [[l0, l1, l2]] = bitsW W (slotN (some l0)) ++ bitsW W (slotN (some l1)) ++
      bitsW W (slotN (some l2)) := by
  simp [encN, List.range_succ]

/-- The truth-table bits of a gate operation. -/
def ttBits (op : GateOp) : List Bool :=
  [op.eval [false, false], op.eval [true, false], op.eval [false, true], op.eval [true, true]]

/-- The record of one gate: truth table and two wire indices. -/
def rec1 (w : ℕ) (g : Gate) : List Bool :=
  ttBits g.op ++ bitsW w (g.inputs.getD 0 0) ++ bitsW w (g.inputs.getD 1 0)

/-- The records of a gate list. -/
def recs (w : ℕ) (gs : List Gate) : List Bool := gs.flatMap (rec1 w)

/-- **The circuit word.** -/
def encC (C : Circuit) (r : ℕ) : List Bool :=
  pr (List.replicate (r + C.size) true) (pr (List.replicate (Nat.log2 (2 * (r + C.size))) true)
    (pr (bitsW (Nat.log2 (2 * (r + C.size))) r) (pr (bitsW (Nat.log2 (2 * (r + C.size))) C.output)
      (recs (Nat.log2 (2 * (r + C.size))) C.gates))))

theorem gateBits_spec (w off : ℕ) (g : Gate) (i1 i2 : ℕ) (hg : g.inputs = [i1, i2]) (h1 : i1 < off)
    (h2 : i2 < off) (hoff : off + 1 < 2 ^ w) :
    gateBits (ttBits g.op) (bitsW w off) (bitsW w i1) (bitsW w i2) = encN 3 (w + 1) (gateClauses off g) := by
  rw [gate_explicit off g i1 i2 hg h1 h2]
  have e : ∀ (a b c d : Clause), encN 3 (w + 1) [a, b, c, d] =
      encN 3 (w + 1) [a] ++ (encN 3 (w + 1) [b] ++ (encN 3 (w + 1) [c] ++ encN 3 (w + 1) [d])) := by
    intro a b c d; simp [encN]
  rw [e]
  simp only [cl4, encN_three]
  rw [← slotB_spec w off _ hoff, ← slotB_spec w off _ hoff, ← slotB_spec w off _ hoff,
    ← slotB_spec w off _ hoff, ← slotB_spec w i1 _ (by omega), ← slotB_spec w i1 _ (by omega),
    ← slotB_spec w i2 _ (by omega), ← slotB_spec w i2 _ (by omega)]
  simp [gateBits, ttBits]

theorem stepG_rec (w off : ℕ) (g : Gate) (i1 i2 : ℕ) (hg : g.inputs = [i1, i2]) (h1 : i1 < off)
    (h2 : i2 < off) (hoff : off + 1 < 2 ^ w) (R acc : List Bool) :
    stepG (pr (List.replicate w true) (pr (bitsW w off) (pr (rec1 w g ++ R) acc))) =
      pr (List.replicate w true) (pr (bitsW w (off + 1)) (pr R
        (acc ++ encN 3 (w + 1) (gateClauses off g)))) := by
  have hne : (rec1 w g ++ R).isEmpty = false := by simp [rec1, ttBits]
  have e0 : g.inputs.getD 0 0 = i1 := by rw [hg]; rfl
  have e1 : g.inputs.getD 1 0 = i2 := by rw [hg]; rfl
  have hrec : rec1 w g ++ R = ttBits g.op ++ (bitsW w i1 ++ (bitsW w i2 ++ R)) := by
    unfold rec1
    rw [e0, e1]
    simp
  have t4 : (rec1 w g ++ R).take 4 = ttBits g.op := by rw [hrec]; simp [ttBits]
  have d4 : (rec1 w g ++ R).drop 4 = bitsW w i1 ++ (bitsW w i2 ++ R) := by rw [hrec]; simp [ttBits]
  have tw1 : (bitsW w i1 ++ (bitsW w i2 ++ R)).take w = bitsW w i1 := by
    rw [List.take_left' (bitsW_length w i1)]
  have dw1 : (bitsW w i1 ++ (bitsW w i2 ++ R)).drop w = bitsW w i2 ++ R := by
    rw [List.drop_left' (bitsW_length w i1)]
  have tw2 : (bitsW w i2 ++ R).take w = bitsW w i2 := by rw [List.take_left' (bitsW_length w i2)]
  have dw2 : (bitsW w i2 ++ R).drop w = R := by rw [List.drop_left' (bitsW_length w i2)]
  unfold stepG
  simp only [sR, sW, sC, sA, stepBody, fstS_pr, sndS_pr, hne, Bool.false_eq_true, if_false,
    List.length_replicate, t4, d4, tw1, dw1, tw2, dw2]
  rw [incS_bitsW w off hoff, gateBits_spec w off g i1 i2 hg h1 h2 hoff]

theorem stepG_done (Wl c acc : List Bool) : stepG (pr Wl (pr c (pr [] acc))) = pr Wl (pr c (pr [] acc)) := by
  simp [stepG, sR]

theorem stepG_iter (w : ℕ) : ∀ (gs : List Gate) (off k : ℕ) (acc : List Bool), RegL gs off →
    off + gs.length < 2 ^ w →
    stepG^[gs.length + k] (pr (List.replicate w true) (pr (bitsW w off) (pr (recs w gs) acc))) =
      pr (List.replicate w true) (pr (bitsW w (off + gs.length)) (pr []
        (acc ++ encN 3 (w + 1) (cls gs off)))) := by
  intro gs
  induction gs with
  | nil =>
    intro off k acc _ _
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero, recs, List.flatMap_nil, cls, encN,
      List.append_nil]
    exact Function.iterate_fixed (stepG_done _ _ _) k
  | cons g gs ih =>
    intro off k acc hreg hlt
    obtain ⟨⟨i1, i2, hg, h1, h2⟩, hrest⟩ := hreg
    have hlen : (g :: gs).length + k = (gs.length + k) + 1 := by simp only [List.length_cons]; omega
    have hrecs : recs w (g :: gs) = rec1 w g ++ recs w gs := by simp [recs]
    rw [hlen, Function.iterate_succ_apply, hrecs,
      stepG_rec w off g i1 i2 hg h1 h2 (by simp only [List.length_cons] at hlt; omega),
      ih (off + 1) k _ hrest (by simp only [List.length_cons] at hlt; omega)]
    simp only [cls, encN_append, List.length_cons, List.append_assoc]
    congr 3
    omega

theorem lt_pow_log2 (N : ℕ) (hN : 1 ≤ N) : N < 2 ^ Nat.log2 (2 * N) := by
  have h := Nat.lt_log2_self (n := 2 * N)
  rw [pow_succ] at h
  omega

/-- **The writer is correct on regular circuits.** -/
theorem Tf_encC (C : Circuit) (r : ℕ) (h : Reg C r) (hN : 1 ≤ r + C.size) :
    Tf (encC C r) = [true, true, true, false] ++ List.replicate (r + C.size) true ++ [false] ++
      encN 3 (Nat.log2 (2 * (r + C.size)) + 1) (psi C r) := by
  obtain ⟨hreg, -, hout⟩ := h
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = Nat.log2 (2 * (r + C.size)) := ⟨_, rfl⟩
  have hlt : r + C.size < 2 ^ w := hw ▸ lt_pow_log2 _ hN
  have hsz : C.gates.length = C.size := rfl
  have hit := stepG_iter w C.gates r r [] hreg (by rw [hsz]; exact hlt)
  have hcount : r + C.size = C.gates.length + r := by rw [hsz]; omega
  unfold Tf encC
  rw [← hw]
  simp only [fstS_pr, sndS_pr, List.length_replicate]
  rw [hcount, hit]
  simp only [sA, sndS_pr, List.nil_append]
  rw [← hcount]
  have hpsi : encN 3 (w + 1) (psi C r) = encN 3 (w + 1) (cls C.gates r) ++
      encN 3 (w + 1) [[(C.output, true), (C.output, true)]] := by
    unfold psi; rw [encN_append]
  have hlast : encN 3 (w + 1) [[(C.output, true), (C.output, true)]] =
      slotB (bitsW w C.output) true ++ slotB (bitsW w C.output) true ++
        ((List.replicate w true).map (fun _ => false) ++ [false]) := by
    rw [slotB_spec w C.output true (by omega)]
    have hz : (List.replicate w true).map (fun _ => false) ++ [false] = bitsW (w + 1) 0 := by
      rw [bitsW_zero, List.replicate_succ']
      simp
    rw [hz]
    simp [encN, List.range_succ, slotN]
  rw [hpsi, hlast]
  simp only [List.append_assoc]

end SP312

-- ===== SP312 part Plain =====
/-!
# The Fin-indexed formula and its input word, in own definitions (no outside file is imported)

`phiP C r h` is the formula of a regular circuit with literals in `Fin (r + C.size) × Bool`. `slotF`,
`encClausesF`, `encInputF`, `binaryF` restate, in this project's own words, the input and output words that
the counting theorem's statement describes (clause fields of `log2 (2 n) + 1` bits holding slot numbers, the
count in `n + 1` bits). `encInputF_phiP`: the writer `Tf` produces exactly `encInputF 3 (phiP C r h)`.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311 SP271

/-- A clause list with variables below `N`, as a formula of the counting theorem. -/
def toFin (N : ℕ) (ψ : List Clause) (hb : ∀ cl ∈ ψ, ∀ l ∈ cl, l.1 < N) : List (List (Fin N × Bool)) :=
  ψ.attach.map fun cl => cl.1.attach.map fun l => (⟨l.1.1, hb cl.1 cl.2 l.1 l.2⟩, l.1.2)

theorem toFin_back (N : ℕ) (ψ : List Clause) (hb : ∀ cl ∈ ψ, ∀ l ∈ cl, l.1 < N) :
    (toFin N ψ hb).map (fun cl => cl.map fun l => (l.1.val, l.2)) = ψ := by
  unfold toFin
  rw [List.map_map]
  have : ∀ cl : {cl // cl ∈ ψ},
      ((fun cl : List (Fin N × Bool) => cl.map fun l => (l.1.val, l.2)) ∘
        fun cl : {cl // cl ∈ ψ} => cl.1.attach.map fun l => ((⟨l.1.1, hb cl.1 cl.2 l.1 l.2⟩ : Fin N), l.1.2)) cl
        = cl.1 := by
    intro cl
    simp only [Function.comp, List.map_map]
    have h2 : ((fun l : Fin N × Bool => (l.1.val, l.2)) ∘
        fun l : {l // l ∈ cl.1} => ((⟨l.1.1, hb cl.1 cl.2 l.1 l.2⟩ : Fin N), l.1.2)) = Subtype.val := by
      funext l; rfl
    rw [h2, List.attach_map_subtype_val]
  rw [List.map_congr_left (fun cl _ => this cl), List.attach_map_subtype_val]

theorem toFin_facts (N : ℕ) (ψ : List Clause) (hb : ∀ cl ∈ ψ, ∀ l ∈ cl, l.1 < N) :
    (toFin N ψ hb).length = ψ.length ∧ (ψ.Nodup → (toFin N ψ hb).Nodup) ∧
    (∀ k, (∀ cl ∈ ψ, cl.length ≤ k) → ∀ cl ∈ toFin N ψ hb, cl.length ≤ k) ∧
    ((∀ v < N, ∃ cl ∈ ψ, ∃ l ∈ cl, l.1 = v) → (∀ i : Fin N, ∃ C ∈ toFin N ψ hb, ∃ l ∈ C, l.1 = i)) ∧
    ∀ a : Fin N → Bool, (∀ C ∈ toFin N ψ hb, ∃ l ∈ C, a l.1 = l.2) ↔ SatN (ext a) ψ := by
  have hback := toFin_back N ψ hb
  refine ⟨by simp [toFin], ?_, ?_, ?_, ?_⟩
  · intro hnd
    rw [← hback] at hnd
    exact List.Nodup.of_map _ hnd
  · intro k hk cl hcl
    obtain ⟨cl0, -, rfl⟩ := List.mem_map.mp hcl
    simpa using hk cl0.1 cl0.2
  · intro hocc i
    obtain ⟨cl, hcl, l, hl, hlv⟩ := hocc i.val i.isLt
    refine ⟨_, List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩,
      (⟨l.1, hb cl hcl l hl⟩, l.2), List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    exact Fin.ext hlv
  · intro a
    unfold SatN
    constructor
    · intro h cl hcl
      obtain ⟨l', hl', he⟩ := h _ (List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩)
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl'
      refine ⟨l.1, l.2, ?_⟩
      have hlt := hb cl hcl l.1 l.2
      simpa [ext, hlt] using he
    · intro h C hC
      obtain ⟨cl, -, rfl⟩ := List.mem_map.mp hC
      obtain ⟨l, hl, he⟩ := h cl.1 cl.2
      have hlt := hb cl.1 cl.2 l hl
      refine ⟨(⟨l.1, hlt⟩, l.2), List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      simpa [ext, hlt] using he


/-- The formula of a regular circuit with literals in `Fin (r + C.size) × Bool`. -/
def phiP (C : Circuit) (r : ℕ) (h : Reg C r) : List (List (Fin (r + C.size) × Bool)) :=
  toFin (r + C.size) (psi C r) (fun cl hcl l hl => ((psi_facts C r h).2.2.1 cl hcl).2 l hl)

/-- Length `4 g + 1`; clauses of at most three literals, none repeated; every variable occurs; the number of
satisfying assignments is the number of accepting inputs. -/
theorem phiP_facts (C : Circuit) (r : ℕ) (h : Reg C r) :
    (phiP C r h).length = 4 * C.size + 1 ∧
    ((∀ cl ∈ phiP C r h, cl.length ≤ 3) ∧ (phiP C r h).Nodup) ∧
    (∀ i : Fin (r + C.size), ∃ cl ∈ phiP C r h, ∃ l ∈ cl, l.1 = i) ∧
    (Finset.univ.filter fun a : Fin (r + C.size) → Bool => ∀ cl ∈ phiP C r h, ∃ l ∈ cl, a l.1 = l.2).card =
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} := by
  classical
  obtain ⟨p1, p2, p3, p4⟩ := psi_facts C r h
  obtain ⟨t1, t2, t3, t4, t5⟩ := toFin_facts (r + C.size) (psi C r)
    (fun cl hcl l hl => (p3 cl hcl).2 l hl)
  refine ⟨by unfold phiP; rw [t1, p1], ⟨t3 3 (fun cl hcl => (p3 cl hcl).1), t2 p2⟩, t4 p4, ?_⟩
  rw [← card_sem C r, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => (t5 a).trans (sat_psi C r h.2.2 a)))

/-! ### The words -/

/-- The slot number of a position of a clause. -/
def slotF {n : ℕ} : Option (Fin n × Bool) → ℕ
  | none => 0
  | some l => 2 * l.1.val + 1 + l.2.toNat

/-- `1^n 0`, then per clause `k` fields of `log2 (2 n) + 1` bits. -/
def encClausesF (k : ℕ) {n : ℕ} (φ : List (List (Fin n × Bool))) : List Bool :=
  List.replicate n true ++ false :: φ.flatMap fun C => (List.range k).flatMap fun j =>
    (List.range (Nat.log2 (2 * n) + 1)).map (slotF C[j]?).testBit

/-- `1^k 0`, then `encClausesF k φ`. -/
def encInputF (k : ℕ) {n : ℕ} (φ : List (List (Fin n × Bool))) : List Bool :=
  List.replicate k true ++ false :: encClausesF k φ

/-- The lowest `n + 1` bits of `c`, lowest first. -/
def binaryF (n c : ℕ) : List Bool := (List.range (n + 1)).map c.testBit

theorem slot_map {n : ℕ} (C : List (Fin n × Bool)) (j : ℕ) :
    slotN (C.map fun l => (l.1.val, l.2))[j]? = slotF C[j]? := by
  rw [List.getElem?_map]
  cases C[j]? <;> rfl

theorem encN_map {n : ℕ} (k W : ℕ) (φ : List (List (Fin n × Bool))) :
    encN k W (φ.map fun cl => cl.map fun l => (l.1.val, l.2)) =
      φ.flatMap fun C => (List.range k).flatMap fun j => (List.range W).map (slotF C[j]?).testBit := by
  unfold encN
  rw [List.flatMap_map]
  refine List.flatMap_congr fun C _ => ?_
  refine List.flatMap_congr fun j _ => ?_
  show bitsW W (slotN (C.map fun l => (l.1.val, l.2))[j]?) = _
  rw [slot_map]
  rfl

/-- **The writer produces the input word of the formula.** -/
theorem encInputF_phiP (C : Circuit) (r : ℕ) (h : Reg C r) (hN : 1 ≤ r + C.size) :
    Tf (encC C r) = encInputF 3 (phiP C r h) := by
  rw [Tf_encC C r h hN]
  unfold encInputF encClausesF phiP
  rw [← encN_map, toFin_back]
  simp [List.replicate]

end SP312

-- ===== SP312 part Compose =====
/-!
# Stage C: running a machine after the writer

`comp_partial`: a polynomial-time function `f` followed by any machine `M`. Whenever `M`, started on `f a`,
outputs `o` within `t` steps, the composite machine, started on `a`, outputs `o` within `P(|a|) + t` steps,
for one polynomial `P`. `M` need not compute a total function.
-/

namespace SP271.Machines

open Turing

theorem comp_partial {f : List Bool → List Bool}
    (c1 : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (M : TM2ComputableAux Bool Bool) :
    ∃ (M' : TM2ComputableAux Bool Bool) (P : Polynomial ℕ), ∀ (a o : List Bool) (t : ℕ),
      Nonempty (TM2OutputsInTime M.tm ((f a).map M.inputAlphabet.invFun)
        (some (o.map M.outputAlphabet.invFun)) t) →
      Nonempty (TM2OutputsInTime M'.tm (a.map M'.inputAlphabet.invFun)
        (some (o.map M'.outputAlphabet.invFun)) (P.eval a.length + t)) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → M.tm.Γ M.tm.k₀ := fun x => M.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (M.tm.Γ M.tm.k₀) :=
    if h : Nonempty (M.tm.Γ M.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (M.tm.Γ M.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (M.tm.Γ M.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let P : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) + Polynomial.C 2)
  refine ⟨{ tm := comp c1.tm M.tm φ d
            inputAlphabet := c1.inputAlphabet
            outputAlphabet := M.outputAlphabet }, P, ?_⟩
  rintro a o t ⟨r2⟩
  have r1 := c1.outputsFun a
  have hφ : (List.map c1.outputAlphabet.invFun (f a)).map φ = List.map M.inputAlphabet.invFun (f a) := by
    rw [List.map_map]
    refine List.map_congr_left fun y _ => ?_
    show M.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
    exact congrArg _ (c1.outputAlphabet.right_inv y)
  have h2 : (flip bind (TM2.step M.tm.m))^[r2.steps]
      (some (initList M.tm ((List.map c1.outputAlphabet.invFun (f a)).map φ))) =
      some (haltList M.tm (List.map M.outputAlphabet.invFun o)) := by
    rw [hφ]; exact r2.evals_in_steps
  obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
  have b1 := r1.steps_le_m
  have b2 := r2.steps_le_m
  simp only [List.length_map] at hlen b1
  have hmul : maxPush c1.tm * r1.steps ≤ maxPush c1.tm * Polynomial.eval a.length c1.time :=
    Nat.mul_le_mul_left _ b1
  refine ⟨⟨⟨n, hrun⟩, ?_⟩⟩
  refine hn.trans ?_
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    List.length_map]
  omega

end SP271.Machines

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **Stage C, plain form.** Let `M` be any machine that, for every regular circuit with at least one gate
and at least four wires, started on the input word of its formula, outputs the number of satisfying
assignments (in `n + 1` bits) within `t C r` steps. Then one machine `M'` and one polynomial `P` exist such
that `M'`, started on the circuit word `encC C r`, outputs the number of accepting inputs of `C` within
`P(|encC C r|) + t C r` steps. -/
theorem counts_circuit (M : TM2ComputableAux Bool Bool) (t : Circuit → ℕ → ℕ)
    (hM : ∀ (C : Circuit) (r : ℕ) (h : Reg C r), 1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M.tm ((encInputF 3 (phiP C r h)).map M.inputAlphabet.invFun)
        (some ((binaryF (r + C.size) (Finset.univ.filter fun a : Fin (r + C.size) → Bool =>
          ∀ cl ∈ phiP C r h, ∃ l ∈ cl, a l.1 = l.2).card).map M.outputAlphabet.invFun)) (t C r))) :
    ∃ (M' : TM2ComputableAux Bool Bool) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ), Reg C r →
      1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC C r).map M'.inputAlphabet.invFun)
        (some ((binaryF (r + C.size)
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC C r).length + t C r)) := by
  obtain ⟨c1⟩ := PT_Tf
  obtain ⟨M', P, hM'⟩ := comp_partial c1 M
  refine ⟨M', P, fun C r h hg hn => ?_⟩
  have h1 := hM C r h hg hn
  rw [(phiP_facts C r h).2.2.2, ← encInputF_phiP C r h (by omega)] at h1
  exact hM' _ _ _ h1

end SP312

-- ===== SP312 part Label =====
/-!
# The label is a function of the count

With `c` accepting inputs among `2^r` and `n ≥ 2`: if at most a `2^-n` fraction is rejected then `2 c > 2^r`,
and if at most a `2^-n` fraction is accepted then `2 c ≤ 2^r`. So comparing twice the count with `2^r`
gives the label of a circuit of the game.
-/

namespace SP312

theorem label_one (r n c : ℕ) (hn : 2 ≤ n) (hc : c ≤ 2 ^ r) (h : (2 ^ r - c) * 2 ^ n ≤ 2 ^ r) :
    2 ^ r < 2 * c := by
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hpos : 0 < 2 ^ r := by positivity
  have h1 : (2 ^ r - c) * 4 ≤ 2 ^ r := (Nat.mul_le_mul_left _ h4).trans h
  omega

theorem label_zero (r n c : ℕ) (hn : 1 ≤ n) (h : c * 2 ^ n ≤ 2 ^ r) : 2 * c ≤ 2 ^ r := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h1 : c * 2 ≤ 2 ^ r := (Nat.mul_le_mul_left _ h2).trans h
  omega

end SP312

-- ===== SP312 part PlainMain =====
/-!
# The conditional classifier with the hypothesis stated in this project's own definitions

`CountingHyp` restates, with the definitions of `SP312.Plain`, the counting theorem as the paper prints it
(Appendix E of "A 2^o(n) time algorithm for 3-SAT"): one machine and one constant `K` such that for every
`k ≥ 1`, `n ≥ 4` and every formula on `n` variables with clauses of at most `k` literals, none repeated, at
least two clauses and every variable occurring, the machine, started on `encInputF k φ`, outputs the number
of satisfying assignments in `n + 1` bits within `timeMinF K k m n` steps. No outside file is imported; that
this statement coincides with the outside Lean statement is checked separately (module `SP312.Final`).
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- Logarithm to base 2. -/
noncomputable def lgF (x : ℝ) : ℝ := Real.logb 2 x

/-- `k m / sqrt (log m)`. -/
noncomputable def expMF (k m : ℕ) : ℝ := (k : ℝ) * m / Real.sqrt (lgF m)

/-- `k^2 n log log n / sqrt (log n)`. -/
noncomputable def expNF (k n : ℕ) : ℝ := (k : ℝ) ^ 2 * n * lgF (lgF n) / Real.sqrt (lgF n)

/-- `2^(K min{k m / sqrt (log m), k^2 n log log n / sqrt (log n)})`, rounded down. -/
noncomputable def timeMinF (K k m n : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ ((K : ℝ) * min (expMF k m) (expNF k n))⌋₊

/-- The counting theorem, as a hypothesis in own definitions. -/
def CountingHyp : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (K : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ (k n : ℕ) (φ : List (List (Fin n × Bool))), 1 ≤ k →
      ((∀ C ∈ φ, C.length ≤ k) ∧ φ.Nodup) → 2 ≤ φ.length → 4 ≤ n →
      (∀ i : Fin n, ∃ C ∈ φ, ∃ l ∈ C, l.1 = i) →
      Nonempty (TM2OutputsInTime M.tm ((encInputF k φ).map M.inputAlphabet.invFun)
        (some ((binaryF n (Finset.univ.filter fun a : Fin n → Bool =>
          ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2).card).map M.outputAlphabet.invFun))
        (timeMinF K k φ.length n))

/-- **The conditional circuit counter.** Under the counting hypothesis there are one machine `M'`, one
constant `K` and one polynomial `P` such that for every regular circuit `C` on `r` inputs with at least one
gate and at least four wires, `M'`, started on the circuit word `encC C r`, outputs the number of accepting
inputs of `C` in `r + C.size + 1` bits within `P(|encC C r|) + timeMinF K 3 (4 * C.size + 1) (r + C.size)`
steps. -/
theorem circuit_counterF (hMain : CountingHyp) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ), Reg C r →
      1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC C r).map M'.inputAlphabet.invFun)
        (some ((binaryF (r + C.size)
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC C r).length + timeMinF K 3 (4 * C.size + 1) (r + C.size))) := by
  obtain ⟨M, K, -, hM⟩ := hMain
  obtain ⟨M', P, hM'⟩ := counts_circuit M (fun C r => timeMinF K 3 (4 * C.size + 1) (r + C.size))
    (fun C r h hg hn => by
      obtain ⟨f1, f2, f3, -⟩ := phiP_facts C r h
      have := hM 3 (r + C.size) (phiP C r h) (by norm_num) f2 (by rw [f1]; omega) hn f3
      rw [f1] at this
      exact this)
  exact ⟨M', K, P, hM'⟩

end SP312

-- ===== SP312 part Normal =====
/-!
# Normal form: every fan-in ≤ 2 circuit as a regular circuit with two more gates

`norm C r` has two helper gates (a constant true from input 0, and its negation) followed by one two-input
gate per gate of `C`; reads of wires that do not exist go to the constant false, gates with one input are
replaced according to their truth table, gates without inputs by constants. `norm_eval`: same value on every
input of length `r`. `norm_reg`: `norm C r` is regular when `r ≥ 1` and every input of `C` is read.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311

/-- The new index of wire `i` read at original position `off`: inputs stay, gate wires move up by two, a wire
that does not exist yet becomes the constant-false wire `r + 1`. -/
def mI (r off i : ℕ) : ℕ := if i < r then i else if i < off then i + 2 else r + 1

/-- The translated gate. -/
def tr (r off : ℕ) (g : Gate) : Gate :=
  match g.inputs with
  | [] => if g.op.eval [] = true then ⟨GateOp.not, [r + 1, r + 1]⟩ else ⟨GateOp.or, [r + 1, r + 1]⟩
  | [i] =>
    match g.op.eval [false], g.op.eval [true] with
    | false, false => ⟨GateOp.and, [mI r off i, r + 1]⟩
    | true, true => ⟨GateOp.mod 1, [mI r off i, mI r off i]⟩
    | false, true => ⟨GateOp.or, [mI r off i, mI r off i]⟩
    | true, false => ⟨GateOp.not, [mI r off i, mI r off i]⟩
  | [i1, i2] => ⟨g.op, [mI r off i1, mI r off i2]⟩
  | _ => g

/-- The translated gate list. -/
def trL (r : ℕ) : List Gate → ℕ → List Gate
  | [], _ => []
  | g :: gs, off => tr r off g :: trL r gs (off + 1)

/-- **The normal form.** -/
def norm (C : Circuit) (r : ℕ) : Circuit :=
  ⟨⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r, mI r (r + C.size) C.output⟩

theorem getD_new (x v : List Bool) (off i : ℕ) (hoff : off = x.length + v.length) :
    (x ++ ([true, false] ++ v)).getD (mI x.length off i) false = (x ++ v).getD i false := by
  unfold mI
  by_cases h1 : i < x.length
  · rw [if_pos h1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · rw [if_neg h1]
    have hl : ([true, false] : List Bool).length = 2 := rfl
    by_cases h2 : i < off
    · rw [if_pos h2]
      have e1 : (x ++ ([true, false] ++ v))[i + 2]? = v[i - x.length]? := by
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [hl]; omega), hl]
        congr 1
        omega
      have e2 : (x ++ v)[i]? = v[i - x.length]? := List.getElem?_append_right (by omega)
      simp only [List.getD_eq_getElem?_getD, e1, e2]
    · rw [if_neg h2]
      have e1 : (x ++ ([true, false] ++ v))[x.length + 1]? = some false := by
        rw [List.getElem?_append_right (by omega)]
        have : x.length + 1 - x.length = 1 := by omega
        rw [this]
        rfl
      have e2 : (x ++ v)[i]? = none := List.getElem?_eq_none (by rw [List.length_append]; omega)
      simp only [List.getD_eq_getElem?_getD, e1, e2]
      rfl

theorem getD_F (x v : List Bool) : (x ++ ([true, false] ++ v)).getD (x.length + 1) false = false := by
  have e1 : (x ++ ([true, false] ++ v))[x.length + 1]? = some false := by
    rw [List.getElem?_append_right (by omega)]
    have : x.length + 1 - x.length = 1 := by omega
    rw [this]
    rfl
  simp only [List.getD_eq_getElem?_getD, e1]
  rfl

theorem eval_not2 (a b : Bool) : GateOp.not.eval [a, b] = !a := rfl
theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by simp [GateOp.eval]
theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by simp [GateOp.eval]
theorem eval_mod1 (a b : Bool) : (GateOp.mod 1).eval [a, b] = true := by simp [GateOp.eval, Nat.mod_one]

theorem tr_val (x v : List Bool) (off : ℕ) (hoff : off = x.length + v.length) (g : Gate)
    (hg : g.inputs.length ≤ 2) :
    (tr x.length off g).op.eval ((tr x.length off g).inputs.map fun i => (x ++ ([true, false] ++ v)).getD i false) =
      g.op.eval (g.inputs.map fun i => (x ++ v).getD i false) := by
  have hF := getD_F x v
  have hN := fun i => getD_new x v off i hoff
  unfold tr
  match hin : g.inputs, hg with
  | [], _ =>
    simp only [List.map_nil]
    by_cases h : g.op.eval [] = true
    · rw [if_pos h, h]
      simp only [List.map_cons, List.map_nil, hF, eval_not2]
      rfl
    · rw [if_neg h]
      have h' : g.op.eval [] = false := by simpa using h
      rw [h']
      simp only [List.map_cons, List.map_nil, hF, eval_or2]
      rfl
  | [i], _ =>
    simp only [List.map_cons, List.map_nil]
    cases h0 : g.op.eval [false] <;> cases h1 : g.op.eval [true] <;>
      cases ha : (x ++ v).getD i false <;>
      simp only [List.map_cons, List.map_nil, hN, hF, ha, h0, h1, eval_and2, eval_or2, eval_not2,
        eval_mod1] <;> rfl
  | [i1, i2], _ =>
    simp only [List.map_cons, List.map_nil, hN]
  | _ :: _ :: _ :: _, h => simp at h

theorem trL_wires (x : List Bool) : ∀ (gs : List Gate) (off : ℕ) (v : List Bool),
    off = x.length + v.length → (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∃ V : List Bool, gs.foldl wstep (x ++ v) = x ++ V ∧
      (trL x.length gs off).foldl wstep (x ++ ([true, false] ++ v)) = x ++ ([true, false] ++ V) := by
  intro gs
  induction gs with
  | nil => intro off v _ _; exact ⟨v, rfl, rfl⟩
  | cons g gs ih =>
    intro off v hoff hfan
    have hv := tr_val x v off hoff g (hfan g (List.mem_cons_self ..))
    obtain ⟨V, h1, h2⟩ := ih (off + 1) (v ++ [g.op.eval (g.inputs.map fun i => (x ++ v).getD i false)])
      (by simp; omega) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    refine ⟨V, ?_, ?_⟩
    · rw [List.foldl_cons, ← h1]
      congr 1
      simp [wstep]
    · rw [trL, List.foldl_cons, ← h2]
      congr 1
      unfold wstep
      rw [hv]
      simp

/-- **Same value on every input.** -/
theorem norm_eval (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (x : List Bool)
    (hx : 1 ≤ x.length) : (norm C x.length).eval x = C.eval x := by
  obtain ⟨V, h1, h2⟩ := trL_wires x C.gates x.length [] (by simp) hC
  have hw : C.wires x = x ++ V := by
    have : C.wires x = C.gates.foldl wstep (x ++ []) := by rw [List.append_nil]; rfl
    rw [this, h1]
  have hT : wstep x ⟨GateOp.mod 1, [0, 0]⟩ = x ++ [true] := by
    simp [wstep, GateOp.eval, Nat.mod_one]
  have hFg : wstep (x ++ [true]) ⟨GateOp.not, [x.length, x.length]⟩ = x ++ [true, false] := by
    simp [wstep, GateOp.eval, List.getD_eq_getElem?_getD]
  have hw' : (norm C x.length).wires x = x ++ ([true, false] ++ V) := by
    show (⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [x.length, x.length]⟩ :: trL x.length C.gates x.length).foldl
      wstep x = _
    rw [List.foldl_cons, List.foldl_cons, hT, hFg]
    have : x ++ [true, false] = x ++ ([true, false] ++ []) := by simp
    rw [this, h2]
  have hlen : (C.wires x).length = x.length + C.size := by
    show (C.gates.foldl wstep x).length = _
    rw [foldl_length]; rfl
  have hVlen : V.length = C.size := by
    rw [hw, List.length_append] at hlen; omega
  unfold Circuit.eval
  rw [hw', hw]
  exact getD_new x V (x.length + C.size) C.output (by rw [hVlen])

theorem mI_lt (r off i : ℕ) (hoff : r ≤ off) : mI r off i < off + 2 := by
  unfold mI; split_ifs <;> omega

theorem tr_reg (r off : ℕ) (hoff : r ≤ off) (g : Gate) (hg : g.inputs.length ≤ 2) :
    ∃ i1 i2, (tr r off g).inputs = [i1, i2] ∧ i1 < off + 2 ∧ i2 < off + 2 := by
  have hm := fun i => mI_lt r off i hoff
  unfold tr
  match hin : g.inputs, hg with
  | [], _ => split_ifs <;> exact ⟨r + 1, r + 1, rfl, by omega, by omega⟩
  | [i], _ =>
    cases g.op.eval [false] <;> cases g.op.eval [true]
    · exact ⟨_, _, rfl, hm i, by omega⟩
    · exact ⟨_, _, rfl, hm i, hm i⟩
    · exact ⟨_, _, rfl, hm i, hm i⟩
    · exact ⟨_, _, rfl, hm i, hm i⟩
  | [i1, i2], _ => exact ⟨_, _, rfl, hm i1, hm i2⟩
  | _ :: _ :: _ :: _, h => simp at h

theorem trL_reg (r : ℕ) : ∀ (gs : List Gate) (off : ℕ), r ≤ off → (∀ g ∈ gs, g.inputs.length ≤ 2) →
    RegL (trL r gs off) (off + 2) := by
  intro gs
  induction gs with
  | nil => intro off _ _; trivial
  | cons g gs ih =>
    intro off hoff hfan
    exact ⟨tr_reg r off hoff g (hfan g (List.mem_cons_self ..)),
      ih (off + 1) (by omega) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))⟩

theorem tr_reads (r off : ℕ) (g : Gate) (hg : g.inputs.length ≤ 2) (v : ℕ) (hv : v < r)
    (hmem : v ∈ g.inputs) : v ∈ (tr r off g).inputs := by
  have hmv : mI r off v = v := by unfold mI; rw [if_pos hv]
  unfold tr
  match hin : g.inputs, hg with
  | [], _ => rw [hin] at hmem; simp at hmem
  | [i], _ =>
    rw [hin] at hmem
    have : v = i := by simpa using hmem
    subst this
    cases g.op.eval [false] <;> cases g.op.eval [true] <;> simp [hmv]
  | [i1, i2], _ =>
    rw [hin] at hmem
    have : v = i1 ∨ v = i2 := by simpa using hmem
    rcases this with rfl | rfl <;> simp [hmv]
  | _ :: _ :: _ :: _, h => simp at h

theorem trL_reads (r : ℕ) : ∀ (gs : List Gate) (off : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∀ v < r, (∃ g ∈ gs, v ∈ g.inputs) → ∃ g' ∈ trL r gs off, v ∈ g'.inputs := by
  intro gs
  induction gs with
  | nil => intro off _ v _ h; obtain ⟨g, hg, -⟩ := h; simp at hg
  | cons g gs ih =>
    intro off hfan v hv h
    obtain ⟨g0, hg0, hmem⟩ := h
    rcases List.mem_cons.mp hg0 with rfl | hin
    · exact ⟨tr r off g0, by simp [trL], tr_reads r off g0 (hfan g0 (List.mem_cons_self ..)) v hv hmem⟩
    · obtain ⟨g', hg', hv'⟩ := ih (off + 1) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) v hv
        ⟨g0, hin, hmem⟩
      exact ⟨g', by simp [trL, hg'], hv'⟩

theorem trL_length (r : ℕ) : ∀ (gs : List Gate) (off : ℕ), (trL r gs off).length = gs.length := by
  intro gs
  induction gs with
  | nil => intro off; rfl
  | cons g gs ih => intro off; simp [trL, ih]

theorem norm_size (C : Circuit) (r : ℕ) : (norm C r).size = C.size + 2 := by
  show (⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r).length = C.gates.length + 2
  simp [trL_length]

/-- **The normal form is regular** when there is at least one input and every input is read. -/
theorem norm_reg (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r)
    (hread : ∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) : Reg (norm C r) r := by
  refine ⟨?_, ?_, ?_⟩
  · show RegL (⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r) r
    exact ⟨⟨0, 0, rfl, by omega, by omega⟩, ⟨r, r, rfl, by omega, by omega⟩, trL_reg r C.gates r le_rfl hC⟩
  · intro v hv
    obtain ⟨g', hg', hv'⟩ := trL_reads r C.gates r hC v hv (hread v hv)
    exact ⟨g', by show g' ∈ ⟨GateOp.mod 1, [0, 0]⟩ :: ⟨GateOp.not, [r, r]⟩ :: trL r C.gates r; simp [hg'], hv'⟩
  · rw [norm_size]
    have := mI_lt r (r + C.size) C.output (by omega)
    show mI r (r + C.size) C.output < r + (C.size + 2)
    omega

/-- **Normal form.** A circuit with gates of fan-in at most two, on `r ≥ 1` inputs all of which are read,
has a regular circuit with two more gates and the same value on every input, hence the same count. -/
theorem normal_form (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r)
    (hread : ∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) :
    Reg (norm C r) r ∧ (norm C r).size = C.size + 2 ∧
      (∀ x : List Bool, x.length = r → (norm C r).eval x = C.eval x) ∧
      Fintype.card {x : Fin r → Bool // (norm C r).eval (List.ofFn x) = true} =
        Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} := by
  have hev : ∀ x : List Bool, x.length = r → (norm C r).eval x = C.eval x := by
    intro x hx
    subst hx
    exact norm_eval C hC x hr
  refine ⟨norm_reg C hC r hr hread, norm_size C r, hev, ?_⟩
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [hev (List.ofFn x) (by simp)]))

end SP312

-- ===== SP312 part Reduce =====
/-!
# Unused inputs: every circuit on `r ≥ 1` inputs as a circuit in which every input is read

`reduce_inputs`: one more gate, `r'` inputs with `1 ≤ r' ≤ r`, every input read, and
`count C = 2^(r - r') * count C'`. With `normal_form`: every circuit of fan-in at most two has a regular
circuit with three more gates and that count relation (`regular_form`).
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311

/-- `C` with one more gate at the end that reads input 0 and, if the output wire is an input, that input. -/
def addDummy (C : Circuit) (r : ℕ) : Circuit :=
  ⟨C.gates ++ [⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩],
    if C.output < r + C.size then C.output else r + C.size + 1⟩

theorem addDummy_eval (C : Circuit) (x : List Bool) :
    (addDummy C x.length).eval x = C.eval x := by
  have hlen : (C.gates.foldl wstep x).length = x.length + C.size := by rw [foldl_length]; rfl
  have hw : (addDummy C x.length).wires x = C.wires x ++
      [GateOp.or.eval ([0, if C.output < x.length then C.output else 0].map fun i => (C.wires x).getD i false)] := by
    show (C.gates ++ [_]).foldl wstep x = _
    rw [List.foldl_append]
    rfl
  unfold Circuit.eval
  rw [hw]
  show (C.wires x ++ _).getD (if C.output < x.length + C.size then C.output else x.length + C.size + 1) false = _
  have hl : (C.wires x).length = x.length + C.size := hlen
  by_cases h : C.output < x.length + C.size
  · rw [if_pos h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact h)]
  · rw [if_neg h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [List.length_append, hl]; simp),
      List.getElem?_eq_none (by rw [hl]; omega)]

/-- A gate list with every wire index sent through `μ`. -/
def renG (μ : ℕ → ℕ) (gs : List Gate) : List Gate := gs.map fun g => ⟨g.op, g.inputs.map μ⟩

theorem ren_wires (μ : ℕ → ℕ) (x x' : List Bool) : ∀ (gs : List Gate) (v : List Bool),
    (∀ g ∈ gs, ∀ i ∈ g.inputs, ∀ u : List Bool, u.length = v.length ∨ v.length ≤ u.length →
      (x' ++ u).getD (μ i) false = (x ++ u).getD i false) →
    ∃ V : List Bool, v.length ≤ V.length ∧ gs.foldl wstep (x ++ v) = x ++ V ∧
      (renG μ gs).foldl wstep (x' ++ v) = x' ++ V := by
  intro gs
  induction gs with
  | nil => intro v _; exact ⟨v, le_rfl, rfl, rfl⟩
  | cons g gs ih =>
    intro v h
    have hval : (g.inputs.map μ).map (fun i => (x' ++ v).getD i false) =
        g.inputs.map (fun i => (x ++ v).getD i false) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => h g (List.mem_cons_self ..) i hi v (Or.inl rfl)
    obtain ⟨V, hV, h1, h2⟩ := ih (v ++ [g.op.eval (g.inputs.map fun i => (x ++ v).getD i false)])
      (fun g' hg' i hi u hu => h g' (List.mem_cons_of_mem _ hg') i hi u (Or.inr (by
        rcases hu with hu | hu <;> simp at hu <;> omega)))
    refine ⟨V, by simp at hV; omega, ?_, ?_⟩
    · rw [List.foldl_cons, ← h1]
      congr 1
      simp [wstep]
    · show (⟨g.op, g.inputs.map μ⟩ :: renG μ gs).foldl wstep (x' ++ v) = _
      rw [List.foldl_cons, ← h2]
      congr 1
      unfold wstep
      simp only [hval]
      simp

section renumber

open Classical

variable (D : Circuit) (r : ℕ)

/-- The inputs that some gate reads. -/
noncomputable def readSet : Finset (Fin r) := Finset.univ.filter fun v => ∃ g ∈ D.gates, v.val ∈ g.inputs

/-- The new index of a wire: read inputs are renumbered, gate wires move by `r' - r`. -/
noncomputable def muR (i : ℕ) : ℕ :=
  if h : i < r then
    (if hu : (⟨i, h⟩ : Fin r) ∈ readSet D r then ((readSet D r).equivFin ⟨⟨i, h⟩, hu⟩).val else 0)
  else i - r + (readSet D r).card

/-- The circuit on the read inputs only. -/
noncomputable def renC : Circuit := ⟨renG (muR D r) D.gates, muR D r D.output⟩

/-- The restriction of an input to the read inputs. -/
noncomputable def restr (x : Fin r → Bool) : Fin (readSet D r).card → Bool :=
  fun j => x ((readSet D r).equivFin.symm j).1

theorem getD_ren (x : Fin r → Bool) (u : List Bool) (i : ℕ) (hi : ∀ h : i < r, (⟨i, h⟩ : Fin r) ∈ readSet D r) :
    (List.ofFn (restr D r x) ++ u).getD (muR D r i) false = (List.ofFn x ++ u).getD i false := by
  unfold muR
  by_cases h : i < r
  · rw [dif_pos h, dif_pos (hi h)]
    have h1 : ((readSet D r).equivFin ⟨⟨i, h⟩, hi h⟩).val < (List.ofFn (restr D r x)).length := by simp
    have h2 : i < (List.ofFn x).length := by simpa using h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_ofFn, Option.getD_some]
    simp [restr]
  · rw [dif_neg h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega)]
    congr 2
    simp <;> omega

theorem renC_eval (hout : ∀ h : D.output < r, (⟨D.output, h⟩ : Fin r) ∈ readSet D r) (x : Fin r → Bool) :
    (renC D r).eval (List.ofFn (restr D r x)) = D.eval (List.ofFn x) := by
  obtain ⟨V, -, h1, h2⟩ := ren_wires (muR D r) (List.ofFn x) (List.ofFn (restr D r x)) D.gates []
    (fun g hg i hi u _ => getD_ren D r x u i (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hi⟩))
  rw [List.append_nil] at h1 h2
  unfold Circuit.eval
  show ((renG (muR D r) D.gates).foldl wstep (List.ofFn (restr D r x))).getD (muR D r D.output) false =
    (D.gates.foldl wstep (List.ofFn x)).getD D.output false
  rw [h1, h2]
  exact getD_ren D r x V D.output hout

theorem renC_reads : ∀ v < (readSet D r).card, ∃ g ∈ (renC D r).gates, v ∈ g.inputs := by
  intro v hv
  obtain ⟨g, hg, hmem⟩ := (Finset.mem_filter.mp ((readSet D r).equivFin.symm ⟨v, hv⟩).2).2
  refine ⟨⟨g.op, g.inputs.map (muR D r)⟩, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
  refine List.mem_map.mpr ⟨_, hmem, ?_⟩
  have hlt := ((readSet D r).equivFin.symm ⟨v, hv⟩).1.isLt
  unfold muR
  rw [dif_pos hlt, dif_pos ((readSet D r).equivFin.symm ⟨v, hv⟩).2]
  simp

theorem renC_count (hout : ∀ h : D.output < r, (⟨D.output, h⟩ : Fin r) ∈ readSet D r) :
    Fintype.card {x : Fin r → Bool // D.eval (List.ofFn x) = true} =
      2 ^ (r - (readSet D r).card) *
        Fintype.card {x' : Fin (readSet D r).card → Bool // (renC D r).eval (List.ofFn x') = true} := by
  let U := readSet D r
  let E : (Fin r → Bool) ≃ (Fin U.card → Bool) × ({v : Fin r // ¬ v ∈ U} → Bool) :=
    (Equiv.piEquivPiSubtypeProd (fun v : Fin r => v ∈ U) (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.arrowCongr U.equivFin (Equiv.refl Bool)) (Equiv.refl _))
  have hE : ∀ x : Fin r → Bool, (E x).1 = restr D r x := by
    intro x
    funext j
    simp [E, Equiv.arrowCongr, restr, U]
  have h1 : Fintype.card {x : Fin r → Bool // D.eval (List.ofFn x) = true} =
      Fintype.card {p : (Fin U.card → Bool) × ({v : Fin r // ¬ v ∈ U} → Bool) //
        (renC D r).eval (List.ofFn p.1) = true} :=
    Fintype.card_congr (E.subtypeEquiv (fun x => by rw [hE, renC_eval D r hout]))
  have h2 : Fintype.card {p : (Fin U.card → Bool) × ({v : Fin r // ¬ v ∈ U} → Bool) //
        (renC D r).eval (List.ofFn p.1) = true} =
      Fintype.card ({b : Fin U.card → Bool // (renC D r).eval (List.ofFn b) = true} ×
        ({v : Fin r // ¬ v ∈ U} → Bool)) :=
    Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun b : Fin U.card → Bool => (renC D r).eval (List.ofFn b) = true))
  have h3 : Fintype.card ({v : Fin r // ¬ v ∈ U} → Bool) = 2 ^ (r - U.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
    congr 2
    simp
  rw [h1, h2, Fintype.card_prod, h3, Nat.mul_comm]

end renumber

/-- **Unused inputs.** -/
theorem reduce_inputs (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ r ∧ (∀ g ∈ C'.gates, g.inputs.length ≤ 2) ∧
      C'.size = C.size + 1 ∧ (∀ v < r', ∃ g ∈ C'.gates, v ∈ g.inputs) ∧
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} =
        2 ^ (r - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} := by
  classical
  let D := addDummy C r
  have hdummy : (⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩ : Gate) ∈ D.gates := by
    show _ ∈ C.gates ++ [_]
    simp
  have h0 : (⟨0, by omega⟩ : Fin r) ∈ readSet D r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hdummy, by simp⟩
  have hout : ∀ h : D.output < r, (⟨D.output, h⟩ : Fin r) ∈ readSet D r := by
    intro h
    have hD : D.output = if C.output < r + C.size then C.output else r + C.size + 1 := rfl
    have hlt : C.output < r := by
      rw [hD] at h
      split_ifs at h with h'
      · exact h
      · omega
    have hDo : D.output = C.output := by rw [hD, if_pos (by omega)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hdummy, ?_⟩
    simp [hDo, hlt]
  have hcount := renC_count D r hout
  have hevalD : ∀ x : Fin r → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x) := by
    intro x
    have := addDummy_eval C (List.ofFn x)
    rw [List.length_ofFn] at this
    exact this
  refine ⟨(readSet D r).card, renC D r, ?_, ?_, ?_, ?_, renC_reads D r, ?_⟩
  · exact Finset.card_pos.mpr ⟨_, h0⟩
  · calc (readSet D r).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := by simp
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    rw [List.length_map]
    have : g0 ∈ C.gates ++ [⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩] := hg0
    rcases List.mem_append.mp this with h | h
    · exact hC g0 h
    · have : g0 = ⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩ := by simpa using h
      rw [this]; simp
  · show (renG (muR D r) D.gates).length = C.gates.length + 1
    simp [renG, D, addDummy]
  · rw [← hcount]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [hevalD x]))

/-- **Every circuit of fan-in at most two has a regular form.** On `r ≥ 1` inputs: a regular circuit `C'` on
`r'` inputs, `1 ≤ r' ≤ r`, with three more gates and `count C = 2^(r - r') * count C'`. -/
theorem regular_form (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ r ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} =
        2 ^ (r - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} := by
  obtain ⟨r', C1, h1, h2, h3, h4, h5, h6⟩ := reduce_inputs C hC r hr
  obtain ⟨n1, n2, -, n4⟩ := normal_form C1 h3 r' h1 h5
  exact ⟨r', norm C1 r', h1, h2, n1, by rw [n2, h4], by rw [h6, n4]⟩

end SP312

-- ===== SP312 part Arith =====
/-!
# The counting time is `2^(O(eps n))` when the number of clauses is at most `eps n sqrt(log2 n)`

`timeMin_small`: for every `K` and `eps > 0` there is `n0` such that for all `n ≥ n0` and all `m ≥ 2` with
`m ≤ eps * n * sqrt (log2 n)`: `timeMinF K 3 m N ≤ 2^(5 K eps n)`, whatever `N` is.
-/

namespace SP312

theorem lgF_sqrt (x : ℝ) (hx : 0 ≤ x) : lgF (Real.sqrt x) = lgF x / 2 := by
  unfold lgF Real.logb
  rw [Real.log_sqrt hx]
  ring

theorem lgF_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : lgF x ≤ lgF y :=
  Real.logb_le_logb_of_le (by norm_num) hx hxy

theorem lgF_two : lgF 2 = 1 := by unfold lgF; exact Real.logb_self_eq_one (by norm_num)

/-- The core inequality: `3 m / sqrt (log2 m) ≤ 5 eps n`. -/
theorem expM_small (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ m : ℕ, 2 ≤ m →
    (m : ℝ) ≤ eps * n * Real.sqrt (lgF n) → expMF 3 m ≤ 5 * eps * n := by
  refine ⟨max 2 ⌈1 / eps ^ 2⌉₊, fun n hn m hm hle => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnc : 1 / eps ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have he2 : 0 < eps ^ 2 := by positivity
  have h1 : 1 ≤ (n : ℝ) * eps ^ 2 := by rwa [div_le_iff₀ he2] at hnc
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hen : 0 ≤ eps * n := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL1 : 1 ≤ lgF m := by rw [← lgF_two]; exact lgF_mono (by norm_num) hm2
  have hs1 : 1 ≤ Real.sqrt (lgF m) := Real.one_le_sqrt.mpr hL1
  have hspos : 0 < Real.sqrt (lgF m) := by linarith
  unfold expMF
  rw [div_le_iff₀ hspos]
  push_cast
  by_cases hA : (m : ℝ) ≤ eps * n
  · nlinarith
  · have hB : eps * n < m := lt_of_not_ge hA
    -- eps n ≥ sqrt n
    have hsq : Real.sqrt n ≤ eps * n := by
      rw [Real.sqrt_le_iff]
      refine ⟨hen, ?_⟩
      nlinarith
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog : lgF n / 2 ≤ lgF m := by
      rw [← lgF_sqrt _ hn0]
      exact lgF_mono hsn_pos (hsq.trans hB.le)
    have h2L : lgF n ≤ 2 * lgF m := by linarith
    have hsq2 : Real.sqrt (lgF n) ≤ 5 / 3 * Real.sqrt (lgF m) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (5 / 3 * Real.sqrt (lgF m)) ^ 2 = 25 / 9 * lgF m := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      rw [this]
      linarith
    calc (3 : ℝ) * m ≤ 3 * (eps * n * Real.sqrt (lgF n)) := by linarith
      _ ≤ 3 * (eps * n * (5 / 3 * Real.sqrt (lgF m))) := by
          have := mul_le_mul_of_nonneg_left hsq2 hen
          linarith
      _ = 5 * eps * n * Real.sqrt (lgF m) := by ring

/-- **The time bound.** -/
theorem timeMin_small (K : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ m N : ℕ, 2 ≤ m →
    (m : ℝ) ≤ eps * n * Real.sqrt (lgF n) →
    (timeMinF K 3 m N : ℝ) ≤ (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) := by
  obtain ⟨n0, h⟩ := expM_small eps heps
  refine ⟨n0, fun n hn m N hm hle => ?_⟩
  have h1 := h n hn m hm hle
  unfold timeMinF
  refine (Nat.floor_le (by positivity)).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc (K : ℝ) * min (expMF 3 m) (expNF 3 N) ≤ K * expMF 3 m :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hK
    _ ≤ K * (5 * eps * n) := mul_le_mul_of_nonneg_left h1 hK
    _ = 5 * K * eps * n := by ring

end SP312

-- ===== SP312 part Len =====
/-!
# The polynomial term: word length and "polynomial below exponential"
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311 SP271

theorem recs_length (w : ℕ) : ∀ gs : List Gate, (recs w gs).length = gs.length * (4 + 2 * w) := by
  intro gs
  induction gs with
  | nil => simp [recs]
  | cons g gs ih =>
    have h : recs w (g :: gs) = rec1 w g ++ recs w gs := by simp [recs]
    rw [h, List.length_append, ih]
    simp only [rec1, ttBits, List.length_append, bitsW_length, List.length_cons, List.length_nil]
    ring

theorem log2_le (N : ℕ) : Nat.log2 (2 * N) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h : Nat.log2 (2 * N) < N + 1 := by
      rw [Nat.log2_lt (by omega)]
      have := Nat.lt_two_pow_self (n := N)
      rw [pow_succ]; omega
    omega

/-- The circuit word has length at most `2 N^2 + 12 N + 4`, `N = r + C.size`. -/
theorem encC_length (C : Circuit) (r : ℕ) :
    (encC C r).length ≤ 2 * (r + C.size) ^ 2 + 12 * (r + C.size) + 4 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = r + C.size := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = Nat.log2 (2 * N) := ⟨_, rfl⟩
  have hWN : W ≤ N := hW ▸ log2_le N
  have hg : C.gates.length ≤ N := by rw [hN]; show C.gates.length ≤ r + C.gates.length; omega
  unfold encC
  rw [← hN, ← hW, pr_length, pr_length, pr_length, pr_length, recs_length]
  simp only [List.length_replicate, bitsW_length]
  have h1 : C.gates.length * (4 + 2 * W) ≤ N * (4 + 2 * N) := Nat.mul_le_mul hg (by omega)
  have h2 : N * (4 + 2 * N) = 4 * N + 2 * N ^ 2 := by ring
  omega

/-- A polynomial is below a power of `m + 2`. -/
theorem poly_le_pow (p : Polynomial ℕ) : ∃ d : ℕ, ∀ m : ℕ, p.eval m ≤ (m + 2) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d1, h1⟩ := hp
    obtain ⟨d2, h2⟩ := hq
    refine ⟨d1 + d2 + 1, fun m => ?_⟩
    rw [Polynomial.eval_add]
    have b : 2 ≤ m + 2 := by omega
    have e1 : (m + 2) ^ d1 ≤ (m + 2) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (m + 2) ^ d2 ≤ (m + 2) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : (m + 2) ^ (d1 + d2 + 1) = (m + 2) ^ (d1 + d2) * (m + 2) := pow_succ _ _
    have e4 : (m + 2) ^ (d1 + d2) * 2 ≤ (m + 2) ^ (d1 + d2) * (m + 2) := Nat.mul_le_mul_left _ b
    have := h1 m
    have := h2 m
    omega
  | monomial n a =>
    refine ⟨a + n, fun m => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have e1 : a ≤ (m + 2) ^ a := (Nat.lt_pow_self (by omega : 1 < m + 2)).le
    have e2 : m ^ n ≤ (m + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    exact Nat.mul_le_mul e1 e2

/-- A polynomial of a word of length at most `2 N^2 + 12 N + 4` with `N ≤ n^2 + n + 3` is below `2^(eps n)`
for large `n`. -/
theorem poly_small (P : Polynomial ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∀ L N : ℕ, N ≤ n ^ 2 + n + 3 → L ≤ 2 * N ^ 2 + 12 * N + 4 →
    ((P.eval L : ℕ) : ℝ) ≤ (2 : ℝ) ^ (eps * n) := by
  obtain ⟨d, hd⟩ := poly_le_pow P
  have hb : (1 : ℝ) < (2 : ℝ) ^ eps := Real.one_lt_rpow (by norm_num) heps
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (4 * d) hb
  have hpos : (0 : ℝ) < 1 / (100 : ℝ) ^ d := by positivity
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max n1 2, fun n hn L N hN hL => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have h1 := hn1 n ((le_max_left _ _).trans hn)
  have hbn : (0 : ℝ) < ((2 : ℝ) ^ eps) ^ n := by positivity
  rw [div_lt_div_iff₀ hbn (by positivity), one_mul] at h1
  -- L + 2 ≤ 100 n^4
  have hNn : N ≤ 3 * n ^ 2 := by nlinarith
  have hL2 : L + 2 ≤ 100 * n ^ 4 := by
    have a1 : N ^ 2 ≤ 9 * n ^ 4 := by
      calc N ^ 2 ≤ (3 * n ^ 2) ^ 2 := Nat.pow_le_pow_left hNn 2
        _ = 9 * n ^ 4 := by ring
    have a2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : P.eval L ≤ (100 * n ^ 4) ^ d := (hd L).trans (Nat.pow_le_pow_left hL2 d)
  have h3 : ((P.eval L : ℕ) : ℝ) ≤ (100 : ℝ) ^ d * (n : ℝ) ^ (4 * d) := by
    have : (((100 * n ^ 4) ^ d : ℕ) : ℝ) = (100 : ℝ) ^ d * (n : ℝ) ^ (4 * d) := by
      push_cast; rw [mul_pow, ← pow_mul]
    rw [← this]; exact_mod_cast h2
  have h4 : ((2 : ℝ) ^ eps) ^ n = (2 : ℝ) ^ (eps * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [← h4]
  calc ((P.eval L : ℕ) : ℝ) ≤ (100 : ℝ) ^ d * (n : ℝ) ^ (4 * d) := h3
    _ = (n : ℝ) ^ (4 * d) * (100 : ℝ) ^ d := by ring
    _ ≤ ((2 : ℝ) ^ eps) ^ n := h1.le

/-- From the clause bound: `g ≤ n^2` for large `n`. -/
theorem size_small (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ g : ℕ,
    ((4 * g + 13 : ℕ) : ℝ) ≤ eps * n * Real.sqrt (lgF n) → g ≤ n ^ 2 := by
  refine ⟨max 1 ⌈eps ^ 2⌉₊, fun n hn g hle => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hne : eps ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlg : lgF n ≤ n := by
    unfold lgF
    rw [Real.logb_le_iff_le_rpow (by norm_num) hn0, Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hs1 : Real.sqrt (lgF n) ≤ Real.sqrt n := Real.sqrt_le_sqrt hlg
  have hs2 : eps ≤ Real.sqrt n := by
    rw [Real.le_sqrt' heps]; exact hne
  have hsn : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (lgF n) := Real.sqrt_nonneg _
  have hsn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have key : eps * n * Real.sqrt (lgF n) ≤ (n : ℝ) * n := by
    calc eps * n * Real.sqrt (lgF n) ≤ eps * n * Real.sqrt n := by
          exact mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ ≤ Real.sqrt n * n * Real.sqrt n := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (by linarith)) hsn0
      _ = (n : ℝ) * n := by nlinarith
  have hfin : ((4 * g + 13 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by push_cast at hle ⊢; linarith
  have : 4 * g + 13 ≤ n * n := by exact_mod_cast hfin
  nlinarith

end SP312

-- ===== SP312 part StageA =====
/-!
# Stage A: the formula of a regular circuit meets the hypotheses of the counting theorem

This module imports the outside statement file `SP312.MainResults`. The definitions of that file and the plain
ones of `SP312.Plain` unfold to the same terms.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311

/-- The formula of a regular circuit, in the type of the counting theorem. -/
def phi (C : Circuit) (r : ℕ) (h : Reg C r) : MainResults.CNF (r + C.size) := phiP C r h

/-- **The formula of a regular circuit meets every hypothesis of the counting theorem.** -/
theorem phi_facts (C : Circuit) (r : ℕ) (h : Reg C r) :
    (phi C r h).length = 4 * C.size + 1 ∧ MainResults.IsKCNF 3 (phi C r h) ∧
    MainResults.AllOccur (phi C r h) ∧
    MainResults.numSat (phi C r h) = Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} :=
  phiP_facts C r h

/-- **Stage A.** From the counting theorem: one machine that, started on the input word of the formula of any
regular circuit with at least one gate and at least four wires, outputs the number of accepting inputs within
the counting theorem's time for `4 g + 1` clauses and `r + g` variables. -/
theorem stageA (hMain : MainResults.MainTheorem) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (K : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (C : Circuit) (r : ℕ) (h : Reg C r), 1 ≤ C.size → 4 ≤ r + C.size →
        MainResults.numSat (phi C r h) = Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} ∧
        MainResults.CountsWithin M 3 (phi C r h) (MainResults.timeMin K 3 (4 * C.size + 1) (r + C.size)) := by
  obtain ⟨M, K, hfin, hM⟩ := hMain
  refine ⟨M, K, hfin, fun C r h hg hn => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := phi_facts C r h
  refine ⟨f4, ?_⟩
  have := hM 3 (r + C.size) (phi C r h) (by norm_num) f2 (by rw [f1]; omega) hn f3
  rw [f1] at this
  exact this

end SP312

-- ===== SP312 part Final =====
/-!
# The conditional classifier: from the counting theorem to a machine on circuit words

This module imports the outside statement file through `SP312.StageA`.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **From the counting theorem (hypothesis, verbatim statement of the outside file) to circuits.** One machine
`M'`, one constant `K` and one polynomial `P`: for every regular circuit `C` on `r` inputs with at least one
gate and at least four wires, `M'`, started on the circuit word `encC C r`, outputs the number of accepting
inputs of `C` (in `r + C.size + 1` bits, lowest first) within
`P(|encC C r|) + timeMin K 3 (4 * C.size + 1) (r + C.size)` steps. -/
theorem circuit_counter (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ), Reg C r →
      1 ≤ C.size → 4 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC C r).map M'.inputAlphabet.invFun)
        (some ((MainResults.binary (r + C.size)
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC C r).length + MainResults.timeMin K 3 (4 * C.size + 1) (r + C.size))) := by
  obtain ⟨M, K, -, hM⟩ := stageA hMain
  obtain ⟨M', P, hM'⟩ := counts_circuit M
    (fun C r => MainResults.timeMin K 3 (4 * C.size + 1) (r + C.size))
    (fun C r h hg hn => (hM C r h hg hn).2)
  exact ⟨M', K, P, hM'⟩

/-- The hypothesis in own definitions is the outside statement. -/
theorem hyp_iff : CountingHyp ↔ MainResults.MainTheorem := Iff.rfl

end SP312

-- ===== SP312 part Final2 =====
/-!
# The conditional circuit counter for circuits of fan-in at most two (all inputs read)
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **From the counting theorem to every circuit of fan-in at most two whose inputs are all read.** One machine
`M'`, one constant `K`, one polynomial `P`: for every hub circuit `C` on `r ≥ 1` inputs with gates reading at
most two wires, every input read by some gate, and at least two wires, `M'`, started on the circuit word of
the normal form `norm C r` (two more gates), outputs the number of accepting inputs of `C` within
`P(|word|) + timeMin K 3 (4 * (C.size + 2) + 1) (r + (C.size + 2))` steps. -/
theorem circuit_counter_fanin2 (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ),
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) → 1 ≤ r → (∀ v < r, ∃ g ∈ C.gates, v ∈ g.inputs) →
      2 ≤ r + C.size →
      Nonempty (TM2OutputsInTime M'.tm ((encC (norm C r) r).map M'.inputAlphabet.invFun)
        (some ((MainResults.binary (r + (C.size + 2))
          (Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true})).map M'.outputAlphabet.invFun))
        (P.eval (encC (norm C r) r).length +
          MainResults.timeMin K 3 (4 * (C.size + 2) + 1) (r + (C.size + 2)))) := by
  obtain ⟨M', K, P, h⟩ := circuit_counter hMain
  refine ⟨M', K, P, fun C r hC hr hread hw => ?_⟩
  obtain ⟨hreg, hsize, -, hcount⟩ := normal_form C hC r hr hread
  have := h (norm C r) r hreg (by rw [hsize]; omega) (by rw [hsize]; omega)
  rw [hsize, hcount] at this
  exact this

end SP312

-- ===== SP312 part Final3 =====
/-!
# The conditional circuit counter for every circuit of fan-in at most two
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **From the counting theorem to every hub circuit of fan-in at most two.** One machine `M'`, one constant
`K`, one polynomial `P`: every circuit `C` on `r ≥ 1` inputs with gates reading at most two wires has a
regular circuit `C'` on `r'` inputs (`1 ≤ r' ≤ r`, three more gates) with
`count C = 2^(r - r') * count C'`, and `M'`, started on the word `encC C' r'`, outputs `count C'` within
`P(|word|) + timeMin K 3 (4 * (C.size + 3) + 1) (r' + (C.size + 3))` steps. -/
theorem circuit_counter_all (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ) (P : Polynomial ℕ), ∀ (C : Circuit) (r : ℕ),
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) → 1 ≤ r →
      ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ r ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
        Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} =
          2 ^ (r - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} ∧
        Nonempty (TM2OutputsInTime M'.tm ((encC C' r').map M'.inputAlphabet.invFun)
          (some ((MainResults.binary (r' + (C.size + 3))
            (Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true})).map
              M'.outputAlphabet.invFun))
          (P.eval (encC C' r').length +
            MainResults.timeMin K 3 (4 * (C.size + 3) + 1) (r' + (C.size + 3)))) := by
  obtain ⟨M', K, P, h⟩ := circuit_counter hMain
  refine ⟨M', K, P, fun C r hC hr => ?_⟩
  obtain ⟨r', C', h1, h2, hreg, hsize, hcount⟩ := regular_form C hC r hr
  have := h C' r' hreg (by rw [hsize]; omega) (by rw [hsize]; omega)
  rw [hsize] at this
  exact ⟨r', C', h1, h2, hreg, hsize, hcount, this⟩

end SP312

-- ===== SP312 part Final4 =====
/-!
# The time bound on the outside file's `timeMin`
-/

namespace SP312

/-- For every `K` and `eps > 0` there is `n0` such that for all `n ≥ n0`, all `m ≥ 2` with
`m ≤ eps * n * sqrt (log2 n)` and all `N`: `MainResults.timeMin K 3 m N ≤ 2^(5 K eps n)`. With
`m = 4 * (g + 3) + 1` this is the time of `circuit_counter_all` up to its polynomial term. -/
theorem timeMin_small' (K : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ m N : ℕ, 2 ≤ m →
    (m : ℝ) ≤ eps * n * Real.sqrt (MainResults.lg n) →
    (MainResults.timeMin K 3 m N : ℝ) ≤ (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) :=
  timeMin_small K eps heps

end SP312

-- ===== SP312 part Final5 =====
/-!
# The combined theorem: small circuits are counted in `2^(O(eps n))` steps
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP271 SP271.Machines Turing

/-- **Small circuits are counted in `2^((5K+2) eps n)` steps, given the counting theorem.** One machine `M'`
and one constant `K`; for every `eps > 0` there is `n0` such that for every `n ≥ n0` and every circuit `C` on
`n` inputs with gates reading at most two wires and `4 * C.size + 13 ≤ eps * n * sqrt (log2 n)`, there are a
regular circuit `C'` on `r' ≤ n` inputs with `count C = 2^(n - r') * count C'` and a number of steps
`t ≤ 2^((5K+2) eps n)` within which `M'`, started on the word `encC C' r'`, outputs `count C'`. -/
theorem small_circuits_fast (hMain : MainResults.MainTheorem) :
    ∃ (M' : TM2ComputableAux Bool Bool) (K : ℕ), ∀ eps : ℝ, 0 < eps → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ C : Circuit, (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
      ((4 * C.size + 13 : ℕ) : ℝ) ≤ eps * n * Real.sqrt (MainResults.lg n) →
      ∃ (r' : ℕ) (C' : Circuit) (t : ℕ), 1 ≤ r' ∧ r' ≤ n ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
        Fintype.card {x : Fin n → Bool // C.eval (List.ofFn x) = true} =
          2 ^ (n - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} ∧
        Nonempty (TM2OutputsInTime M'.tm ((encC C' r').map M'.inputAlphabet.invFun)
          (some ((MainResults.binary (r' + (C.size + 3))
            (Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true})).map
              M'.outputAlphabet.invFun)) t) ∧
        (t : ℝ) ≤ (2 : ℝ) ^ ((5 * K + 2 : ℝ) * eps * n) := by
  obtain ⟨M', K, P, h⟩ := circuit_counter_all hMain
  refine ⟨M', K, fun eps heps => ?_⟩
  obtain ⟨n1, h1⟩ := timeMin_small' K eps heps
  obtain ⟨n2, h2⟩ := poly_small P eps heps
  obtain ⟨n3, h3⟩ := size_small eps heps
  refine ⟨max (max n1 n2) (max n3 (max 1 ⌈1 / eps⌉₊)), fun n hn C hC hle => ?_⟩
  have hn1 : n1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : n2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : n3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : max 1 ⌈1 / eps⌉₊ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnpos : 1 ≤ n := (le_max_left _ _).trans hn4
  have hx : 1 ≤ eps * n := by
    have : 1 / eps ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn4)
    rw [div_le_iff₀ heps] at this
    linarith
  have hg : C.size ≤ n ^ 2 := h3 n hn3 C.size hle
  obtain ⟨r', C', hr1, hr2, hreg, hsize, hcount, hrun⟩ := h C n hC hnpos
  refine ⟨r', C', _, hr1, hr2, hreg, hsize, hcount, hrun, ?_⟩
  have hm : 4 * (C.size + 3) + 1 = 4 * C.size + 13 := by ring
  have b1 : (MainResults.timeMin K 3 (4 * (C.size + 3) + 1) (r' + (C.size + 3)) : ℝ) ≤
      (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) :=
    h1 n hn1 _ _ (by omega) (by rw [hm]; exact hle)
  have b2 : ((P.eval (encC C' r').length : ℕ) : ℝ) ≤ (2 : ℝ) ^ (eps * n) :=
    h2 n hn2 _ (r' + C'.size) (by rw [hsize]; omega) (encC_length C' r')
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e1 : (2 : ℝ) ^ (eps * n) ≤ (2 : ℝ) ^ ((5 * K + 1 : ℝ) * (eps * n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have e2 : (2 : ℝ) ^ ((5 * K : ℝ) * eps * n) ≤ (2 : ℝ) ^ ((5 * K + 1 : ℝ) * (eps * n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have e3 : (2 : ℝ) * (2 : ℝ) ^ ((5 * K + 1 : ℝ) * (eps * n)) = (2 : ℝ) ^ (1 + (5 * K + 1 : ℝ) * (eps * n)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have e4 : (2 : ℝ) ^ (1 + (5 * K + 1 : ℝ) * (eps * n)) ≤ (2 : ℝ) ^ ((5 * K + 2 : ℝ) * eps * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  push_cast
  linarith

end SP312

-- ===== SP312 part LabelReg =====
/-!
# The label of a circuit is the label of its regular form
-/

namespace SP312

open PEqualNP.CircuitLowerBounds

/-- With `c = 2^(n - r') * c'` and `r' ≤ n`: `2 c > 2^n` exactly when `2 c' > 2^r'`. -/
theorem label_scale (n r' c c' : ℕ) (hr : r' ≤ n) (hc : c = 2 ^ (n - r') * c') :
    2 ^ n < 2 * c ↔ 2 ^ r' < 2 * c' := by
  have hn : 2 ^ n = 2 ^ (n - r') * 2 ^ r' := by rw [← pow_add]; congr 1; omega
  have hp : 0 < 2 ^ (n - r') := by positivity
  rw [hc, hn, show 2 * (2 ^ (n - r') * c') = 2 ^ (n - r') * (2 * c') by ring]
  exact Nat.mul_lt_mul_left hp

/-- **The majority label of every circuit of fan-in at most two is the majority label of a regular circuit
with three more gates.** No factor has to be applied to the count that the machine outputs. -/
theorem label_regular (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ n ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
      (2 ^ n < 2 * Fintype.card {x : Fin n → Bool // C.eval (List.ofFn x) = true} ↔
        2 ^ r' < 2 * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true}) := by
  obtain ⟨r', C', h1, h2, h3, h4, h5⟩ := regular_form C hC n hn
  exact ⟨r', C', h1, h2, h3, h4, label_scale n r' _ _ h2 h5⟩

end SP312
