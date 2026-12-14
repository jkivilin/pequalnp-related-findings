import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Defs.MetaComplexity

-- ===== SP307 part Census =====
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

-- ===== SP307 part Subst =====
/-!
# Substituting inputs of a circuit

`subst C m sel` is a circuit on `m` inputs that first computes, with one gate each, the values listed by `sel`
(a copy of an input, or a constant) and then runs `C` on them. Used to hardwire part of the input.
-/

namespace SP307

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The value named by a selector: input number `j`, or a constant. -/
def selVal (x : List Bool) : ℕ ⊕ Bool → Bool
  | Sum.inl j => x.getD j false
  | Sum.inr b => b

/-- The gate computing a selector. -/
def selGate : ℕ ⊕ Bool → Gate
  | Sum.inl j => ⟨GateOp.or, [j]⟩
  | Sum.inr true => ⟨GateOp.and, []⟩
  | Sum.inr false => ⟨GateOp.or, []⟩

/-- A gate with all wire numbers moved up by `m`. -/
def shiftGate (m : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (· + m)⟩

/-- `C` run on the values of the selectors. -/
def subst (C : Circuit) (m : ℕ) (sel : List (ℕ ⊕ Bool)) : Circuit :=
  ⟨sel.map selGate ++ C.gates.map (shiftGate m), C.output + m⟩

/-- One step of `Circuit.wires`. -/
def wstep (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl wstep x := rfl

theorem getD_app_left (x w : List Bool) (j : ℕ) (hj : j < x.length) : (x ++ w).getD j false = x.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem getD_app_right (x w : List Bool) (i : ℕ) : (x ++ w).getD (i + x.length) false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem selGate_val (x w : List Bool) (s : ℕ ⊕ Bool) (hs : ∀ j, s = Sum.inl j → j < x.length) :
    (selGate s).op.eval ((selGate s).inputs.map fun i => (x ++ w).getD i false) = selVal x s := by
  rcases s with j | b
  · have hj := hs j rfl
    show GateOp.eval GateOp.or ([j].map fun i => (x ++ w).getD i false) = x.getD j false
    rw [List.map_singleton, getD_app_left x w j hj]
    simp [GateOp.eval]
  · cases b <;> simp [selGate, selVal, GateOp.eval]

theorem wires_sel (x : List Bool) : ∀ (sel : List (ℕ ⊕ Bool)) (w : List Bool),
    (∀ s ∈ sel, ∀ j, s = Sum.inl j → j < x.length) →
    (sel.map selGate).foldl wstep (x ++ w) = x ++ (w ++ sel.map (selVal x)) := by
  intro sel
  induction sel with
  | nil => intro w _; simp
  | cons s sel ih =>
    intro w hs
    rw [List.map_cons, List.foldl_cons]
    have h1 : wstep (x ++ w) (selGate s) = x ++ (w ++ [selVal x s]) := by
      unfold wstep
      rw [selGate_val x w s (hs s (List.mem_cons_self ..)), List.append_assoc]
    rw [h1, ih (w ++ [selVal x s]) (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs'))]
    simp

theorem wires_shift (x : List Bool) : ∀ (gs : List Gate) (w : List Bool),
    (gs.map (shiftGate x.length)).foldl wstep (x ++ w) = x ++ gs.foldl wstep w := by
  intro gs
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have h1 : wstep (x ++ w) (shiftGate x.length g) = x ++ wstep w g := by
      unfold wstep shiftGate
      rw [List.append_assoc, List.map_map]
      have hm : List.map ((fun i => (x ++ w).getD i false) ∘ fun i => i + x.length) g.inputs =
          List.map (fun i => w.getD i false) g.inputs :=
        List.map_congr_left fun i _ => getD_app_right x w i
      rw [hm]
    rw [h1, ih]

/-- **Substitution.** -/
theorem subst_eval (C : Circuit) (x : List Bool) (sel : List (ℕ ⊕ Bool))
    (hs : ∀ s ∈ sel, ∀ j, s = Sum.inl j → j < x.length) :
    (subst C x.length sel).eval x = C.eval (sel.map (selVal x)) := by
  unfold Circuit.eval
  rw [wires_eq, wires_eq]
  show ((sel.map selGate ++ C.gates.map (shiftGate x.length)).foldl wstep x).getD (C.output + x.length) false = _
  rw [List.foldl_append]
  have h0 := wires_sel x sel [] hs
  rw [List.append_nil, List.nil_append] at h0
  rw [h0, wires_shift]
  exact getD_app_right x _ C.output

theorem subst_size (C : Circuit) (m : ℕ) (sel : List (ℕ ⊕ Bool)) : (subst C m sel).size = sel.length + C.size := by
  simp [subst, Circuit.size]

theorem subst_fanIn (C : Circuit) (m : ℕ) (sel : List (ℕ ⊕ Bool))
    (hC : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (subst C m sel).gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp h
    rcases s with j | b
    · simp [selGate]
    · cases b <;> simp [selGate]
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := hC g' hg'
    exact ⟨h1, by simpa [shiftGate] using h2⟩

end SP307

-- ===== SP307 part Main =====
/-!
# NEXP ⊆ PPoly implies EXP^NP with parallel queries ⊆ PPoly (truth-table form), on the hub's Defs

Route: Buhrman's census argument (Fortnow–Klivans, "NP with Small Advice", Theorem 15), through the census
verifier `SP271.census_card` and the polynomial-time combinators `SP271.PT`.
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-! ## NEW DEFINITIONS (the only new notions of this file) -/

/-- `T` is the membership table of `B` on strings of length `N`: it has `2^N` entries and the entry at
position `tableIndex y` says whether `List.ofFn y` is in `B`. -/
def IsTable (B : Language Bool) (N : ℕ) (T : List Bool) : Prop :=
  T.length = 2 ^ N ∧ ∀ y : Fin N → Bool, (tableFun N T y = true ↔ List.ofFn y ∈ B)

/-- EXP^NP with parallel queries, truth-table form: a polynomial-time decidable set `E` of pairs (an evaluator
that is polynomial in `|x| + 2^N`, so exponential-time in `|x|`) decides `x ∈ L` from `x` and the answers to
ALL questions of length `N = p(|x|)` to one NEXP language `B`. -/
def EXPttNP : Set (Language Bool) :=
  {L | ∃ B ∈ NEXP, ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)),
    DecidableInPolyTime encodePair E ∧
    ∀ x T : List Bool, IsTable B (p.eval x.length) T → (x ∈ L ↔ (x, T) ∈ E)}

/-! ## Polynomial-time pieces -/

/-- A decision procedure on coded pairs gives a polynomial-time decidable pair relation. -/
theorem dec_of_PT (d : List Bool → Bool) (h : PT (fun z => [d z])) :
    DecidableInPolyTime encodePair {q : List Bool × List Bool | d (pr q.1 q.2) = true} := by
  refine ⟨fun q => d (pr q.1 q.2), fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := cpt_comp cpt_mkpair h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

/-- A string without its last two symbols. -/
def dl2 (y : List Bool) : List Bool := y.dropLast.dropLast

theorem rev_tail (l : List Bool) : l.reverse.tail = l.dropLast.reverse := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · rfl
  · simp

theorem PT_dl2 : PT dl2 := by
  refine (PT.reverse.comp (PT.tail.comp (PT.tail.comp PT.reverse))).congr (fun z => ?_)
  show (z.reverse.tail.tail).reverse = z.dropLast.dropLast
  rw [rev_tail, rev_tail, List.reverse_reverse]

theorem dl2_length_le (y : List Bool) : (dl2 y).length ≤ y.length := by
  simp [dl2]; omega

/-- The first `2^|c|` symbols of `w` (when `w` is that long). -/
def tk (c w : List Bool) : List Bool := (splitPow c.length w).2.2.reverse

theorem tk_ge (c w : List Bool) (h : 2 ^ c.length ≤ w.length) : tk c w = w.take (2 ^ c.length) := by
  unfold tk; rw [splitPow_ge _ _ h]; simp

theorem PT_tk {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) : PT (fun z => tk (fc z) (fw z)) := by
  have h1 := PT.split hc hw
  refine (PT.reverse.comp (PT.snd.comp (PT.snd.comp (PT.snd.comp h1)))).congr (fun z => ?_)
  obtain ⟨y', hy⟩ := split_run (fc z) (fw z)
  show (sndS (sndS (sndS (step1^[(fw z).length]
    (pr [false] (pr ((fc z).map (fun _ => false)) (pr (fw z) []))))))).reverse = _
  rw [hy]
  simp [tk]

/-- Whether `|w| ≤ 2^(|x|^k) + k`, without writing `2^(|x|^k)`. -/
def lok (k : ℕ) (x w : List Bool) : Bool :=
  !(splitPow (x.length ^ k) w).1 || decide ((splitPow (x.length ^ k) w).2.1.length ≤ k)

theorem lok_iff (k : ℕ) (x w : List Bool) : lok k x w = true ↔ w.length ≤ 2 ^ (x.length ^ k) + k := by
  unfold lok
  by_cases h : 2 ^ (x.length ^ k) ≤ w.length
  · rw [splitPow_ge _ _ h]
    simp
    omega
  · rw [splitPow_lt _ _ (by omega)]
    simp
    omega

theorem PT_lok (k : ℕ) {fx fw : List Bool → List Bool} (hx : PT fx) (hw : PT fw) :
    PT (fun z => [lok k (fx z) (fw z)]) := by
  have hc : PT (fun z => List.replicate ((fx z).length ^ k) true) := PT.pow hx k
  have h1 := PT.split hc hw
  have hreach : PT (fun z => [(splitPow ((fx z).length ^ k) (fw z)).1]) := by
    refine (PT.head.comp (PT.fst.comp h1)).congr (fun z => ?_)
    obtain ⟨y', hy⟩ := split_run (List.replicate ((fx z).length ^ k) true) (fw z)
    show [(fstS (step1^[(fw z).length] (pr [false] (pr ((List.replicate ((fx z).length ^ k) true).map
      (fun _ => false)) (pr (fw z) []))))).headD false] = _
    rw [hy]
    simp
  have hrest : PT (fun z => (splitPow ((fx z).length ^ k) (fw z)).2.1) := by
    refine (PT.fst.comp (PT.snd.comp (PT.snd.comp h1))).congr (fun z => ?_)
    obtain ⟨y', hy⟩ := split_run (List.replicate ((fx z).length ^ k) true) (fw z)
    show fstS (sndS (sndS (step1^[(fw z).length] (pr [false] (pr ((List.replicate ((fx z).length ^ k) true).map
      (fun _ => false)) (pr (fw z) [])))))) = _
    rw [hy]
    simp
  have hle : PT (fun z => [decide ((splitPow ((fx z).length ^ k) (fw z)).2.1.length ≤ k)]) := by
    refine (PT.lenLE (PT.const (List.replicate k true)) hrest).congr (fun z => ?_)
    simp
  refine (PT.not (PT.and hreach (PT.not hle))).congr (fun z => ?_)
  unfold lok
  cases (splitPow ((fx z).length ^ k) (fw z)).1 <;> simp

/-! ## Padding by two symbols -/

/-- `B` read on strings with two extra symbols at the end. -/
def plus2 (B : Language Bool) : Language Bool := {y | dl2 y ∈ B}

theorem plus2_NEXP {B : Language Bool} (hB : B ∈ NEXP) : plus2 B ∈ NEXP := by
  obtain ⟨R0, k, ⟨f, hf, hcpt⟩, hchar⟩ := hB
  let d : List Bool → Bool := fun u => f (dl2 (fstS u), sndS u) && lok k (dl2 (fstS u)) (sndS u)
  have hPT : PT (fun u => [d u]) :=
    PT.and (b := fun u => f (dl2 (fstS u), sndS u)) (c := fun u => lok k (dl2 (fstS u)) (sndS u))
      (PT.of_pair₂ (H := fun q => [f q]) (cpt_of_bool hcpt) (PT_dl2.comp PT.fst) PT.snd)
      (PT_lok k (PT_dl2.comp PT.fst) PT.snd)
  refine ⟨{q | d (pr q.1 q.2) = true}, k, dec_of_PT d hPT, fun y => ?_⟩
  have hd : ∀ w, d (pr y w) = (f (dl2 y, w) && lok k (dl2 y) w) := by
    intro w; simp [d]
  constructor
  · intro hy
    obtain ⟨w, hw, hR⟩ := (hchar (dl2 y)).mp hy
    refine ⟨w, hw.trans ?_, ?_⟩
    · exact Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_left (dl2_length_le y) k)) k
    · show d (pr y w) = true
      rw [hd, Bool.and_eq_true]
      exact ⟨(hf _).mp hR, (lok_iff k _ w).mpr hw⟩
  · rintro ⟨w, -, hR⟩
    have hR' : d (pr y w) = true := hR
    rw [hd, Bool.and_eq_true] at hR'
    exact (hchar (dl2 y)).mpr ⟨w, (lok_iff k _ w).mp hR'.2, (hf _).mpr hR'.1⟩

/-- A table of `plus2 B` at length `N + 2` starts with the table of `B` at length `N`. -/
theorem isTable_plus2 (B : Language Bool) (N : ℕ) (T : List Bool) (h : IsTable (plus2 B) (N + 2) T) :
    IsTable B N (T.take (2 ^ N)) := by
  obtain ⟨hlen, htab⟩ := h
  have hpow : 2 ^ N ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨by rw [List.length_take, hlen]; omega, fun y => ?_⟩
  let y2 : Fin (N + 2) → Bool := fun i => if h : i.val < N then y ⟨i.val, h⟩ else false
  let g : ℕ → ℕ := fun i => if ∃ h : i < N, y ⟨i, h⟩ = true then 2 ^ i else 0
  have hidx : tableIndex y2 = tableIndex y := by
    have e1 : tableIndex y2 = ∑ i : Fin (N + 2), g i.val := by
      unfold tableIndex
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < N
      · simp [y2, g, hi]
      · simp [y2, g, hi]
    have e2 : tableIndex y = ∑ i : Fin N, g i.val := by
      unfold tableIndex
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g, i.isLt]
    rw [e1, e2, Fin.sum_univ_eq_sum_range g (N + 2), Fin.sum_univ_eq_sum_range g N,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have g1 : g N = 0 := by simp [g]
    have g2 : g (N + 1) = 0 := by simp [g]
    rw [g1, g2, add_zero, add_zero]
  have hof : dl2 (List.ofFn y2) = List.ofFn y := by
    have hd : ∀ l : List Bool, dl2 l = l.take (l.length - 2) := by
      intro l
      unfold dl2
      rw [List.dropLast_eq_take, List.dropLast_eq_take, List.take_take, List.length_take]
      congr 1
      omega
    rw [hd, List.length_ofFn, show N + 2 - 2 = N by omega]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have hi : i < N := by simpa using h2
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      simp [y2, hi]
  have hlt := SP271.tableIndex_lt y
  have hget : tableFun N (T.take (2 ^ N)) y = tableFun (N + 2) T y2 := by
    unfold tableFun
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [if_pos hlt]
  rw [hget, htab y2]
  show dl2 (List.ofFn y2) ∈ B ↔ _
  rw [hof]

/-! ## The census, as a certificate for the table -/

theorem census_table (B : Language Bool) (hB : B ∈ NEXP) :
    ∃ (R : Set (List Bool × List Bool)) (a : ℕ), DecidableInPolyTime encodePair R ∧
      ∀ N : ℕ, ∃ c : List Bool, c.length = N + 3 ∧
        (∃ w : List Bool, w.length ≤ 2 ^ (c.length ^ a) + a ∧ (c, w) ∈ R) ∧
        ∀ w : List Bool, (c, w) ∈ R → 2 ^ N ≤ w.length ∧ IsTable B N (w.take (2 ^ N)) := by
  classical
  obtain ⟨R, a, hR, hc⟩ := SP271.census_card (plus2 B) (plus2_NEXP hB)
  refine ⟨R, a, hR, fun N => ?_⟩
  let S : Finset (Fin (N + 2) → Bool) := Finset.univ.filter fun y => List.ofFn y ∈ plus2 B
  obtain ⟨c, hlen, hex, hsound⟩ := hc (N + 2) (by omega) S (fun y => by simp [S])
  refine ⟨c, hlen, hex, fun w hw => ?_⟩
  obtain ⟨h1, U, hU, hcard, htab⟩ := hsound w hw
  have hUS : U = S := Finset.eq_of_subset_of_card_le hU hcard
  have hpow : 2 ^ N ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT : IsTable (plus2 B) (N + 2) (w.take (2 ^ (N + 2))) := by
    refine ⟨by rw [List.length_take]; omega, fun y => ?_⟩
    rw [htab y, hUS]
    simp [S]
  have := isTable_plus2 B N _ hT
  rw [List.take_take, min_eq_left hpow] at this
  exact ⟨hpow.trans h1, this⟩

/-! ## Hardwiring the census -/

/-- Selectors producing `pr x c` from `x`. -/
def selPr (n : ℕ) (c : List Bool) : List (ℕ ⊕ Bool) :=
  (List.range n).flatMap (fun j => [Sum.inr true, Sum.inl j]) ++ Sum.inr false :: c.map Sum.inr

theorem selPr_map (x c : List Bool) : (selPr x.length c).map (selVal x) = pr x c := by
  have hx : x = (List.range x.length).map (fun j => x.getD j false) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem?_eq_getElem h1]
  unfold selPr pr
  rw [List.map_append, List.map_cons, List.map_map, List.map_flatMap]
  have h1 : (c.map (selVal x ∘ Sum.inr)) = c := by
    have : (selVal x ∘ Sum.inr) = id := by funext b; rfl
    rw [this, List.map_id]
  rw [h1]
  congr 1
  conv_rhs => rw [hx, List.flatMap_map]
  rfl

theorem selPr_valid (n : ℕ) (c : List Bool) : ∀ s ∈ selPr n c, ∀ j, s = Sum.inl j → j < n := by
  intro s hs j hj
  subst hj
  unfold selPr at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp h
    simp at hmem
    rw [hmem]; exact List.mem_range.mp hi
  · simp at h

theorem selPr_length (n : ℕ) (c : List Bool) : (selPr n c).length = 2 * n + 1 + c.length := by
  have h := congrArg List.length (selPr_map (List.replicate n false) c)
  rw [List.length_map, List.length_replicate, pr_length, List.length_replicate] at h
  exact h

/-! ## The main theorem -/

/-- **If NEXP has polynomial-size circuits, so does EXP^NP with parallel queries (truth-table form).** -/
theorem main (hNP : NEXP ⊆ PPoly) : EXPttNP ⊆ PPoly := by
  rintro L ⟨B, hB, p, E, ⟨fE, hfE, hcE⟩, hL⟩
  obtain ⟨R, a, ⟨fR, hfR, hcR⟩, hcen⟩ := census_table B hB
  let d2 : List Bool → Bool := fun u =>
    fR (sndS (fstS u), sndS u) && fE (fstS (fstS u), tk (sndS (fstS u)).tail.tail.tail (sndS u))
  have hPT : PT (fun u => [d2 u]) :=
    PT.and (b := fun u => fR (sndS (fstS u), sndS u))
      (c := fun u => fE (fstS (fstS u), tk (sndS (fstS u)).tail.tail.tail (sndS u)))
      (PT.of_pair₂ (H := fun q => [fR q]) (cpt_of_bool hcR) (PT.snd.comp PT.fst) PT.snd)
      (PT.of_pair₂ (H := fun q => [fE q]) (cpt_of_bool hcE) (PT.fst.comp PT.fst)
        (PT_tk (PT.tail.comp (PT.tail.comp (PT.tail.comp (PT.snd.comp PT.fst)))) PT.snd))
  let B2 : Language Bool := {z | ∃ w : List Bool, w.length ≤ 2 ^ (z.length ^ a) + a ∧
    (z, w) ∈ {q : List Bool × List Bool | d2 (pr q.1 q.2) = true}}
  have hB2 : B2 ∈ NEXP := ⟨_, a, dec_of_PT d2 hPT, fun z => Iff.rfl⟩
  obtain ⟨P2, hP2⟩ := hNP hB2
  let M : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + p
  refine ⟨M + P2.comp M, fun n => ?_⟩
  obtain ⟨c, hclen, ⟨w0, hw0len, hw0R⟩, hsound⟩ := hcen (p.eval n)
  have hM : M.eval n = 2 * n + 1 + c.length := by
    simp [M, hclen]; omega
  obtain ⟨C, hfan, hsize, hdec⟩ := hP2 (2 * n + 1 + c.length)
  have hd2 : ∀ x w, d2 (pr (pr x c) w) = (fR (c, w) && fE (x, tk c.tail.tail.tail w)) := by
    intro x w; simp [d2]
  have htl : c.tail.tail.tail.length = p.eval n := by simp [hclen]
  have key : ∀ x : List Bool, x.length = n → (pr x c ∈ B2 ↔ x ∈ L) := by
    intro x hx
    have hE : ∀ w, (c, w) ∈ R → (fE (x, tk c.tail.tail.tail w) = true ↔ x ∈ L) := by
      intro w hw
      obtain ⟨h1, h2⟩ := hsound w hw
      rw [tk_ge _ _ (by rw [htl]; exact h1), htl, ← hfE]
      exact (hL x _ (by rw [hx]; exact h2)).symm
    constructor
    · rintro ⟨w, -, hw⟩
      have hw' : d2 (pr (pr x c) w) = true := hw
      rw [hd2, Bool.and_eq_true] at hw'
      exact (hE w ((hfR _).mpr hw'.1)).mp hw'.2
    · intro hxL
      refine ⟨w0, hw0len.trans ?_, ?_⟩
      · refine Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left ?_ a)) a
        rw [pr_length]; omega
      · show d2 (pr (pr x c) w0) = true
        rw [hd2, Bool.and_eq_true]
        exact ⟨(hfR _).mp hw0R, (hE w0 hw0R).mpr hxL⟩
  refine ⟨subst C n (selPr n c), subst_fanIn C n _ hfan, ?_, ?_⟩
  · rw [subst_size, selPr_length]
    show _ ≤ (M + P2.comp M).eval n
    rw [Polynomial.eval_add, Polynomial.eval_comp, hM]
    exact Nat.add_le_add_left hsize _
  · intro x hx
    subst hx
    rw [subst_eval C x _ (selPr_valid _ c), selPr_map]
    exact (hdec (pr x c) (by rw [pr_length])).trans (key x rfl)

end SP307

-- ===== SP307 part Equiv =====
/-!
# NEXP is inside the truth-table class, and the two lower bounds are equivalent
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-- One step of the table lookup on `pr counter table`: stop at zero, else decrement and drop one entry. -/
def lstep (s : List Bool) : List Bool :=
  if isZeroS (fstS s) = true then s else pr (decS (fstS s)) (sndS s).tail

theorem PT_lstep : PT lstep :=
  PT.ite (b := fun s => isZeroS (fstS s)) (PT.isZeroS.comp PT.fst) PT.id
    (PT.pair (PT.decS.comp PT.fst) (PT.tail.comp PT.snd))

theorem lstep_length (s : List Bool) : (lstep s).length ≤ s.length + 1 := by
  unfold lstep
  split_ifs
  · omega
  · have := fst_decomp s
    rw [pr_length, decS_length, List.length_tail]
    omega

theorem lstep_iter : ∀ (k : ℕ) (c t : List Bool),
    ∃ c' : List Bool, lstep^[k] (pr c t) = pr c' (t.drop (min k (val c))) := by
  intro k
  induction k with
  | zero => intro c t; exact ⟨c, by simp⟩
  | succ k ih =>
    intro c t
    rw [Function.iterate_succ_apply]
    by_cases hz : isZeroS c = true
    · have h0 : val c = 0 := (isZeroS_iff c).mp hz
      have hs : lstep (pr c t) = pr c t := by simp [lstep, hz]
      obtain ⟨c', hc'⟩ := ih c t
      rw [hs, hc', h0]
      exact ⟨c', by simp⟩
    · have h0 : val c ≠ 0 := fun h => hz ((isZeroS_iff c).mpr h)
      have hs : lstep (pr c t) = pr (decS c) t.tail := by simp [lstep, hz]
      obtain ⟨c', hc'⟩ := ih (decS c) t.tail
      rw [hs, hc', val_decS]
      refine ⟨c', ?_⟩
      congr 1
      rw [← List.drop_one, List.drop_drop]
      congr 1
      omega

/-- Table lookup: the entry of the table `sndS u` at the position written by `fstS u`. -/
def look (u : List Bool) : Bool := (sndS (lstep^[(sndS u).length] u)).headD false

theorem look_pr (x T : List Bool) : look (pr x T) = T.getD (val x) false := by
  unfold look
  rw [sndS_pr]
  obtain ⟨c', hc'⟩ := lstep_iter T.length x T
  rw [hc', sndS_pr]
  by_cases h : val x < T.length
  · rw [min_eq_right h.le]
    simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  · rw [min_eq_left (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : T.length ≤ val x)]

theorem PT_look : PT (fun u => [look u]) :=
  PT.head.comp (PT.snd.comp (PT.iter_const PT_lstep 1 lstep_length PT.id PT.snd))

/-- **NEXP is contained in the truth-table class.** -/
theorem NEXP_sub_EXPttNP : NEXP ⊆ EXPttNP := by
  intro L hL
  refine ⟨L, hL, Polynomial.X, {q | look (pr q.1 q.2) = true}, dec_of_PT look PT_look, ?_⟩
  intro x T hT
  rw [Polynomial.eval_X] at hT
  obtain ⟨-, htab⟩ := hT
  show x ∈ L ↔ look (pr x T) = true
  rw [look_pr]
  have h := htab (fun i => x[i])
  have hx : List.ofFn (fun i : Fin x.length => x[i]) = x := List.ofFn_getElem
  have hv : tableIndex (fun i : Fin x.length => x[i]) = val x := by
    rw [← val_ofFn, hx]
  unfold tableFun at h
  rw [hx, hv] at h
  exact h.symm

/-- **The two lower bounds are equivalent.** -/
theorem lower_bound_iff :
    (∃ L : Language Bool, L ∈ NEXP ∧ L ∉ PPoly) ↔ (∃ L : Language Bool, L ∈ EXPttNP ∧ L ∉ PPoly) := by
  constructor
  · rintro ⟨L, hL, hn⟩
    exact ⟨L, NEXP_sub_EXPttNP hL, hn⟩
  · rintro ⟨L, hL, hn⟩
    by_contra hno
    have hsub : NEXP ⊆ PPoly := by
      intro L' hL'
      by_contra h
      exact hno ⟨L', hL', h⟩
    exact hn (main hsub hL)

end SP307

-- ===== SP307 part Guard =====
/-!
# A polynomial-time map followed by a time-bounded machine

If `f` is polynomial-time and `g` is computed within `c2.time` steps, and `c2.time` at the length of the
output of `f` is bounded by a polynomial in the length of the input, then `g ∘ f` is polynomial-time. This is
how an exponential-time function is run on padded input.
-/

namespace SP271.Machines

open Turing

theorem comp_guard {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1 : TM2ComputableInPolyTime ea eb f)
    (c2 : TM2ComputableInTime eb ec g) (Q : Polynomial ℕ)
    (hQ : ∀ a, c2.time (eb (f a)).length ≤ Q.eval (ea a).length) :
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
      Polynomial.C 2) + Q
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
    have b3 := hQ a
    simp only [List.length_map] at hlen b2
    have hmul : maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time := Nat.mul_le_mul_left _ b1
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, List.length_map]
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

-- ===== SP307 part Gen1 =====
/-!
# Helpers for the query-generator form: more string functions, output length, witness-length arithmetic
-/

namespace SP271.Machines

open Turing

/-- The output of a time-bounded machine is at most the input length plus `maxPush` per step. -/
theorem out_length {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {g : α → β}
    (c : TM2ComputableInTime ea eb g) (a : α) :
    (eb (g a)).length ≤ (ea a).length + maxPush c.tm * c.time (ea a).length := by
  have r := c.outputsFun a
  have hs := r.evals_in_steps
  have hle : r.steps ≤ c.time (ea a).length := by simpa using r.steps_le_m
  generalize r.steps = st at hs hle
  have h := run_length c.tm c.tm.k₁ st _ _ hs
  rw [haltList_eq, initList_eq] at h
  simp only [Function.update_self, List.length_map] at h
  have hm : maxPush c.tm * st ≤ maxPush c.tm * c.time (ea a).length := Nat.mul_le_mul_left _ hle
  refine h.trans (Nat.add_le_add ?_ hm)
  by_cases hk : c.tm.k₁ = c.tm.k₀
  · rw [hk, Function.update_self]; simp
  · rw [Function.update_of_ne hk]; simp

end SP271.Machines

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-! ## More polynomial-time string functions -/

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

theorem PT_reach {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) :
    PT (fun z => [(splitPow (fc z).length (fw z)).1]) := by
  have h1 := PT.split hc hw
  refine (PT.head.comp (PT.fst.comp h1)).congr (fun z => ?_)
  obtain ⟨y', hy⟩ := split_run (fc z) (fw z)
  show [(fstS (step1^[(fw z).length] (pr [false] (pr ((fc z).map (fun _ => false)) (pr (fw z) []))))).headD
    false] = _
  rw [hy]
  simp

theorem PT_rest {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) :
    PT (fun z => (splitPow (fc z).length (fw z)).2.1) := by
  have h1 := PT.split hc hw
  refine (PT.fst.comp (PT.snd.comp (PT.snd.comp h1))).congr (fun z => ?_)
  obtain ⟨y', hy⟩ := split_run (fc z) (fw z)
  show fstS (sndS (sndS (step1^[(fw z).length] (pr [false] (pr ((fc z).map (fun _ => false))
    (pr (fw z) [])))))) = _
  rw [hy]
  simp

/-- Whether `2^|c| + k ≤ |w|`. -/
def geq (k : ℕ) (c w : List Bool) : Bool :=
  (splitPow c.length w).1 && decide (k ≤ (splitPow c.length w).2.1.length)

theorem geq_iff (k : ℕ) (c w : List Bool) : geq k c w = true ↔ 2 ^ c.length + k ≤ w.length := by
  unfold geq
  by_cases h : 2 ^ c.length ≤ w.length
  · rw [splitPow_ge _ _ h]
    simp
    omega
  · rw [splitPow_lt _ _ (by omega)]
    simp
    omega

theorem PT_geq (k : ℕ) {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) :
    PT (fun z => [geq k (fc z) (fw z)]) := by
  have hle : PT (fun z => [decide (k ≤ (splitPow (fc z).length (fw z)).2.1.length)]) :=
    (PT.lenLE (PT_rest hc hw) (PT.const (List.replicate k true))).congr (fun z => by simp)
  exact PT.and (PT_reach hc hw) hle

/-- The value of a polynomial at a length, in unary. -/
theorem PT_polyEval {f : List Bool → List Bool} (hf : PT f) (p : Polynomial ℕ) :
    PT (fun z => List.replicate (p.eval (f z).length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (PT.append hp hq).congr (fun z => ?_)
    rw [Polynomial.eval_add, List.replicate_append_replicate]
  | monomial n a =>
    refine (PT.mul (PT.const (List.replicate a true)) (PT.pow hf n)).congr (fun z => ?_)
    simp [Polynomial.eval_monomial]

/-! ## Arithmetic for witness lengths -/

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

/-- An exponent that is linear in `N^k + N` fits under `N^a`, up to an additive constant. -/
theorem exp_fit (K k : ℕ) : ∃ a : ℕ, ∀ N : ℕ, 2 ^ (K * (N ^ k + N + 1)) ≤ 2 ^ (N ^ a) + a := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 ^ (3 * K) := ⟨_, rfl⟩
  refine ⟨c + 3 * K + k + 1, fun N => ?_⟩
  by_cases hN : N ≤ 1
  · have h1 : N ^ k + N + 1 ≤ 3 := by
      have : N ^ k ≤ 1 := by
        calc N ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hN k
          _ = 1 := one_pow k
      omega
    have h2 : 2 ^ (K * (N ^ k + N + 1)) ≤ c := by
      rw [hc]
      exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm 3 K]; exact Nat.mul_le_mul_left K h1)
    exact h2.trans (le_trans (by omega : c ≤ c + 3 * K + k + 1) (Nat.le_add_left _ _))
  · have hN2 : 2 ≤ N := by omega
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (Nat.le_add_right _ _)
    have e1 : N ^ k ≤ N ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : N ≤ N ^ (k + 1) := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : 1 ≤ N ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : N ^ k + N + 1 ≤ 3 * N ^ (k + 1) := by omega
    have h2 : 3 * K ≤ N ^ (3 * K) := (Nat.lt_pow_self (by omega : 1 < N)).le
    calc K * (N ^ k + N + 1) ≤ K * (3 * N ^ (k + 1)) := Nat.mul_le_mul_left K h1
      _ = (3 * K) * N ^ (k + 1) := by ring
      _ ≤ N ^ (3 * K) * N ^ (k + 1) := Nat.mul_le_mul_right _ h2
      _ = N ^ (3 * K + (k + 1)) := (pow_add N _ _).symm
      _ ≤ N ^ (c + 3 * K + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem val_append (a b : List Bool) : val (a ++ b) = val a + 2 ^ a.length * val b := by
  induction a with
  | nil => simp [val]
  | cons x a ih =>
    simp only [List.cons_append, val, ih, List.length_cons, pow_succ]
    ring

theorem ofFn_getD (l : List Bool) (N : ℕ) (h : N = l.length) :
    List.ofFn (fun i : Fin N => l.getD i.val false) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end SP307

-- ===== SP307 part Gen2 =====
/-!
# The query-generator form: definition, and the query language is in NEXP
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-! ## NEW DEFINITION: EXP^NP with parallel queries, query-generator form -/

/-- An exponential-time query generator `q` (the `j`-th query of `x`, for `j` of length `|x|^k`), an NP oracle
`A` in verifier form, and a polynomial-time evaluator `D` on `x` and the vector `T` of the `2^(|x|^k)` answers
(so exponential-time in `|x|`). -/
def EXPNPpar : Set (Language Bool) :=
  {L | ∃ A ∈ NP, ∃ (k : ℕ) (q : List Bool × List Bool → List Bool) (D : Set (List Bool × List Bool)),
    ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k) ∧
    DecidableInPolyTime encodePair D ∧
    ∀ x T : List Bool, T.length = 2 ^ (x.length ^ k) →
      (∀ j : Fin (x.length ^ k) → Bool,
        (tableFun (x.length ^ k) T j = true ↔ q (x, List.ofFn j) ∈ A)) →
      (x ∈ L ↔ (x, T) ∈ D)}

/-- The questions as one language on short inputs: `j ++ x` with `|j| = |x|^k` and `q (x, j) ∈ A`. -/
def Bq (A : Language Bool) (k : ℕ) (q : List Bool × List Bool → List Bool) : Language Bool :=
  {y | ∃ x j : List Bool, y = j ++ x ∧ j.length = x.length ^ k ∧ q (x, j) ∈ A}

/-! ## The verifier, as string functions of `s = pr y (pr u (pr v pad))` -/

def vY (s : List Bool) : List Bool := fstS s
def vU (s : List Bool) : List Bool := fstS (sndS s)
def vV (s : List Bool) : List Bool := fstS (sndS (sndS s))
def vP (s : List Bool) : List Bool := sndS (sndS (sndS s))
def vJu (k : ℕ) (s : List Bool) : List Bool := List.replicate ((vU s).length ^ k) true
def chk1 (k : ℕ) (s : List Bool) : Bool :=
  decide ((vY s).length ≤ (vJu k s ++ vU s).length) && decide ((vJu k s ++ vU s).length ≤ (vY s).length)
def vX (k : ℕ) (s : List Bool) : List Bool := (vY s).drop (vJu k s).length
def vJ (k : ℕ) (s : List Bool) : List Bool := (vY s).take (vJu k s).length
def vC (k : ℕ) (s : List Bool) : List Bool := List.replicate ((vY s).length ^ k) true
def okS (k : ℕ) (s : List Bool) : Bool := chk1 k s && geq k (vC k s) (vP s)
def gx (k : ℕ) (s : List Bool) : List Bool := if okS k s = true then vX k s else []
def gj (k : ℕ) (s : List Bool) : List Bool := if okS k s = true then vJ k s else []
def vQ (k : ℕ) (q : List Bool × List Bool → List Bool) (s : List Bool) : List Bool := q (gx k s, gj k s)
def dB (k : ℕ) (q : List Bool × List Bool → List Bool) (fA : List Bool × List Bool → Bool) (pA : Polynomial ℕ)
    (s : List Bool) : Bool :=
  okS k s && (fA (vQ k q s, vV s) && decide ((vV s).length ≤ pA.eval (vQ k q s).length))

theorem PT_vY : PT vY := PT.fst
theorem PT_vU : PT vU := PT.fst.comp PT.snd
theorem PT_vV : PT vV := PT.fst.comp (PT.snd.comp PT.snd)
theorem PT_vP : PT vP := PT.snd.comp (PT.snd.comp PT.snd)
theorem PT_vJu (k : ℕ) : PT (vJu k) := PT.pow PT_vU k
theorem PT_vC (k : ℕ) : PT (vC k) := PT.pow PT_vY k
theorem PT_vX (k : ℕ) : PT (vX k) := PT_drop PT_vY (PT_vJu k)
theorem PT_vJ (k : ℕ) : PT (vJ k) := PT_take PT_vY (PT_vJu k)

theorem PT_chk1 (k : ℕ) : PT (fun s => [chk1 k s]) :=
  PT.and (b := fun s => decide ((vY s).length ≤ (vJu k s ++ vU s).length))
    (c := fun s => decide ((vJu k s ++ vU s).length ≤ (vY s).length))
    (PT.lenLE (PT.append (PT_vJu k) PT_vU) PT_vY) (PT.lenLE PT_vY (PT.append (PT_vJu k) PT_vU))

theorem PT_okS (k : ℕ) : PT (fun s => [okS k s]) :=
  PT.and (b := chk1 k) (c := fun s => geq k (vC k s) (vP s)) (PT_chk1 k) (PT_geq k (PT_vC k) PT_vP)

theorem PT_gx (k : ℕ) : PT (gx k) := PT.ite (b := okS k) (PT_okS k) (PT_vX k) (PT.const [])
theorem PT_gj (k : ℕ) : PT (gj k) := PT.ite (b := okS k) (PT_okS k) (PT_vJ k) (PT.const [])

theorem enc_length (a b : List Bool) : (encodePair (a, b)).length = a.length + b.length := by
  simp [encodePair]

theorem sndS3_length (s : List Bool) : (vP s).length ≤ s.length :=
  (sndS_length _).trans ((sndS_length _).trans (sndS_length _))

/-- When the checks pass, `gx`, `gj` split `y` and the padding covers the generator's time. -/
theorem ok_facts (k : ℕ) (s : List Bool) (h : okS k s = true) :
    (vY s).length = (vU s).length ^ k + (vU s).length ∧
    (vX k s).length = (vU s).length ∧ (vJ k s).length = (vU s).length ^ k ∧
    vJ k s ++ vX k s = vY s ∧ 2 ^ ((vY s).length ^ k) + k ≤ (vP s).length := by
  unfold okS chk1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, vJu, List.length_replicate] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := (geq_iff k _ _).mp h3
  simp only [vC, List.length_replicate] at h4
  refine ⟨by omega, ?_, ?_, ?_, h4⟩
  · simp only [vX, vJu, List.length_drop, List.length_replicate]; omega
  · simp only [vJ, vJu, List.length_take, List.length_replicate]; omega
  · simp only [vJ, vX]; exact List.take_append_drop _ _

theorem PT_vQ (k : ℕ) (q : List Bool × List Bool → List Bool)
    (hq : ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k)) :
    PT (vQ k q) := by
  obtain ⟨c2, hc2⟩ := hq
  obtain ⟨c1⟩ := cpt_pair (PT_gx k) (PT_gj k)
  refine comp_guard _ _ _ _ q c1 c2 (Polynomial.X + Polynomial.C (k + 2)) (fun s => ?_)
  rw [enc_length]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  refine (hc2 _).trans ?_
  by_cases h : okS k s = true
  · obtain ⟨f1, f2, f3, -, f5⟩ := ok_facts k s h
    have e : (gx k s).length + (gj k s).length = (vY s).length := by
      simp only [gx, gj, h, if_true]; omega
    rw [e]
    show 2 ^ ((vY s).length ^ k) + k ≤ s.length + (k + 2)
    have := sndS3_length s
    omega
  · have e : (gx k s).length + (gj k s).length = 0 := by simp [gx, gj, h]
    rw [e]
    have h0 : (0 : ℕ) ^ k ≤ 1 := by
      cases k with
      | zero => simp
      | succ k => simp
    have : 2 ^ ((0 : ℕ) ^ k) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h0
    show 2 ^ ((0 : ℕ) ^ k) + k ≤ s.length + (k + 2)
    omega

theorem PT_dB (k : ℕ) (q : List Bool × List Bool → List Bool)
    (hq : ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k))
    (fA : List Bool × List Bool → Bool) (pA : Polynomial ℕ)
    (hcA : ComputableInPolyTime encodePair Computability.encodeBool fA) :
    PT (fun s => [dB k q fA pA s]) := by
  have hQ := PT_vQ k q hq
  have h1 : PT (fun s => [fA (vQ k q s, vV s)]) :=
    PT.of_pair₂ (H := fun p => [fA p]) (cpt_of_bool hcA) hQ PT_vV
  have h2 : PT (fun s => [decide ((vV s).length ≤ pA.eval (vQ k q s).length)]) :=
    (PT.lenLE (PT_polyEval hQ pA) PT_vV).congr (fun s => by simp)
  exact PT.and (b := okS k)
    (c := fun s => fA (vQ k q s, vV s) && decide ((vV s).length ≤ pA.eval (vQ k q s).length))
    (PT_okS k) (PT.and (b := fun s => fA (vQ k q s, vV s))
      (c := fun s => decide ((vV s).length ≤ pA.eval (vQ k q s).length)) h1 h2)

end SP307

-- ===== SP307 part Gen3 =====
/-!
# The query language `Bq` is in NEXP
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-- The honest witness `pr u (pr v pad)` is short enough. -/
theorem wit_bound (mp k d : ℕ) : ∃ K : ℕ, ∀ N L v : ℕ, L ≤ N + mp * (2 ^ (N ^ k) + k) → v ≤ (L + 2) ^ d →
    2 * N + 1 + (2 * v + 1 + (2 ^ (N ^ k) + k)) ≤ 2 ^ (K * (N ^ k + N + 1)) := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, c0 = mp + mp * k + 3 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = (c0 + 1) * d := ⟨_, rfl⟩
  refine ⟨A + k + 5, fun N L v hL hv => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = N ^ k + N + 1 := ⟨_, rfl⟩
  rw [← hE]
  have hE1 : 1 ≤ E := by omega
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ E := ⟨_, rfl⟩
  have pw : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hNP : N ≤ P := by
    rw [hP]; exact (Nat.lt_two_pow_self).le.trans (pw (by omega))
  have hJP : 2 ^ (N ^ k) ≤ P := by rw [hP]; exact pw (by omega)
  have hP1 : 1 ≤ P := by rw [hP]; exact Nat.one_le_two_pow
  -- L + 2 ≤ c0 * P
  have hL2 : L + 2 ≤ c0 * P := by
    have a1 : mp * 2 ^ (N ^ k) ≤ mp * P := Nat.mul_le_mul_left _ hJP
    have a2 : mp * k ≤ mp * k * P := Nat.le_mul_of_pos_right _ hP1
    have e : c0 * P = mp * P + mp * k * P + 3 * P := by rw [hc0]; ring
    rw [Nat.mul_add] at hL
    omega
  have hc0' : c0 ≤ 2 ^ c0 := (Nat.lt_two_pow_self).le
  have hv2 : v ≤ 2 ^ (A * E) := by
    refine hv.trans ?_
    calc (L + 2) ^ d ≤ (2 ^ c0 * 2 ^ E) ^ d :=
          Nat.pow_le_pow_left (hL2.trans (by rw [hP]; exact Nat.mul_le_mul_right _ hc0')) d
      _ = 2 ^ ((c0 + E) * d) := by rw [← pow_add, ← pow_mul]
      _ ≤ 2 ^ (A * E) := by
          refine pw ?_
          have h1 : c0 + E ≤ (c0 + 1) * E := by
            have : c0 ≤ c0 * E := Nat.le_mul_of_pos_right _ hE1
            rw [Nat.add_mul]; omega
          calc (c0 + E) * d ≤ (c0 + 1) * E * d := Nat.mul_le_mul_right d h1
            _ = A * E := by rw [hA]; ring
  have e2 : (A + k + 3) * E = A * E + k * E + 3 * E := by ring
  have e3 : (A + k + 5) * E = A * E + k * E + 5 * E := by ring
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ ((A + k + 3) * E) := ⟨_, rfl⟩
  have t1 : 2 * N + 2 ≤ M := by
    have h1 : 2 * N + 2 ≤ 4 * P := by omega
    have h2 : 4 * P = 2 ^ (E + 2) := by rw [hP, pow_add]; ring
    rw [hM]
    exact h1.trans (h2 ▸ pw (by rw [e2]; omega))
  have t2 : 2 * v ≤ M := by
    have h1 : 2 * v ≤ 2 ^ (A * E + 1) := by rw [pow_succ]; omega
    rw [hM]
    exact h1.trans (pw (by rw [e2]; omega))
  have t3 : 2 ^ (N ^ k) + k ≤ M := by
    have h1 : k ≤ 2 ^ (k * E) := (Nat.lt_two_pow_self).le.trans (pw (Nat.le_mul_of_pos_right _ hE1))
    have h2 : P ≤ 2 ^ (k * E + E) := by rw [hP]; exact pw (by omega)
    have h3 : 2 ^ (k * E) ≤ 2 ^ (k * E + E) := pw (by omega)
    have h4 : 2 ^ (k * E + E) + 2 ^ (k * E + E) = 2 ^ (k * E + E + 1) := by rw [pow_succ]; ring
    have h5 : 2 ^ (k * E + E + 1) ≤ M := by rw [hM]; exact pw (by rw [e2]; omega)
    omega
  have t4 : 4 * M = 2 ^ ((A + k + 3) * E + 2) := by rw [hM, pow_add]; ring
  have t5 : 2 ^ ((A + k + 3) * E + 2) ≤ 2 ^ ((A + k + 5) * E) := pw (by rw [e2, e3]; omega)
  omega

/-- **The query language is in NEXP.** -/
theorem Bq_NEXP {A : Language Bool} (hA : A ∈ NP) (k : ℕ) (q : List Bool × List Bool → List Bool)
    (hq : ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k)) :
    Bq A k q ∈ NEXP := by
  obtain ⟨RA, pA, ⟨fA, hfA, hcA⟩, hAm⟩ := hA
  have hPT := PT_dB k q hq fA pA hcA
  obtain ⟨c2, hc2⟩ := hq
  obtain ⟨d, hd⟩ := poly_le_pow pA
  obtain ⟨K, hK⟩ := wit_bound (maxPush c2.tm) k d
  obtain ⟨a, ha⟩ := exp_fit K k
  refine ⟨{p | dB k q fA pA (pr p.1 p.2) = true}, a, dec_of_PT _ hPT, fun y => ?_⟩
  constructor
  · rintro ⟨x, j, rfl, hj, hmem⟩
    obtain ⟨v, hv, hRv⟩ := (hAm _).mp hmem
    obtain ⟨u, hu⟩ : ∃ u : List Bool, u = List.replicate x.length true := ⟨_, rfl⟩
    obtain ⟨pad, hpad⟩ : ∃ pad : List Bool, pad = List.replicate (2 ^ ((j ++ x).length ^ k) + k) true :=
      ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : List Bool, s = pr (j ++ x) (pr u (pr v pad)) := ⟨_, rfl⟩
    have eY : vY s = j ++ x := by rw [hs]; simp [vY]
    have eU : vU s = u := by rw [hs]; simp [vU]
    have eV : vV s = v := by rw [hs]; simp [vV]
    have eP : vP s = pad := by rw [hs]; simp [vP]
    have eJu : (vJu k s).length = j.length := by simp [vJu, eU, hu, hj]
    have hok : okS k s = true := by
      unfold okS chk1
      rw [Bool.and_eq_true, geq_iff, Bool.and_eq_true]
      simp only [decide_eq_true_eq, List.length_append, eJu, eY, eU, eP, hu, hpad, vC,
        List.length_replicate]
      omega
    have eX : gx k s = x := by
      simp only [gx, hok, if_true, vX, eY, eJu]
      exact List.drop_left' rfl
    have eJ : gj k s = j := by
      simp only [gj, hok, if_true, vJ, eY, eJu]
      exact List.take_left' rfl
    have eQ : vQ k q s = q (x, j) := by simp only [vQ, eX, eJ]
    refine ⟨pr u (pr v pad), ?_, ?_⟩
    · -- the length of the witness
      have hL : (q (x, j)).length ≤ (j ++ x).length +
          maxPush c2.tm * (2 ^ ((j ++ x).length ^ k) + k) := by
        have h1 := out_length c2 (x, j)
        rw [enc_length] at h1
        have h2 := hc2 (x.length + j.length)
        have h3 : maxPush c2.tm * c2.time (x.length + j.length) ≤
            maxPush c2.tm * (2 ^ ((x.length + j.length) ^ k) + k) := Nat.mul_le_mul_left _ h2
        have h4 : (j ++ x).length = x.length + j.length := by simp; omega
        rw [h4]
        exact h1.trans (Nat.add_le_add_left h3 _)
      have hv' : v.length ≤ ((q (x, j)).length + 2) ^ d := hv.trans (hd _)
      have hb := hK (j ++ x).length (q (x, j)).length v.length hL hv'
      have hux : u.length ≤ (j ++ x).length := by simp [hu]
      rw [pr_length, pr_length, hpad, List.length_replicate]
      refine le_trans ?_ ((hb.trans (ha _)))
      omega
    · show dB k q fA pA (pr (j ++ x) (pr u (pr v pad))) = true
      rw [← hs]
      unfold dB
      rw [Bool.and_eq_true, Bool.and_eq_true, eQ, eV]
      exact ⟨hok, (hfA _).mp hRv, by simpa using hv⟩
  · rintro ⟨w, -, hw⟩
    have hdB : dB k q fA pA (pr y w) = true := hw
    unfold dB at hdB
    rw [Bool.and_eq_true, Bool.and_eq_true] at hdB
    obtain ⟨hok, hf, hlen⟩ := hdB
    obtain ⟨f1, f2, f3, f4, f5⟩ := ok_facts k _ hok
    refine ⟨vX k (pr y w), vJ k (pr y w), ?_, by rw [f3, f2], ?_⟩
    · rw [f4]; simp [vY]
    · have hQ : vQ k q (pr y w) = q (vX k (pr y w), vJ k (pr y w)) := by simp [vQ, gx, gj, hok]
      rw [← hQ]
      exact (hAm _).mpr ⟨vV (pr y w), by simpa using hlen, (hfA _).mpr hf⟩

end SP307

-- ===== SP307 part Gen4 =====
/-!
# The evaluator's block of answers, and `EXPNPpar ⊆ EXPttNP`
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

theorem rest_len (m : ℕ) (w : List Bool) : (splitPow m w).2.1.length ≤ w.length := by
  by_cases h : 2 ^ m ≤ w.length
  · rw [splitPow_ge _ _ h]; simp
  · rw [splitPow_lt _ _ (by omega)]; simp

/-- One step on `pr counter table`: stop at zero, else decrement and drop `2^(|counter|^k)` entries. -/
def bstep (k : ℕ) (s : List Bool) : List Bool :=
  if isZeroS (fstS s) = true then s
  else pr (decS (fstS s)) (splitPow ((fstS s).length ^ k) (sndS s)).2.1

theorem PT_bstep (k : ℕ) : PT (bstep k) := by
  have hr : PT (fun s => (splitPow ((fstS s).length ^ k) (sndS s)).2.1) :=
    (PT_rest (PT.pow PT.fst k) PT.snd).congr (fun s => by simp)
  exact PT.ite (b := fun s => isZeroS (fstS s)) (PT.isZeroS.comp PT.fst) PT.id
    (PT.pair (PT.decS.comp PT.fst) hr)

theorem bstep_length (k : ℕ) (s : List Bool) : (bstep k s).length ≤ s.length + 1 := by
  unfold bstep
  split_ifs
  · omega
  · have := fst_decomp s
    have := rest_len ((fstS s).length ^ k) (sndS s)
    rw [pr_length, decS_length]
    omega

theorem bstep_iter (k : ℕ) : ∀ (i : ℕ) (c t : List Bool), val c * 2 ^ (c.length ^ k) ≤ t.length →
    ∃ c' : List Bool, (bstep k)^[i] (pr c t) = pr c' (t.drop (min i (val c) * 2 ^ (c.length ^ k))) := by
  intro i
  induction i with
  | zero => intro c t _; exact ⟨c, by simp⟩
  | succ i ih =>
    intro c t ht
    rw [Function.iterate_succ_apply]
    by_cases hz : isZeroS c = true
    · have h0 : val c = 0 := (isZeroS_iff c).mp hz
      have hs : bstep k (pr c t) = pr c t := by simp [bstep, hz]
      obtain ⟨c', hc'⟩ := ih c t ht
      rw [hs, hc', h0]
      exact ⟨c', by simp⟩
    · have h0 : val c ≠ 0 := fun h => hz ((isZeroS_iff c).mpr h)
      obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (c.length ^ k) := ⟨_, rfl⟩
      rw [← hP] at ht ⊢
      have hPt : P ≤ t.length := by
        have : 1 * P ≤ val c * P := Nat.mul_le_mul_right P (by omega)
        omega
      have hs : bstep k (pr c t) = pr (decS c) (t.drop P) := by
        simp [bstep, hz, splitPow_ge _ _ (hP ▸ hPt), ← hP]
      have hsub : (val c - 1) * P = val c * P - P := by rw [Nat.sub_mul, Nat.one_mul]
      obtain ⟨c', hc'⟩ := ih (decS c) (t.drop P) (by
        rw [val_decS, decS_length, ← hP, List.length_drop, hsub]; omega)
      rw [hs, hc', val_decS, decS_length, ← hP]
      refine ⟨c', ?_⟩
      congr 1
      rw [List.drop_drop]
      congr 1
      have hm : min (i + 1) (val c) = min i (val c - 1) + 1 := by omega
      rw [hm, Nat.succ_mul]
      omega

/-- The block of `2^(|x|^k)` table entries that belongs to `x`. -/
def blk (k : ℕ) (x T : List Bool) : List Bool :=
  tk (List.replicate (x.length ^ k) true) (sndS ((bstep k)^[T.length] (pr x T)))

theorem blk_eq (k : ℕ) (x T : List Bool) (hT : T.length = 2 ^ (x.length ^ k) * 2 ^ x.length) :
    blk k x T = (T.drop (val x * 2 ^ (x.length ^ k))).take (2 ^ (x.length ^ k)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (x.length ^ k) := ⟨_, rfl⟩
  rw [← hP] at hT ⊢
  have hP1 : 1 ≤ P := by rw [hP]; exact Nat.one_le_two_pow
  have hv := val_lt x
  have h1 : (val x + 1) * P ≤ T.length := by
    rw [hT, Nat.mul_comm P]; exact Nat.mul_le_mul_right P hv
  rw [Nat.succ_mul] at h1
  have h2 : val x ≤ T.length := by
    have : val x * 1 ≤ val x * P := Nat.mul_le_mul_left _ hP1
    omega
  obtain ⟨c', hc'⟩ := bstep_iter k T.length x T (by rw [← hP]; omega)
  unfold blk
  rw [hc', sndS_pr, min_eq_right h2, ← hP, tk_ge _ _ (by
    rw [List.length_replicate, ← hP, List.length_drop]; omega), List.length_replicate, ← hP]

/-- The evaluator on coded pairs. -/
def dE (k : ℕ) (fD : List Bool × List Bool → Bool) (u : List Bool) : Bool :=
  fD (fstS u, tk (List.replicate ((fstS u).length ^ k) true) (sndS ((bstep k)^[(sndS u).length] u)))

theorem PT_dE (k : ℕ) (fD : List Bool × List Bool → Bool)
    (hcD : ComputableInPolyTime encodePair Computability.encodeBool fD) : PT (fun u => [dE k fD u]) :=
  PT.of_pair₂ (H := fun p => [fD p]) (cpt_of_bool hcD) PT.fst
    (PT_tk (PT.pow PT.fst k) (PT.snd.comp (PT.iter_const (PT_bstep k) 1 (bstep_length k) PT.id PT.snd)))

theorem dE_pr (k : ℕ) (fD : List Bool × List Bool → Bool) (x T : List Bool) :
    dE k fD (pr x T) = fD (x, blk k x T) := by
  simp [dE, blk]

theorem pow_add_inj (k : ℕ) {a b : ℕ} (h : a ^ k + a = b ^ k + b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := Nat.pow_le_pow_left hlt.le k; omega
  · exact heq
  · have := Nat.pow_le_pow_left hgt.le k; omega

/-- **The query-generator form is contained in the truth-table form.** -/
theorem EXPNPpar_sub_EXPttNP : EXPNPpar ⊆ EXPttNP := by
  rintro L ⟨A, hA, k, q, D, hq, ⟨fD, hfD, hcD⟩, hL⟩
  refine ⟨Bq A k q, Bq_NEXP hA k q hq, Polynomial.X ^ k + Polynomial.X,
    {p | dE k fD (pr p.1 p.2) = true}, dec_of_PT _ (PT_dE k fD hcD), ?_⟩
  intro x T hT
  have hN : (Polynomial.X ^ k + Polynomial.X : Polynomial ℕ).eval x.length = x.length ^ k + x.length := by
    simp
  rw [hN] at hT
  obtain ⟨hlen, htab⟩ := hT
  show x ∈ L ↔ dE k fD (pr x T) = true
  rw [dE_pr, blk_eq k x T (by rw [hlen, pow_add]), ← hfD]
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (x.length ^ k) := ⟨_, rfl⟩
  rw [← hP]
  have hv := val_lt x
  have hTP : T.length = P * 2 ^ x.length := by rw [hlen, pow_add, hP]
  have hroom : (val x + 1) * P ≤ T.length := by
    rw [hTP, Nat.mul_comm P]; exact Nat.mul_le_mul_right P hv
  rw [Nat.succ_mul] at hroom
  refine hL x _ (by rw [List.length_take, List.length_drop, ← hP]; omega) (fun j => ?_)
  -- the entry of the block at `j` is the entry of `T` at `j ++ x`
  obtain ⟨l, hl⟩ : ∃ l : List Bool, l = List.ofFn j ++ x := ⟨_, rfl⟩
  have hll : x.length ^ k + x.length = l.length := by rw [hl]; simp
  have hy := ofFn_getD l _ hll
  have hidx : tableIndex (fun i : Fin (x.length ^ k + x.length) => l.getD i.val false) =
      tableIndex j + P * val x := by
    rw [← val_ofFn, hy, hl, val_append, val_ofFn, List.length_ofFn, hP]
  have hjlt : tableIndex j < P := by rw [hP]; exact SP271.tableIndex_lt j
  have h := htab (fun i : Fin (x.length ^ k + x.length) => l.getD i.val false)
  rw [hy] at h
  unfold tableFun at h ⊢
  rw [hidx] at h
  have hget : ((T.drop (val x * P)).take P).getD (tableIndex j) false =
      T.getD (tableIndex j + P * val x) false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hjlt, List.getElem?_drop]
    congr 2
    rw [Nat.mul_comm P]; omega
  rw [hget, h]
  constructor
  · rintro ⟨x', j', hl', hj', hm⟩
    have hlen' : j'.length + x'.length = x.length ^ k + x.length := by
      have := congrArg List.length hl'
      rw [List.length_append] at this
      omega
    have hx' : x'.length = x.length := pow_add_inj k (by omega)
    have hjj : (List.ofFn j).length = j'.length := by rw [List.length_ofFn, hj', hx']
    obtain ⟨e1, e2⟩ := List.append_inj (hl ▸ hl') hjj
    rw [e1, e2]; exact hm
  · intro hm
    exact ⟨x, List.ofFn j, hl, by simp, hm⟩

/-- **If NEXP has polynomial-size circuits, so does EXP^NP with parallel queries (query-generator form).** -/
theorem main_gen (hNP : NEXP ⊆ PPoly) : EXPNPpar ⊆ PPoly :=
  fun _ hL => main hNP (EXPNPpar_sub_EXPttNP hL)

end SP307

-- ===== SP307 part Final =====
/-!
# Final statements with all definitions written out (hub Defs and Mathlib only)
-/

theorem SP307.mem_iff (L : Language Bool) :
    L ∈ SP307.EXPttNP ↔ (∃ B : Language Bool, B ∈ PEqualNP.Library.NEXP ∧ ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair E ∧ ∀ x T : List Bool, T.length = 2 ^ (p.eval x.length) → (∀ y : Fin (p.eval x.length) → Bool, (PEqualNP.MetaComplexity.tableFun (p.eval x.length) T y = true ↔ List.ofFn y ∈ B)) → (x ∈ L ↔ (x, T) ∈ E)) := by
  constructor
  · rintro ⟨B, hB, p, E, hE, h⟩
    exact ⟨B, hB, p, E, hE, fun x T h1 h2 => h x T ⟨h1, h2⟩⟩
  · rintro ⟨B, hB, p, E, hE, h⟩
    exact ⟨B, hB, p, E, hE, fun x T hT => h x T hT.1 hT.2⟩

/-- **If NEXP has polynomial-size circuits, so does every language decided by a polynomial-time evaluator from
the full truth table, at a polynomially longer length, of an NEXP language** (EXP^NP with parallel queries in
truth-table form). -/
theorem SP307.nexp_ppoly_imp : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ L : Language Bool, (∃ B : Language Bool, B ∈ PEqualNP.Library.NEXP ∧ ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair E ∧ ∀ x T : List Bool, T.length = 2 ^ (p.eval x.length) → (∀ y : Fin (p.eval x.length) → Bool, (PEqualNP.MetaComplexity.tableFun (p.eval x.length) T y = true ↔ List.ofFn y ∈ B)) → (x ∈ L ↔ (x, T) ∈ E)) → L ∈ PEqualNP.CircuitLowerBounds.PPoly := by
  intro h L hL
  exact SP307.main h ((SP307.mem_iff L).mpr hL)

/-- **The two lower bounds are equivalent.** -/
theorem SP307.nexp_iff_tt : (∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly) ↔ ∃ L : Language Bool, (∃ B : Language Bool, B ∈ PEqualNP.Library.NEXP ∧ ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair E ∧ ∀ x T : List Bool, T.length = 2 ^ (p.eval x.length) → (∀ y : Fin (p.eval x.length) → Bool, (PEqualNP.MetaComplexity.tableFun (p.eval x.length) T y = true ↔ List.ofFn y ∈ B)) → (x ∈ L ↔ (x, T) ∈ E)) ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly := by
  rw [SP307.lower_bound_iff]
  constructor
  · rintro ⟨L, hL, hn⟩
    exact ⟨L, (SP307.mem_iff L).mp hL, hn⟩
  · rintro ⟨L, hL, hn⟩
    exact ⟨L, (SP307.mem_iff L).mpr hL, hn⟩

/-- **If NEXP has polynomial-size circuits, so does every language decided by an exponential-time evaluator from
the answers to the parallel queries of an exponential-time query generator to an NP oracle.** -/
theorem SP307.nexp_ppoly_gen : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ L : Language Bool, (∃ A : Language Bool, A ∈ PEqualNP.Library.NP ∧ ∃ (k : ℕ) (q : List Bool × List Bool → List Bool) (D : Set (List Bool × List Bool)), PEqualNP.Library.ComputableInTime PEqualNP.Library.encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k) ∧ PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair D ∧ ∀ x T : List Bool, T.length = 2 ^ (x.length ^ k) → (∀ j : Fin (x.length ^ k) → Bool, (PEqualNP.MetaComplexity.tableFun (x.length ^ k) T j = true ↔ q (x, List.ofFn j) ∈ A)) → (x ∈ L ↔ (x, T) ∈ D)) → L ∈ PEqualNP.CircuitLowerBounds.PPoly :=
  fun h _ hL => SP307.main_gen h hL
