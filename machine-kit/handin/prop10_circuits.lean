import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.Classes
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.Oracle

/-
  machine-kit/handin/prop10_circuits.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_a74bf933.
-/

/-! Single-file form of SP271 module Prop10 with the modules it needs, in order: Run, Compose, ComposeRun, FilterMap, TwoPass, First, FirstRun, FirstPoly, Iter, IterRun, IterMeasure, Transducer, Pairing, Mul, LenLE, Reverse, ConstList, PT, Bits, Within, Closure, FPT, OracleTranslate, TableauExpr, TableauMachine, TableauEnc, TableauStep, TableauRun, TableauFinal, PUnion, Circuits, Prop10.
Copied from pequalnp-proofs main, lean/PEqualNP/Library/Machines (Apache-2.0), namespace renamed: Run, Compose, ComposeRun, FilterMap, TwoPass, First, FirstRun, FirstPoly, Iter, IterRun, IterMeasure, Transducer, Pairing, Mul, LenLE, Reverse, ConstList, OracleTranslate, TableauExpr, TableauMachine, TableauEnc, TableauStep, TableauRun, TableauFinal, PUnion.
The other modules are new in side project 271 (BM and REP ported from pequalnp-related-findings). -/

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_1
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

private theorem wm__gh_jkivilin_a74bf933_1 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_2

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

private theorem wm__gh_jkivilin_a74bf933_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_3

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

private theorem wm__gh_jkivilin_a74bf933_3 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_4

namespace SP271.Machines

open Turing

/-- The five stacks: input, three temporary stacks, output. -/
inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq

private theorem wm__gh_jkivilin_a74bf933_4 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_5
    cases hφ : φ₁ x <;> simp [hφ]

private theorem wm__gh_jkivilin_a74bf933_5 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_6
private theorem wm__gh_jkivilin_a74bf933_6 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_7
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

private theorem wm__gh_jkivilin_a74bf933_7 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_8

open Turing

/-- The four extra stacks. -/
inductive IX
  | I | C | T | O
  deriving DecidableEq

private theorem wm__gh_jkivilin_a74bf933_8 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_9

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

private theorem wm__gh_jkivilin_a74bf933_9 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_10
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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_11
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

private theorem wm__gh_jkivilin_a74bf933_11 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_12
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

private theorem wm__gh_jkivilin_a74bf933_12 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_13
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

private theorem wm__gh_jkivilin_a74bf933_13 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_14

/-- Configurations of the machine. -/
abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)

/-- One step of the machine on an optional configuration. -/
abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)

/-! ### Single steps -/

theorem split_inl (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inl y :: i) a b c o⟩) =
      some ⟨some .split, some true, mstk i (true :: a) b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

private theorem wm__gh_jkivilin_a74bf933_14 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_15

private theorem wm__gh_jkivilin_a74bf933_15 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_16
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

private theorem wm__gh_jkivilin_a74bf933_16 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_17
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

private theorem wm__gh_jkivilin_a74bf933_17 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_18
  | cons b y ih => simp [fstRun2, pδ, ih]

private theorem wm__gh_jkivilin_a74bf933_18 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_19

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

private theorem wm__gh_jkivilin_a74bf933_19 : True := trivial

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


-- ===== module Within =====

/-!
# Per-input time: composition, parallel decisions, bridges

`CW ea eb f T` is `ComputableWithin` of `PEqualNP.Defs.CircuitLowerBounds` with arbitrary finite alphabets: one
machine that on each `a` halts with the code of `f a` within `T a` steps. Over `Bool` it is `ComputableWithin`
itself (`cw_iff`). Composition and the linear-time base machines are stated with their exact step counts, and
`cw_par` runs two deciders on the same input and combines the answers with any Boolean operation.
-/

namespace SP271

open Turing PEqualNP.Library SP271.Machines PEqualNP.CircuitLowerBounds

/-- Computed by one machine within `T a` steps on each input `a`. -/
def CW {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) (T : α → ℕ) : Prop :=
  ∃ c : TM2ComputableAux αΓ βΓ,
    ∀ a, Nonempty (TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (f a)).map c.outputAlphabet.invFun)) (T a))

theorem cw_iff {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) (T : α → ℕ) :
    CW ea eb f T ↔ ComputableWithin ea eb f T := Iff.rfl

section
variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ} {T T' T1 : α → ℕ} {T2 : β → ℕ}

theorem CW.mono (h : CW ea eb f T) (hT : ∀ a, T a ≤ T' a) : CW ea eb f T' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  exact ⟨⟨⟨r.steps, r.evals_in_steps⟩, r.steps_le_m.trans (hT a)⟩⟩

/-- From a run of a concrete machine whose alphabets are the given ones. -/
theorem CW.of_tm (tm : FinTM2) {α β : Type} (ea : α → List (tm.Γ tm.k₀))
    (eb : β → List (tm.Γ tm.k₁)) (f : α → β) (T : α → ℕ)
    (h : ∀ a, ∃ n, n ≤ T a ∧ (flip bind (TM2.step tm.m))^[n] (some (initList tm (ea a))) =
      some (haltList tm (eb (f a)))) : CW ea eb f T := by
  refine ⟨⟨tm, Equiv.refl _, Equiv.refl _⟩, fun a => ?_⟩
  obtain ⟨n, hn, hr⟩ := h a
  have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l := fun γ l => by simp
  exact ⟨⟨⟨n, (congrArg (fun l => (flip bind (TM2.step tm.m))^[n] (some (initList tm l)))
    (hm _ (ea a))).trans (hr.trans (congrArg (fun l => some (haltList tm l))
      (hm _ (eb (f a))).symm))⟩, hn⟩⟩

/-- Composition: the first machine, a transfer linear in the middle code, the second machine. -/
theorem CW.comp (h1 : CW ea eb f T1) (h2 : CW eb ec g T2) :
    CW ea ec (fun a => g (f a)) (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) := by
  classical
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  have key : ∀ a, ∃ n, n ≤ T1 a + (2 * (eb (f a)).length + 2) + T2 (f a) ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (Machines.comp c1.tm c2.tm φ d)
            (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (Machines.comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    obtain ⟨r1⟩ := hc1 a
    obtain ⟨r2⟩ := hc2 (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2' : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, -, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2'
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map]
    omega
  exact ⟨⟨Machines.comp c1.tm c2.tm φ d, c1.inputAlphabet, c2.outputAlphabet⟩, fun a =>
    ⟨⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
      (Classical.choose_spec (key a)).1⟩⟩⟩

/-- A letter-by-letter partial map, in `2 |input| + 2` steps. -/
theorem CW.filterMap [Fintype αΓ] (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) : CW ea eb f (fun a => 2 * (ea a).length + 2) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : d = none → ∀ x, φ x = none := by
    intro hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  refine CW.of_tm (fm φ d) ea eb f _ (fun a => ⟨_, ?_, by rw [h a]; exact fm_run φ d hd (ea a)⟩)
  omega
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_20

/-- Two letter-by-letter partial maps, one output after the other, in `4 |input| + 4` steps. -/
theorem CW.twoPass [Fintype αΓ] (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    CW ea eb f (fun a => 4 * (ea a).length + 4) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  refine CW.of_tm (tp φ₁ φ₂ d) ea eb f _
    (fun a => ⟨_, ?_, by rw [h a]; exact tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)⟩)
  omega

/-- A finite-state transducer writing up to two letters per step, in `2 |input| + 3` steps. -/
theorem CW.fst2 {Q : Type} [Fintype αΓ] [Fintype Q] (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    CW ea eb f (fun a => 2 * (ea a).length + 3) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  refine CW.of_tm (trM δ fin q₀ d) ea eb f _
    (fun a => ⟨_, ?_, by rw [h a]; exact trM_run δ fin q₀ d hd (ea a)⟩)
  omega

end

/-- Acting on the first component of a pair, the second carried along. -/
theorem CW.first {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T : α → ℕ} (ew : γ → List Bool) (h : CW ea eb f T) :
    CW (fun q : α × γ => encodePair (ea q.1, ew q.2))
      (fun r : β × γ => encodePair (eb r.1, ew r.2)) (fun q => (f q.1, q.2))
      (fun q => T q.1 + 2 * (ea q.1).length + 2 * (ew q.2).length +
        2 * (eb (f q.1)).length + 5) := by
  obtain ⟨c, hc⟩ := h
  refine CW.of_tm (firstM c.tm c.inputAlphabet.invFun c.outputAlphabet) _ _ _ _ (fun q => ?_)
  obtain ⟨r⟩ := hc q.1
  obtain ⟨n, hn, hr⟩ := first_run c.inputAlphabet.invFun c.outputAlphabet (ea q.1) (ew q.2)
    (List.map c.outputAlphabet.invFun (eb (f q.1))) r.steps r.evals_in_steps
  have hmap : (List.map c.outputAlphabet.invFun (eb (f q.1))).map c.outputAlphabet = eb (f q.1) := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (eb (f q.1))]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  rw [hmap] at hr
  refine ⟨n, ?_, hr⟩
  have := r.steps_le_m
  simp only [List.length_map] at hn
  omega

/-! ## Two deciders on one input -/

theorem fm_inl_some {A B : Type} (l : List A) :
    l.filterMap (fun b => some (Sum.inl (β := B) b)) = l.map Sum.inl := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem wm__gh_jkivilin_a74bf933_20 : True := trivial

theorem fm_inr_some {A B : Type} (l : List B) :
    l.filterMap (fun b => some (Sum.inr (α := A) b)) = l.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Duplicating the input. -/
theorem cw_dup {α : Type} (ea : α → List Bool) :
    CW ea (fun p : α × α => encodePair (ea p.1, ea p.2)) (fun a => (a, a))
      (fun a => 4 * (ea a).length + 4) :=
  CW.twoPass (fun b => some (Sum.inl b)) (fun b => some (Sum.inr b))
    (fun a => by simp [encodePair, fm_inl_some, fm_inr_some])

/-- Swapping the components of a pair. -/
theorem cw_swap {β γ : Type} (eb : β → List Bool) (ew : γ → List Bool) :
    CW (fun p : β × γ => encodePair (eb p.1, ew p.2))
      (fun p : γ × β => encodePair (ew p.1, eb p.2)) (fun p => (p.2, p.1))
      (fun p => 4 * ((eb p.1).length + (ew p.2).length) + 4) := by
  have h := CW.twoPass (ea := fun p : β × γ => encodePair (eb p.1, ew p.2))
    (eb := fun p : γ × β => encodePair (ew p.1, eb p.2)) (f := fun p => (p.2, p.1))
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s)
    (fun p => by
      simp only [encodePair, List.filterMap_append, List.filterMap_map]
      have e1 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun _ => none) (fun b => some (Sum.inl (β := Bool) b)) s) ∘ Sum.inl) = [] := by
        intro l; induction l <;> simp_all
      have e2 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun _ => none) (fun b => some (Sum.inl (β := Bool) b)) s) ∘ Sum.inr) =
          l.map Sum.inl := by
        intro l; induction l <;> simp_all
      have e3 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun b => some (Sum.inr (α := Bool) b)) (fun _ => none) s) ∘ Sum.inl) =
          l.map Sum.inr := by
        intro l; induction l <;> simp_all
      have e4 : ∀ l : List Bool, l.filterMap ((fun s : Bool ⊕ Bool =>
          Sum.elim (fun b => some (Sum.inr (α := Bool) b)) (fun _ => none) s) ∘ Sum.inr) = [] := by
        intro l; induction l <;> simp_all
      rw [e1, e2, e3, e4]
      simp)
  exact h.mono (fun p => by simp [encodePair])

/-- Combining two answer bits. -/
theorem cw_combine (op : Bool → Bool → Bool) :
    CW (fun p : Bool × Bool => encodePair (Computability.encodeBool p.1, Computability.encodeBool p.2))
      Computability.encodeBool (fun p => op p.2 p.1) (fun _ => 7) := by
  have h := CW.fst2 (ea := fun p : Bool × Bool =>
      encodePair (Computability.encodeBool p.1, Computability.encodeBool p.2))
    (eb := Computability.encodeBool) (f := fun p => op p.2 p.1) (Q := Option Bool)
    (fun q s => match s with
      | Sum.inl b => (some b, none, none)
      | Sum.inr b => (q, some (op b (q.getD false)), none))
    (fun _ => none) none
    (fun p => by
      obtain ⟨a, b⟩ := p
      rfl)
  exact h.mono (fun p => by simp [encodePair, Computability.encodeBool])

/-- **Two deciders on the same input, any Boolean combination of the answers.** -/
theorem cw_par {α : Type} {ea : α → List Bool} {f1 f2 : α → Bool} {T1 T2 : α → ℕ}
    (h1 : CW ea Computability.encodeBool f1 T1) (h2 : CW ea Computability.encodeBool f2 T2)
    (op : Bool → Bool → Bool) :
    CW ea Computability.encodeBool (fun a => op (f1 a) (f2 a))
      (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  have h := ((((cw_dup ea).comp (h1.first ea)).comp (cw_swap Computability.encodeBool ea)).comp
    (h2.first Computability.encodeBool)).comp (cw_combine op)
  refine h.mono (fun a => ?_)
  simp [encodePair, Computability.encodeBool]
  omega

/-! ## The house notions -/

theorem dec_iff {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) :
    DecidableWithin ea S T ↔ ∃ fb : α → Bool, (∀ a, a ∈ S ↔ fb a = true) ∧
      CW ea Computability.encodeBool fb T := by
  constructor
  · rintro ⟨fb, c, h1, h2⟩
    exact ⟨fb, h1, c, h2⟩
  · rintro ⟨fb, h1, c, h2⟩
    exact ⟨fb, c, h1, h2⟩

/-- Composition for `ComputableWithin`. -/
theorem within_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (f : α → β) (g : β → γ) (T1 : α → ℕ) (T2 : β → ℕ)
    (h1 : ComputableWithin ea eb f T1) (h2 : ComputableWithin eb ec g T2) :
    ComputableWithin ea ec (fun a => g (f a))
      (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) :=
  CW.comp h1 h2

/-- A computation followed by a decision. -/
theorem within_dec {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (S : Set β) (T1 : α → ℕ) (T2 : β → ℕ) (h1 : ComputableWithin ea eb f T1)
    (h2 : DecidableWithin eb S T2) :
    DecidableWithin ea {a | f a ∈ S}
      (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) := by
  obtain ⟨fb, hfb, hc⟩ := (dec_iff eb S T2).mp h2
  exact (dec_iff ea _ _).mpr ⟨fun a => fb (f a), fun a => hfb (f a), CW.comp h1 hc⟩

theorem within_mono {α : Type} (ea : α → List Bool) (S : Set α) (T T' : α → ℕ)
    (h : DecidableWithin ea S T) (hT : ∀ a, T a ≤ T' a) : DecidableWithin ea S T' := by
  obtain ⟨fb, hfb, hc⟩ := (dec_iff ea S T).mp h
  exact (dec_iff ea S T').mpr ⟨fb, hfb, hc.mono hT⟩

/-- Intersection, with the two times added and a linear overhead. -/
theorem within_inter {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : DecidableWithin ea S1 T1) (h2 : DecidableWithin ea S2 T2) :
    DecidableWithin ea (S1 ∩ S2) (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  obtain ⟨f1, hf1, c1⟩ := (dec_iff ea S1 T1).mp h1
  obtain ⟨f2, hf2, c2⟩ := (dec_iff ea S2 T2).mp h2
  refine (dec_iff ea _ _).mpr ⟨fun a => f1 a && f2 a, fun a => ?_, cw_par c1 c2 (· && ·)⟩
  simp [Set.mem_inter_iff, hf1 a, hf2 a]

/-- Union. -/
theorem within_union {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : DecidableWithin ea S1 T1) (h2 : DecidableWithin ea S2 T2) :
    DecidableWithin ea (S1 ∪ S2) (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  obtain ⟨f1, hf1, c1⟩ := (dec_iff ea S1 T1).mp h1
  obtain ⟨f2, hf2, c2⟩ := (dec_iff ea S2 T2).mp h2
  refine (dec_iff ea _ _).mpr ⟨fun a => f1 a || f2 a, fun a => ?_, cw_par c1 c2 (· || ·)⟩
  simp [Set.mem_union, hf1 a, hf2 a]

/-- Any Boolean combination of two decided sets. -/
theorem within_bool {α : Type} (ea : α → List Bool) (S1 S2 : Set α) (T1 T2 : α → ℕ)
    (h1 : DecidableWithin ea S1 T1) (h2 : DecidableWithin ea S2 T2) (P : Prop → Prop → Prop)
    (op : Bool → Bool → Bool) (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    DecidableWithin ea {a | P (a ∈ S1) (a ∈ S2)}
      (fun a => T1 a + T2 a + 22 * (ea a).length + 51) := by
  obtain ⟨f1, hf1, c1⟩ := (dec_iff ea S1 T1).mp h1
  obtain ⟨f2, hf2, c2⟩ := (dec_iff ea S2 T2).mp h2
  refine (dec_iff ea _ _).mpr ⟨fun a => op (f1 a) (f2 a), fun a => ?_, cw_par c1 c2 op⟩
  show P (a ∈ S1) (a ∈ S2) ↔ _
  rw [← hop, propext (hf1 a), propext (hf2 a)]

/-- Complement, eight steps more. -/
theorem within_compl {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ)
    (h : DecidableWithin ea S T) : DecidableWithin ea Sᶜ (fun a => T a + 8) := by
  obtain ⟨f, hf, c⟩ := (dec_iff ea S T).mp h
  have hn : CW Computability.encodeBool Computability.encodeBool (fun b : Bool => !b)
      (fun b => 2 * (Computability.encodeBool b).length + 2) :=
    CW.filterMap (fun b => some (!b)) (fun b => rfl)
  refine (dec_iff ea _ _).mpr ⟨fun a => !f a, fun a => ?_, (c.comp hn).mono (fun a => ?_)⟩
  · simp [hf a]
  · simp [Computability.encodeBool]

/-! ## Bridges to the length-based notions of `Defs.Base` -/

/-- Polynomial time is a per-input bound that is a polynomial of the code length. -/
theorem cw_poly_iff {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    (∃ p : Polynomial ℕ, CW ea eb f (fun a => p.eval (ea a).length)) ↔
      ComputableInPolyTime ea eb f := by
  constructor
  · rintro ⟨p, c, hc⟩
    exact ⟨⟨c, p, fun a => Classical.choice (hc a)⟩⟩
  · rintro ⟨c⟩
    exact ⟨c.time, ⟨c.tm, c.inputAlphabet, c.outputAlphabet⟩, fun a => ⟨c.outputsFun a⟩⟩

/-- A time bound in the code length is a per-input bound. -/
theorem cw_time_iff {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)
    (t : ℕ → ℕ) : CW ea eb f (fun a => t (ea a).length) ↔ ComputableInTime ea eb f t := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨c, t, fun a => Classical.choice (hc a)⟩, fun _ => le_rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨c.tm, c.inputAlphabet, c.outputAlphabet⟩, fun a =>
      ⟨⟨⟨(c.outputsFun a).steps, (c.outputsFun a).evals_in_steps⟩,
        (c.outputsFun a).steps_le_m.trans (hc _)⟩⟩⟩

/-- `DecidableWithin` with a polynomial of the code length is `DecidableInPolyTime`. -/
theorem decWithin_poly_iff {α : Type} (ea : α → List Bool) (S : Set α) :
    (∃ p : Polynomial ℕ, DecidableWithin ea S (fun a => p.eval (ea a).length)) ↔
      DecidableInPolyTime ea S := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨f, hf, c⟩ := (dec_iff ea S _).mp h
    exact ⟨f, hf, (cw_poly_iff ea _ f).mp ⟨p, c⟩⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨p, c⟩ := (cw_poly_iff ea _ f).mpr h
    exact ⟨p, (dec_iff ea S _).mpr ⟨f, hf, c⟩⟩

/-- `DecidableWithin` with a function of the code length is `DecidableInTime`. -/
theorem decWithin_time_iff {α : Type} (ea : α → List Bool) (S : Set α) (t : ℕ → ℕ) :
    DecidableWithin ea S (fun a => t (ea a).length) ↔ DecidableInTime ea S t := by
  constructor
  · intro h
    obtain ⟨f, hf, c⟩ := (dec_iff ea S _).mp h
    exact ⟨f, hf, (cw_time_iff ea _ f t).mp c⟩
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_21
  · rintro ⟨f, hf, h⟩
    exact (dec_iff ea S _).mpr ⟨f, hf, (cw_time_iff ea _ f t).mpr h⟩

end SP271


-- ===== module Closure =====

/-!
# Boolean closure for the polynomial-time notions of `Defs.Base`

For sets over any type with a binary encoding (through the per-input forms), and for relations on pairs of
strings in the two-letter encoding `encodePair` (through the string algebra `PT`).
-/

namespace SP271

open PEqualNP.Library SP271.Machines PEqualNP.CircuitLowerBounds

/-! ## Sets with a binary encoding -/

theorem dipt_bool {α : Type} (ea : α → List Bool) (S1 S2 : Set α)
    (h1 : DecidableInPolyTime ea S1) (h2 : DecidableInPolyTime ea S2) (P : Prop → Prop → Prop)
    (op : Bool → Bool → Bool) (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    DecidableInPolyTime ea {a | P (a ∈ S1) (a ∈ S2)} := by
  obtain ⟨p1, w1⟩ := (decWithin_poly_iff ea S1).mpr h1
  obtain ⟨p2, w2⟩ := (decWithin_poly_iff ea S2).mpr h2
  refine (decWithin_poly_iff ea _).mp
    ⟨p1 + p2 + Polynomial.C 22 * Polynomial.X + Polynomial.C 51, ?_⟩
  refine within_mono ea _ _ _ (within_bool ea S1 S2 _ _ w1 w2 P op hop) (fun a => ?_)
  simp

private theorem wm__gh_jkivilin_a74bf933_21 : True := trivial

theorem dipt_inter {α : Type} (ea : α → List Bool) (S1 S2 : Set α)
    (h1 : DecidableInPolyTime ea S1) (h2 : DecidableInPolyTime ea S2) :
    DecidableInPolyTime ea (S1 ∩ S2) :=
  dipt_bool ea S1 S2 h1 h2 (fun p q => p ∧ q) (· && ·) (fun a b => by simp)

theorem dipt_union {α : Type} (ea : α → List Bool) (S1 S2 : Set α)
    (h1 : DecidableInPolyTime ea S1) (h2 : DecidableInPolyTime ea S2) :
    DecidableInPolyTime ea (S1 ∪ S2) :=
  dipt_bool ea S1 S2 h1 h2 (fun p q => p ∨ q) (· || ·) (fun a b => by simp)

theorem dipt_compl {α : Type} (ea : α → List Bool) (S : Set α)
    (h : DecidableInPolyTime ea S) : DecidableInPolyTime ea Sᶜ := by
  obtain ⟨p, w⟩ := (decWithin_poly_iff ea S).mpr h
  refine (decWithin_poly_iff ea _).mp ⟨p + Polynomial.C 8, ?_⟩
  refine within_mono ea _ _ _ (within_compl ea S _ w) (fun a => ?_)
  simp

/-- P is closed under intersection, union and complement. -/
theorem P_inter {L1 L2 : Language Bool} (h1 : L1 ∈ P) (h2 : L2 ∈ P) : L1 ⊓ L2 ∈ P :=
  dipt_inter (fun x : List Bool => x) L1 L2 h1 h2

theorem P_union {L1 L2 : Language Bool} (h1 : L1 ∈ P) (h2 : L2 ∈ P) : L1 + L2 ∈ P :=
  dipt_union (fun x : List Bool => x) L1 L2 h1 h2

theorem P_compl {L : Language Bool} (h : L ∈ P) : Lᶜ ∈ P :=
  dipt_compl (fun x : List Bool => x) L h

/-! ## Relations on pairs of strings -/

/-- A pair decider read on the string code. -/
theorem PT.of_pair_dec {fR : List Bool × List Bool → Bool}
    (h : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    PT (fun z => [fR (fstS z, sndS z)]) :=
  PT.of_pair (H := fun p => [fR p]) (cpt_of_bool h)

/-- A one-bit string function gives a pair decider. -/
theorem pair_dec_of_PT {b : List Bool → Bool} (h : PT (fun z => [b z])) :
    DecidableInPolyTime encodePair {p : List Bool × List Bool | b (pr p.1 p.2) = true} := by
  refine ⟨fun p => b (pr p.1 p.2), fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := cpt_comp cpt_mkpair h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

/-- A one-bit string function gives a language in P. -/
theorem P_of_PT {b : List Bool → Bool} (h : PT (fun z => [b z])) :
    ({x : List Bool | b x = true} : Language Bool) ∈ P := by
  refine ⟨b, fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

theorem dipt_pair_bool (R1 R2 : Set (List Bool × List Bool))
    (h1 : DecidableInPolyTime encodePair R1) (h2 : DecidableInPolyTime encodePair R2)
    (P : Prop → Prop → Prop) (op : Bool → Bool → Bool)
    (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    DecidableInPolyTime encodePair {p | P (p ∈ R1) (p ∈ R2)} := by
  obtain ⟨f1, hf1, c1⟩ := h1
  obtain ⟨f2, hf2, c2⟩ := h2
  have hb : PT (fun z => [op (f1 (fstS z, sndS z)) (f2 (fstS z, sndS z))]) := by
    have hand : ∀ o : Bool → Bool → Bool, PT (fun z =>
        if f1 (fstS z, sndS z) = true then [o true (f2 (fstS z, sndS z))]
        else [o false (f2 (fstS z, sndS z))]) := fun o =>
      PT.ite (PT.of_pair_dec c1)
        ((PT.map (fun x => o true x)).comp (PT.of_pair_dec c2))
        ((PT.map (fun x => o false x)).comp (PT.of_pair_dec c2))
    refine (hand op).congr (fun z => ?_)
    cases f1 (fstS z, sndS z) <;> simp
  obtain ⟨f, hf, c⟩ := pair_dec_of_PT hb
  refine ⟨f, fun p => ?_, c⟩
  rw [← hf p]
  show P (p ∈ R1) (p ∈ R2) ↔ _
  rw [propext (hf1 p), propext (hf2 p), hop]
  simp

theorem dipt_pair_inter (R1 R2 : Set (List Bool × List Bool))
    (h1 : DecidableInPolyTime encodePair R1) (h2 : DecidableInPolyTime encodePair R2) :
    DecidableInPolyTime encodePair (R1 ∩ R2) :=
  dipt_pair_bool R1 R2 h1 h2 (fun p q => p ∧ q) (· && ·) (fun a b => by simp)

theorem dipt_pair_union (R1 R2 : Set (List Bool × List Bool))
    (h1 : DecidableInPolyTime encodePair R1) (h2 : DecidableInPolyTime encodePair R2) :
    DecidableInPolyTime encodePair (R1 ∪ R2) :=
  dipt_pair_bool R1 R2 h1 h2 (fun p q => p ∨ q) (· || ·) (fun a b => by simp)

theorem dipt_pair_compl (R : Set (List Bool × List Bool))
    (h : DecidableInPolyTime encodePair R) : DecidableInPolyTime encodePair Rᶜ := by
  have := dipt_pair_bool R R h h (fun p _ => ¬ p) (fun a _ => !a) (fun a b => by simp)
  exact this

end SP271


-- ===== module FPT =====

/-!
# Fixed-parameter tractability over the house notions

An instance is a pair `(x, k)` of a string and a parameter, coded as `encodeNat k ++ x`. `FPTset` is the class of
sets decided by one machine within `f k * (|x| ^ c + 1)` steps for some `f` and `c`.
Closure under intersection, union and complement; polynomial time is FPT; closure under parameterized
reductions; and the bound may be given in the more convenient form `A k * (|x| + 1) ^ e`.
-/

namespace SP271

open PEqualNP.Library PEqualNP.CircuitLowerBounds

/-- The code of an instance. -/
def encFPT (p : List Bool × ℕ) : List Bool := encodeNat p.2 ++ p.1

/-- The fixed-parameter tractable sets. -/
def FPTset : Set (Set (List Bool × ℕ)) :=
  {Q | ∃ (f : ℕ → ℕ) (c : ℕ), DecidableWithin encFPT Q (fun p => f p.2 * (p.1.length ^ c + 1))}

theorem encFPT_length (p : List Bool × ℕ) :
    (encFPT p).length = 2 * (Nat.bits p.2).length + 1 + p.1.length := by
  have : encFPT p = pr (Nat.bits p.2) p.1 := by simp [encFPT, encodeNat, pr]
  rw [this, pr_length]

theorem bits_length_le (k : ℕ) : (Nat.bits k).length ≤ k := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem succ_pow_le (n e : ℕ) : (n + 1) ^ e ≤ 2 ^ e * (n ^ e + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    exact Nat.one_le_two_pow.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · calc (n + 1) ^ e ≤ (2 * n) ^ e := Nat.pow_le_pow_left (by omega) e
      _ = 2 ^ e * n ^ e := mul_pow 2 n e
      _ ≤ 2 ^ e * (n ^ e + 1) := Nat.mul_le_mul_left _ (by omega)

theorem pow_succ_le (n d : ℕ) : n ^ d + 1 ≤ 2 * (n + 1) ^ d := by
  have h1 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  omega

theorem succ_pow_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : (n + 1) ^ a ≤ (n + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- **(d)** A decider within `A k * (|x| + 1) ^ e` steps puts the set in `FPTset`. -/
theorem fpt_of_bound {Q : Set (List Bool × ℕ)} {T : List Bool × ℕ → ℕ} (A : ℕ → ℕ) (e : ℕ)
    (h : DecidableWithin encFPT Q T) (hT : ∀ p, T p ≤ A p.2 * (p.1.length + 1) ^ e) :
    Q ∈ FPTset := by
  refine ⟨fun k => A k * 2 ^ e, e, within_mono encFPT Q T _ h (fun p => ?_)⟩
  calc T p ≤ A p.2 * (p.1.length + 1) ^ e := hT p
    _ ≤ A p.2 * (2 ^ e * (p.1.length ^ e + 1)) := Nat.mul_le_mul_left _ (succ_pow_le _ _)
    _ = A p.2 * 2 ^ e * (p.1.length ^ e + 1) := by ring

/-- **(d)** The definition, as a rule: a decider within `f k * (|x| ^ c + 1)` steps, up to an inequality. -/
theorem fpt_of_le {Q : Set (List Bool × ℕ)} {T : List Bool × ℕ → ℕ} (f : ℕ → ℕ) (c : ℕ)
    (h : DecidableWithin encFPT Q T) (hT : ∀ p, T p ≤ f p.2 * (p.1.length ^ c + 1)) :
    Q ∈ FPTset :=
  ⟨f, c, within_mono encFPT Q T _ h hT⟩

theorem fpt_bound {f : ℕ → ℕ} {c : ℕ} (p : List Bool × ℕ) (E : ℕ) (hE : c ≤ E) :
    f p.2 * (p.1.length ^ c + 1) ≤ 2 * (f p.2 * (p.1.length + 1) ^ E) := by
  calc f p.2 * (p.1.length ^ c + 1) ≤ f p.2 * (2 * (p.1.length + 1) ^ E) :=
        Nat.mul_le_mul_left _ ((pow_succ_le _ _).trans
          (Nat.mul_le_mul_left _ (succ_pow_mono _ hE)))
    _ = 2 * (f p.2 * (p.1.length + 1) ^ E) := by ring

theorem fpt_bool_aux {Q1 Q2 : Set (List Bool × ℕ)} (h1 : Q1 ∈ FPTset) (h2 : Q2 ∈ FPTset)
    (P : Prop → Prop → Prop) (op : Bool → Bool → Bool)
    (hop : ∀ a b : Bool, P (a = true) (b = true) ↔ op a b = true) :
    {p | P (p ∈ Q1) (p ∈ Q2)} ∈ FPTset := by
  obtain ⟨f1, c1, w1⟩ := h1
  obtain ⟨f2, c2, w2⟩ := h2
  refine fpt_of_bound (fun k => 2 * f1 k + 2 * f2 k + 44 * (Nat.bits k).length + 95) (c1 + c2 + 1)
    (within_bool encFPT Q1 Q2 _ _ w1 w2 P op hop) (fun p => ?_)
  have a1 := fpt_bound (f := f1) (c := c1) p (c1 + c2 + 1) (by omega)
  have a2 := fpt_bound (f := f2) (c := c2) p (c1 + c2 + 1) (by omega)
  have hX1 : 1 ≤ (p.1.length + 1) ^ (c1 + c2 + 1) := Nat.one_le_pow _ _ (by omega)
  have hXn : p.1.length + 1 ≤ (p.1.length + 1) ^ (c1 + c2 + 1) := by
    calc p.1.length + 1 = (p.1.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := succ_pow_mono _ (by omega)
  have hs : (Nat.bits p.2).length ≤ (Nat.bits p.2).length * (p.1.length + 1) ^ (c1 + c2 + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * f1 p.2 + 2 * f2 p.2 + 44 * (Nat.bits p.2).length + 95) *
      (p.1.length + 1) ^ (c1 + c2 + 1) =
      2 * (f1 p.2 * (p.1.length + 1) ^ (c1 + c2 + 1)) +
      2 * (f2 p.2 * (p.1.length + 1) ^ (c1 + c2 + 1)) +
      44 * ((Nat.bits p.2).length * (p.1.length + 1) ^ (c1 + c2 + 1)) +
      95 * (p.1.length + 1) ^ (c1 + c2 + 1) := by ring
  rw [e, encFPT_length]
  omega

/-- **(a)** Closure under intersection. -/
theorem fpt_inter {Q1 Q2 : Set (List Bool × ℕ)} (h1 : Q1 ∈ FPTset) (h2 : Q2 ∈ FPTset) :
    Q1 ∩ Q2 ∈ FPTset :=
  fpt_bool_aux h1 h2 (fun a b => a ∧ b) (· && ·) (fun a b => by simp)

/-- **(a)** Closure under union. -/
theorem fpt_union {Q1 Q2 : Set (List Bool × ℕ)} (h1 : Q1 ∈ FPTset) (h2 : Q2 ∈ FPTset) :
    Q1 ∪ Q2 ∈ FPTset :=
  fpt_bool_aux h1 h2 (fun a b => a ∨ b) (· || ·) (fun a b => by simp)

/-- **(a)** Closure under complement. -/
theorem fpt_compl {Q : Set (List Bool × ℕ)} (h : Q ∈ FPTset) : Qᶜ ∈ FPTset := by
  obtain ⟨f, c, w⟩ := h
  refine fpt_of_le (fun k => f k + 8) c (within_compl encFPT Q _ w) (fun p => ?_)
  have : 8 ≤ 8 * (p.1.length ^ c + 1) := by omega
  rw [Nat.add_mul]
  omega

/-- A polynomial is bounded by a constant times a power of the successor. -/
theorem poly_bound (q : Polynomial ℕ) :
    ∀ m : ℕ, q.eval m ≤ (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) * (m + 1) ^ q.natDegree := by
  intro m
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  have hi' : i ≤ q.natDegree := by
    have := Finset.mem_range.mp hi
    omega
  exact (Nat.pow_le_pow_left (by omega) i).trans (succ_pow_mono m hi')

/-- **(b)** Polynomial time in the length of the code is fixed-parameter tractable. -/
theorem fpt_of_polyTime {Q : Set (List Bool × ℕ)} (h : DecidableInPolyTime encFPT Q) :
    Q ∈ FPTset := by
  obtain ⟨q, w⟩ := (decWithin_poly_iff encFPT Q).mpr h
  refine fpt_of_bound (fun k => (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) *
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_22
    (2 * (Nat.bits k).length + 2) ^ q.natDegree) q.natDegree w (fun p => ?_)
  have h1 := poly_bound q (encFPT p).length
  have h2 : (encFPT p).length + 1 ≤ (2 * (Nat.bits p.2).length + 2) * (p.1.length + 1) := by
    rw [encFPT_length]
    nlinarith [Nat.zero_le ((Nat.bits p.2).length * p.1.length)]
  calc q.eval (encFPT p).length
      ≤ (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) *
          ((encFPT p).length + 1) ^ q.natDegree := h1
    _ ≤ (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) *
          ((2 * (Nat.bits p.2).length + 2) * (p.1.length + 1)) ^ q.natDegree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = _ := by rw [mul_pow]; ring

/-- **(c)** Closure under parameterized reductions. The map `g` sends `(x, k)` to `(x', k')` with
`k' ≤ h k` and `|x'| ≤ h k * (|x| ^ d + 1)`, and is computed within `h k * (|x| ^ d + 1)` steps. -/
theorem fpt_reduction {Q' : Set (List Bool × ℕ)} (hQ' : Q' ∈ FPTset)
    (g : List Bool × ℕ → List Bool × ℕ) (h : ℕ → ℕ) (d : ℕ) (Tg : List Bool × ℕ → ℕ)
    (hg : ComputableWithin encFPT encFPT g Tg)
    (hT : ∀ p, Tg p ≤ h p.2 * (p.1.length ^ d + 1))
    (hk : ∀ p, (g p).2 ≤ h p.2)
    (hx : ∀ p, (g p).1.length ≤ h p.2 * (p.1.length ^ d + 1)) :
    {p | g p ∈ Q'} ∈ FPTset := by
  obtain ⟨f', c', w'⟩ := hQ'
  have hdec := within_dec encFPT encFPT g Q' Tg _ hg w'
  refine fpt_of_bound (fun k => 2 * h k + 2 * (4 * h k + 1) + 2 +
    2 * ((∑ j ∈ Finset.range (h k + 1), f' j) * (2 * h k + 1) ^ c')) (d + d * c') hdec (fun p => ?_)
  set n := p.1.length with hn
  set X := (n + 1) ^ (d + d * c') with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hXd : (n + 1) ^ d ≤ X := succ_pow_mono n (by omega)
  have hXdc : (n + 1) ^ (d * c') ≤ X := succ_pow_mono n (by omega)
  have b0 : n ^ d + 1 ≤ 2 * X := (pow_succ_le n d).trans (Nat.mul_le_mul_left _ hXd)
  -- the map
  have t1 : Tg p ≤ 2 * (h p.2 * X) := by
    calc Tg p ≤ h p.2 * (n ^ d + 1) := hT p
      _ ≤ h p.2 * (2 * X) := Nat.mul_le_mul_left _ b0
      _ = 2 * (h p.2 * X) := by ring
  -- the length of the image
  have x1 : (g p).1.length ≤ 2 * (h p.2 * (n + 1) ^ d) := by
    calc (g p).1.length ≤ h p.2 * (n ^ d + 1) := hx p
      _ ≤ h p.2 * (2 * (n + 1) ^ d) := Nat.mul_le_mul_left _ (pow_succ_le n d)
      _ = 2 * (h p.2 * (n + 1) ^ d) := by ring
  have hd1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have x2 : (g p).1.length + 1 ≤ (2 * h p.2 + 1) * (n + 1) ^ d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hhX : h p.2 * (n + 1) ^ d ≤ h p.2 * X := Nat.mul_le_mul_left _ hXd
  have t2 : 2 * (encFPT (g p)).length + 2 ≤ 2 * ((4 * h p.2 + 1) * X) + 2 * X := by
    rw [encFPT_length]
    have s1 := (bits_length_le (g p).2).trans (hk p)
    have s2 : h p.2 ≤ h p.2 * X := Nat.le_mul_of_pos_right _ (by omega)
    have e : (4 * h p.2 + 1) * X = 4 * (h p.2 * X) + X := by ring
    rw [e]
    omega
  -- the decision
  have f1 : f' (g p).2 ≤ ∑ j ∈ Finset.range (h p.2 + 1), f' j :=
    Finset.single_le_sum (f := f') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk p)))
  have x3 : (g p).1.length ^ c' + 1 ≤ 2 * ((2 * h p.2 + 1) ^ c' * X) := by
    calc (g p).1.length ^ c' + 1 ≤ 2 * ((g p).1.length + 1) ^ c' := pow_succ_le _ _
      _ ≤ 2 * ((2 * h p.2 + 1) * (n + 1) ^ d) ^ c' :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x2 _)
      _ = 2 * ((2 * h p.2 + 1) ^ c' * (n + 1) ^ (d * c')) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 * ((2 * h p.2 + 1) ^ c' * X) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXdc)
  have t3 : f' (g p).2 * ((g p).1.length ^ c' + 1) ≤
      2 * ((∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * h p.2 + 1) ^ c') * X := by
    calc f' (g p).2 * ((g p).1.length ^ c' + 1)
        ≤ (∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * ((2 * h p.2 + 1) ^ c' * X)) :=
          Nat.mul_le_mul f1 x3
      _ = _ := by ring
  have e : (2 * h p.2 + 2 * (4 * h p.2 + 1) + 2 +
      2 * ((∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * h p.2 + 1) ^ c')) * X =
      2 * (h p.2 * X) + 2 * ((4 * h p.2 + 1) * X) + 2 * X +
      2 * ((∑ j ∈ Finset.range (h p.2 + 1), f' j) * (2 * h p.2 + 1) ^ c') * X := by ring
  show Tg p + (2 * (encFPT (g p)).length + 2) + f' (g p).2 * ((g p).1.length ^ c' + 1) ≤ _
  rw [e]
  omega

end SP271


-- ===== module OracleTranslate =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Helpers/OracleTranslate.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-!
# Translating a machine to other stack indices, alphabets, labels and states

Helper module (proofs only, no statement may use it). Given an equivalence of stack indices
`eK`, a map of labels `eΛ`, an equivalence of internal states `eσ`, a map `π` of all stack
symbols into one alphabet `G`, and partial inverses `ι k : G → Option (Γ k)` of `π` on a set
`T` of symbols, `tr` rewrites a statement over the new types. As long as every symbol on the
stacks lies in `T` and every symbol the statement pushes lies in `T`, the translated statement
does exactly what the original does, read through `mapC` (`stepAux_tr`).
-/

open Turing

namespace SP271.Enum

set_option linter.unusedSectionVars false

section tr

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
  {K' : Type} [DecidableEq K'] {G Λ' σ' : Type}
  (eK : K ≃ K') (eΛ : Λ → Λ') (eσ : σ ≃ σ') (π : (Σ k, Γ k) → G) (ι : ∀ k, G → Option (Γ k))

/-- The translated statement. -/
def tr : TM2.Stmt Γ Λ σ → TM2.Stmt (fun _ : K' => G) Λ' σ'
  | .push k f q => .push (eK k) (fun v => π ⟨k, f (eσ.symm v)⟩) (tr q)
  | .peek k f q => .peek (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .pop k f q => .pop (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .load a q => .load (fun v => eσ (a (eσ.symm v))) (tr q)
  | .branch f q₁ q₂ => .branch (fun v => f (eσ.symm v)) (tr q₁) (tr q₂)
  | .goto f => .goto (fun v => eΛ (f (eσ.symm v)))
  | .halt => .halt

/-- The translated stacks. -/
def mapS (S : ∀ k, List (Γ k)) : K' → List G :=
  fun k' => (S (eK.symm k')).map (fun s => π ⟨eK.symm k', s⟩)

/-- The translated configuration. -/
def mapC (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (fun _ : K' => G) Λ' σ' :=
  ⟨c.l.map eΛ, eσ c.var, mapS eK π c.stk⟩

/-- The symbols a statement may push. -/
def pushSet : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushSet q
  | .peek _ _ q => pushSet q
  | .pop _ _ q => pushSet q
  | .load _ q => pushSet q
  | .branch _ q₁ q₂ => pushSet q₁ ∪ pushSet q₂
  | .goto _ => ∅
  | .halt => ∅

private theorem wm__gh_jkivilin_a74bf933_22 : True := trivial

theorem pushSet_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSet q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- Every symbol on the stacks lies in `T`. -/
def Good (T : Set (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k, ∀ s ∈ S k, (⟨k, s⟩ : Σ k, Γ k) ∈ T

theorem mapS_apply (S : ∀ k, List (Γ k)) (k : K) :
    mapS eK π S (eK k) = (S k).map (fun s => π ⟨k, s⟩) := by
  unfold mapS
  rw [Equiv.symm_apply_apply]

theorem mapS_update (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    mapS eK π (Function.update S k l) =
      Function.update (mapS eK π S) (eK k) (l.map (fun s => π ⟨k, s⟩)) := by
  funext k'
  obtain ⟨j, rfl⟩ := eK.surjective k'
  rw [mapS_apply]
  by_cases h : j = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (eK.injective.ne h), mapS_apply]

theorem mapS_empty : mapS eK π (fun _ => ([] : List (Γ _))) = fun _ => [] := rfl

variable {π ι} (T : Set (Σ k, Γ k))

theorem good_update {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) (l : List (Γ k))
    (hl : ∀ s ∈ l, (⟨k, s⟩ : Σ k, Γ k) ∈ T) : Good T (Function.update S k l) := by
  intro j s hs
  by_cases h : j = k
  · subst h; rw [Function.update_self] at hs; exact hl s hs
  · rw [Function.update_of_ne h] at hs; exact hS j s hs

theorem head_bind (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) :
    ((mapS eK π S (eK k)).head?).bind (ι k) = (S k).head? := by
  rw [mapS_apply]
  have hk := hS k
  cases h : S k with
  | nil => rfl
  | cons s r =>
    rw [h] at hk
    simp only [List.map_cons, List.head?_cons, Option.bind_some]
    exact hι k s (hk s (by simp))

theorem stepAux_tr (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    (q : TM2.Stmt Γ Λ σ) (hq : pushSet q ⊆ T) (v : σ) (S : ∀ k, List (Γ k)) (hS : Good T S) :
    TM2.stepAux (tr eK eΛ eσ π ι q) (eσ v) (mapS eK π S) = mapC eK eΛ eσ π (TM2.stepAux q v S) ∧
      Good T (TM2.stepAux q v S).stk := by
  induction q generalizing v S with
  | push k f q ih =>
    have hq' : pushSet q ⊆ T := fun x hx => hq (Or.inr hx)
    have hf : (⟨k, f v⟩ : Σ k, Γ k) ∈ T := hq (Or.inl ⟨v, rfl⟩)
    have hS' : Good T (Function.update S k (f v :: S k)) := by
      refine good_update T hS k _ (fun s hs => ?_)
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hf
      · exact hS k s hs
    have e : Function.update (mapS eK π S) (eK k) (π ⟨k, f (eσ.symm (eσ v))⟩ :: mapS eK π S (eK k))
        = mapS eK π (Function.update S k (f v :: S k)) := by
      rw [mapS_update, mapS_apply, Equiv.symm_apply_apply, List.map_cons]
    simp only [tr, TM2.stepAux]
    rw [e]
    exact ih hq' v _ hS'
  | peek k f q ih =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply, head_bind eK T hι hS k]
    exact ih hq _ S hS
  | pop k f q ih =>
    have hS' : Good T (Function.update S k (S k).tail) :=
      good_update T hS k _ (fun s hs => hS k s (List.mem_of_mem_tail hs))
    have e : Function.update (mapS eK π S) (eK k) (mapS eK π S (eK k)).tail
        = mapS eK π (Function.update S k (S k).tail) := by
      rw [mapS_update, mapS_apply, List.map_tail]
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply, head_bind eK T hι hS k, e]
    exact ih hq _ _ hS'
  | load a q ih =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    exact ih hq _ S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    cases f v
    · exact ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    · exact ih₁ (fun x hx => hq (Or.inl hx)) v S hS
  | goto f =>
    simp only [tr, TM2.stepAux, Equiv.symm_apply_apply]
    exact ⟨rfl, hS⟩
  | halt =>
    simp only [tr, TM2.stepAux]
    exact ⟨rfl, hS⟩

theorem mapC_inj (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    (heΛ : Function.Injective eΛ) {c c' : TM2.Cfg Γ Λ σ} (hc : Good T c.stk)
    (hc' : Good T c'.stk) (h : mapC eK eΛ eσ π c = mapC eK eΛ eσ π c') : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  simp only [mapC, TM2.Cfg.mk.injEq] at h
  obtain ⟨hl, hv, hS⟩ := h
  have hl' : l = l' := Option.map_injective heΛ hl
  have hv' : v = v' := eσ.injective hv
  subst hl' hv'
  have hS' : S = S' := by
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_23
    funext k
    have e := congrFun hS (eK k)
    rw [mapS_apply, mapS_apply] at e
    have e2 := congrArg (List.map (ι k)) e
    rw [List.map_map, List.map_map] at e2
    have r1 : (S k).map (ι k ∘ fun s => π ⟨k, s⟩) = (S k).map some :=
      List.map_congr_left (fun s hs => hι k s (hc k s hs))
    have r2 : (S' k).map (ι k ∘ fun s => π ⟨k, s⟩) = (S' k).map some :=
      List.map_congr_left (fun s hs => hι k s (hc' k s hs))
    rw [r1, r2] at e2
    exact List.map_injective_iff.mpr (Option.some_injective _) e2
  rw [hS']

end tr

end SP271.Enum

-- ===== module TableauExpr =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Helpers/TableauExpr.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-!
# Layered circuits from formulas

Helper module (proofs only, no statement may use it).

* `Ex α`: formulas over variables `α` with constants, NOT, binary AND and OR; `Ex.eval`,
  `Ex.size` (number of nodes), `Ex.bind` (substitution).
* `Sim F s`: a fan-in-two AND/OR/NOT gate list of at most `s` gates that, appended to any wire
  list whose wires `w a` carry `ρ a`, makes wires `w' b` carry `F ρ b`. The gate list depends
  only on the length of the wire list and on `w`, not on the values.
* `sim_comp`, `sim_iter`, `sim_layer`: composition, iteration and one layer of formulas.
* `exists_ex`: every function of the bits of a finite type is a formula of size bounded by the
  size of the type; `exists_ex_det`: the same for a quantity determined by an encoding.
-/

namespace SP271.Tableau

open PEqualNP.CircuitLowerBounds

/-- Formulas. -/
inductive Ex (α : Type) where
  | var : α → Ex α
  | const : Bool → Ex α
  | not : Ex α → Ex α
  | and : Ex α → Ex α → Ex α
  | or : Ex α → Ex α → Ex α

namespace Ex

variable {α β : Type}

/-- Value of a formula. -/
def eval (ρ : α → Bool) : Ex α → Bool
  | var a => ρ a
  | const b => b
  | not e => !(eval ρ e)
  | and e f => eval ρ e && eval ρ f
  | or e f => eval ρ e || eval ρ f

/-- Number of nodes. -/
def size : Ex α → ℕ
  | var _ => 1
  | const _ => 1
  | not e => size e + 1
  | and e f => size e + size f + 1
  | or e f => size e + size f + 1

/-- Substitution. -/
def bind (σ : α → Ex β) : Ex α → Ex β
  | var a => σ a
  | const b => const b
  | not e => not (bind σ e)
  | and e f => and (bind σ e) (bind σ f)
  | or e f => or (bind σ e) (bind σ f)

private theorem wm__gh_jkivilin_a74bf933_23 : True := trivial

theorem eval_bind (ρ : β → Bool) (σ : α → Ex β) (e : Ex α) :
    eval ρ (bind σ e) = eval (fun a => eval ρ (σ a)) e := by
  induction e with
  | var a => rfl
  | const b => rfl
  | not e ih => simp [bind, eval, ih]
  | and e f ih1 ih2 => simp [bind, eval, ih1, ih2]
  | or e f ih1 ih2 => simp [bind, eval, ih1, ih2]

theorem size_bind (σ : α → Ex β) (hσ : ∀ a, size (σ a) = 1) (e : Ex α) :
    size (bind σ e) = size e := by
  induction e with
  | var a => exact hσ a
  | const b => rfl
  | not e ih => simp [bind, size, ih]
  | and e f ih1 ih2 => simp [bind, size, ih1, ih2]
  | or e f ih1 ih2 => simp [bind, size, ih1, ih2]

end Ex

open Ex

/-! ## Wires -/

/-- All wires after running a gate list on the wire list `W`. -/
def run (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W

theorem run_wires (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (gs gs' : List Gate) (W : List Bool) :
    run (gs ++ gs') W = run gs' (run gs W) := by
  simp [run, List.foldl_append]

theorem run_nil (W : List Bool) : run [] W = W := rfl

theorem run_single (g : Gate) (W : List Bool) :
    run [g] W = W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)] := rfl

theorem run_prefix (gs : List Gate) : ∀ W : List Bool, ∃ t, run gs W = W ++ t := by
  induction gs with
  | nil => intro W; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro W
    obtain ⟨t, ht⟩ := ih (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => W.getD i false)] ++ t, ?_⟩
    change run gs _ = _
    rw [ht, List.append_assoc]

theorem length_run (gs : List Gate) : ∀ W : List Bool, (run gs W).length = W.length + gs.length := by
  induction gs with
  | nil => intro W; simp [run]
  | cons g gs ih =>
    intro W
    change (run gs _).length = _
    rw [ih]; simp; omega

theorem getD_run (gs : List Gate) (W : List Bool) (i : ℕ) (h : i < W.length) :
    (run gs W).getD i false = W.getD i false := by
  obtain ⟨t, ht⟩ := run_prefix gs W
  rw [ht, List.getD_append _ _ _ _ h]

/-- `W` carries `ρ` on the wires `w`. -/
def Rep {α : Type} (W : List Bool) (w : α → ℕ) (ρ : α → Bool) : Prop :=
  ∀ a, w a < W.length ∧ W.getD (w a) false = ρ a

theorem rep_run {α : Type} {W : List Bool} {w : α → ℕ} {ρ : α → Bool} (h : Rep W w ρ)
    (gs : List Gate) : Rep (run gs W) w ρ := by
  intro a
  refine ⟨?_, ?_⟩
  · rw [length_run]; have := (h a).1; omega
  · rw [getD_run _ _ _ (h a).1]; exact (h a).2

/-- A gate allowed in `SIZE`. -/
def Basic (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

/-! ## Compiling one formula -/

section compile

variable {α : Type} (w : α → ℕ)

/-- The gates of a formula appended after `N` wires, and its output wire. -/
def compile : Ex α → ℕ → List Gate × ℕ
  | .var a, _ => ([], w a)
  | .const b, N => ([⟨if b then GateOp.and else GateOp.or, []⟩], N)
  | .not e, N =>
    let p := compile e N
    (p.1 ++ [⟨GateOp.not, [p.2]⟩], N + p.1.length)
  | .and e f, N =>
    let p := compile e N
    let q := compile f (N + p.1.length)
    (p.1 ++ q.1 ++ [⟨GateOp.and, [p.2, q.2]⟩], N + p.1.length + q.1.length)
  | .or e f, N =>
    let p := compile e N
    let q := compile f (N + p.1.length)
    (p.1 ++ q.1 ++ [⟨GateOp.or, [p.2, q.2]⟩], N + p.1.length + q.1.length)

theorem compile_basic : ∀ (e : Ex α) (N : ℕ), ∀ g ∈ (compile w e N).1, Basic g
  | .var a, N => by simp [compile]
  | .const b, N => by
    intro g hg
    simp only [compile, List.mem_singleton] at hg
    subst hg
    cases b <;> simp [Basic]
  | .not e, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact compile_basic e N g hg
    · subst hg; simp [Basic]
  | .and e f, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact compile_basic e N g hg
    · exact compile_basic f _ g hg
    · subst hg; simp [Basic]
  | .or e f, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact compile_basic e N g hg
    · exact compile_basic f _ g hg
    · subst hg; simp [Basic]

theorem compile_length : ∀ (e : Ex α) (N : ℕ), (compile w e N).1.length ≤ size e
  | .var a, N => by simp [compile, size]
  | .const b, N => by simp [compile, size]
  | .not e, N => by
    have := compile_length e N
    simp only [compile, size, List.length_append, List.length_singleton]; omega
  | .and e f, N => by
    have := compile_length e N
    have := compile_length f (N + (compile w e N).1.length)
    simp only [compile, size, List.length_append, List.length_singleton]; omega
  | .or e f, N => by
    have := compile_length e N
    have := compile_length f (N + (compile w e N).1.length)
    simp only [compile, size, List.length_append, List.length_singleton]; omega

theorem getD_snoc_len (W : List Bool) (b : Bool) : (W ++ [b]).getD W.length false = b := by
  simp

theorem compile_spec : ∀ (e : Ex α) (W : List Bool) (ρ : α → Bool), Rep W w ρ →
    (compile w e W.length).2 < W.length + (compile w e W.length).1.length ∧
    (run (compile w e W.length).1 W).getD (compile w e W.length).2 false = eval ρ e
  | .var a, W, ρ, h => by
    simp only [compile, List.length_nil, Nat.add_zero, run_nil, eval]
    exact h a
  | .const b, W, ρ, h => by
    simp only [compile, List.length_singleton, run_single, eval]
    refine ⟨by omega, ?_⟩
    rw [getD_snoc_len]
    cases b <;> simp [GateOp.eval]
  | .not e, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    have hl := length_run (compile w e W.length).1 W
    rw [← hl, getD_snoc_len]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    exact congrArg _ h2
  | .and e f, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    set p := compile w e W.length
    have hl := length_run p.1 W
    have h' := rep_run h p.1
    obtain ⟨h3, h4⟩ := compile_spec f (run p.1 W) ρ h'
    rw [hl] at h3 h4
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_24
    refine ⟨by omega, ?_⟩
    set q := compile w f (W.length + p.1.length)
    have hl2 := length_run q.1 (run p.1 W)
    rw [hl] at hl2
    have e1 : W.length + p.1.length + q.1.length = (run q.1 (run p.1 W)).length := by
      rw [hl2]
    rw [e1, getD_snoc_len]
    have e2 : (run q.1 (run p.1 W)).getD p.2 false = eval ρ e := by
      rw [getD_run _ _ _ (by rw [hl]; omega), h2]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
      Bool.and_true]
    exact congrArg₂ _ e2 h4
  | .or e f, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    set p := compile w e W.length
    have hl := length_run p.1 W
    have h' := rep_run h p.1
    obtain ⟨h3, h4⟩ := compile_spec f (run p.1 W) ρ h'
    rw [hl] at h3 h4
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    set q := compile w f (W.length + p.1.length)
    have hl2 := length_run q.1 (run p.1 W)
    rw [hl] at hl2
    have e1 : W.length + p.1.length + q.1.length = (run q.1 (run p.1 W)).length := by
      rw [hl2]
    rw [e1, getD_snoc_len]
    have e2 : (run q.1 (run p.1 W)).getD p.2 false = eval ρ e := by
      rw [getD_run _ _ _ (by rw [hl]; omega), h2]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
      Bool.or_false]
    exact congrArg₂ _ e2 h4

end compile

/-! ## Simulations -/

/-- A gate list of at most `s` gates computing `F` from wires `w` to wires `w'`. -/
def Sim {α β : Type} (F : (α → Bool) → (β → Bool)) (s : ℕ) : Prop :=
  ∀ (N : ℕ) (w : α → ℕ), ∃ (gs : List Gate) (w' : β → ℕ), (∀ g ∈ gs, Basic g) ∧
    gs.length ≤ s ∧ ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
      Rep (run gs W) w' (F ρ)

private theorem wm__gh_jkivilin_a74bf933_24 : True := trivial

theorem sim_mono {α β : Type} {F : (α → Bool) → (β → Bool)} {s t : ℕ} (h : Sim F s)
    (hst : s ≤ t) : Sim F t := by
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := h N w
  exact ⟨gs, w', h1, h2.trans hst, h3⟩

theorem sim_id {α : Type} : Sim (fun ρ : α → Bool => ρ) 0 := by
  intro N w
  exact ⟨[], w, by simp, by simp, fun W ρ _ h => h⟩

theorem sim_comp {α β γ : Type} {F : (α → Bool) → (β → Bool)} {G : (β → Bool) → (γ → Bool)}
    {s t : ℕ} (hF : Sim F s) (hG : Sim G t) : Sim (fun ρ => G (F ρ)) (s + t) := by
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := hF N w
  obtain ⟨gs', w'', h1', h2', h3'⟩ := hG (N + gs.length) w'
  refine ⟨gs ++ gs', w'', ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h1 g hg
    · exact h1' g hg
  · rw [List.length_append]; omega
  · intro W ρ hW hR
    rw [run_append]
    exact h3' _ _ (by rw [length_run, hW]) (h3 W ρ hW hR)

theorem sim_iter {α : Type} {F : (α → Bool) → (α → Bool)} {s : ℕ} (hF : Sim F s) :
    ∀ k : ℕ, Sim (F^[k]) (k * s) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]; exact sim_id
  | succ k ih =>
    have := sim_comp hF ih
    refine sim_mono ?_ (by rw [Nat.succ_mul, Nat.add_comm])
    rw [Function.iterate_succ]; exact this

theorem sim_layer_list {α β : Type} (e : β → Ex α) (l : List β) (N : ℕ) (w : α → ℕ) :
    ∃ (gs : List Gate) (w' : β → ℕ), (∀ g ∈ gs, Basic g) ∧
      gs.length ≤ (l.map fun b => size (e b)).sum ∧
      ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
        ∀ b ∈ l, w' b < (run gs W).length ∧ (run gs W).getD (w' b) false = eval ρ (e b) := by
  classical
  induction l generalizing N with
  | nil => exact ⟨[], fun _ => 0, by simp, by simp, fun W ρ _ _ b hb => by simp at hb⟩
  | cons b l ih =>
    have c0 := compile_basic w (e b) N
    have cL := compile_length w (e b) N
    have cS : ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
        (compile w (e b) N).2 < N + (compile w (e b) N).1.length ∧
        (run (compile w (e b) N).1 W).getD (compile w (e b) N).2 false = eval ρ (e b) := by
      intro W ρ hW hR; subst hW; exact compile_spec w (e b) W ρ hR
    generalize compile w (e b) N = p at c0 cL cS
    obtain ⟨gs, w', h1, h2, h3⟩ := ih (N + p.1.length)
    refine ⟨p.1 ++ gs, fun b' => if b' = b then p.2 else w' b', ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact c0 g hg
      · exact h1 g hg
    · simp only [List.length_append, List.map_cons, List.sum_cons]; omega
    · intro W ρ hW hR b' hb'
      rw [run_append]
      have hl := length_run p.1 W
      have hR' := rep_run hR p.1
      by_cases hbb : b' = b
      · subst hbb
        simp only [ite_true]
        obtain ⟨c1, c2⟩ := cS W ρ hW hR
        refine ⟨?_, ?_⟩
        · rw [length_run, hl]; omega
        · rw [getD_run _ _ _ (by rw [hl]; omega)]; exact c2
      · simp only [hbb, ite_false]
        have hb'' : b' ∈ l := by
          rcases List.mem_cons.1 hb' with h | h
          · exact absurd h hbb
          · exact h
        exact h3 (run p.1 W) ρ (by rw [hl, hW]) hR' b' hb''

theorem sim_layer {α β : Type} [Fintype β] (e : β → Ex α) :
    Sim (fun ρ b => eval ρ (e b)) (∑ b, size (e b)) := by
  classical
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := sim_layer_list e Finset.univ.toList N w
  refine ⟨gs, w', h1, ?_, ?_⟩
  · refine h2.trans (le_of_eq ?_)
    rw [Finset.sum_map_toList]
  · intro W ρ hW hR b
    exact h3 W ρ hW hR b (Finset.mem_toList.2 (Finset.mem_univ b))

/-! ## Every function of finitely many bits is a formula -/

theorem exists_ex_fin : ∀ (k : ℕ) (f : (Fin k → Bool) → Bool),
    ∃ E : Ex (Fin k), size E + 6 ≤ 7 * 2 ^ k ∧ ∀ ρ, eval ρ E = f ρ
  | 0, f => ⟨Ex.const (f fun i => i.elim0), by simp [size], fun ρ => by
      simp only [eval]; congr 1; funext i; exact i.elim0⟩
  | k + 1, f => by
    obtain ⟨E1, s1, e1⟩ := exists_ex_fin k (fun τ => f (Fin.snoc τ true))
    obtain ⟨E0, s0, e0⟩ := exists_ex_fin k (fun τ => f (Fin.snoc τ false))
    let σ : Fin k → Ex (Fin (k + 1)) := fun i => Ex.var i.castSucc
    have hσ : ∀ i, size (σ i) = 1 := fun i => rfl
    refine ⟨Ex.or (Ex.and (Ex.var (Fin.last k)) (bind σ E1))
      (Ex.and (Ex.not (Ex.var (Fin.last k))) (bind σ E0)),
      ?_, ?_⟩
    · simp only [size, size_bind σ hσ]; rw [pow_succ]; omega
    · intro ρ
      simp only [eval, eval_bind, σ, e1, e0]
      have h := Fin.snoc_init_self ρ
      cases hl : ρ (Fin.last k)
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
        conv_rhs => rw [← h, hl]
        rfl
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        conv_rhs => rw [← h, hl]
        rfl

theorem exists_ex {V : Type} [Fintype V] (f : (V → Bool) → Bool) :
    ∃ E : Ex V, size E + 6 ≤ 7 * 2 ^ Fintype.card V ∧ ∀ ρ, eval ρ E = f ρ := by
  let e := Fintype.equivFin V
  obtain ⟨E, s, h⟩ := exists_ex_fin (Fintype.card V) (fun τ => f (fun v => τ (e v)))
  let σ : Fin (Fintype.card V) → Ex V := fun i => Ex.var (e.symm i)
  refine ⟨bind σ E, by rw [size_bind σ (fun _ => rfl)]; exact s, fun ρ => ?_⟩
  rw [eval_bind, h]
  simp [σ, eval]

theorem exists_ex_det {X V : Type} [Fintype V] (enc : X → V → Bool) (P : X → Prop)
    (f : X → Bool) (hdet : ∀ x y, P x → P y → enc x = enc y → f x = f y) :
    ∃ E : Ex V, size E + 6 ≤ 7 * 2 ^ Fintype.card V ∧ ∀ x, P x → eval (enc x) E = f x := by
  classical
  let F : (V → Bool) → Bool := fun b => if h : ∃ x, P x ∧ enc x = b then f h.choose else false
  obtain ⟨E, s, h⟩ := exists_ex F
  refine ⟨E, s, fun x hx => ?_⟩
  rw [h]
  have hex : ∃ y, P y ∧ enc y = enc x := ⟨x, hx, rfl⟩
  simp only [F, hex]
  exact hdet _ _ hex.choose_spec.1 hx hex.choose_spec.2

end SP271.Tableau

-- ===== module TableauMachine =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Helpers/TableauMachine.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-!
# One step of a stack machine only looks at the tops of the stacks

Helper module (proofs only, no statement may use it).

* `pops q`: the largest number of pops and peeks along one run of the statement `q`.
* `stepAux_split`: running `q` on stacks `P k ++ R k` is running it on `P` and putting `R` back
  underneath, as long as each `P k` holds at least `pops q` symbols or `R k` is empty.
* `good_stepAux`: a statement that only pushes symbols of `T` keeps every stack inside `T`.
* `stepT`: the step function made total (a halted configuration stays put), and
  `iterate_stepT`: a run that halts within `s` steps is reached by `stepT^[m]` for every
  `m ≥ s`.
-/

open Turing

namespace SP271.Tableau

section stmt

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of pops and peeks one run of a statement can make. -/
def pops : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pops q
  | .peek _ _ q => pops q + 1
  | .pop _ _ q => pops q + 1
  | .load _ q => pops q
  | .branch _ q₁ q₂ => max (pops q₁) (pops q₂)
  | .goto _ => 0
  | .halt => 0

theorem update_append (P R : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    Function.update (fun k => P k ++ R k) k (l ++ R k) =
      fun k' => Function.update P k l k' ++ R k' := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem head_append_of (P R : List α) (h : 1 ≤ P.length ∨ R = []) :
    (P ++ R).head? = P.head? := by
  rcases h with h | h
  · cases P with
    | nil => simp at h
    | cons a P => rfl
  · subst h; simp

theorem tail_append_of (P R : List α) (h : 1 ≤ P.length ∨ R = []) :
    (P ++ R).tail = P.tail ++ R := by
  rcases h with h | h
  · cases P with
    | nil => simp at h
    | cons a P => rfl
  · subst h; simp

theorem stepAux_split (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (P R : ∀ k, List (Γ k)),
    (∀ k, pops q ≤ (P k).length ∨ R k = []) →
    TM2.stepAux q v (fun k => P k ++ R k) =
      ⟨(TM2.stepAux q v P).l, (TM2.stepAux q v P).var,
        fun k => (TM2.stepAux q v P).stk k ++ R k⟩ := by
  induction q with
  | push k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have e : Function.update (fun k => P k ++ R k) k (f v :: (P k ++ R k)) =
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_25
        fun k' => Function.update P k (f v :: P k) k' ++ R k' := by
      rw [← update_append]; rfl
    rw [e]
    apply ih
    intro k'
    rcases h k' with h | h
    · left
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self, List.length_cons]; simp only [pops] at h; omega
      · rw [Function.update_of_ne hk]; exact h
    · right; exact h
  | peek k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have e : (P k ++ R k).head? = (P k).head? := by
      apply head_append_of
      rcases h k with h | h
      · left; simp only [pops] at h; omega
      · right; exact h
    rw [e]
    apply ih
    intro k'
    rcases h k' with h | h
    · left; simp only [pops] at h; omega
    · right; exact h
  | pop k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have h1 : 1 ≤ (P k).length ∨ R k = [] := by
      rcases h k with h | h
      · left; simp only [pops] at h; omega
      · right; exact h
    rw [head_append_of _ _ h1, tail_append_of _ _ h1, update_append]
    apply ih
    intro k'
    rcases h k' with h | h
    · left
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self, List.length_tail]; simp only [pops] at h
        omega
      · rw [Function.update_of_ne hk]; simp only [pops] at h; omega
    · right; exact h
  | load a q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    exact ih _ P R (fun k => by simpa [pops] using h k)
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v P R h
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ v P R (fun k => by
        rcases h k with h | h
        · left; simp only [pops] at h; omega
        · right; exact h)
    · exact ih₁ v P R (fun k => by
        rcases h k with h | h
        · left; simp only [pops] at h; omega
        · right; exact h)
  | goto f => intro v P R h; rfl
  | halt => intro v P R h; rfl

/-- Running a statement on the stacks is running it on the top `d` symbols of each stack,
for `d` at least `pops q`. -/
theorem stepAux_take (q : TM2.Stmt Γ Λ σ) (d : ℕ) (hd : pops q ≤ d) (v : σ)
    (S : ∀ k, List (Γ k)) :
    TM2.stepAux q v S =
      ⟨(TM2.stepAux q v (fun k => (S k).take d)).l,
        (TM2.stepAux q v (fun k => (S k).take d)).var,
        fun k => (TM2.stepAux q v (fun k => (S k).take d)).stk k ++ (S k).drop d⟩ := by
  have e : S = fun k => (S k).take d ++ (S k).drop d := by
    funext k; simp
  conv_lhs => rw [e]
  apply stepAux_split
  intro k
  by_cases h : d ≤ (S k).length
  · left; rw [List.length_take]; omega
  · right; rw [List.drop_eq_nil_iff]; omega

open SP271.Enum in
theorem good_stepAux (T : Set (Σ k, Γ k)) (q : TM2.Stmt Γ Λ σ) (hq : pushSet q ⊆ T) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)), Good T S → Good T (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro v S hS
    simp only [TM2.stepAux]
    apply ih (fun x hx => hq (Or.inr hx))
    intro k' s hs
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at hs
      rcases List.mem_cons.1 hs with hs | hs
      · subst hs; exact hq (Or.inl ⟨v, rfl⟩)
      · exact hS k' s hs
    · rw [Function.update_of_ne hk] at hs; exact hS k' s hs
  | peek k f q ih => intro v S hS; exact ih hq _ S hS
  | pop k f q ih =>
    intro v S hS
    simp only [TM2.stepAux]
    apply ih hq
    intro k' s hs
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at hs
      exact hS k' s (List.mem_of_mem_tail hs)
    · rw [Function.update_of_ne hk] at hs; exact hS k' s hs
  | load a q ih => intro v S hS; exact ih hq _ S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S hS
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    · exact ih₁ (fun x hx => hq (Or.inl hx)) v S hS
  | goto f => intro v S hS; exact hS
  | halt => intro v S hS; exact hS

end stmt

section run

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The step function made total: a halted configuration stays put. -/
def stepT (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  match c.l with
  | none => c
  | some l => TM2.stepAux (M l) c.var c.stk

private theorem wm__gh_jkivilin_a74bf933_25 : True := trivial

theorem stepT_of_step (M : Λ → TM2.Stmt Γ Λ σ) (c c' : TM2.Cfg Γ Λ σ)
    (h : TM2.step M c = some c') : stepT M c = c' := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l => simpa [TM2.step, stepT] using h

theorem stepT_none (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) (h : c.l = none) :
    stepT M c = c := by
  simp [stepT, h]

theorem iterate_stepT (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (s : ℕ) (a b : TM2.Cfg Γ Λ σ), (flip bind (TM2.step M))^[s] (some a) = some b →
      b.l = none → ∀ m, s ≤ m → (stepT M)^[m] a = b := by
  intro s
  induction s with
  | zero =>
    intro a b hab hb m _
    have : a = b := Option.some.inj hab
    subst this
    exact Function.iterate_fixed (stepT_none M a hb) m
  | succ s ih =>
    intro a b hab hb m hm
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step M a with
    | none =>
      have e : flip bind (TM2.step M) (some a) = none := hfa
      rw [e, SP271.Machines.iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step M) (some a) = some c := hfa
      rw [e] at hab
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Function.iterate_succ_apply, stepT_of_step M a c hfa]
      exact ih c b hab hb m' (by omega)

/-- Every configuration of a total run: also the configurations of the real run. -/
theorem iterate_stepT_mem (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (j : ℕ) (a : TM2.Cfg Γ Λ σ), ∃ s ≤ j,
      (flip bind (TM2.step M))^[s] (some a) = some ((stepT M)^[j] a) := by
  intro j
  induction j with
  | zero => intro a; exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    intro a
    cases hfa : TM2.step M a with
    | none =>
      have hl : a.l = none := by
        obtain ⟨l, v, S⟩ := a
        cases l with
        | none => rfl
        | some l => simp [TM2.step] at hfa
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Function.iterate_fixed (stepT_none M a hl)]; rfl
    | some c =>
      obtain ⟨s, hs, h⟩ := ih c
      refine ⟨s + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepT_of_step M a c hfa]
      have e : flip bind (TM2.step M) (some a) = some c := hfa
      rw [e]; exact h

end run

end SP271.Tableau

-- ===== module TableauEnc =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Helpers/TableauEnc.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-!
# Configurations of a stack machine as bit vectors

Helper module (proofs only, no statement may use it).

A configuration whose symbols lie in a finite set `T` and whose stacks hold at most `H` symbols
is written as bits (`enc`): one bit per label and per internal state (one-hot), and for each
stack and each of `H` cells (counted from the bottom) one bit per symbol of `T`, plus a bit
saying whether the cell is below the height. `wenc` writes the label, the state and the top `d`
symbols of each stack (the window). `locenc` adds, for one cell, its old content and the height
of its stack relative to the cell, clamped. The new value of each bit after a step is
determined by the window (label and state bits) or by the local bits (cell bits).
-/

open Turing

namespace SP271.Tableau

open SP271.Enum
open Classical

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section enc

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Bit `g` of the content `o` of a cell of stack `k`. -/
noncomputable def symBit {T : Set (Σ k, Γ k)} (k : K) (o : Option (Γ k)) (g : T) : Bool :=
  decide (o.map (Sigma.mk k) = some g.1)

theorem symBit_inj {T : Set (Σ k, Γ k)} (k : K) (o o' : Option (Γ k))
    (ho : ∀ s, o = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T)
    (ho' : ∀ s, o' = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T)
    (h : ∀ g : T, symBit k o g = symBit k o' g) : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some s' =>
      have := h ⟨⟨k, s'⟩, ho' s' rfl⟩
      simp [symBit] at this
  | some s =>
    have := h ⟨⟨k, s⟩, ho s rfl⟩
    simp only [symBit, Option.map_some, decide_true] at this
    cases o' with
    | none => simp at this
    | some s' =>
      simp only [Option.map_some, Option.some.injEq] at this
      have := (Sigma.mk.inj (decide_eq_true_iff.1 this.symm)).2
      rw [eq_of_heq this]

/-- The configuration bits. -/
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_26
abbrev Idx (Λ σ : Type) (T : Set (Σ k, Γ k)) (H : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin H × T) ⊕ (K × Fin H)

/-- The window bits. -/
abbrev Wix (Λ σ : Type) (T : Set (Σ k, Γ k)) (d : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin d × T)

variable (T : Set (Σ k, Γ k)) (H d : ℕ)

/-- The bits of a configuration. -/
noncomputable def enc (c : TM2.Cfg Γ Λ σ) : Idx Λ σ T H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (.inl (k, i, g))) => symBit k ((c.stk k).reverse[i.1]?) g
  | .inr (.inr (.inr (k, i))) => decide (i.1 < (c.stk k).length)

/-- The window bits of a configuration. -/
noncomputable def wenc (c : TM2.Cfg Γ Λ σ) : Wix Λ σ T d → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (k, r, g)) => symBit k ((c.stk k)[r.1]?) g

private theorem wm__gh_jkivilin_a74bf933_26 : True := trivial

theorem good_getElem? {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) (l : List (Γ k))
    (hl : ∀ s ∈ l, s ∈ S k) (j : ℕ) : ∀ s, l[j]? = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T := by
  intro s hs
  exact hS k s (hl s (List.mem_of_getElem? hs))

theorem window_det (c c' : TM2.Cfg Γ Λ σ) (hc : Good T c.stk) (hc' : Good T c'.stk)
    (h : wenc T d c = wenc T d c') :
    c.l = c'.l ∧ c.var = c'.var ∧ ∀ k, (c.stk k).take d = (c'.stk k).take d := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h (.inl c.l)
    simp only [wenc, decide_true] at this
    exact (decide_eq_true_iff.1 this.symm).symm
  · have := congrFun h (.inr (.inl c.var))
    simp only [wenc, decide_true] at this
    exact (decide_eq_true_iff.1 this.symm).symm
  · intro k
    apply List.ext_getElem?
    intro r
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hr
    · apply symBit_inj (T := T) k
      · exact good_getElem? T hc k _ (fun s hs => hs) r
      · exact good_getElem? T hc' k _ (fun s hs => hs) r
      · intro g
        exact congrFun h (.inr (.inr (k, ⟨r, hr⟩, g)))
    · rfl

/-! ## One step -/

variable (M : Λ → TM2.Stmt Γ Λ σ)

/-- The new top part of stack `k` after one step from a configuration at label `l`. -/
def newTop (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) : List (Γ k) :=
  (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).stk k

theorem stepT_some (hd : ∀ l, pops (M l) ≤ d) (c : TM2.Cfg Γ Λ σ) (l : Λ) (hl : c.l = some l) :
    stepT M c = ⟨(TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).l,
      (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).var,
      fun k => newTop d M l c k ++ (c.stk k).drop d⟩ := by
  simp only [stepT, hl]
  exact stepAux_take (M l) d (hd l) c.var c.stk

theorem newTop_length (p : ℕ) (hp : ∀ l, SP271.Machines.pushes (M l) ≤ p)
    (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) :
    (newTop d M l c k).length ≤ min (c.stk k).length d + p := by
  have h1 := SP271.Machines.stepAux_length (M l) c.var
    (fun k => (c.stk k).take d) k
  have h2 := hp l
  simp only [List.length_take] at h1
  unfold newTop
  omega

theorem stepT_det_l (hd : ∀ l, pops (M l) ≤ d) (c c' : TM2.Cfg Γ Λ σ) (hc : Good T c.stk)
    (hc' : Good T c'.stk) (h : wenc T d c = wenc T d c') :
    (stepT M c).l = (stepT M c').l ∧ (stepT M c).var = (stepT M c').var := by
  obtain ⟨h1, h2, h3⟩ := window_det T d c c' hc hc' h
  cases hl : c.l with
  | none =>
    have hl' : c'.l = none := by rw [← h1, hl]
    rw [stepT_none M c hl, stepT_none M c' hl']
    exact ⟨by rw [hl, hl'], h2⟩
  | some l =>
    have hl' : c'.l = some l := by rw [← h1, hl]
    rw [stepT_some d M hd c l hl, stepT_some d M hd c' l hl']
    have e : (fun k => (c.stk k).take d) = (fun k => (c'.stk k).take d) := funext h3
    simp only [e, h2]
    exact ⟨trivial, trivial⟩

/-- The new content of cell `i` given the new top `r`, the height `h` and the old content
`o`. -/
def newCell {α : Type} (r : List α) (h : ℕ) (o : Option α) (i : ℕ) : Option α :=
  if i < h - d then o else r.reverse[i - (h - d)]?

theorem newCell_true {α : Type} (r S : List α) (i : ℕ) :
    (r ++ S.drop d).reverse[i]? = newCell d r S.length S.reverse[i]? i := by
  unfold newCell
  rw [List.reverse_append, List.getElem?_append, List.length_reverse, List.length_drop]
  split_ifs with h
  · have e : S.reverse = (S.drop d).reverse ++ (S.take d).reverse := by
      rw [← List.reverse_append, List.take_append_drop]
    rw [e, List.getElem?_append_left (by rw [List.length_reverse, List.length_drop]; exact h)]
  · rfl

variable (p : ℕ)

/-- The local radius. -/
def rad : ℕ := d + p + 1

/-- The clamped height `h` of a stack seen from cell `i`. -/
def clampH (h i : ℕ) : ℕ := min (2 * rad d p) (h + rad d p - i) + i - rad d p

theorem newCell_clamp {α : Type} (r : List α) (h : ℕ) (o : Option α) (i : ℕ)
    (hr : r.length ≤ d + p) : newCell d r h o i = newCell d r (clampH d p h i) o i := by
  unfold newCell clampH rad
  rcases Nat.lt_or_ge h (i + (d + p + 1)) with h1 | h1
  · rcases Nat.lt_or_ge i (h + (d + p + 1)) with h2 | h2
    · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) = h := by omega
      rw [e]
    · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) =
          i - (d + p + 1) := by omega
      rw [e, if_neg (show ¬ _ by omega), if_neg (show ¬ _ by omega), List.getElem?_eq_none, List.getElem?_eq_none]
      · rw [List.length_reverse]; omega
      · rw [List.length_reverse]; omega
  · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) =
        i + (d + p + 1) := by omega
    rw [e, if_pos (by omega), if_pos (by omega)]

theorem newMark_clamp (rl h i : ℕ) (hr : rl ≤ d + p) :
    i < rl + (h - d) ↔ i < rl + (clampH d p h i - d) := by
  unfold clampH rad; omega

theorem oldMark_clamp (h i : ℕ) : i < h ↔ rad d p < min (2 * rad d p) (h + rad d p - i) := by
  unfold rad; omega

/-- The local bits of cell `i` of stack `k`: the window, the height of the stack seen from the
cell (in unary, clamped) and the old content of the cell. -/
noncomputable def locenc (c : TM2.Cfg Γ Λ σ) (k : K) (i : ℕ) :
    Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T → Bool
  | .inl w => wenc T d c w
  | .inr (.inl δ) => decide (δ.1 + i < (c.stk k).length + rad d p)
  | .inr (.inr g) => symBit k ((c.stk k).reverse[i]?) g

theorem cnt_det (R h h' i : ℕ)
    (H : ∀ δ : Fin (2 * R), decide (δ.1 + i < h + R) = decide (δ.1 + i < h' + R)) :
    min (2 * R) (h + R - i) = min (2 * R) (h' + R - i) := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hb : min (2 * R) (h + R - i) < 2 * R := by omega
    have := H ⟨_, hb⟩
    simp only [decide_eq_decide] at this
    omega
  · have hb : min (2 * R) (h' + R - i) < 2 * R := by omega
    have := H ⟨_, hb⟩
    simp only [decide_eq_decide] at this
    omega

theorem locenc_det (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, SP271.Machines.pushes (M l) ≤ p) (c c' : TM2.Cfg Γ Λ σ) (k : K) (i : ℕ)
    (hc : Good T c.stk) (hc' : Good T c'.stk) (h : locenc T d p c k i = locenc T d p c' k i) :
    ((stepT M c).stk k).reverse[i]? = ((stepT M c').stk k).reverse[i]? ∧
      (i < ((stepT M c).stk k).length ↔ i < ((stepT M c').stk k).length) := by
  have hw : wenc T d c = wenc T d c' := funext fun w => congrFun h (.inl w)
  obtain ⟨h1, h2, h3⟩ := window_det T d c c' hc hc' hw
  have ho : (c.stk k).reverse[i]? = (c'.stk k).reverse[i]? := by
    apply symBit_inj (T := T) k
    · exact good_getElem? T hc k _ (fun s hs => List.mem_reverse.1 hs) i
    · exact good_getElem? T hc' k _ (fun s hs => List.mem_reverse.1 hs) i
    · intro g; exact congrFun h (.inr (.inr g))
  have hn := cnt_det (rad d p) (c.stk k).length (c'.stk k).length i
    (fun δ => congrFun h (.inr (.inl δ)))
  have hcl : clampH d p (c.stk k).length i = clampH d p (c'.stk k).length i := by
    unfold clampH; rw [hn]
  cases hl : c.l with
  | none =>
    have hl' : c'.l = none := by rw [← h1, hl]
    rw [stepT_none M c hl, stepT_none M c' hl']
    refine ⟨ho, ?_⟩
    rw [oldMark_clamp d p (c.stk k).length i, oldMark_clamp d p (c'.stk k).length i, hn]
  | some l =>
    have hl' : c'.l = some l := by rw [← h1, hl]
    rw [stepT_some d M hd c l hl, stepT_some d M hd c' l hl']
    have hr : newTop d M l c k = newTop d M l c' k := by
      unfold newTop
      have e : (fun k => (c.stk k).take d) = (fun k => (c'.stk k).take d) := funext h3
      rw [e, h2]
    have hlen := newTop_length d M p hp l c k
    have hlen' : (newTop d M l c k).length ≤ d + p := by omega
    simp only
    refine ⟨?_, ?_⟩
    · rw [newCell_true, newCell_true, newCell_clamp d p _ _ _ _ hlen', ho, hcl, hr,
        ← newCell_clamp d p _ _ _ _ (hr ▸ hlen')]
    · rw [List.length_append, List.length_append, List.length_drop, List.length_drop,
        newMark_clamp d p _ _ _ hlen', hcl, hr, ← newMark_clamp d p _ _ _ (hr ▸ hlen')]

end enc

end SP271.Tableau

-- ===== module TableauStep =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Helpers/TableauStep.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-!
# One step of a stack machine as a layered circuit

Helper module (proofs only, no statement may use it).

* Layer A (`eA`) computes the window bits from the configuration bits: the top symbols of each
  stack, picked out with the height bits, `O(H)` gates per window bit.
* Layer B (`exists_eB`) computes each new configuration bit from the window and the local bits
  of its cell, with a constant number of gates per bit.
* `sim_step`: the composite is a `Sim` of size linear in `H` computing `stepT` on the bits of
  every configuration with symbols in `T` and stacks of height at most `H`.
* `sim_init`: the bits of the initial configuration from the input bits.
-/

open Turing

namespace SP271.Tableau

open SP271.Enum
open Classical

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- A disjunction of a list of formulas. -/
def orL {α : Type} : List (Ex α) → Ex α
  | [] => .const false
  | e :: l => .or e (orL l)

theorem eval_orL {α : Type} (ρ : α → Bool) (l : List (Ex α)) :
    Ex.eval ρ (orL l) = l.any (Ex.eval ρ) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [orL, Ex.eval, ih]

theorem size_orL {α : Type} (l : List (Ex α)) :
    Ex.size (orL l) = (l.map Ex.size).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [orL, Ex.size, ih]; omega

section step

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
  [Fintype σ] (T : Set (Σ k, Γ k)) [Fintype T] (H d p : ℕ)

-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_27
/-- Every stack holds at most `H` symbols. -/
def Bounded (c : TM2.Cfg Γ Λ σ) : Prop := ∀ k, (c.stk k).length ≤ H

/-- The height bit at position `m` of stack `k` (false beyond `H`). -/
def Ubit (k : K) (m : ℕ) : Ex (Idx Λ σ T H) :=
  if h : m < H then .var (.inr (.inr (.inr (k, ⟨m, h⟩)))) else .const false

private theorem wm__gh_jkivilin_a74bf933_27 : True := trivial

theorem eval_Ubit (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (k : K) (m : ℕ) :
    Ex.eval (enc T H c) (Ubit (Λ := Λ) (σ := σ) T H k m) = decide (m < (c.stk k).length) := by
  unfold Ubit
  split_ifs with h
  · rfl
  · have := hc k
    simp only [Ex.eval]
    symm; rw [decide_eq_false_iff_not]; omega

theorem size_Ubit (k : K) (m : ℕ) : Ex.size (Ubit (Λ := Λ) (σ := σ) T H k m) = 1 := by
  unfold Ubit; split_ifs <;> rfl

/-- Layer A: the configuration bits are kept, the window bits are computed. -/
noncomputable def eA : Idx Λ σ T H ⊕ Wix Λ σ T d → Ex (Idx Λ σ T H)
  | .inl j => .var j
  | .inr (.inl l) => .var (.inl l)
  | .inr (.inr (.inl s)) => .var (.inr (.inl s))
  | .inr (.inr (.inr (k, r, g))) =>
    orL ((List.finRange H).map fun i =>
      .and (.and (Ubit T H k (i.1 + r.1)) (.not (Ubit T H k (i.1 + r.1 + 1))))
        (.var (.inr (.inr (.inl (k, i, g))))))

theorem size_eA (b : Idx Λ σ T H ⊕ Wix Λ σ T d) : Ex.size (eA T H d b) ≤ 7 * H + 1 := by
  rcases b with j | l | s | ⟨k, r, g⟩
  · simp [eA, Ex.size]
  · simp [eA, Ex.size]
  · simp [eA, Ex.size]
  · simp only [eA, size_orL, List.length_map, List.length_finRange, List.map_map]
    have : ∀ x ∈ List.map (Ex.size ∘ fun i : Fin H =>
        Ex.and (Ex.and (Ubit (Λ := Λ) (σ := σ) T H k (i.1 + r.1))
          (Ex.not (Ubit T H k (i.1 + r.1 + 1))))
          (Ex.var (Sum.inr (Sum.inr (Sum.inl (k, i, g)))))) (List.finRange H), x = 6 := by
      intro x hx
      simp only [List.mem_map, Function.comp] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp [Ex.size, size_Ubit]
    rw [List.sum_eq_card_nsmul _ 6 this]
    simp; omega

theorem eval_eA (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (b : Idx Λ σ T H ⊕ Wix Λ σ T d) :
    Ex.eval (enc T H c) (eA T H d b) = Sum.elim (enc T H c) (wenc T d c) b := by
  rcases b with j | l | s | ⟨k, r, g⟩
  · rfl
  · rfl
  · rfl
  · simp only [eA, eval_orL, Sum.elim_inr, wenc]
    rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true]
    simp only [List.mem_finRange, true_and, Function.comp, Ex.eval, eval_Ubit T H c hc,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, enc]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3⟩
      have hi : i.1 < (c.stk k).length := by omega
      rw [List.getElem?_reverse hi] at h3
      have e : (c.stk k).length - 1 - i.1 = r.1 := by omega
      rw [e] at h3; exact h3
    · intro h
      have hr : r.1 < (c.stk k).length := by
        by_contra hr
        rw [List.getElem?_eq_none (by omega)] at h
        simp [symBit] at h
      have hH := hc k
      refine ⟨⟨(c.stk k).length - 1 - r.1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, ?_⟩
      rw [List.getElem?_reverse (by simp; omega)]
      have e : (c.stk k).length - 1 - ((c.stk k).length - 1 - r.1) = r.1 := by omega
      simp only [e]; exact h

/-- The local variables of cell `i` of stack `k`, read off the wires of layer A. -/
noncomputable def tau (k : K) (i : Fin H) :
    Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T → Ex (Idx Λ σ T H ⊕ Wix Λ σ T d)
  | .inl w => .var (.inr w)
  | .inr (.inl δ) =>
    if δ.1 + i.1 < rad d p then .const true
    else if h : δ.1 + i.1 - rad d p < H then .var (.inl (.inr (.inr (.inr (k, ⟨_, h⟩)))))
    else .const false
  | .inr (.inr g) => .var (.inl (.inr (.inr (.inl (k, i, g)))))

theorem size_tau (k : K) (i : Fin H) (v : Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) :
    Ex.size (tau T H d p k i v) = 1 := by
  rcases v with w | δ | g
  · rfl
  · simp only [tau]; split_ifs <;> rfl
  · rfl

theorem eval_tau (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (k : K) (i : Fin H)
    (v : Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) :
    Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v) = locenc T d p c k i.1 v := by
  rcases v with w | δ | g
  · rfl
  · simp only [tau, locenc]
    have hH := hc k
    split_ifs with h1 h2
    · simp only [Ex.eval]; symm; rw [decide_eq_true_iff]; omega
    · simp only [Ex.eval, Sum.elim_inl, enc, decide_eq_decide]; omega
    · simp only [Ex.eval]; symm; rw [decide_eq_false_iff_not]; omega
  · rfl

/-- The size bound of one formula of layer B. -/
noncomputable def CB : ℕ :=
  7 * 2 ^ (Fintype.card (Wix Λ σ T d) + 2 * rad d p + Fintype.card T)

theorem exists_eB (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, SP271.Machines.pushes (M l) ≤ p) :
    ∃ eB : Idx Λ σ T H → Ex (Idx Λ σ T H ⊕ Wix Λ σ T d),
      (∀ j, Ex.size (eB j) ≤ CB (Λ := Λ) (σ := σ) T d p) ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c → ∀ j,
        Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (eB j) = enc T H (stepT M c) j := by
  have hW : 7 * 2 ^ Fintype.card (Wix Λ σ T d) ≤ CB (Λ := Λ) (σ := σ) T d p := by
    unfold CB
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hL : 7 * 2 ^ Fintype.card (Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) ≤
      CB (Λ := Λ) (σ := σ) T d p := by
    unfold CB
    simp [Fintype.card_sum, Nat.add_assoc]
  have key : ∀ j : Idx Λ σ T H, ∃ E : Ex (Idx Λ σ T H ⊕ Wix Λ σ T d),
      Ex.size E ≤ CB (Λ := Λ) (σ := σ) T d p ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c →
        Ex.eval (Sum.elim (enc T H c) (wenc T d c)) E = enc T H (stepT M c) j := by
    intro j
    rcases j with l' | s' | ⟨k, i, g⟩ | ⟨k, i⟩
    · obtain ⟨E, hs, he⟩ := exists_ex_det (wenc T d) (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide ((stepT M c).l = l'))
        (fun x y hx hy h => by rw [(stepT_det_l T d M hd x y hx hy h).1])
      refine ⟨Ex.bind (fun w => .var (.inr w)) E, ?_, fun c hc _ => ?_⟩
      · rw [Ex.size_bind _ (fun _ => rfl)]; omega
      · rw [Ex.eval_bind]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (wenc T d) (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide ((stepT M c).var = s'))
        (fun x y hx hy h => by rw [(stepT_det_l T d M hd x y hx hy h).2])
      refine ⟨Ex.bind (fun w => .var (.inr w)) E, ?_, fun c hc _ => ?_⟩
      · rw [Ex.size_bind _ (fun _ => rfl)]; omega
      · rw [Ex.eval_bind]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (fun c => locenc T d p c k i.1)
        (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => symBit k (((stepT M c).stk k).reverse[i.1]?) g)
        (fun x y hx hy h => by rw [(locenc_det T d M p hd hp x y k i.1 hx hy h).1])
      refine ⟨Ex.bind (tau T H d p k i) E, ?_, fun c hc hb => ?_⟩
      · rw [Ex.size_bind _ (size_tau T H d p k i)]; omega
      · rw [Ex.eval_bind]
        have e : (fun v => Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v)) =
            locenc T d p c k i.1 := funext (eval_tau T H d p c hb k i)
        rw [e]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (fun c => locenc T d p c k i.1)
        (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide (i.1 < ((stepT M c).stk k).length))
        (fun x y hx hy h => by
          simp only [decide_eq_decide]; exact (locenc_det T d M p hd hp x y k i.1 hx hy h).2)
      refine ⟨Ex.bind (tau T H d p k i) E, ?_, fun c hc hb => ?_⟩
      · rw [Ex.size_bind _ (size_tau T H d p k i)]; omega
      · rw [Ex.eval_bind]
        have e : (fun v => Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v)) =
            locenc T d p c k i.1 := funext (eval_tau T H d p c hb k i)
        rw [e]; exact he c hc
  choose eB h1 h2 using key
  exact ⟨eB, h1, fun c hc hb j => h2 j c hc hb⟩

theorem sim_step (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, SP271.Machines.pushes (M l) ≤ p) :
    ∃ F : (Idx Λ σ T H → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H ⊕ Wix (K := K) Λ σ T d) * (7 * H + 1) +
        Fintype.card (Idx (K := K) Λ σ T H) * CB (Λ := Λ) (σ := σ) T d p) ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c → F (enc T H c) = enc T H (stepT M c) := by
  obtain ⟨eB, hs, he⟩ := exists_eB T H d p M hd hp
  have hA := sim_layer (eA (Λ := Λ) (σ := σ) T H d)
  have hB := sim_layer eB
  refine ⟨_, sim_mono (sim_comp hA hB) ?_, fun c hc hb => ?_⟩
  · apply add_le_add
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun b _ => size_eA T H d b)).trans ?_
      simp
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hs j)).trans ?_
      simp
  · funext j
    have e : (fun b => Ex.eval (enc T H c) (eA T H d b)) = Sum.elim (enc T H c) (wenc T d c) :=
      funext (eval_eA T H d c hb)
    simp only [e]
    exact he c hc hb j

end step

end SP271.Tableau

-- ===== module TableauRun =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Helpers/TableauRun.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-!
# A whole run of a stack machine as a layered circuit

Helper module (proofs only, no statement may use it).

* `sim_init`: the bits of the initial configuration on input bits `ρ`, a constant number of
  gates per bit.
* `run_bits`: for `n + p * tt ≤ H`, a `Sim` from the `n` input bits to the bits of the
  configuration after `tt` total steps, of size linear in `H` per step.
-/

open Turing

namespace SP271.Tableau

open SP271.Enum
open Classical

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section run

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
  [Fintype σ] (T : Set (Σ k, Γ k)) [Fintype T] (H d p : ℕ)
  (k₀ : K) (main : Λ) (s0 : σ) (ι : Bool → Γ k₀)

/-- The initial configuration on input bits `ρ`. -/
def initCfg {n : ℕ} (ρ : Fin n → Bool) : TM2.Cfg Γ Λ σ :=
  ⟨some main, s0, Function.update (fun _ => []) k₀ ((List.ofFn ρ).map ι)⟩

theorem init_det {n : ℕ} (ρ ρ' : Fin n → Bool) (k : K) (i : ℕ)
    (h : ∀ hi : i < n, ρ ⟨n - 1 - i, by omega⟩ = ρ' ⟨n - 1 - i, by omega⟩) :
    ((initCfg k₀ main s0 ι ρ).stk k).reverse[i]? =
      ((initCfg k₀ main s0 ι ρ').stk k).reverse[i]? := by
  by_cases hk : k = k₀
  · subst hk
    simp only [initCfg, Function.update_self]
    by_cases hi : i < n
    · rw [List.getElem?_reverse (by simpa using hi), List.getElem?_reverse (by simpa using hi)]
      simp only [List.length_map, List.length_ofFn, List.getElem?_map, List.getElem?_ofFn]
      rw [dif_pos (by omega), dif_pos (by omega)]
      simp only [Option.map_some]
      rw [h hi]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp [initCfg, Function.update_of_ne hk]

theorem init_len {n : ℕ} (ρ : Fin n → Bool) (k : K) :
    ((initCfg k₀ main s0 ι ρ).stk k).length = if k = k₀ then n else 0 := by
  by_cases hk : k = k₀
  · subst hk; simp [initCfg]
  · simp [initCfg, hk]

theorem sim_init (n : ℕ) :
    ∃ F : (Fin n → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H) * 14) ∧
      ∀ ρ, F ρ = enc T H (initCfg k₀ main s0 ι ρ) := by
  have key : ∀ j : Idx Λ σ T H, ∃ E : Ex (Fin n), Ex.size E ≤ 14 ∧
      ∀ ρ, Ex.eval ρ E = enc T H (initCfg k₀ main s0 ι ρ) j := by
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_28
    intro j
    rcases j with l | s | ⟨k, i, g⟩ | ⟨k, i⟩
    · exact ⟨.const (decide (some main = l)), by simp [Ex.size], fun ρ => rfl⟩
    · exact ⟨.const (decide (s0 = s)), by simp [Ex.size], fun ρ => rfl⟩
    · let v : Unit → Ex (Fin n) := fun _ =>
        if hi : i.1 < n then .var ⟨n - 1 - i.1, by omega⟩ else .const false
      have hv : ∀ u, Ex.size (v u) = 1 := by intro u; simp only [v]; split_ifs <;> rfl
      obtain ⟨E, hs, he⟩ := exists_ex_det (V := Unit)
        (fun ρ (_ : Unit) => Ex.eval ρ (v ())) (fun _ => True)
        (fun ρ => enc T H (initCfg k₀ main s0 ι ρ) (.inr (.inr (.inl (k, i, g)))))
        (fun x y _ _ hxy => by
          simp only [enc]
          rw [init_det k₀ main s0 ι x y k i.1]
          intro hi
          have := congrFun hxy ()
          simpa [v, hi, Ex.eval] using this)
      refine ⟨Ex.bind v E, ?_, fun ρ => ?_⟩
      · rw [Ex.size_bind v hv]; simp at hs; omega
      · rw [Ex.eval_bind]; exact he ρ trivial
    · refine ⟨.const (decide (i.1 < if k = k₀ then n else 0)), by simp [Ex.size], fun ρ => ?_⟩
      simp only [Ex.eval, enc, init_len]
  choose eI h1 h2 using key
  refine ⟨_, sim_mono (sim_layer eI) ?_, fun ρ => funext fun j => h2 j ρ⟩
  refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => h1 j)).trans ?_
  simp

private theorem wm__gh_jkivilin_a74bf933_28 : True := trivial

theorem stepT_len (M : Λ → TM2.Stmt Γ Λ σ)
    (hp : ∀ l, SP271.Machines.pushes (M l) ≤ p) (c : TM2.Cfg Γ Λ σ) (k : K) :
    ((stepT M c).stk k).length ≤ (c.stk k).length + p := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; omega
  | some l =>
    simp only [stepT, hl]
    exact (SP271.Machines.stepAux_length _ _ _ _).trans (by have := hp l; omega)

theorem stepT_good (M : Λ → TM2.Stmt Γ Λ σ) (hT : ∀ l, pushSet (M l) ⊆ T) (c : TM2.Cfg Γ Λ σ)
    (hc : Good T c.stk) : Good T (stepT M c).stk := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; exact hc
  | some l =>
    simp only [stepT, hl]
    exact good_stepAux T (M l) (hT l) c.var c.stk hc

theorem run_bits (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, SP271.Machines.pushes (M l) ≤ p) (hT : ∀ l, pushSet (M l) ⊆ T)
    (hι : ∀ b, (⟨k₀, ι b⟩ : Σ k, Γ k) ∈ T) (n tt : ℕ) (hH : n + p * tt ≤ H) :
    ∃ F : (Fin n → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H) * 14 +
        tt * (Fintype.card (Idx (K := K) Λ σ T H ⊕ Wix (K := K) Λ σ T d) * (7 * H + 1) +
          Fintype.card (Idx (K := K) Λ σ T H) * CB (Λ := Λ) (σ := σ) T d p)) ∧
      ∀ ρ, F ρ = enc T H ((stepT M)^[tt] (initCfg k₀ main s0 ι ρ)) := by
  obtain ⟨FI, hI, eI⟩ := sim_init T H k₀ main s0 ι n
  obtain ⟨FS, hS, eS⟩ := sim_step T H d p M hd hp
  refine ⟨fun ρ => FS^[tt] (FI ρ), sim_comp hI (sim_iter hS tt), fun ρ => ?_⟩
  -- invariants along the run
  have hgood : ∀ j, Good T ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)).stk := by
    intro j
    induction j with
    | zero =>
      intro k s hs
      by_cases hk : k = k₀
      · subst hk
        simp only [Function.iterate_zero, id, initCfg, Function.update_self, List.mem_map] at hs
        obtain ⟨b, _, rfl⟩ := hs
        exact hι b
      · simp [initCfg, Function.update_of_ne hk] at hs
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact stepT_good T M hT _ ih
  have hlen : ∀ j k, (((stepT M)^[j] (initCfg k₀ main s0 ι ρ)).stk k).length ≤ n + p * j := by
    intro j
    induction j with
    | zero =>
      intro k
      simp only [Function.iterate_zero, id, init_len]
      split_ifs <;> omega
    | succ j ih =>
      intro k
      rw [Function.iterate_succ_apply']
      have := stepT_len p M hp ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)) k
      have := ih k
      rw [Nat.mul_succ]; omega
  have main' : ∀ j, j ≤ tt →
      FS^[j] (FI ρ) = enc T H ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)) := by
    intro j
    induction j with
    | zero => intro _; simp [eI]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      apply eS _ (hgood j)
      intro k
      have := hlen j k
      have : p * j ≤ p * tt := Nat.mul_le_mul_left _ (by omega)
      omega
  exact main' tt le_rfl

end run

end SP271.Tableau

-- ===== module TableauFinal =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Helpers/TableauFinal.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-!
# DTIME(t) has circuits of size O((t + n + 1)^3)

Helper module (proofs only, no statement may use it).

`dtime_size`: the machine is simulated by `t n` layers of the step circuit of
`TableauStep`, on configurations of height at most `H = n + p * t n + 1`, from the bits of the
initial configuration; the answer is the bottom cell of the output stack. The symbols are
restricted to the finitely many that can ever be on a stack (`pushSet`, the input symbols and
the accepting output symbol). The size is `O(t n * H)`, below `c * (t n + n + 1) ^ 3`.
-/

open Turing

namespace SP271.Tableau

open SP271.Enum
open PEqualNP.CircuitLowerBounds
open Classical

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

theorem arith (A W0 CB P X Y tt : ℕ) (hY : Y ≤ P * X) (ht : tt ≤ X) (hX : 1 ≤ X) :
    14 * A * Y + tt * ((A * Y + W0) * (7 * Y) + A * Y * CB) ≤
      (14 * A * P + (A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by
  have hX2 : X ≤ X ^ 3 := by nlinarith [pow_le_pow_right₀ hX (show 1 ≤ 3 by norm_num), pow_one X]
  have h1 : 14 * A * Y + tt * ((A * Y + W0) * (7 * Y) + A * Y * CB) ≤
      14 * A * (P * X) + X * ((A * (P * X) + W0 * X) * (7 * (P * X)) + A * (P * X) * (CB * X)) := by
    have : W0 ≤ W0 * X := Nat.le_mul_of_pos_right _ hX
    have : CB ≤ CB * X := Nat.le_mul_of_pos_right _ hX
    gcongr
  refine h1.trans ?_
  have e : 14 * A * (P * X) + X * ((A * (P * X) + W0 * X) * (7 * (P * X)) + A * (P * X) * (CB * X))
      = 14 * A * P * X + ((A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by ring
  rw [e]
  have e2 : (14 * A * P + (A * P + W0) * 7 * P + A * P * CB) * X ^ 3 =
      14 * A * P * X ^ 3 + ((A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by ring
  rw [e2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hX2) _

theorem dtime_size (t : ℕ → ℕ) (L : Language Bool) (hL : L ∈ PEqualNP.Library.DTIME t) :
    ∃ c : ℕ, L ∈ SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) := by
  obtain ⟨f, hf, cm, hcm⟩ := hL
  let tm := cm.tm
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  let ι : Bool → tm.Γ tm.k₀ := cm.inputAlphabet.invFun
  let ι' : Bool → tm.Γ tm.k₁ := cm.outputAlphabet.invFun
  let T : Set (Σ k, tm.Γ k) := ((⋃ l, pushSet (tm.m l)) ∪
    Set.range (fun b => (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k))) ∪ {⟨tm.k₁, ι' true⟩}
  have hTfin : T.Finite :=
    ((Set.finite_iUnion fun l => pushSet_finite (tm.m l)).union (Set.finite_range _)).union
      (Set.finite_singleton _)
  letI : Fintype T := hTfin.fintype
  have hT : ∀ l, pushSet (tm.m l) ⊆ T := fun l x hx =>
    Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩))
  have hι : ∀ b, (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k) ∈ T := fun b => Or.inl (Or.inr ⟨b, rfl⟩)
  have hgT : (⟨tm.k₁, ι' true⟩ : Σ k, tm.Γ k) ∈ T := Or.inr rfl
  let d : ℕ := Finset.univ.sup fun l => pops (tm.m l)
  let p : ℕ := SP271.Machines.maxPush tm
  have hd : ∀ l, pops (tm.m l) ≤ d := fun l =>
    Finset.le_sup (f := fun l => pops (tm.m l)) (Finset.mem_univ l)
  have hp : ∀ l, SP271.Machines.pushes (tm.m l) ≤ p := fun l =>
    Finset.le_sup (f := fun l => SP271.Machines.pushes (tm.m l)) (Finset.mem_univ l)
  let A : ℕ := Fintype.card (Option tm.Λ) + Fintype.card tm.σ +
    Fintype.card tm.K * Fintype.card T + Fintype.card tm.K
  let W0 : ℕ := Fintype.card (Wix (K := tm.K) tm.Λ tm.σ T d)
  let C0 : ℕ := CB (Λ := tm.Λ) (σ := tm.σ) T d p
  let P : ℕ := p + 2
  refine ⟨14 * A * P + (A * P + W0) * 7 * P + A * P * C0, fun n => ?_⟩
  let H : ℕ := n + p * t n + 1
  obtain ⟨F, hF, eF⟩ := run_bits T H d p tm.k₀ tm.main tm.initialState ι tm.m hd hp hT hι n
    (t n) (by omega)
  obtain ⟨gs, w', hbasic, hlen, hsem⟩ := hF n (fun i : Fin n => i.1)
  let gT : T := ⟨⟨tm.k₁, ι' true⟩, hgT⟩
  let oIdx : Idx (K := tm.K) tm.Λ tm.σ T H := .inr (.inr (.inl (tm.k₁, ⟨0, by omega⟩, gT)))
  refine ⟨⟨gs, w' oIdx⟩, hbasic, ?_, ?_⟩
  · -- size
    change gs.length ≤ _
    refine hlen.trans ?_
    have hcI : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) ≤ A * (H + 1) := by
      simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, A]
      nlinarith
    have hcIW : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H ⊕ Wix (K := tm.K) tm.Λ tm.σ T d) ≤
        A * (H + 1) + W0 := by
      rw [Fintype.card_sum]; omega
    have h7 : 7 * H + 1 ≤ 7 * (H + 1) := by omega
    have step1 : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * 14 +
        t n * (Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H ⊕ Wix (K := tm.K) tm.Λ tm.σ T d) *
          (7 * H + 1) + Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * C0) ≤
        14 * A * (H + 1) + t n * ((A * (H + 1) + W0) * (7 * (H + 1)) + A * (H + 1) * C0) := by
      have : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * 14 ≤ 14 * A * (H + 1) := by
        nlinarith
      gcongr
    refine step1.trans (arith A W0 C0 P (t n + n + 1) (H + 1) (t n) ?_ (by omega) (by omega))
    simp only [H, P]
    nlinarith
  · -- correctness
    intro x hx
    subst hx
    let ρ : Fin x.length → Bool := fun i => x[i.1]
    have hrep : Rep x (fun i : Fin x.length => i.1) ρ := by
      intro i
      refine ⟨i.2, ?_⟩
      simp [ρ, List.getD_eq_getElem?_getD]
    have hout := (hsem x ρ rfl hrep oIdx).2
    rw [eF] at hout
    -- the run of the machine
    have hrun := cm.outputsFun x
    obtain ⟨⟨s, hs⟩, hsm⟩ := hrun
    have hinit : initList tm (List.map cm.inputAlphabet.invFun x) =
        initCfg tm.k₀ tm.main tm.initialState ι ρ := by
      rw [SP271.Machines.initList_eq]
      simp only [initCfg, ρ, List.ofFn_getElem]
      rfl
    have hfinal : (stepT tm.m)^[t x.length] (initCfg tm.k₀ tm.main tm.initialState ι ρ) =
        haltList tm [ι' (f x)] := by
      rw [← hinit]
      exact iterate_stepT tm.m s _ _ hs rfl _ (hsm.trans (hcm _))
    rw [hfinal] at hout
    change Circuit.eval _ x = true ↔ x ∈ L
    unfold Circuit.eval
    rw [run_wires]
    change (run gs x).getD (w' oIdx) false = true ↔ x ∈ L
    rw [hout]
    refine Iff.trans ?_ (hf x).symm
    simp only [oIdx, enc, SP271.Machines.haltList_eq, Function.update_self,
      List.reverse_singleton, symBit, gT, decide_eq_true_eq]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Sigma.mk.injEq,
      heq_eq_eq, true_and]
    constructor
    · intro h; exact cm.outputAlphabet.symm.injective h
    · intro h; rw [h]

end SP271.Tableau

-- ===== module PUnion =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/L004.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271), imports narrowed to Mathlib and PEqualNP.Defs modules. -/

/-- P is the union of DTIME(n^k + k). -/
theorem SP271.P_eq_union_DTIME : ∀ L : Language Bool, L ∈ PEqualNP.Library.P ↔
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_29
    ∃ k : ℕ, L ∈ PEqualNP.Library.DTIME (fun n : ℕ => n ^ k + k) := by
  intro L
  -- every polynomial with natural coefficients is below some n^k + k
  have bound : ∀ p : Polynomial ℕ, ∃ k : ℕ, ∀ n : ℕ, Polynomial.eval n p ≤ n ^ k + k := by
    intro p
    have small : ∀ (n e : ℕ), n < 2 → n ^ e ≤ 1 := fun n e hn => by
      have := Nat.pow_le_pow_left (show n ≤ 1 by omega) e
      rwa [Nat.one_pow] at this
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨a + b + 2, fun n => ?_⟩
      rw [Polynomial.eval_add]
      have h1 := ha n
      have h2 := hb n
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have e1 := small n a hn
        have e2 := small n b hn
        omega
      · have pa : n ^ a ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
        have pb : n ^ b ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
        have ps : n ^ (a + b + 1) = n ^ (a + b) * n := Nat.pow_succ ..
        have pt : n ^ (a + b + 1) ≤ n ^ (a + b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 * n ^ (a + b) ≤ n ^ (a + b) * n := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hn
        omega
    | monomial d c =>
      refine ⟨d + c, fun n => ?_⟩
      rw [Polynomial.eval_monomial]
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have e1 := small n d hn
        calc c * n ^ d ≤ c * 1 := Nat.mul_le_mul_left _ e1
          _ ≤ n ^ (d + c) + (d + c) := by omega
      · have hc : c ≤ n ^ c := (Nat.lt_pow_self (by omega)).le
        calc c * n ^ d ≤ n ^ c * n ^ d := Nat.mul_le_mul_right _ hc
          _ = n ^ (d + c) := by rw [Nat.add_comm, Nat.pow_add]
          _ ≤ n ^ (d + c) + (d + c) := Nat.le_add_right _ _
  constructor
  · rintro ⟨f, hf, ⟨c⟩⟩
    obtain ⟨k, hk⟩ := bound c.time
    exact ⟨k, f, hf, c.toTM2ComputableInTime, hk⟩
  · rintro ⟨k, f, hf, c, hc⟩
    refine ⟨f, hf, ⟨⟨c.toTM2ComputableAux, Polynomial.X ^ k + Polynomial.C k, fun a => ?_⟩⟩⟩
    refine ⟨(c.outputsFun a).toEvalsTo, (c.outputsFun a).steps_le_m.trans ((hc _).trans ?_)⟩
    simp

-- ===== module Circuits =====

/-!
# Polynomial time has polynomial-size circuits

`P_subset_PPoly`, an input-substitution lemma for circuits (each input of the old circuit is fed by an input of
the new one or by a constant, at the cost of two gates), and `pair_circuit`: a polynomial-time relation on
`encodePair` has, for all lengths `n` and `ℓ`, a fan-in-two circuit of polynomial size on the `n + ℓ` inputs
`x ++ w` deciding `(x, w) ∈ R`. The tableau construction itself is `SP271.Tableau.dtime_size`, copied from
pequalnp-proofs main.
-/

namespace SP271

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271.Machines

/-- **P ⊆ P/poly** on the house definitions. -/
theorem P_subset_PPoly : PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly := by
  intro L hL
  obtain ⟨k, hk⟩ := (SP271.P_eq_union_DTIME L).1 hL
  obtain ⟨c, hc⟩ := Tableau.dtime_size _ L hk
  refine ⟨Polynomial.C c * (Polynomial.X ^ k + Polynomial.C k + Polynomial.X + 1) ^ 3, ?_⟩
  have : (fun n : ℕ => (Polynomial.C c * (Polynomial.X ^ k + Polynomial.C k + Polynomial.X + 1) ^ 3).eval n) =
      fun n : ℕ => c * (n ^ k + k + n + 1) ^ 3 := by
    funext n; simp
  rw [this]
  exact hc

/-! ## Substituting the inputs of a circuit -/

/-- Where wire `r` of the old circuit (on `N` inputs) goes in the new one (on `M` inputs, then the constants
`true` at `M` and `false` at `M + 1`, then the gates). -/
def reW (N M : ℕ) (σ : ℕ → ℕ) (r : ℕ) : ℕ := if r < N then σ r else r - N + (M + 2)

/-- The circuit with its inputs substituted. -/
def substC (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) : Circuit :=
  ⟨⟨GateOp.not, []⟩ :: ⟨GateOp.not, [M]⟩ ::
    C.gates.map (fun g => ⟨g.op, g.inputs.map (reW N M σ)⟩), reW N M σ C.output⟩

private theorem wm__gh_jkivilin_a74bf933_29 : True := trivial

theorem getD_snoc' (l : List Bool) (b : Bool) (r : ℕ) :
    (l ++ [b]).getD r false =
      if r < l.length then l.getD r false else if r = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem subst_fold (N M : ℕ) (σ : ℕ → ℕ) (hσ : ∀ r, r < N → σ r < M + 2) :
    ∀ (gs : List Gate) (W V : List Bool) (k : ℕ), W.length = N + k → V.length = M + 2 + k →
    (∀ r, V.getD (reW N M σ r) false = W.getD r false) →
    ∀ r, ((gs.map (fun g => (⟨g.op, g.inputs.map (reW N M σ)⟩ : Gate))).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) V).getD
          (reW N M σ r) false =
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W).getD r false
  | [], W, V, k, _, _, h => by simpa using h
  | g :: gs, W, V, k, hW, hV, h => by
      simp only [List.map_cons, List.foldl_cons]
      refine subst_fold N M σ hσ gs _ _ (k + 1) (by simp [hW]; omega) (by simp [hV]; omega) ?_
      intro r
      have hval : (List.map (fun i => V.getD i false) (List.map (reW N M σ) g.inputs)) =
          List.map (fun i => W.getD i false) g.inputs := by
        rw [List.map_map]
        exact List.map_congr_left (fun i _ => h i)
      rw [hval, getD_snoc', getD_snoc', hV, hW]
      by_cases hr : r < N
      · have h1 := hσ r hr
        have e : reW N M σ r = σ r := by simp [reW, hr]
        rw [e, if_pos (by omega), if_pos (by omega), ← e]
        exact h r
      · have e : reW N M σ r = r - N + (M + 2) := by simp [reW, hr]
        by_cases h2 : r < N + k
        · rw [if_pos (by rw [e]; omega), if_pos h2]
          exact h r
        · rw [if_neg (by rw [e]; omega), if_neg h2]
          by_cases h3 : r = N + k
          · rw [if_pos (by rw [e]; omega), if_pos h3]
          · rw [if_neg (by rw [e]; omega), if_neg h3]

/-- **Input substitution.** If every input `r < N` of `C` is fed from position `σ r` of `y ++ [true, false]`
and that position carries the bit `z[r]`, the substituted circuit on `y` computes what `C` computes on `z`. -/
theorem subst_eval (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) (y z : List Bool) (hy : y.length = M)
    (hz : z.length = N) (hσ : ∀ r, r < N → σ r < M + 2)
    (hv : ∀ r, r < N → (y ++ [true, false]).getD (σ r) false = z.getD r false) :
    (substC N M σ C).eval y = C.eval z := by
  simp only [Circuit.eval, Circuit.wires, substC, List.foldl_cons]
  have h0 : (y ++ [GateOp.not.eval (List.map (fun i => y.getD i false) [])]) ++
      [GateOp.not.eval (List.map (fun i =>
        (y ++ [GateOp.not.eval (List.map (fun i => y.getD i false) [])]).getD i false) [M])] =
      y ++ [true, false] := by
    simp [GateOp.eval, List.getD_eq_getElem?_getD, ← hy]
  rw [h0]
  refine subst_fold N M σ hσ C.gates z (y ++ [true, false]) 0 (by simp [hz]) (by simp [hy]) ?_ C.output
  intro r
  by_cases hr : r < N
  · have e : reW N M σ r = σ r := by simp [reW, hr]
    rw [e]; exact hv r hr
  · have e : reW N M σ r = r - N + (M + 2) := by simp [reW, hr]
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [hy]), List.getElem?_eq_none (by simp [hz]; omega)]

theorem subst_fanIn (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) (h : FanInTwo C) :
    FanInTwo (substC N M σ C) := by
  intro g hg
  simp only [substC, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | rfl | ⟨g', hg', rfl⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨(h g' hg').1, by simpa using (h g' hg').2⟩

theorem subst_size (N M : ℕ) (σ : ℕ → ℕ) (C : Circuit) : (substC N M σ C).size = C.size + 2 := by
  simp [substC, Circuit.size]

/-! ## Circuits for pair relations -/

theorem pr_getD : ∀ (x w : List Bool) (r : ℕ), (pr x w).getD r false =
    if r < 2 * x.length then (if r % 2 = 0 then true else x.getD (r / 2) false)
    else if r = 2 * x.length then false else w.getD (r - 2 * x.length - 1) false
  | [], w, 0 => by simp [pr]
  | [], w, r + 1 => by simp [pr]
  | b :: x, w, 0 => by
      have e : pr (b :: x) w = true :: b :: pr x w := by simp [pr]
      have c : 0 < 2 * (b :: x).length := by simp
      rw [e, if_pos c]
      simp
  | b :: x, w, 1 => by
      have e : pr (b :: x) w = true :: b :: pr x w := by simp [pr]
      have c : 1 < 2 * (b :: x).length := by simp; omega
      rw [e, if_pos c]
      simp
  | b :: x, w, r + 2 => by
      have ih := pr_getD x w r
      have e : pr (b :: x) w = true :: b :: pr x w := by simp [pr]
      rw [e, List.getD_cons_succ, List.getD_cons_succ, ih]
      have h1 : (r + 2) % 2 = r % 2 := by omega
      have h2 : (r + 2) / 2 = r / 2 + 1 := by omega
      have h3 : (b :: x).getD ((r + 2) / 2) false = x.getD (r / 2) false := by
        rw [h2, List.getD_cons_succ]
      have c1 : (r + 2 < 2 * (x.length + 1)) ↔ r < 2 * x.length := by omega
      have c2 : (r + 2 = 2 * (x.length + 1)) ↔ r = 2 * x.length := by omega
      have c3 : r + 2 - 2 * (x.length + 1) - 1 = r - 2 * x.length - 1 := by omega
      rw [h1, h3]
      simp only [List.length_cons, c1, c2, c3]

/-- The wiring from the inputs `x ++ w` (with `|x| = n`) to the code `pr x w`. -/
def prWire (n ℓ : ℕ) (r : ℕ) : ℕ :=
  if r < 2 * n then (if r % 2 = 0 then n + ℓ else r / 2)
  else if r = 2 * n then n + ℓ + 1 else n + (r - 2 * n - 1)

/-- **A polynomial-time relation on pairs has polynomial-size circuits on the concatenated inputs.** -/
theorem pair_circuit (R : Set (List Bool × List Bool))
    (hR : DecidableInPolyTime encodePair R) :
    ∃ c d : ℕ, ∀ n ℓ : ℕ, ∃ C : Circuit, FanInTwo C ∧ C.size ≤ c * (n + ℓ + 1) ^ d ∧
      ∀ x w : List Bool, x.length = n → w.length = ℓ → (C.eval (x ++ w) = true ↔ (x, w) ∈ R) := by
  obtain ⟨f, hf, hc⟩ := hR
  have hP : ({z : List Bool | f (fstS z, sndS z) = true} : Language Bool) ∈ P :=
    P_of_PT (b := fun z => f (fstS z, sndS z)) (PT.of_pair_dec hc)
  obtain ⟨p, hp⟩ := P_subset_PPoly hP
  refine ⟨(∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * 2 ^ p.natDegree + 2, p.natDegree,
    fun n ℓ => ?_⟩
  obtain ⟨C0, hfan, hsize, hdec⟩ := hp (2 * n + 1 + ℓ)
  refine ⟨substC (2 * n + 1 + ℓ) (n + ℓ) (prWire n ℓ) C0, subst_fanIn _ _ _ C0 hfan, ?_, ?_⟩
  · rw [subst_size]
    have h1 := poly_bound p (2 * n + 1 + ℓ)
    have h2 : (2 * n + 1 + ℓ + 1) ^ p.natDegree ≤ (2 * (n + ℓ + 1)) ^ p.natDegree :=
      Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at h2
    have h3 := Nat.mul_le_mul_left (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) h2
    have h4 : 1 ≤ (n + ℓ + 1) ^ p.natDegree := Nat.one_le_pow _ _ (by omega)
    have e : ((∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * 2 ^ p.natDegree + 2) *
        (n + ℓ + 1) ^ p.natDegree =
        (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) *
          (2 ^ p.natDegree * (n + ℓ + 1) ^ p.natDegree) + 2 * (n + ℓ + 1) ^ p.natDegree := by ring
    rw [e]
    have h5 : C0.size ≤ p.eval (2 * n + 1 + ℓ) := hsize
    omega
  · intro x w hx hw
    have hsub := subst_eval (2 * n + 1 + ℓ) (n + ℓ) (prWire n ℓ) C0 (x ++ w) (pr x w)
      (by simp [hx, hw]) (by rw [pr_length, hx, hw])
      (fun r hr => by unfold prWire; split_ifs <;> omega)
      (fun r hr => by
        rw [pr_getD, hx]
        unfold prWire
        simp only [List.getD_eq_getElem?_getD]
        by_cases h1 : r < 2 * n
        · rw [if_pos h1, if_pos h1]
          by_cases h2 : r % 2 = 0
          · rw [if_pos h2, if_pos h2, List.getElem?_append_right (by simp [hx, hw])]
            simp [hx, hw]
          · rw [if_neg h2, if_neg h2, List.append_assoc,
              List.getElem?_append_left (by rw [hx]; omega)]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : r = 2 * n
          · rw [if_pos h2, if_pos h2, List.getElem?_append_right (by simp [hx, hw])]
            simp [hx, hw]
          · rw [if_neg h2, if_neg h2, List.append_assoc,
              List.getElem?_append_right (by rw [hx]; omega),
              List.getElem?_append_left (by rw [hx, hw]; omega), hx]
            congr 2
            omega)
    rw [hsub, hdec (pr x w) (by rw [pr_length, hx, hw])]
    show f (fstS (pr x w), sndS (pr x w)) = true ↔ _
-- github.com/jkivilin/pequalnp-related-findings · machine-kit/handin/prop10_circuits.lean · wm__gh_jkivilin_a74bf933_30
    rw [fstS_pr, sndS_pr]
    exact (hf (x, w)).symm

end SP271


-- ===== module Prop10 =====

/-! Proposal 10: polynomial time has polynomial-size circuits, for languages and for pair relations.
The tableau construction is that of pequalnp-proofs main (Library/Helpers/Tableau*), restated over Defs. -/

theorem SP271.prop_P_sub_PPoly : PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly :=
  SP271.P_subset_PPoly

private theorem wm__gh_jkivilin_a74bf933_30 : True := trivial

theorem SP271.prop_pair_circuit (R : Set (List Bool × List Bool))
    (hR : PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R) :
    ∃ c d : ℕ, ∀ n ℓ : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ c * (n + ℓ + 1) ^ d ∧
      ∀ x w : List Bool, x.length = n → w.length = ℓ → (C.eval (x ++ w) = true ↔ (x, w) ∈ R) :=
  SP271.pair_circuit R hR

theorem SP271.prop_dtime_size (t : ℕ → ℕ) (L : Language Bool)
    (hL : L ∈ PEqualNP.Library.DTIME t) :
    ∃ c : ℕ, L ∈ PEqualNP.CircuitLowerBounds.SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) :=
  SP271.Tableau.dtime_size t L hL


#print axioms SP271.prop_P_sub_PPoly
#print axioms SP271.prop_pair_circuit
#print axioms SP271.prop_dtime_size

-- End of machine-kit/handin/prop10_circuits.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_a74bf933
