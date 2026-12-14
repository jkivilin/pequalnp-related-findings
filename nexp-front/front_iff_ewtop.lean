import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.CircuitLowerBounds

/-
  nexp-front/front_iff_ewtop.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f3c76358.
-/

/-! Single file: SP271 modules Run, Compose, ComposeRun, FilterMap, TwoPass, First, FirstRun, FirstPoly, Iter, IterRun, IterMeasure, Transducer, Pairing, Mul, LenLE, Reverse, ConstList, PT, Bits, Split, Scan, Table, Census, CensusCard, Within, Closure, FPT; then SP272 modules HardPrefix, Restrict, Advice, Forward, ForwardTop.
Copied from pequalnp-proofs main, lean/PEqualNP/Library/Machines (Apache-2.0), namespace renamed: Run, Compose, ComposeRun, FilterMap, TwoPass, First, FirstRun, FirstPoly, Iter, IterRun, IterMeasure, Transducer, Pairing, Mul, LenLE, Reverse, ConstList. -/

-- ===== SP271 module Run =====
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

-- ===== SP271 module Compose =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_1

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

private theorem wm__gh_jkivilin_f3c76358_1 : True := trivial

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

-- ===== SP271 module ComposeRun =====
/- Copied from pequalnp-proofs (main), lean/PEqualNP/Library/Machines/ComposeRun.lean, Apache-2.0; credit: the pequalnp-proofs authors.
   Changes: module and namespace renamed (SP271.Machines), imports narrowed to Mathlib and PEqualNP.Defs.Base. -/

/-!
# The composite machine computes the composition in polynomial time

Helper module (proofs only, no statement may use it). The run of `comp M1 M2 φ d` is the run of
`M1`, then the two transfer loops, then the run of `M2`. The output of `M1` is no longer than the
input plus `maxPush M1` per step, which keeps the whole run polynomial.
-/
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_2

namespace SP271.Machines

open Turing

variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)

/-- Configurations of the composite. -/
abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)

private theorem wm__gh_jkivilin_f3c76358_2 : True := trivial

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

-- ===== SP271 module FilterMap =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_3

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

private theorem wm__gh_jkivilin_f3c76358_3 : True := trivial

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

-- ===== SP271 module TwoPass =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_4

namespace SP271.Machines

open Turing

/-- The five stacks: input, three temporary stacks, output. -/
inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq

private theorem wm__gh_jkivilin_f3c76358_4 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_5
    cases hφ : φ₁ x <;> simp [hφ]

private theorem wm__gh_jkivilin_f3c76358_5 : True := trivial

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

-- ===== SP271 module First =====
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

-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_6
private theorem wm__gh_jkivilin_f3c76358_6 : True := trivial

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

-- ===== SP271 module FirstRun =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_7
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

private theorem wm__gh_jkivilin_f3c76358_7 : True := trivial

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

-- ===== SP271 module FirstPoly =====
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

-- ===== SP271 module Iter =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_8

open Turing

/-- The four extra stacks. -/
inductive IX
  | I | C | T | O
  deriving DecidableEq

private theorem wm__gh_jkivilin_f3c76358_8 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_9

-- ===== SP271 module IterRun =====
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

private theorem wm__gh_jkivilin_f3c76358_9 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_10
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

-- ===== SP271 module IterMeasure =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_11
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

private theorem wm__gh_jkivilin_f3c76358_11 : True := trivial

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

-- ===== SP271 module Transducer =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_12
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

private theorem wm__gh_jkivilin_f3c76358_12 : True := trivial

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

-- ===== SP271 module Pairing =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_13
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

-- ===== SP271 module Mul =====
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

private theorem wm__gh_jkivilin_f3c76358_13 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_14

/-- Configurations of the machine. -/
abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)

/-- One step of the machine on an optional configuration. -/
abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)

/-! ### Single steps -/

theorem split_inl (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inl y :: i) a b c o⟩) =
      some ⟨some .split, some true, mstk i (true :: a) b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

private theorem wm__gh_jkivilin_f3c76358_14 : True := trivial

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

-- ===== SP271 module LenLE =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_15

private theorem wm__gh_jkivilin_f3c76358_15 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_16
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

private theorem wm__gh_jkivilin_f3c76358_16 : True := trivial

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

-- ===== SP271 module Reverse =====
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_17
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

-- ===== SP271 module ConstList =====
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

private theorem wm__gh_jkivilin_f3c76358_17 : True := trivial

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

-- ===== SP271 module PT =====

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_18
  | cons b y ih => simp [fstRun2, pδ, ih]

private theorem wm__gh_jkivilin_f3c76358_18 : True := trivial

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


-- ===== SP271 module Bits =====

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_19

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

private theorem wm__gh_jkivilin_f3c76358_19 : True := trivial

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


-- ===== SP271 module Split =====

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_20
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

private theorem wm__gh_jkivilin_f3c76358_20 : True := trivial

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


-- ===== SP271 module Scan =====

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


-- ===== SP271 module Table =====

-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_21
/-!
# Row indices of a truth table as binary counters

`tableIndex y` (of `PEqualNP.Defs.MetaComplexity`) is the value of `List.ofFn y` read least significant bit
first; the row counter of the scan reaches `List.ofFn y` after `tableIndex y` increments from zero; and the
rows with a `true` entry are counted by `List.count`.
-/

namespace SP271

open PEqualNP.MetaComplexity

private theorem wm__gh_jkivilin_f3c76358_21 : True := trivial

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


-- ===== SP271 module Census =====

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


-- ===== SP271 module CensusCard =====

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

-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_22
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

private theorem wm__gh_jkivilin_f3c76358_22 : True := trivial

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


-- ===== SP271 module Within =====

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_23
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

private theorem wm__gh_jkivilin_f3c76358_23 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_24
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
  · rintro ⟨f, hf, h⟩
    exact (dec_iff ea S _).mpr ⟨f, hf, (cw_time_iff ea _ f t).mpr h⟩

end SP271


-- ===== SP271 module Closure =====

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

private theorem wm__gh_jkivilin_f3c76358_24 : True := trivial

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


-- ===== SP271 module FPT =====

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_25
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


-- ===== SP272 module HardPrefix =====

/-!
# Hard prefixes from the census specification

If a pair relation `R` meets the census specification of hub card ec9782f7518a for a language `L`, and `L` is
outside `PPoly`, then for every `k` there are arbitrarily large `n` with a census `x` of `n + 1` bits such that
some transcript passes and the first `2 ^ n` bits of every passing transcript are a truth table with no circuit
of at most `n ^ k` gates.

Part A proves, from the definitions alone, that every language has some fan-in-two circuit at every length
(no size bound is needed); Part B is the transfer.
-/

namespace SP272

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! ## Part A: every language has a circuit at every length -/

/-- Wire values of a gate list on an input (the fold of `Circuit.wires`). -/
def W (G : List Gate) (x : List Bool) : List Bool :=
  G.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- AND, OR, NOT gates of fan-in at most two. -/
def Good (G : List Gate) : Prop :=
  ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private theorem wm__gh_jkivilin_f3c76358_25 : True := trivial

theorem W_snoc (G : List Gate) (g : Gate) (x : List Bool) :
    W (G ++ [g]) x = W G x ++ [g.op.eval (g.inputs.map fun i => (W G x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (G : List Gate) (x : List Bool) : (W G x).length = x.length + G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton G g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (G : List Gate) (x : List Bool) (i : ℕ) (v : Bool) (h : (W G x)[i]? = some v) :
    ∀ E : List Gate, (W (G ++ E) x)[i]? = some v := by
  intro E
  induction E using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton E g ih =>
    rw [← List.append_assoc, W_snoc]
    have hi : i < (W (G ++ E) x).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at ih
      exact absurd ih (by simp)
    rw [List.getElem?_append_left hi]
    exact ih

/-- Wire `i` of `G` carries `F` on inputs of length `n`. -/
def Has (n : ℕ) (G : List Gate) (i : ℕ) (F : List Bool → Bool) : Prop :=
  ∀ x : List Bool, x.length = n → (W G x)[i]? = some (F x)

/-- Any good gate list can be extended to one carrying `F`. -/
def Reach (n : ℕ) (F : List Bool → Bool) : Prop :=
  ∀ G : List Gate, Good G → ∃ (E : List Gate) (i : ℕ), Good E ∧ Has n (G ++ E) i F

theorem Has.getD {n : ℕ} {G : List Gate} {i : ℕ} {F : List Bool → Bool} (h : Has n G i F)
    (x : List Bool) (hx : x.length = n) : (W G x).getD i false = F x := by
  rw [List.getD_eq_getElem?_getD, h x hx]
  rfl

theorem good_append {G E : List Gate} (hG : Good G) (hE : Good E) : Good (G ++ E) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hG g h
  · exact hE g h

theorem reach_congr {n : ℕ} {F F' : List Bool → Bool} (h : ∀ x, x.length = n → F x = F' x)
    (hF : Reach n F) : Reach n F' := by
  intro G hG
  obtain ⟨E, i, hE, hH⟩ := hF G hG
  exact ⟨E, i, hE, fun x hx => by rw [← h x hx]; exact hH x hx⟩

/-- One more gate reading two carried wires. -/
theorem reach_gate {n : ℕ} {F1 F2 : List Bool → Bool} (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : Reach n F1) (h2 : Reach n F2) : Reach n (fun x => op.eval [F1 x, F2 x]) := by
  intro G hG
  obtain ⟨E1, i1, hE1, hH1⟩ := h1 G hG
  obtain ⟨E2, i2, hE2, hH2⟩ := h2 (G ++ E1) (good_append hG hE1)
  have hH1' : Has n (G ++ E1 ++ E2) i1 F1 := fun x hx => W_prefix _ x i1 _ (hH1 x hx) E2
  refine ⟨E1 ++ E2 ++ [⟨op, [i1, i2]⟩], n + (G ++ E1 ++ E2).length, ?_, ?_⟩
  · refine good_append (good_append hE1 hE2) ?_
    intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    exact ⟨hop, by simp⟩
  · intro x hx
    have e : G ++ (E1 ++ E2 ++ [⟨op, [i1, i2]⟩]) = (G ++ E1 ++ E2) ++ [⟨op, [i1, i2]⟩] := by
      simp [List.append_assoc]
    rw [e, W_snoc]
    have hl : (W (G ++ E1 ++ E2) x).length = n + (G ++ E1 ++ E2).length := by
      rw [W_length, hx]
    rw [← hl, List.getElem?_concat_length]
    simp only [List.map_cons, List.map_nil, hH1'.getD x hx, hH2.getD x hx]

theorem reach_and {n : ℕ} {F1 F2 : List Bool → Bool} (h1 : Reach n F1) (h2 : Reach n F2) :
    Reach n (fun x => F1 x && F2 x) :=
  reach_congr (fun x _ => by simp [GateOp.eval]) (reach_gate GateOp.and (by simp) h1 h2)

theorem reach_or {n : ℕ} {F1 F2 : List Bool → Bool} (h1 : Reach n F1) (h2 : Reach n F2) :
    Reach n (fun x => F1 x || F2 x) :=
  reach_congr (fun x _ => by simp [GateOp.eval]) (reach_gate GateOp.or (by simp) h1 h2)

theorem reach_not {n : ℕ} {F : List Bool → Bool} (h : Reach n F) : Reach n (fun x => !F x) :=
  reach_congr (fun x _ => by simp [GateOp.eval]) (reach_gate GateOp.not (by simp) h h)

theorem reach_input {n : ℕ} (i : ℕ) (hi : i < n) : Reach n (fun x => x.getD i false) := by
  intro G _
  refine ⟨[], i, fun g hg => by simp at hg, fun x hx => ?_⟩
  have h0 : (W [] x)[i]? = some (x.getD i false) := by
    have : i < x.length := by omega
    simp [W, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  simpa using W_prefix [] x i _ h0 G

theorem reach_const {n : ℕ} (hn : 0 < n) (b : Bool) : Reach n (fun _ => b) := by
  have h0 := reach_input (n := n) 0 hn
  cases b
  · exact reach_congr (fun x _ => by simp) (reach_and h0 (reach_not h0))
  · exact reach_congr (fun x _ => by simp) (reach_or h0 (reach_not h0))

/-- Shannon expansion on the first `m` coordinates. -/
theorem reach_dep {n : ℕ} (hn : 0 < n) : ∀ m : ℕ, m ≤ n → ∀ F : List Bool → Bool,
    (∀ x y : List Bool, x.length = n → y.length = n → x.take m = y.take m → F x = F y) →
    Reach n F
  | 0, _, F, hF =>
    reach_congr (fun x hx => (hF x (List.replicate n false) hx (by simp) (by simp)).symm)
      (reach_const hn (F (List.replicate n false)))
  | m + 1, hm, F, hF => by
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_26
    have hdep : ∀ b : Bool, ∀ x y : List Bool, x.length = n → y.length = n →
        x.take m = y.take m → F (x.set m b) = F (y.set m b) := by
      intro b x y hx hy hxy
      refine hF _ _ (by simp [hx]) (by simp [hy]) ?_
      have hxm : m < x.length := by omega
      have hym : m < y.length := by omega
      rw [List.take_succ, List.take_succ, List.take_set_of_le (le_refl m),
        List.take_set_of_le (le_refl m), hxy]
      simp [hxm, hym]
    have r0 := reach_dep hn m (by omega) (fun x => F (x.set m false)) (hdep false)
    have r1 := reach_dep hn m (by omega) (fun x => F (x.set m true)) (hdep true)
    have ri := reach_input (n := n) m (by omega)
    refine reach_congr ?_ (reach_or (reach_and ri r1) (reach_and (reach_not ri) r0))
    intro x hx
    have hxm : m < x.length := by omega
    have hset : x.set m (x.getD m false) = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxm]
      simp
    cases hb : x.getD m false
    · rw [hb] at hset; simp [hset]
    · rw [hb] at hset; simp [hset]

/-- Every language is decided at every length by some fan-in-two circuit. -/
theorem exists_circuit (L : Language Bool) (n : ℕ) :
    ∃ C : Circuit, FanInTwo C ∧ C.Decides L n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases h : ([] : List Bool) ∈ L
    · refine ⟨⟨[⟨GateOp.and, []⟩], 0⟩, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        exact ⟨by simp, by simp⟩
      · intro x hx
        have : x = [] := List.length_eq_zero_iff.mp hx
        subst this
        simp [Circuit.eval, Circuit.wires, GateOp.eval, h]
    · refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, ?_⟩
      intro x hx
      have : x = [] := List.length_eq_zero_iff.mp hx
      subst this
      simp [Circuit.eval, Circuit.wires, h]
  · obtain ⟨E, i, hE, hH⟩ := reach_dep hn n le_rfl (fun x => decide (x ∈ L))
      (fun x y hx hy h => by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
        rw [h]) [] (fun g hg => by simp at hg)
    refine ⟨⟨E, i⟩, hE, fun x hx => ?_⟩
    have := Has.getD hH x hx
    simp only [List.nil_append] at this
    show (W E x).getD i false = true ↔ _
    rw [this]
    simp

/-! ## Part B: the transfer -/

/-- **Hard prefixes from the census specification.** -/
theorem hard_prefix (L : Language Bool) (hL : L ∉ PPoly)
    (R : Set (List Bool × List Bool)) (a : ℕ)
    (spec : ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool),
          (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
          ∃ x : List Bool, x.length = n+1 ∧
          (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x,w) ∈ R) ∧
          ∀ w : List Bool, (x,w) ∈ R → 2 ^ n ≤ w.length ∧
            ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
              ∀ y, PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U) :
    ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ x : List Bool, x.length = n + 1 ∧
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x, w) ∈ R) ∧
      ∀ w : List Bool, (x, w) ∈ R → 2 ^ n ≤ w.length ∧
        ¬ PEqualNP.MetaComplexity.HasCircuitSize n
          (PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n))) (n ^ k) := by
  classical
  intro k N
  by_contra hcon
  apply hL
  -- circuits for the short lengths
  choose D hD using fun n => exists_circuit L n
  refine ⟨Polynomial.X ^ k + Polynomial.C (∑ m ∈ Finset.range (max N 2), (D m).size), fun n => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hn : n < max N 2
  · exact ⟨D n, (hD n).1, (Finset.single_le_sum (f := fun m => (D m).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)).trans (Nat.le_add_left _ _), (hD n).2⟩
  · have hN : N ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    by_contra hno
    apply hcon
    obtain ⟨x, hx, hw, hall⟩ := spec n h2 (Finset.univ.filter fun y => List.ofFn y ∈ L)
      (fun y => by simp)
    refine ⟨n, hN, x, hx, hw, fun w hRw => ⟨(hall w hRw).1, fun hc => hno ?_⟩⟩
    obtain ⟨-, U, hUS, hcard, hU⟩ := hall w hRw
    have hUeq : U = Finset.univ.filter fun y : Fin n → Bool => List.ofFn y ∈ L :=
      Finset.eq_of_subset_of_card_le hUS hcard
    obtain ⟨C, hfan, hsize, hev⟩ := hc
    refine ⟨C, hfan, hsize.trans (Nat.le_add_right _ _), fun z hz => ?_⟩
    subst hz
    have hz' : List.ofFn (fun i : Fin z.length => z[i]) = z := List.ofFn_getElem
    have h1 := hev (fun i => z[i])
    rw [hz'] at h1
    rw [h1, hU, hUeq]
    simp [hz']

end SP272


-- ===== SP272 module Restrict =====

/-!
# The prefix of a truth table is no harder than the table

If the table `T` on `m` inputs has a circuit with `s` gates, then its first `2 ^ n` bits, read as a table on
`n ≤ m` inputs, have a circuit with `s + (m - n)` gates: the inputs `n, ..., m - 1` are replaced by `m - n`
constant-false gates, which occupy exactly the same wire positions.
-/

namespace SP272

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271

private theorem wm__gh_jkivilin_f3c76358_26 : True := trivial

theorem hcs_mono {n : ℕ} {f : (Fin n → Bool) → Bool} {s s' : ℕ} (h : HasCircuitSize n f s)
    (hs : s ≤ s') : HasCircuitSize n f s' := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, h2.trans hs, h3⟩

theorem foldl_false (G : List Gate) : ∀ (j : ℕ) (x : List Bool),
    (List.replicate j (⟨GateOp.or, []⟩ : Gate) ++ G).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x =
      G.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (x ++ List.replicate j false)
  | 0, x => by simp
  | j + 1, x => by
      rw [List.replicate_succ, List.cons_append, List.foldl_cons, foldl_false G j]
      simp [GateOp.eval, List.replicate_succ]

theorem val_append_false (l : List Bool) (j : ℕ) : val (l ++ List.replicate j false) = val l := by
  induction l with
  | nil =>
    induction j with
    | zero => rfl
    | succ j ih => simpa [List.replicate_succ, val] using ih
  | cons b l ih => simp [val, ih]

/-- Padding a row with zeros. -/
def padRow {n m : ℕ} (y : Fin n → Bool) : Fin m → Bool :=
  fun i => if h : (i : ℕ) < n then y ⟨i, h⟩ else false

theorem ofFn_padRow {n m : ℕ} (hnm : n ≤ m) (y : Fin n → Bool) :
    List.ofFn (padRow (m := m) y) = List.ofFn y ++ List.replicate (m - n) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, padRow]
    by_cases hi : i < n
    · rw [dif_pos hi, List.getElem_append_left (by simpa using hi)]
      simp
    · rw [dif_neg hi, List.getElem_append_right (by simpa using hi)]
      simp

theorem tableIndex_padRow {n m : ℕ} (hnm : n ≤ m) (y : Fin n → Bool) :
    tableIndex (padRow (m := m) y) = tableIndex y := by
  rw [← val_ofFn, ← val_ofFn, ofFn_padRow hnm, val_append_false]

/-- **Prefix restriction.** -/
theorem prefix_circuit {n m : ℕ} (hnm : n ≤ m) (T : List Bool) (s : ℕ)
    (h : HasCircuitSize m (tableFun m T) s) :
    HasCircuitSize n (tableFun n (T.take (2 ^ n))) (s + (m - n)) := by
  obtain ⟨C, hfan, hsize, hev⟩ := h
  refine ⟨⟨List.replicate (m - n) ⟨GateOp.or, []⟩ ++ C.gates, C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · rw [List.eq_of_mem_replicate h]
      exact ⟨by simp, by simp⟩
    · exact hfan g h
  · simp [Circuit.size] at hsize ⊢
    omega
  · intro y
    have h1 := hev (padRow (m := m) y)
    rw [ofFn_padRow hnm] at h1
    have h2 : (⟨List.replicate (m - n) ⟨GateOp.or, []⟩ ++ C.gates, C.output⟩ : Circuit).eval
        (List.ofFn y) = C.eval (List.ofFn y ++ List.replicate (m - n) false) := by
      simp only [Circuit.eval, Circuit.wires]
      rw [foldl_false]
    rw [h2, h1]
    simp only [tableFun, tableIndex_padRow hnm]
    have hlt := tableIndex_lt y
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hlt]

end SP272


-- ===== SP272 module Advice =====

/-!
# The advice form: a polynomial-time verifier of whole truth tables

For a NEXP language outside `PPoly` there is a polynomial-time pair relation `R'` on (advice, table) such that,
for every `j`, at arbitrarily large `m` some advice `x` of at most `m` bits has an accepted table, every accepted
table has length exactly `2 ^ m`, and no accepted table has a circuit with at most `m ^ j` gates.
The verifier is polynomial in the table length. The advice is the census, which is not computed.
-/

namespace SP272

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

variable (fR : List Bool × List Bool → Bool) (k : ℕ)

/-! ## Padded transcripts -/

theorem foldr_pr_pad_length (pad : List Bool) : ∀ ws : List (List Bool),
    (ws.foldr pr pad).length = (ws.foldr pr []).length + pad.length
  | [] => by simp
  | u :: ws => by
      simp only [List.foldr_cons, pr_length, foldr_pr_pad_length pad ws]
      omega

theorem run2_complete_pad (Bd pad : List Bool) :
    ∀ (T : List Bool) (ws : List (List Bool)) (y c : List Bool),
    ws.length = T.length →
    (∀ (i : ℕ) (h1 : i < T.length) (h2 : i < ws.length), T[i] = true →
      ws[i].length ≤ Bd.length ∧ fR (incS^[i] y, ws[i]) = true) →
    (run2 fR Bd T (ws.foldr pr pad) y c).1 = true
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
      · refine run2_complete_pad Bd pad T ws (incS y) _ (by simpa using hlen) ?_
        intro i h1 h2 hb
        have := h (i + 1) (by simpa using h1) (by simpa using h2) (by simpa using hb)
        simpa [Function.iterate_succ_apply] using this

theorem two_pow_add_le (E c : ℕ) : 2 ^ E + c ≤ 2 ^ (E + c) := by
  have h1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

/-- Completeness with a transcript of length exactly `2 ^ ((n + 1) ^ (k + 2) + (k + 2))`. -/
theorem census_complete_pad (L : Language Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ fR (x, w) = true)
    (n : ℕ) (hn : 2 ≤ n) (S : Finset (Fin n → Bool)) (hS : ∀ y, y ∈ S ↔ List.ofFn y ∈ L) :
    ∃ x : List Bool, x.length = n + 1 ∧ val x = S.card ∧
      ∃ w : List Bool, w.length = 2 ^ ((n + 1) ^ (k + 2) + (k + 2)) ∧ (x, w) ∈ Rc fR k := by
  classical
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_27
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
  have hhon : 2 ^ n + (ws.foldr pr []).length ≤ 2 ^ ((n + 1) ^ (k + 2) + (k + 2)) := by
    have h1 := foldr_pr_length_le (2 ^ (n ^ k) + k) ws hws
    have h2 := size_arith n k hn
    have h3 := two_pow_add_le ((n + 1) ^ (k + 2)) (k + 2)
    rw [hwslen] at h1
    omega
  let pad : List Bool := List.replicate
    (2 ^ ((n + 1) ^ (k + 2) + (k + 2)) - (2 ^ n + (ws.foldr pr []).length)) false
  refine ⟨x, hx, hv, T ++ ws.foldr pr pad, ?_, ?_⟩
  · rw [List.length_append, hTlen, foldr_pr_pad_length]
    simp only [pad, List.length_replicate]
    omega
  · show cdecS fR k (pr x (T ++ ws.foldr pr pad)) = true
    rw [cdecS_iff, map_false, hn', List.take_left' hTlen, List.drop_left' hTlen]
    have hrun : (run2 fR (bdOf k n (T ++ ws.foldr pr pad)) T (ws.foldr pr pad)
        (List.replicate n false) x).1 = true := by
      refine run2_complete_pad fR _ pad T ws _ x (by rw [hwslen, hTlen]) ?_
      intro i h1 h2 hb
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
      have h4 : (ws.foldr pr []).length ≤ (T ++ ws.foldr pr pad).length := by
        have hp := foldr_pr_pad_length pad ws
        rw [List.length_append]
        omega
      rcases le_total (2 ^ (n ^ k)) (T ++ ws.foldr pr pad).length with h6 | h6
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

/-! ## The length test -/

/-- The counter for the length test: `|x| ^ (k + 2) + (k + 2)` symbols. -/
def cntS (z : List Bool) : List Bool :=
  List.replicate ((fstS z).length ^ (k + 2)) true ++ List.replicate (k + 2) true

/-- The split of the table by that counter. -/
def LSf (z : List Bool) : List Bool :=
  step1^[(sndS z).length] (pr [false] (pr ((cntS k z).map (fun _ => false)) (pr (sndS z) [])))

/-- The table has length exactly `2 ^ (|x| ^ (k + 2) + (k + 2))`. -/
def lenS (z : List Bool) : Bool :=
  (fstS (LSf k z)).headD false && (fstS (sndS (sndS (LSf k z)))).isEmpty

private theorem wm__gh_jkivilin_f3c76358_27 : True := trivial

theorem PT.lenS : PT (fun z => [SP272.lenS k z]) := by
  have hc : PT (cntS k) := PT.append (PT.pow PT.fst (k + 2)) (PT.const (List.replicate (k + 2) true))
  have hS : PT (LSf k) := PT.split hc PT.snd
  exact PT.and (PT.head.comp (PT.fst.comp hS))
    (PT.isEmpty.comp (PT.fst.comp (PT.snd.comp (PT.snd.comp hS))))

theorem lenS_iff (x w : List Bool) :
    lenS k (pr x w) = true ↔ w.length = 2 ^ (x.length ^ (k + 2) + (k + 2)) := by
  obtain ⟨y', h⟩ := split_run (cntS k (pr x w)) w
  have hc : (cntS k (pr x w)).length = x.length ^ (k + 2) + (k + 2) := by simp [cntS]
  rw [hc] at h
  have e : LSf k (pr x w) = pr [(splitPow (x.length ^ (k + 2) + (k + 2)) w).1]
      (pr y' (pr (splitPow (x.length ^ (k + 2) + (k + 2)) w).2.1
        (splitPow (x.length ^ (k + 2) + (k + 2)) w).2.2)) := by
    simp only [LSf, sndS_pr]
    exact h
  by_cases hge : 2 ^ (x.length ^ (k + 2) + (k + 2)) ≤ w.length
  · rw [splitPow_ge _ _ hge] at e
    simp only [lenS, e, fstS_pr, sndS_pr, List.headD_cons, Bool.true_and, List.isEmpty_iff,
      List.drop_eq_nil_iff]
    omega
  · rw [splitPow_lt _ _ (by omega)] at e
    simp only [lenS, e, fstS_pr, sndS_pr, List.headD_cons, Bool.false_and]
    constructor
    · intro h; simp at h
    · intro h; omega

/-- The verifier of whole tables: the census relation, on tables of the exact length. -/
def Rt : Set (List Bool × List Bool) :=
  {p | (cdecS fR k (pr p.1 p.2) && lenS k (pr p.1 p.2)) = true}

theorem Rt_polyTime (hR : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    DecidableInPolyTime encodePair (Rt fR k) :=
  pair_dec_of_PT (b := fun z => cdecS fR k z && lenS k z) (PT.and (PT.cdecS fR k hR) (PT.lenS k))

theorem mem_Rt (x w : List Bool) :
    (x, w) ∈ Rt fR k ↔ (x, w) ∈ Rc fR k ∧ w.length = 2 ^ (x.length ^ (k + 2) + (k + 2)) := by
  show (cdecS fR k (pr x w) && lenS k (pr x w)) = true ↔ _
  rw [Bool.and_eq_true, lenS_iff]
  rfl

/-! ## Arithmetic -/

theorem m_le (n a : ℕ) (hn : 2 ≤ n) (ha : 1 ≤ a) : (n + 1) ^ a + a ≤ n ^ (2 * a + 1) := by
  have h1 : (n + 1) ^ a ≤ (2 * n) ^ a := Nat.pow_le_pow_left (by omega) a
  have h2 : (2 * n) ^ a = 2 ^ a * n ^ a := mul_pow 2 n a
  have h3 : 2 ^ a ≤ n ^ a := Nat.pow_le_pow_left hn a
  have h4 : a < 2 ^ a := Nat.lt_two_pow_self
  have h5 : n ^ (2 * a + 1) = n ^ a * n ^ a * n := by ring
  have h6 : 2 ^ a * n ^ a ≤ n ^ a * n ^ a := Nat.mul_le_mul_right _ h3
  have h7 : 1 ≤ n ^ a := Nat.one_le_pow _ _ (by omega)
  have h8 : n ^ a ≤ n ^ a * n ^ a := Nat.le_mul_of_pos_right _ (by omega)
  have h9 : 2 * (n ^ a * n ^ a) ≤ n ^ a * n ^ a * n := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hn
  omega

theorem pow_add_le (m j : ℕ) (hm : 2 ≤ m) : m ^ j + m ≤ m ^ (j + 2) := by
  have h1 : 1 ≤ m ^ j := Nat.one_le_pow _ _ (by omega)
  have h2 : m ^ (j + 2) = m ^ j * (m * m) := by ring
  have h3 : 2 * m ≤ m * m := Nat.mul_le_mul_right _ hm
  have h4 : m ^ j * 1 + 1 * m ≤ m ^ j * (m * m) := by
    have a1 : m ^ j * 1 ≤ m ^ j * m := Nat.mul_le_mul_left _ (by omega)
    have a2 : 1 * m ≤ m ^ j * m := Nat.mul_le_mul_right _ h1
    have a3 : m ^ j * m + m ^ j * m = m ^ j * (2 * m) := by ring
    have a4 : m ^ j * (2 * m) ≤ m ^ j * (m * m) := Nat.mul_le_mul_left _ h3
    omega
  rw [h2]
  omega

theorem exp_le (b k : ℕ) (hb : 2 ≤ b) : b ^ (k + 2) + (k + 2) ≤ b ^ (k + 3) := by
  have h2 : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k + 2) ≤ b ^ (k + 2) := Nat.pow_le_pow_left hb _
  have h4 : b ^ (k + 3) = b ^ (k + 2) * b := by ring
  have h5 : b ^ (k + 2) * 2 ≤ b ^ (k + 2) * b := Nat.mul_le_mul_left _ hb
  omega

/-! ## The theorem -/

/-- **Advice form of the converse.** -/
theorem nexp_hard_tables :
    ∀ L : Language Bool, L ∈ PEqualNP.Library.NEXP → L ∉ PEqualNP.CircuitLowerBounds.PPoly →
    ∃ R' : Set (List Bool × List Bool),
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧
    ∀ j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧
      (∃ T : List Bool, (x, T) ∈ R') ∧
      ∀ T : List Bool, (x, T) ∈ R' → T.length = 2 ^ m ∧
        ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j) := by
  intro L hN hP
  obtain ⟨R0, k, ⟨f, hf, hcpt⟩, hchar⟩ := hN
  have hL' : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ f (x, w) = true := by
    intro x
    rw [hchar]
    simp only [hf]
  refine ⟨Rt f k, Rt_polyTime f k hcpt, ?_⟩
  -- the census specification for `Rt`, with exponent `k + 3`
  have spec : ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool),
      (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
      ∃ x : List Bool, x.length = n+1 ∧
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ (k + 3)) + (k + 3) ∧ (x,w) ∈ Rt f k) ∧
      ∀ w : List Bool, (x,w) ∈ Rt f k → 2 ^ n ≤ w.length ∧
        ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
          ∀ y, PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U := by
    intro n hn S hS
    obtain ⟨x, hx, hv, w, hw, hRw⟩ := census_complete_pad f k L hL' n hn S hS
    refine ⟨x, hx, ⟨w, ?_, (mem_Rt f k x w).mpr ⟨hRw, by rw [hw, hx]⟩⟩, fun w' hw' =>
      census_sound f k L hL' n S hS x w' hx hv ((mem_Rt f k x w').mp hw').1⟩
    rw [hw, hx]
    exact (Nat.pow_le_pow_right (by omega) (exp_le (n + 1) k (by omega))).trans (Nat.le_add_right _ _)
  intro j N
  obtain ⟨n, hn, x, hx, ⟨w, -, hw⟩, hall⟩ :=
    hard_prefix L hP (Rt f k) (k + 3) spec ((2 * (k + 2) + 1) * (j + 2)) (max N 2)
  have hn2 : 2 ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hbase : n + 1 ≤ (n + 1) ^ (k + 2) := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(n + 1) ^ (k + 2) + (k + 2), by omega, x, by omega, ⟨w, hw⟩, fun T hT => ?_⟩
  have hlen : T.length = 2 ^ ((n + 1) ^ (k + 2) + (k + 2)) := by
    have := ((mem_Rt f k x T).mp hT).2
    rwa [hx] at this
  refine ⟨hlen, fun hc => (hall T hT).2 ?_⟩
  have h1 := prefix_circuit (n := n) (m := (n + 1) ^ (k + 2) + (k + 2)) (by omega) T _ hc
  refine hcs_mono h1 ?_
  have h2 := m_le n (k + 2) hn2 (by omega)
  have h3 := pow_add_le ((n + 1) ^ (k + 2) + (k + 2)) j (by omega)
  have h4 : ((n + 1) ^ (k + 2) + (k + 2)) ^ (j + 2) ≤ (n ^ (2 * (k + 2) + 1)) ^ (j + 2) :=
    Nat.pow_le_pow_left h2 _
  rw [← pow_mul] at h4
  omega

end SP272


-- ===== SP272 module Forward =====

/-!
# The forward direction with advice, conditional on the easy witness lemma

`EWStatement` is the easy witness lemma in the form of the open hub piece 56b21a0a393f (a split piece of
250adfa58a66): if NEXP is inside PPoly, every NEXP verifier has, on every long enough accepted input, a witness
that is a prefix of the truth table of a small circuit. It is a hypothesis here, not proved.

Given it, an advice-taking polynomial-time verifier whose accepted tables are hard at arbitrarily large `m`
puts a NEXP language outside PPoly (`forward`), and with `nexp_hard_tables` this is an equivalence (`front_iff`).
-/

namespace SP272

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-- The easy witness lemma, as stated on hub piece 56b21a0a393f. -/
def EWStatement : Prop :=
  PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∃ p : Polynomial ℕ, ∃ N : ℕ, ∀ x : List Bool, N ≤ x.length → (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) → ∃ (m l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧ (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2) ∧ (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))) ∈ R

/-- The advice-taking verifier of hard tables. -/
def HardTableVerifier (R' : Set (List Bool × List Bool)) : Prop :=
  PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧
    ∀ j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧
      (∃ T : List Bool, (x, T) ∈ R') ∧
      ∀ T : List Bool, (x, T) ∈ R' → T.length = 2 ^ m ∧
        ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j)

theorem testBit_val : ∀ (l : List Bool) (b : ℕ), (val l).testBit b = l.getD b false
  | [], b => by simp [val]
-- github.com/jkivilin/pequalnp-related-findings · nexp-front/front_iff_ewtop.lean · wm__gh_jkivilin_f3c76358_28
  | a :: l, 0 => by cases a <;> simp [val, Nat.testBit_zero] <;> omega
  | a :: l, b + 1 => by
      rw [Nat.testBit_succ]
      have h : val (a :: l) / 2 = val l := by cases a <;> simp [val] <;> omega
      rw [h, testBit_val l b]
      simp

private theorem wm__gh_jkivilin_f3c76358_28 : True := trivial

theorem bits_tableIndex {m m' : ℕ} (hmm : m ≤ m') (y : Fin m → Bool) :
    (List.range m').map (fun b => Nat.testBit (tableIndex y) b) =
      List.ofFn y ++ List.replicate (m' - m) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, ← val_ofFn, testBit_val]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [List.getD_eq_getElem?_getD, hi]
    · rw [List.getElem_append_right (by simpa using hi)]
      simp [List.getD_eq_getElem?_getD, hi]

/-- A circuit on `m'` inputs used with its high inputs at zero is a circuit on `m` inputs. -/
theorem hcs_of_padded {m m' : ℕ} (C : Circuit) (hfan : FanInTwo C) (f : (Fin m → Bool) → Bool)
    (h : ∀ y : Fin m → Bool, C.eval (List.ofFn y ++ List.replicate (m' - m) false) = f y) :
    HasCircuitSize m f (C.size + (m' - m)) := by
  refine ⟨⟨List.replicate (m' - m) ⟨GateOp.or, []⟩ ++ C.gates, C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · rw [List.eq_of_mem_replicate h]
      exact ⟨by simp, by simp⟩
    · exact hfan g h
  · simp [Circuit.size]
    omega
  · intro y
    rw [← h y]
    simp only [Circuit.eval, Circuit.wires]
    rw [foldl_false]

theorem size_arith2 (c d m : ℕ) (hm : 2 * c + 3 ≤ m) : 2 * (c * (2 * m + 1 + 1) ^ d) ≤ m ^ (2 * d + 1) := by
  have h1 : 2 * m + 1 + 1 ≤ m * m := by nlinarith
  have h2 : (2 * m + 1 + 1) ^ d ≤ (m * m) ^ d := Nat.pow_le_pow_left h1 d
  have h3 : (m * m) ^ d = m ^ (2 * d) := by rw [← pow_two, ← pow_mul]
  have h4 : m ^ (2 * d + 1) = m * m ^ (2 * d) := by ring
  rw [h4, ← h3]
  calc 2 * (c * (2 * m + 1 + 1) ^ d) = (2 * c) * (2 * m + 1 + 1) ^ d := by ring
    _ ≤ m * (m * m) ^ d := Nat.mul_le_mul (by omega) h2

/-- **Forward direction with advice**, given the easy witness lemma. -/
theorem forward (hEW : EWStatement) (R' : Set (List Bool × List Bool))
    (hV : HardTableVerifier R') :
    ¬ PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly := by
  intro hsub
  obtain ⟨⟨f', hf', hc'⟩, hyp⟩ := hV
  -- the verifier on padded advice
  have hb : PT (fun z => [f' (fstS (fstS z), sndS z)]) :=
    PT.of_pair₂ (H := fun p => [f' p]) (cpt_of_bool hc') (PT.fst.comp PT.fst) PT.snd
  have hRdec := pair_dec_of_PT (b := fun z => f' (fstS (fstS z), sndS z)) hb
  obtain ⟨p, N0, hew⟩ := hEW hsub _ 1 hRdec
  have hpb := poly_bound p
  set c := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i with hc
  set d := p.natDegree with hd
  obtain ⟨m, hmN, x, hxm, ⟨T, hT⟩, hall⟩ := hyp (2 * d + 1) (max N0 (2 * c + 3))
  have hlenu : (pr x (List.replicate (2 * (m - x.length)) false)).length = 2 * m + 1 := by
    rw [pr_length, List.length_replicate]; omega
  have hmemR : ∀ T' : List Bool,
      (pr x (List.replicate (2 * (m - x.length)) false), T') ∈
        {q : List Bool × List Bool | f' (fstS (fstS (pr q.1 q.2)), sndS (pr q.1 q.2)) = true} ↔
      (x, T') ∈ R' := by
    intro T'
    simp only [Set.mem_setOf_eq, fstS_pr, sndS_pr]
    exact (hf' (x, T')).symm
  obtain ⟨m', l, C, hm', hl, hsize, hfan, hmem⟩ :=
    hew (pr x (List.replicate (2 * (m - x.length)) false)) (by rw [hlenu]; omega)
      ⟨T, by
        rw [(hall T hT).1, hlenu, pow_one]
        exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_add_right _ _),
       (hmemR T).mpr hT⟩
  rw [hlenu] at hm' hsize
  obtain ⟨hlen, hhard⟩ := hall _ ((hmemR _).mp hmem)
  rw [List.length_ofFn] at hlen
  subst hlen
  have hmm : m ≤ m' := (Nat.pow_le_pow_iff_right (by omega)).mp hl
  apply hhard
  have hcs := hcs_of_padded (m := m) (m' := m') C hfan
    (tableFun m (List.ofFn (fun i : Fin (2 ^ m) =>
      C.eval ((List.range m').map (fun b => Nat.testBit i.val b))))) (fun y => by
      have hlt := tableIndex_lt y
      simp only [tableFun, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simpa using hlt)]
      simp [bits_tableIndex hmm])
  refine hcs_mono hcs ?_
  have h1 := hpb (2 * m + 1)
  have h2 := size_arith2 c d m (by omega)
  omega

/-- **The advice form of the front as an equivalence**, given the easy witness lemma. -/
theorem front_iff (hEW : EWStatement) :
    (∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly) ↔
    ∃ R' : Set (List Bool × List Bool),
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧
      ∀ j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧
        (∃ T : List Bool, (x, T) ∈ R') ∧
        ∀ T : List Bool, (x, T) ∈ R' → T.length = 2 ^ m ∧
          ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j) := by
  constructor
  · rintro ⟨L, hN, hP⟩
    exact nexp_hard_tables L hN hP
  · rintro ⟨R', hV⟩
    by_contra hno
    exact forward hEW R' hV (fun L hL => by
      by_contra hLP
      exact hno ⟨L, hL, hLP⟩)

end SP272


-- ===== SP272 module ForwardTop =====

/-!
# The advice-form front resting on EW-TOP

The hypothesis is the statement of hub task 250adfa58a66 (EW-TOP), verbatim from its record. It implies the form
with a length threshold used in `SP272.forward` (take the threshold 0), so `front_iff` holds with EW-TOP as its
only hypothesis.
-/

namespace SP272

/-- The statement of EW-TOP (250adfa58a66), verbatim. -/
def EWTop : Prop :=
  PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∃ p : Polynomial ℕ, ∀ x : List Bool, (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) → ∃ (m l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧ (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2) ∧ (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))) ∈ R

theorem ew_of_top (h : EWTop) : EWStatement := by
  intro hsub R k hdec
  obtain ⟨p, hp⟩ := h hsub R k hdec
  exact ⟨p, 0, fun x _ hx => hp x hx⟩

end SP272

/-- **The advice form of the NEXP front, resting on EW-TOP.** -/
theorem SP272.front_iff_ewtop
    (hEW : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∃ p : Polynomial ℕ, ∀ x : List Bool, (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) → ∃ (m l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧ (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2) ∧ (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))) ∈ R) :
    (∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly) ↔
    ∃ R' : Set (List Bool × List Bool),
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧
      ∀ j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧
        (∃ T : List Bool, (x, T) ∈ R') ∧
        ∀ T : List Bool, (x, T) ∈ R' → T.length = 2 ^ m ∧
          ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j) :=
  SP272.front_iff (SP272.ew_of_top hEW)


#print axioms SP272.hard_prefix
#print axioms SP272.nexp_hard_tables
#print axioms SP272.forward
#print axioms SP272.front_iff
#print axioms SP272.front_iff_ewtop

-- End of nexp-front/front_iff_ewtop.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f3c76358
