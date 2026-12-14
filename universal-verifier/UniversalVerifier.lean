import Mathlib
import PEqualNP.Defs.Base


/-
  universal-verifier/UniversalVerifier.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_6093df1e.
-/

/-! ## Inlined from PEqualNP.Library.Machines.Run -/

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

namespace PEqualNP.Library.Machines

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

end PEqualNP.Library.Machines

/-! ## Inlined from PEqualNP.Library.Machines.Compose -/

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

namespace PEqualNP.Library.Machines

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
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_1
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

private theorem wm__gh_jkivilin_6093df1e_1 : True := trivial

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

end PEqualNP.Library.Machines

/-! ## Inlined from PEqualNP.Library.Machines.ComposeRun -/

/-!
# The composite machine computes the composition in polynomial time

Helper module (proofs only, no statement may use it). The run of `comp M1 M2 φ d` is the run of
`M1`, then the two transfer loops, then the run of `M2`. The output of `M1` is no longer than the
input plus `maxPush M1` per step, which keeps the whole run polynomial.
-/

namespace PEqualNP.Library.Machines

open Turing

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_2
variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)

/-- Configurations of the composite. -/
abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)

private theorem wm__gh_jkivilin_6093df1e_2 : True := trivial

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

end PEqualNP.Library.Machines

/-! ## Inlined from PEqualNP.Library.Machines.FirstG -/

/-!
# Running a machine on the first component of a pair, any alphabets

Helper module (proofs only, no statement may use it).

A pair of a list over `A` and a list over `C` is written over `A ⊕ C`: the first list tagged
`Sum.inl`, then the second tagged `Sum.inr`. For a machine `M` computing `f` from strings over
`A` to strings over `B`, `firstM M e₀ e₁` computes `(a, w) ↦ (f a, w)`. It has the stacks of `M`
and five more: the input `I`, a store `W` for the second component, temporary stacks `TA` and
`TB`, and the output `O`.

1. `l1`: empty `I`; first components go to `TA`, second components to `W` (both reversed).
2. `l2`: move `TA` to the input stack of `M` (order restored).
3. run `M`, whose statements never touch the five extra stacks.
4. `l3`: move `W` to `O`, tagged as second components (order restored).
5. `l4`: move the output of `M` to `TB`. `l5`: move `TB` to `O`, tagged as first components.

A push needs a total function from the internal state to the symbol pushed, so the alphabets
are asked to be inhabited; the default symbols are never written.
-/
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_3

namespace PEqualNP.Library.Machines.Gen

open Turing PEqualNP.Library.Machines

/-- The pair of two lists, over the sum alphabet. -/
def gpair {A C : Type} (p : List A × List C) : List (A ⊕ C) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

/-- The five extra stacks. -/
inductive FX
  | I | W | TA | TB | O
  deriving DecidableEq

private theorem wm__gh_jkivilin_6093df1e_3 : True := trivial

instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.TA, FX.TB, FX.O] (fun x => by cases x <;> simp)

/-- The five extra labels. -/
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq

instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)

variable (M : FinTM2) (A B C : Type)

/-- Stack alphabets of the composite. -/
@[reducible] def FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => A ⊕ C
  | Sum.inr FX.W => C
  | Sum.inr FX.TA => A
  | Sum.inr FX.TB => B
  | Sum.inr FX.O => B ⊕ C

/-- Labels of the composite. -/
abbrev FstΛ : Type := M.Λ ⊕ FL

/-- Internal state of the composite: that of `M` and one symbol in transit. -/
abbrev Fstσ : Type := M.σ × Option (A ⊕ B ⊕ C)

variable {A B C}

/-- The symbol in transit, read as a symbol of `A`. -/
def getA [Inhabited A] : Option (A ⊕ B ⊕ C) → A
  | some (Sum.inl a) => a
  | _ => default

/-- The symbol in transit, read as a symbol of `B`. -/
def getB [Inhabited B] : Option (A ⊕ B ⊕ C) → B
  | some (Sum.inr (Sum.inl b)) => b
  | _ => default

/-- The symbol in transit, read as a symbol of `C`. -/
def getC [Inhabited C] : Option (A ⊕ B ⊕ C) → C
  | some (Sum.inr (Sum.inr c)) => c
  | _ => default

/-- Whether the symbol in transit is a symbol of `A`. -/
def isA : Option (A ⊕ B ⊕ C) → Bool
  | some (Sum.inl _) => true
  | _ => false

/-- An input symbol as a symbol in transit. -/
def ofI : A ⊕ C → A ⊕ B ⊕ C
  | Sum.inl a => Sum.inl a
  | Sum.inr c => Sum.inr (Sum.inr c)

variable {M}
variable (A B C)

/-- A statement of `M` inside the composite. Halting becomes a jump to `l3`. -/
def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)

variable (M) {A B}
variable [Inhabited A] [Inhabited B] [Inhabited C]

/-- The program of the composite. -/
def firstProg (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B) :
    FstΛ M → TM2.Stmt (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)
  | Sum.inl l => trF A B C (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o.map ofI))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isA s.2)
          (.push (Sum.inr FX.TA) (fun s => getA s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => getC s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.TA) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (getA s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map fun c => Sum.inr (Sum.inr c)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (getC s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inr (Sum.inl (e₁ y))))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.TB) (fun s => getB s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.TB) (fun s o => (s.1, o.map fun b => Sum.inr (Sum.inl b)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (getB s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)

/-- The composite machine. -/
def firstM [Fintype A] [Fintype B] [Fintype C] (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B) :
    FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M A B C
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M A B C
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (A ⊕ C))
    m := firstProg M C e₀ e₁ }

omit [Inhabited A] [Inhabited B] [Inhabited C]
variable {M} {C}

/-- All stacks of the composite: those of `M`, then `I`, `W`, `TA`, `TB`, `O`. -/
def fstk (S : ∀ k, List (M.Γ k)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
    (o : List (B ⊕ C)) : ∀ k, List (FstΓ M A B C k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.TA => ta
  | Sum.inr FX.TB => tb
  | Sum.inr FX.O => o

section fstk

variable (S : ∀ k, List (M.Γ k)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
  (o : List (B ⊕ C))

@[simp] theorem fstk_M (k : M.K) : fstk S i w ta tb o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w ta tb o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w ta tb o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_TA : fstk S i w ta tb o (Sum.inr FX.TA) = ta := rfl
@[simp] theorem fstk_TB : fstk S i w ta tb o (Sum.inr FX.TB) = tb := rfl
@[simp] theorem fstk_O : fstk S i w ta tb o (Sum.inr FX.O) = o := rfl

theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w ta tb o) (Sum.inl k) x =
      fstk (Function.update S k x) i w ta tb o := by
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

theorem fstk_set_I (i' : List (A ⊕ C)) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.I) i' = fstk S i' w ta tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_W (w' : List C) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.W) w' = fstk S i w' ta tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_TA (ta' : List A) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.TA) ta' = fstk S i w ta' tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_TB (tb' : List B) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.TB) tb' = fstk S i w ta tb' o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_O (o' : List (B ⊕ C)) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.O) o' = fstk S i w ta tb o' := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end fstk

variable (M A B C) in
/-- Configurations of the composite. -/
abbrev FCfg : Type := TM2.Cfg (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)

/-- A configuration of `M` inside the composite; a halted `M` stands at `l3`. -/
def embF (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
    (o : List (B ⊕ C)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg M A B C :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w ta tb o⟩

theorem simF (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF A B C q) ((v, b) : Fstσ M A B C) (fstk S i w ta tb o) =
      embF b i w ta tb o (TM2.stepAux q v S) := by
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
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_4
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private theorem wm__gh_jkivilin_6093df1e_4 : True := trivial

theorem stepF [Inhabited A] [Inhabited B] [Inhabited C] (e₀ : A → M.Γ M.k₀)
    (e₁ : M.Γ M.k₁ → B) (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C)
    (ta : List A) (tb : List B) (o : List (B ⊕ C))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M C e₀ e₁) (embF b i w ta tb o c) = some (embF b i w ta tb o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w ta tb o (M.m l) v S)

end PEqualNP.Library.Machines.Gen

/-! ## Inlined from PEqualNP.Library.Machines.FirstGRun -/

/-!
# The run of the first-component machine over any alphabets

Helper module (proofs only, no statement may use it). Five loops and the run of `M` in between,
then the time bound: the output of `M` is at most the input plus `maxPush M` per step. The
result is that running a polynomial-time function on the first component of a pair is
polynomial time, for any encodings of the first component.
-/

namespace PEqualNP.Library.Machines.Gen

open Turing PEqualNP.Library.Machines

theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

variable {M : FinTM2} {A B C : Type} [Inhabited A] [Inhabited B] [Inhabited C]
  (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B)

variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List C) (o : List (B ⊕ C))

/-! ### `l1`: split the input -/

theorem f1_inl (b : Option (A ⊕ B ⊕ C)) (a : A) (i : List (A ⊕ C)) (t : List A)
    (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_TA, isA, getA, ofI]

theorem f1_inr (b : Option (A ⊕ B ⊕ C)) (a : C) (i : List (A ⊕ C)) (t : List A)
    (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr (Sum.inr a))),
        fstk S i (a :: w) t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isA, getC, ofI]

theorem f1_nil (b : Option (A ⊕ B ⊕ C)) (t : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]

theorem loop1 (tb : List B) : ∀ (i : List (A ⊕ C)) (w : List C) (t : List A)
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) tb o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t tb
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M C e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t tb o⟩ :
            FCfg M A B C)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) tb o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t tb
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M C e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t tb o⟩ :
            FCfg M A B C)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr (Sum.inr a))),
            fstk S i (a :: w) t tb o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t tb
      rw [e, ih]; simp [List.filterMap_cons]

/-! ### `l2`: load the input stack of `M` -/

theorem f2_cons (b : Option (A ⊕ B ⊕ C)) (a : A) (t : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TA, fstk_set_M, getA]

theorem f2_nil (b : Option (A ⊕ B ⊕ C)) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TA]

theorem loop2 (tb : List B) : ∀ (t : List A) (S : ∀ k, List (M.Γ k))
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] tb o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List A).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b tb
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) tb o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t tb o⟩ :=
      f2_cons e₀ e₁ v S w o b a t tb
    rw [e, ih]; simp

/-! ### `l3`: the second component goes to the output -/

theorem f3_cons (b : Option (A ⊕ B ⊕ C)) (a : C) (w : List C) (ta : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) ta tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inr (Sum.inr a))),
        fstk S [] w ta tb (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, getC]

theorem f3_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] ta tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] ta tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]

theorem loop3 (ta : List A) (tb : List B) : ∀ (w : List C) (o : List (B ⊕ C))
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w ta tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l4), (v, none),
        fstk S [] [] ta tb (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b ta tb
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) ta tb o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inr (Sum.inr a))),
          fstk S [] w ta tb (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w ta tb
    rw [e, ih]; simp

/-! ### `l4`: the output of `M` goes to the temporary stack -/

theorem f4_cons (b : Option (A ⊕ B ⊕ C)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (ta : List A)
    (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] ta t o⟩ :
          FCfg M A B C) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inr (Sum.inl (e₁ y)))),
        fstk (Function.update S M.k₁ m) [] [] ta (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB, fstk_set_M, getB]

theorem f4_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] ta t o⟩ :
          FCfg M A B C) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] ta t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]

theorem loop4 (ta : List A) : ∀ (m : List (M.Γ M.k₁)) (t : List B) (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] ta t o⟩ :
          FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] ta (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b ta t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b),
          fstk (Function.update S M.k₁ (y :: m)) [] [] ta t o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inr (Sum.inl (e₁ y)))),
          fstk (Function.update S M.k₁ m) [] [] ta (e₁ y :: t) o⟩ :=
      f4_cons e₀ e₁ v S o b y m ta t
    rw [e, ih]; simp

/-! ### `l5`: the first component goes to the output -/

theorem f5_cons (b : Option (A ⊕ B ⊕ C)) (a : B) (ta : List A) (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta (a :: t) o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inr (Sum.inl a))),
        fstk S [] [] ta t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB, fstk_set_O, getB]

theorem f5_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta [] o⟩ : FCfg M A B C) =
      some ⟨none, (v, none), fstk S [] [] ta [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB]

theorem loop5 (ta : List A) : ∀ (t : List B) (o : List (B ⊕ C)) (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta t o⟩ : FCfg M A B C)) =
      some ⟨none, (v, none), fstk S [] [] ta [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b ta
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta (a :: t) o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inr (Sum.inl a))),
          fstk S [] [] ta t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a ta t
    rw [e, ih]; simp

/-! ### The whole run -/

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil :
    (fstk (fun _ => []) [] [] [] [] [] : ∀ k, List (FstΓ M A B C k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _ | _) <;> rfl
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_5

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil_I (i : List (A ⊕ C)) :
    (fstk (fun _ => []) i [] [] [] [] : ∀ k, List (FstΓ M A B C k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M A B C k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] [] i).symm.trans (by rw [fstk_nil])

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil_O (o : List (B ⊕ C)) :
    (fstk (fun _ => []) [] [] [] [] o : ∀ k, List (FstΓ M A B C k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M A B C k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] [] o).symm.trans (by rw [fstk_nil])

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem embF_init (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (l : List (M.Γ M.k₀)) :
    embF b i w ta tb o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w ta tb o⟩ : FCfg M A B C) := by
  rw [initList_eq]; rfl

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem embF_halt (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (m : List (M.Γ M.k₁)) :
    embF b i w ta tb o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w ta tb o⟩ : FCfg M A B C) := by
  rw [haltList_eq]; rfl

private theorem wm__gh_jkivilin_6093df1e_5 : True := trivial

theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem gpair_left {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : A → A ⊕ C) : A → Option A) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : C → A ⊕ C) : C → Option A) = fun _ => none := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]

theorem gpair_right {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : A → A ⊕ C) : A → Option C) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : C → A ⊕ C) : C → Option C) = some := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]

theorem gpair_length {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).length = x.length + w.length := by
  simp [gpair]

/-- The run of the composite on a pair. -/
theorem first_run [Fintype A] [Fintype B] [Fintype C] (x : List A) (w0 : List C)
    (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M C e₀ e₁)))^[n]
          (some (initList (firstM M C e₀ e₁) (gpair (x, w0)))) =
        some (haltList (firstM M C e₀ e₁) (gpair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[(gpair (x, w0)).length + 1]
      (some (initList (firstM M C e₀ e₁) (gpair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse [] []⟩ : FCfg M A B C) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] [] (gpair (x, w0)) [] [] none
    rw [gpair_left, gpair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M C e₀ e₁)))^[
      (gpair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M C e₀ e₁) (gpair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse [] []⟩ : FCfg M A B C)) =
      some (embF none [] w0.reverse [] [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse ([] : List (B ⊕ C)) [] x.reverse
      (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M C e₀ e₁))
    (embF none [] w0.reverse [] [] []) (stepF e₀ e₁ none [] w0.reverse [] [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] [] []⟩ : FCfg M A B C)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] [] (w0.map Sum.inr)⟩ :
          FCfg M A B C) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) ([] : List A)
      ([] : List B) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] [] (w0.map Sum.inr)⟩ :
          FCfg M A B C)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg M A B C) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) ([] : List A) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg M A B C)) =
      some (haltList (firstM M C e₀ e₁) (gpair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) ([] : List A) (m.reverse.map e₁)
      (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M C e₀ e₁) (gpair (m.map e₁, w0)))).symm)
    simp [gpair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [gpair_length, List.length_reverse, List.length_map]
  omega

/-- If `f` is polynomial-time computable for the encodings `ea`, `eb` then so is
`(a, w) ↦ (f a, w)` for the pair encodings. -/
theorem first_polyTime {α β A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Inhabited A] [Inhabited B] [Inhabited C]
    (ea : α → List A) (eb : β → List B) (f : α → β)
    (c : Turing.TM2ComputableInPolyTime ea eb f) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : α × List C => gpair (ea p.1, p.2))
      (fun p : β × List C => gpair (eb p.1, p.2))
      (fun p : α × List C => (f p.1, p.2))) := by
  let e₀ : A → c.tm.Γ c.tm.k₀ := fun a => c.inputAlphabet.invFun a
  let e₁ : c.tm.Γ c.tm.k₁ → B := fun y => c.outputAlphabet y
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : α × List C, ∃ n, n ≤ T.eval (gpair (ea p.1, p.2)).length ∧
      (flip bind (TM2.step (firstProg c.tm C e₀ e₁)))^[n]
          (some (initList (firstM c.tm C e₀ e₁) (gpair (ea p.1, p.2)))) =
        some (haltList (firstM c.tm C e₀ e₁) (gpair (eb (f p.1), p.2))) := by
    rintro ⟨a, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval (ea a).length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm ((ea a).map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (eb (f a)))) :=
      ⟨(c.outputsFun a).steps, (c.outputsFun a).steps_le_m, (c.outputsFun a).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run (C := C) e₀ e₁ (ea a) w _ s h
    have hm : (List.map c.outputAlphabet.invFun (eb (f a))).map e₁ = eb (f a) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (eb (f a))]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ ((ea a).map e₀))
        c.tm.k₁).length ≤ (ea a).length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval (ea a).length c.time ≤
        Polynomial.eval ((ea a).length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval ((ea a).length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, gpair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm C e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm C e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm C e₀ e₁) l)))
            (hm _ (gpair (ea p.1, p.2)))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm C e₀ e₁) l))
              (hm _ (gpair (eb (f p.1), p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩

end PEqualNP.Library.Machines.Gen

/-! ## Inlined from PEqualNP.Library.Machines.Transducer -/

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

namespace PEqualNP.Library.Machines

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
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_6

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

private theorem wm__gh_jkivilin_6093df1e_6 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_7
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

end PEqualNP.Library.Machines

/-! ## Inlined from PEqualNP.Library.Machines.FilterMap -/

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

namespace PEqualNP.Library.Machines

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

private theorem wm__gh_jkivilin_6093df1e_7 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_8
            (this.trans (congrArg (fun l => some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

end PEqualNP.Library.Machines

/-! ## Inlined from PEqualNP.Library.Machines.TwoPass -/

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

namespace PEqualNP.Library.Machines

open Turing

/-- The five stacks: input, three temporary stacks, output. -/
inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq

private theorem wm__gh_jkivilin_6093df1e_8 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_9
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

private theorem wm__gh_jkivilin_6093df1e_9 : True := trivial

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

end PEqualNP.Library.Machines

/-! ## The proof -/

/-! Micro-steps of a TM2 program: every micro-step does at most one stack operation, and one
`TM2.step` is a chain of micro-steps ending in exactly one boundary (a `goto` or a `halt`). -/

namespace SP107
open Turing Function

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- What a micro-step does to the stacks. -/
inductive Ev (Γ : K → Type) : Type
  | push (k : K) (g : Γ k)
  | pop (k : K) (g : Γ k)
  | popE (k : K)
  | nop

/-- Micro-states: a remaining statement with the internal state; the middle of a peek (the symbol
just popped still has to be pushed back); halted. -/
inductive MS (Γ : K → Type) (Λ σ : Type) : Type
  | run (s : TM2.Stmt Γ Λ σ) (v : σ)
  | mid (k : K) (g : Γ k) (s : TM2.Stmt Γ Λ σ) (v : σ)
  | halted (v : σ)

/-- The transition instances of the program `M`: source, event, boundary flag, target. -/
inductive Tr (M : Λ → TM2.Stmt Γ Λ σ) : MS Γ Λ σ → Ev Γ → Bool → MS Γ Λ σ → Prop
  | push (k f q v) : Tr M (.run (.push k f q) v) (.push k (f v)) false (.run q v)
  | peekS (k f q v g) : Tr M (.run (.peek k f q) v) (.pop k g) false (.mid k g q (f v (some g)))
  | peekN (k f q v) : Tr M (.run (.peek k f q) v) (.popE k) false (.run q (f v none))
  | mid (k g s v) : Tr M (.mid k g s v) (.push k g) false (.run s v)
  | popS (k f q v g) : Tr M (.run (.pop k f q) v) (.pop k g) false (.run q (f v (some g)))
  | popN (k f q v) : Tr M (.run (.pop k f q) v) (.popE k) false (.run q (f v none))
  | load (a q v) : Tr M (.run (.load a q) v) .nop false (.run q (a v))
  | branch (f q₁ q₂ v) : Tr M (.run (.branch f q₁ q₂) v) .nop false (.run (cond (f v) q₁ q₂) v)
  | goto (f v) : Tr M (.run (.goto f) v) .nop true (.run (M (f v)) v)
  | halt (v) : Tr M (.run .halt v) .nop true (.halted v)

/-- The effect of an event on the stacks. -/
def Ev.ok : Ev Γ → (∀ k, List (Γ k)) → (∀ k, List (Γ k)) → Prop
  | .push k g, S, S' => S' = update S k (g :: S k)
  | .pop k g, S, S' => ∃ r, S k = g :: r ∧ S' = update S k r
  | .popE k, S, S' => S k = [] ∧ S' = S
  | .nop, S, S' => S' = S

/-- An entry of a micro-run. -/
structure It (Γ : K → Type) (Λ σ : Type) where
  src : MS Γ Λ σ
  ev : Ev Γ
  bd : Bool
  tgt : MS Γ Λ σ

/-- A chain of valid entries from one micro-configuration to another. -/
inductive Chain (M : Λ → TM2.Stmt Γ Λ σ) :
    List (It Γ Λ σ) → MS Γ Λ σ → (∀ k, List (Γ k)) → MS Γ Λ σ → (∀ k, List (Γ k)) → Prop
  | nil (m S) : Chain M [] m S m S
  | cons {m e b m' S S' L m'' S''} (h : Tr M m e b m') (ho : e.ok S S')
      (hc : Chain M L m' S' m'' S'') : Chain M (⟨m, e, b, m'⟩ :: L) m S m'' S''

theorem Chain.append {M : Λ → TM2.Stmt Γ Λ σ} {L₁ L₂ m S m' S' m'' S''}
    (h₁ : Chain M L₁ m S m' S') (h₂ : Chain M L₂ m' S' m'' S'') :
    Chain M (L₁ ++ L₂) m S m'' S'' := by
  induction h₁ with
  | nil => exact h₂
  | cons h ho _ ih => exact Chain.cons h ho (ih h₂)

/-- Number of boundaries in a list of entries. -/
def nbd (L : List (It Γ Λ σ)) : ℕ := (L.filter (fun i => i.bd)).length

@[simp] theorem nbd_nil : nbd ([] : List (It Γ Λ σ)) = 0 := rfl
theorem nbd_cons (i : It Γ Λ σ) (L) : nbd (i :: L) = (if i.bd then 1 else 0) + nbd L := by
  unfold nbd; by_cases h : i.bd <;> simp [h, List.filter_cons] <;> omega
theorem nbd_append (L₁ L₂ : List (It Γ Λ σ)) : nbd (L₁ ++ L₂) = nbd L₁ + nbd L₂ := by
  unfold nbd; simp

/-- Micro-state a configuration stands for. -/
def tgtOf (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : MS Γ Λ σ :=
  match c.l with
  | some l => .run (M l) c.var
  | none => .halted c.var

/-- Size of a statement: a bound on the number of micro-steps of one step. -/
def ssz : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => ssz q + 1
  | .peek _ _ q => ssz q + 2
  | .pop _ _ q => ssz q + 1
  | .load _ q => ssz q + 1
  | .branch _ q₁ q₂ => max (ssz q₁) (ssz q₂) + 1
  | .goto _ => 1
  | .halt => 1

theorem upd_tail_cons (S : ∀ k, List (Γ k)) (k : K) (g : Γ k) (r : List (Γ k)) (h : S k = g :: r) :
    update (update S k r) k (g :: (update S k r) k) = S := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [h]
  · simp [hj]

/-- One step of the program is a chain with exactly one boundary. -/
theorem chain_of_stepAux (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)),
      ∃ L, Chain M L (.run s v) S (tgtOf M (TM2.stepAux s v S)) (TM2.stepAux s v S).stk ∧
        nbd L = 1 ∧ L.length ≤ ssz s := by
  intro s
  induction s with
  | push k f q ih =>
    intro v S
    obtain ⟨L, hc, hn, hl⟩ := ih v (update S k (f v :: S k))
    exact ⟨_ :: L, Chain.cons (Tr.push k f q v) rfl hc, by rw [nbd_cons, hn]; rfl,
      by simp [ssz]; omega⟩
  | peek k f q ih =>
    intro v S
    obtain ⟨L, hc, hn, hl⟩ := ih (f v (S k).head?) S
    cases hS : S k with
    | nil =>
      rw [hS] at hc
      refine ⟨_ :: L, Chain.cons (Tr.peekN k f q v) ⟨hS, rfl⟩ ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, hS] using hc
      · rw [nbd_cons, hn]; rfl
      · simp [ssz]; omega
    | cons g r =>
      rw [hS] at hc
      refine ⟨_ :: _ :: L, Chain.cons (Tr.peekS k f q v g) ⟨r, hS, rfl⟩
        (Chain.cons (Tr.mid k g q _) rfl ?_), ?_, ?_⟩
      · rw [upd_tail_cons S k g r hS]; simpa [TM2.stepAux, hS] using hc
      · rw [nbd_cons, nbd_cons, hn]; rfl
      · simp [ssz]; omega
  | pop k f q ih =>
    intro v S
    obtain ⟨L, hc, hn, hl⟩ := ih (f v (S k).head?) (update S k (S k).tail)
    cases hS : S k with
    | nil =>
      rw [hS] at hc
      have e : update S k ([] : List (Γ k)) = S := by
        funext j; by_cases hj : j = k
        · subst hj; simp [hS]
        · simp [hj]
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_10
      rw [List.tail_nil, e] at hc
      refine ⟨_ :: L, Chain.cons (Tr.popN k f q v) ⟨hS, rfl⟩ ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, hS, e] using hc
      · rw [nbd_cons, hn]; rfl
      · simp [ssz]; omega
    | cons g r =>
      rw [hS] at hc
      refine ⟨_ :: L, Chain.cons (Tr.popS k f q v g) ⟨r, hS, rfl⟩ ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, hS] using hc
      · rw [nbd_cons, hn]; rfl
      · simp [ssz]; omega
  | load a q ih =>
    intro v S
    obtain ⟨L, hc, hn, hl⟩ := ih (a v) S
    exact ⟨_ :: L, Chain.cons (Tr.load a q v) rfl hc, by rw [nbd_cons, hn]; rfl,
      by simp [ssz]; omega⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    cases hf : f v with
    | true =>
      obtain ⟨L, hc, hn, hl⟩ := ih₁ v S
      refine ⟨_ :: L, Chain.cons (Tr.branch f q₁ q₂ v) rfl ?_, by rw [nbd_cons, hn]; rfl,
        by simp [ssz]; omega⟩
      simpa [TM2.stepAux, hf] using hc
    | false =>
      obtain ⟨L, hc, hn, hl⟩ := ih₂ v S
      refine ⟨_ :: L, Chain.cons (Tr.branch f q₁ q₂ v) rfl ?_, by rw [nbd_cons, hn]; rfl,
        by simp [ssz]; omega⟩
      simpa [TM2.stepAux, hf] using hc
  | goto f =>
    intro v S
    exact ⟨[⟨_, _, _, _⟩], Chain.cons (Tr.goto f v) rfl (Chain.nil _ _), rfl, by simp [ssz]⟩
  | halt =>
    intro v S
    exact ⟨[⟨_, _, _, _⟩], Chain.cons (Tr.halt v) rfl (Chain.nil _ _), rfl, by simp [ssz]⟩

/-- A chain from a running statement to a halted state starts with the chain of that step. -/
theorem stepAux_of_chain (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (L : List (It Γ Λ σ)) (v' : σ)
      (S' : ∀ k, List (Γ k)), Chain M L (.run s v) S (.halted v') S' →
      ∃ L₂, Chain M L₂ (tgtOf M (TM2.stepAux s v S)) (TM2.stepAux s v S).stk (.halted v') S' ∧
        nbd L = nbd L₂ + 1 ∧ L₂.length < L.length := by
  intro s
  induction s with
  | push k f q ih =>
    intro v S L v' S' h
    cases h with
    | cons ht ho hc =>
      cases ht
      obtain rfl := ho
      obtain ⟨L₂, h₂, hn, hl⟩ := ih v _ _ v' S' hc
      exact ⟨L₂, h₂, by rw [nbd_cons, hn]; simp, by simp; omega⟩
  | peek k f q ih =>
    intro v S L v' S' h
    cases h with
    | cons ht ho hc =>
      cases ht with
      | peekS _ _ _ _ g =>
        obtain ⟨r, hS, rfl⟩ := ho
        cases hc with
        | cons ht' ho' hc' =>
          cases ht'
          obtain rfl := ho'
          rw [upd_tail_cons S k g r hS] at hc'
          obtain ⟨L₂, h₂, hn, hl⟩ := ih _ _ _ v' S' hc'
          refine ⟨L₂, ?_, by rw [nbd_cons, nbd_cons, hn]; simp, by simp; omega⟩
          simpa [TM2.stepAux, hS] using h₂
      | peekN =>
        obtain ⟨hS, rfl⟩ := ho
        obtain ⟨L₂, h₂, hn, hl⟩ := ih _ _ _ v' S' hc
        refine ⟨L₂, ?_, by rw [nbd_cons, hn]; simp, by simp; omega⟩
        simpa [TM2.stepAux, hS] using h₂
  | pop k f q ih =>
    intro v S L v' S' h
    cases h with
    | cons ht ho hc =>
      cases ht with
      | popS _ _ _ _ g =>
        obtain ⟨r, hS, rfl⟩ := ho
        obtain ⟨L₂, h₂, hn, hl⟩ := ih _ _ _ v' S' hc
        refine ⟨L₂, ?_, by rw [nbd_cons, hn]; simp, by simp; omega⟩
        simpa [TM2.stepAux, hS] using h₂
      | popN =>
        obtain ⟨hS, hS2⟩ := ho
        rw [hS2] at hc
        obtain ⟨L₂, h₂, hn, hl⟩ := ih _ _ _ v' S' hc
        refine ⟨L₂, ?_, by rw [nbd_cons, hn]; simp, by simp; omega⟩
        have e : update S k ([] : List (Γ k)) = S := by
          funext j; by_cases hj : j = k
          · subst hj; simp [hS]
          · simp [hj]
        simpa [TM2.stepAux, hS, e] using h₂
  | load a q ih =>
    intro v S L v' S' h
    cases h with
    | cons ht ho hc =>
      cases ht
      obtain rfl := ho
      obtain ⟨L₂, h₂, hn, hl⟩ := ih _ _ _ v' S' hc
      exact ⟨L₂, h₂, by rw [nbd_cons, hn]; simp, by simp; omega⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S L v' S' h
    cases h with
    | cons ht ho hc =>
      cases ht
      obtain rfl := ho
      cases hf : f v with
      | true =>
        rw [hf] at hc
        obtain ⟨L₂, h₂, hn, hl⟩ := ih₁ _ _ _ v' S' hc
        refine ⟨L₂, ?_, by rw [nbd_cons, hn]; simp, by simp; omega⟩
        simpa [TM2.stepAux, hf] using h₂
      | false =>
        rw [hf] at hc
        obtain ⟨L₂, h₂, hn, hl⟩ := ih₂ _ _ _ v' S' hc
        refine ⟨L₂, ?_, by rw [nbd_cons, hn]; simp, by simp; omega⟩
        simpa [TM2.stepAux, hf] using h₂
  | goto f =>
    intro v S L v' S' h
    cases h with
    | cons ht ho hc =>
      cases ht
      obtain rfl := ho
      exact ⟨_, hc, by rw [nbd_cons]; simp; omega, by simp⟩
  | halt =>
    intro v S L v' S' h
    cases h with
    | cons ht ho hc =>
      cases ht
      obtain rfl := ho
      exact ⟨_, hc, by rw [nbd_cons]; simp; omega, by simp⟩

private theorem wm__gh_jkivilin_6093df1e_10 : True := trivial

theorem iter_none {α : Type} (f : α → Option α) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

/-- A halting computation of `n` steps is a chain with `n` boundaries. -/
theorem chain_of_steps (M : Λ → TM2.Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, ssz (M l) ≤ d) :
    ∀ (n : ℕ) (c : TM2.Cfg Γ Λ σ) (v' : σ) (S' : ∀ k, List (Γ k)),
      (flip bind (TM2.step M))^[n] (some c) = some ⟨none, v', S'⟩ →
      ∃ L, Chain M L (tgtOf M c) c.stk (.halted v') S' ∧ nbd L = n ∧ L.length ≤ n * d := by
  intro n
  induction n with
  | zero =>
    intro c v' S' h
    have hc : c = ⟨none, v', S'⟩ := by simpa using h
    subst hc
    exact ⟨[], Chain.nil _ _, rfl, by simp⟩
  | succ n ih =>
    intro c v' S' h
    rw [iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have : flip bind (TM2.step M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iter_none] at h
      exact absurd h (by simp)
    | some l =>
      have e : flip bind (TM2.step M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ))
          = some (TM2.stepAux (M l) v S) := rfl
      rw [e] at h
      obtain ⟨L₂, h₂, hn₂, hl₂⟩ := ih _ v' S' h
      obtain ⟨L₁, h₁, hn₁, hl₁⟩ := chain_of_stepAux M (M l) v S
      refine ⟨L₁ ++ L₂, h₁.append h₂, by rw [nbd_append, hn₁, hn₂]; omega, ?_⟩
      have := hd l
      rw [List.length_append, Nat.succ_mul]
      omega

/-- A chain to a halted state is a halting computation with as many steps as boundaries. -/
theorem steps_of_chain (M : Λ → TM2.Stmt Γ Λ σ) (v' : σ) (S' : ∀ k, List (Γ k)) :
    ∀ (N : ℕ) (L : List (It Γ Λ σ)) (c : TM2.Cfg Γ Λ σ), L.length ≤ N →
      Chain M L (tgtOf M c) c.stk (.halted v') S' →
      (flip bind (TM2.step M))^[nbd L] (some c) = some ⟨none, v', S'⟩ := by
  intro N
  induction N with
  | zero =>
    intro L c hL h
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hL)
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => cases h; rfl
    | some l => cases h
  | succ N ih =>
    intro L c hL h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      cases h with
      | nil => rfl
      | cons ht _ _ => cases ht
    | some l =>
      obtain ⟨L₂, h₂, hn, hl⟩ := stepAux_of_chain M (M l) v S L v' S' h
      rw [hn, iterate_succ_apply]
      have e : flip bind (TM2.step M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ))
          = some (TM2.stepAux (M l) v S) := rfl
      rw [e]
      exact ih L₂ _ (by omega) h₂

end
end SP107

/-! Per-stack decomposition of a chain. -/

namespace SP107
open Turing Function

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The effect of an event seen from stack `k` alone. -/
def evK (k : K) : Ev Γ → List (Γ k) → List (Γ k) → Prop
  | .push k' g, st, st' => if h : k' = k then st' = (h ▸ g) :: st else st' = st
  | .pop k' g, st, st' => if h : k' = k then st = (h ▸ g) :: st' else st' = st
  | .popE k', st, st' => if k' = k then st = [] ∧ st' = [] else st' = st
  | .nop, st, st' => st' = st

theorem ok_iff_evK (e : Ev Γ) (S S' : ∀ k, List (Γ k)) :
    e.ok S S' ↔ ∀ k, evK k e (S k) (S' k) := by
  cases e with
  | push k' g =>
    constructor
    · rintro rfl k
      by_cases h : k' = k
      · subst h; simp [evK]
      · simp [evK, h, Ne.symm h]
    · intro h
      funext k
      have := h k
      by_cases hk : k' = k
      · subst hk; simpa [evK] using this
      · simpa [evK, hk, Ne.symm hk] using this
  | pop k' g =>
    constructor
    · rintro ⟨r, hS, rfl⟩ k
      by_cases h : k' = k
      · subst h; simp [evK, hS]
      · simp [evK, h, Ne.symm h]
    · intro h
      refine ⟨S' k', by simpa [evK] using h k', ?_⟩
      funext k
      have := h k
      by_cases hk : k' = k
      · subst hk; simp
      · simpa [evK, hk, Ne.symm hk] using this
  | popE k' =>
    constructor
    · rintro ⟨hS, rfl⟩ k
      by_cases h : k' = k
      · subst h; simp [evK, hS]
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_11
      · simp [evK, h]
    · intro h
      have h0 : S k' = [] ∧ S' k' = [] := by simpa [evK] using h k'
      refine ⟨h0.1, ?_⟩
      funext k
      have := h k
      by_cases hk : k' = k
      · subst hk
        have h2 : S k' = [] ∧ S' k' = [] := by simpa [evK] using this
        rw [h2.1, h2.2]
      · simpa [evK, hk] using this
  | nop =>
    constructor
    · rintro rfl k; simp [evK]
    · intro h; funext k; simpa [evK] using h k

/-- Replaying a list of events on stack `k`. -/
inductive RepK (k : K) : List (Ev Γ) → List (Γ k) → List (Γ k) → Prop
  | nil (st) : RepK k [] st st
  | cons {e es st st' st''} (h : evK k e st st') (hr : RepK k es st' st'') :
      RepK k (e :: es) st st''

private theorem wm__gh_jkivilin_6093df1e_11 : True := trivial

theorem repK_nil {k : K} {st st' : List (Γ k)} (h : RepK k ([] : List (Ev Γ)) st st') :
    st' = st := by
  cases h; rfl

theorem repK_cons {k : K} {e : Ev Γ} {es : List (Ev Γ)} {st st'' : List (Γ k)}
    (h : RepK k (e :: es) st st'') : ∃ st', evK k e st st' ∧ RepK k es st' st'' := by
  cases h with
  | cons h hr => exact ⟨_, h, hr⟩

/-- The entries are valid transition instances and linked from `m` to `m'`. -/
inductive Linked (M : Λ → TM2.Stmt Γ Λ σ) : List (It Γ Λ σ) → MS Γ Λ σ → MS Γ Λ σ → Prop
  | nil (m) : Linked M [] m m
  | cons {m e b m' L m''} (h : Tr M m e b m') (hl : Linked M L m' m'') :
      Linked M (⟨m, e, b, m'⟩ :: L) m m''

theorem chain_iff (M : Λ → TM2.Stmt Γ Λ σ) (L : List (It Γ Λ σ)) :
    ∀ (m : MS Γ Λ σ) (S : ∀ k, List (Γ k)) (m' : MS Γ Λ σ) (S' : ∀ k, List (Γ k)),
      Chain M L m S m' S' ↔
        Linked M L m m' ∧ ∀ k, RepK k (L.map (fun i => i.ev)) (S k) (S' k) := by
  induction L with
  | nil =>
    intro m S m' S'
    constructor
    · intro h; cases h; exact ⟨Linked.nil _, fun k => RepK.nil _⟩
    · rintro ⟨hl, hr⟩
      cases hl
      have : S = S' := by funext k; exact (repK_nil (hr k)).symm
      subst this; exact Chain.nil _ _
  | cons i L ih =>
    intro m S m' S'
    constructor
    · intro h
      cases h with
      | cons ht ho hc =>
        obtain ⟨hl, hr⟩ := (ih _ _ _ _).mp hc
        exact ⟨Linked.cons ht hl, fun k => RepK.cons ((ok_iff_evK _ _ _).mp ho k) (hr k)⟩
    · rintro ⟨hl, hr⟩
      obtain ⟨m0, e0, b0, m1⟩ := i
      cases hl with
      | cons ht hl' =>
        have : ∀ k, ∃ st, evK k e0 (S k) st ∧ RepK k (L.map (fun i => i.ev)) st (S' k) := by
          intro k
          exact repK_cons (hr k)
        choose S₁ h₁ h₂ using this
        exact Chain.cons ht ((ok_iff_evK _ _ _).mpr h₁) ((ih _ _ _ _).mpr ⟨hl', h₂⟩)

end
end SP107

/-! Acceptance within a time bound, as the existence of a transcript. -/

namespace SP107
open Turing Function

/-- A bound on the number of micro-steps of one step of `tm`. -/
noncomputable def dOf (tm : FinTM2) : ℕ :=
  @Finset.sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => ssz (tm.m l))

theorem ssz_le_dOf (tm : FinTM2) (l : tm.Λ) : ssz (tm.m l) ≤ dOf tm := by
  exact @Finset.le_sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => ssz (tm.m l)) l
    (@Finset.mem_univ tm.Λ tm.ΛFin l)

/-- The transcript condition for `tm` on input `inp` with output `out` and at most `N` steps. -/
def AccT (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (N : ℕ)
    (L : List (It tm.Γ tm.Λ tm.σ)) : Prop :=
  Linked tm.m L (.run (tm.m tm.main) tm.initialState) (.halted tm.initialState) ∧
    (∀ k, RepK k (L.map (fun i => i.ev)) ((initList tm inp).stk k) ((haltList tm out).stk k)) ∧
    nbd L ≤ N

theorem acc_iff (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (N : ℕ) :
    Nonempty (TM2OutputsInTime tm inp (some out) N) ↔ ∃ L, AccT tm inp out N L := by
  constructor
  · rintro ⟨⟨⟨steps, h⟩, hle⟩⟩
    replace hle : steps ≤ N := hle
    obtain ⟨L, hc, hn, -⟩ := chain_of_steps tm.m (dOf tm) (ssz_le_dOf tm) steps (initList tm inp)
      tm.initialState (haltList tm out).stk h
    exact ⟨L, ((chain_iff tm.m L _ _ _ _).mp hc).1, ((chain_iff tm.m L _ _ _ _).mp hc).2,
      by omega⟩
  · rintro ⟨L, hl, hr, hn⟩
    have hc : Chain tm.m L (tgtOf tm.m (initList tm inp)) (initList tm inp).stk
        (.halted tm.initialState) (haltList tm out).stk :=
      (chain_iff tm.m L _ _ _ _).mpr ⟨hl, hr⟩
    exact ⟨⟨⟨nbd L, steps_of_chain tm.m _ _ L.length L _ le_rfl hc⟩, hn⟩⟩

/-- The honest transcript is short: at most `N * dOf tm` entries. -/
theorem acc_short (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (N : ℕ)
    (h : Nonempty (TM2OutputsInTime tm inp (some out) N)) :
    ∃ L, AccT tm inp out N L ∧ L.length ≤ N * dOf tm := by
  obtain ⟨⟨⟨steps, h⟩, hle⟩⟩ := h
  replace hle : steps ≤ N := hle
  obtain ⟨L, hc, hn, hlen⟩ := chain_of_steps tm.m (dOf tm) (ssz_le_dOf tm) steps (initList tm inp)
    tm.initialState (haltList tm out).stk h
  refine ⟨L, ⟨((chain_iff tm.m L _ _ _ _).mp hc).1, ((chain_iff tm.m L _ _ _ _).mp hc).2,
    by omega⟩, hlen.trans (Nat.mul_le_mul_right _ hle)⟩

end SP107

/-! The finite list of transition instances of a machine. -/

namespace SP107
open Turing Function

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Sub-statements, the statement itself included. -/
def sub : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: sub q
  | .peek k f q => .peek k f q :: sub q
  | .pop k f q => .pop k f q :: sub q
  | .load a q => .load a q :: sub q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (sub q₁ ++ sub q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

theorem self_mem_sub (s : TM2.Stmt Γ Λ σ) : s ∈ sub s := by
  cases s <;> simp [sub]

theorem sub_trans {s q : TM2.Stmt Γ Λ σ} (h : q ∈ sub s) : ∀ r ∈ sub q, r ∈ sub s := by
  induction s with
  | push k f s ih =>
    simp only [sub, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun r hr => hr
    · exact fun r hr => List.mem_cons_of_mem _ (ih h r hr)
  | peek k f s ih =>
    simp only [sub, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun r hr => hr
    · exact fun r hr => List.mem_cons_of_mem _ (ih h r hr)
  | pop k f s ih =>
    simp only [sub, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun r hr => hr
    · exact fun r hr => List.mem_cons_of_mem _ (ih h r hr)
  | load a s ih =>
    simp only [sub, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun r hr => hr
    · exact fun r hr => List.mem_cons_of_mem _ (ih h r hr)
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [sub, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact fun r hr => hr
    · exact fun r hr => List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h r hr))
    · exact fun r hr => List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h r hr))
  | goto f =>
    simp only [sub, List.mem_singleton] at h
    subst h; exact fun r hr => hr
  | halt =>
    simp only [sub, List.mem_singleton] at h
    subst h; exact fun r hr => hr

/-- The symbols of stack `k` in a list of tagged symbols. -/
def symsAt (k : K) (sy : List (Σ k, Γ k)) : List (Γ k) :=
  sy.filterMap (fun x => if h : x.1 = k then some (h ▸ x.2) else none)

theorem mem_symsAt {k : K} {sy : List (Σ k, Γ k)} {g : Γ k} :
    g ∈ symsAt k sy ↔ (⟨k, g⟩ : Σ k, Γ k) ∈ sy := by
  unfold symsAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨k', g'⟩, hm, hx⟩
    by_cases h : k' = k
    · subst h
      simp only [dite_true, Option.some.injEq] at hx
      subst hx; exact hm
    · simp [h] at hx
  · intro h
    exact ⟨⟨k, g⟩, h, by simp⟩

/-- The transition instances whose source is the statement `s` itself (or the middle of its
peek), for the internal state `v` and popped symbols from `sy`. -/
def trsTop (M : Λ → TM2.Stmt Γ Λ σ) (sy : List (Σ k, Γ k)) (v : σ) :
    TM2.Stmt Γ Λ σ → List (It Γ Λ σ)
  | .push k f q => [⟨.run (.push k f q) v, .push k (f v), false, .run q v⟩]
  | .peek k f q =>
    ⟨.run (.peek k f q) v, .popE k, false, .run q (f v none)⟩ ::
      ((symsAt k sy).map (fun g =>
        (⟨.run (.peek k f q) v, .pop k g, false, .mid k g q (f v (some g))⟩ : It Γ Λ σ)) ++
       (symsAt k sy).map (fun g =>
        (⟨.mid k g q (f v (some g)), .push k g, false, .run q (f v (some g))⟩ : It Γ Λ σ)))
  | .pop k f q =>
    ⟨.run (.pop k f q) v, .popE k, false, .run q (f v none)⟩ ::
      (symsAt k sy).map (fun g =>
        (⟨.run (.pop k f q) v, .pop k g, false, .run q (f v (some g))⟩ : It Γ Λ σ))
  | .load a q => [⟨.run (.load a q) v, .nop, false, .run q (a v)⟩]
  | .branch f q₁ q₂ => [⟨.run (.branch f q₁ q₂) v, .nop, false, .run (cond (f v) q₁ q₂) v⟩]
  | .goto f => [⟨.run (.goto f) v, .nop, true, .run (M (f v)) v⟩]
  | .halt => [⟨.run .halt v, .nop, true, .halted v⟩]

theorem tr_of_mem_trsTop (M : Λ → TM2.Stmt Γ Λ σ) (sy : List (Σ k, Γ k)) (v : σ)
    (s : TM2.Stmt Γ Λ σ) (i : It Γ Λ σ) (h : i ∈ trsTop M sy v s) : Tr M i.src i.ev i.bd i.tgt := by
  cases s with
  | push k f q => simp only [trsTop, List.mem_singleton] at h; subst h; exact Tr.push ..
  | peek k f q =>
    simp only [trsTop, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨g, -, rfl⟩ | ⟨g, -, rfl⟩
    · exact Tr.peekN ..
    · exact Tr.peekS ..
    · exact Tr.mid ..
  | pop k f q =>
    simp only [trsTop, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨g, -, rfl⟩
    · exact Tr.popN ..
    · exact Tr.popS ..
  | load a q => simp only [trsTop, List.mem_singleton] at h; subst h; exact Tr.load ..
  | branch f q₁ q₂ => simp only [trsTop, List.mem_singleton] at h; subst h; exact Tr.branch ..
  | goto f => simp only [trsTop, List.mem_singleton] at h; subst h; exact Tr.goto ..
  | halt => simp only [trsTop, List.mem_singleton] at h; subst h; exact Tr.halt ..

/-- All transition instances with source statement in `sts`, internal state in `vs`, popped
symbols in `sy`. -/
def itemsOf (M : Λ → TM2.Stmt Γ Λ σ) (sts : List (TM2.Stmt Γ Λ σ)) (vs : List σ)
    (sy : List (Σ k, Γ k)) : List (It Γ Λ σ) :=
  sts.flatMap (fun s => vs.flatMap (fun v => trsTop M sy v s))

theorem tr_of_mem_itemsOf (M : Λ → TM2.Stmt Γ Λ σ) (sts vs) (sy : List (Σ k, Γ k))
    (i : It Γ Λ σ) (h : i ∈ itemsOf M sts vs sy) : Tr M i.src i.ev i.bd i.tgt := by
  simp only [itemsOf, List.mem_flatMap] at h
  obtain ⟨s, -, v, -, hi⟩ := h
  exact tr_of_mem_trsTop M sy v s i hi

/-- Symbols a statement can push. -/
def pushSyms (vs : List σ) : TM2.Stmt Γ Λ σ → List (Σ k, Γ k)
  | .push k f _ => vs.map (fun v => ⟨k, f v⟩)
  | _ => []

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_12
/-- Micro-states that stay inside the statement list `sts` with symbols from `sy`. -/
def Good (sts : List (TM2.Stmt Γ Λ σ)) (sy : List (Σ k, Γ k)) : MS Γ Λ σ → Prop
  | .run s _ => s ∈ sts
  | .mid k g q v' => (⟨k, g⟩ : Σ k, Γ k) ∈ sy ∧ ∃ f v, .peek k f q ∈ sts ∧ v' = f v (some g)
  | .halted _ => True

/-- Every symbol on the stacks is in `sy`. -/
def StkOk (sy : List (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k, ∀ g ∈ S k, (⟨k, g⟩ : Σ k, Γ k) ∈ sy

/-- Closure conditions on the statement list and the symbol list. -/
structure Closed (M : Λ → TM2.Stmt Γ Λ σ) (sts : List (TM2.Stmt Γ Λ σ)) (vs : List σ)
    (sy : List (Σ k, Γ k)) : Prop where
  roots : ∀ l, M l ∈ sts
  subs : ∀ s ∈ sts, ∀ r ∈ sub s, r ∈ sts
  vall : ∀ v : σ, v ∈ vs
  pushes : ∀ s ∈ sts, ∀ x ∈ pushSyms vs s, x ∈ sy

private theorem wm__gh_jkivilin_6093df1e_12 : True := trivial

theorem child_mem_sub_push (k : K) (f : σ → Γ k) (q : TM2.Stmt Γ Λ σ) :
    q ∈ sub (TM2.Stmt.push k f q) := List.mem_cons_of_mem _ (self_mem_sub q)
theorem child_mem_sub_peek (k : K) (f : σ → Option (Γ k) → σ) (q : TM2.Stmt Γ Λ σ) :
    q ∈ sub (TM2.Stmt.peek k f q) := List.mem_cons_of_mem _ (self_mem_sub q)
theorem child_mem_sub_pop (k : K) (f : σ → Option (Γ k) → σ) (q : TM2.Stmt Γ Λ σ) :
    q ∈ sub (TM2.Stmt.pop k f q) := List.mem_cons_of_mem _ (self_mem_sub q)
theorem child_mem_sub_load (a : σ → σ) (q : TM2.Stmt Γ Λ σ) :
    q ∈ sub (TM2.Stmt.load a q) := List.mem_cons_of_mem _ (self_mem_sub q)
theorem child_mem_sub_branch (f : σ → Bool) (q₁ q₂ : TM2.Stmt Γ Λ σ) (b : Bool) :
    cond b q₁ q₂ ∈ sub (TM2.Stmt.branch f q₁ q₂) := by
  cases b
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_sub q₂))
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_sub q₁))

/-- One valid micro-step from a good state on good stacks is in the item list, and leads to a
good state on good stacks. -/
theorem step_good (M : Λ → TM2.Stmt Γ Λ σ) {sts vs} {sy : List (Σ k, Γ k)}
    (hC : Closed M sts vs sy) {m e b m'} {S S' : ∀ k, List (Γ k)}
    (ht : Tr M m e b m') (ho : e.ok S S') (hg : Good sts sy m) (hs : StkOk sy S) :
    (⟨m, e, b, m'⟩ : It Γ Λ σ) ∈ itemsOf M sts vs sy ∧ Good sts sy m' ∧ StkOk sy S' := by
  have mem : ∀ (s : TM2.Stmt Γ Λ σ) (v : σ) (i : It Γ Λ σ), s ∈ sts → i ∈ trsTop M sy v s →
      i ∈ itemsOf M sts vs sy := fun s v i hs hi =>
    List.mem_flatMap.mpr ⟨s, hs, List.mem_flatMap.mpr ⟨v, hC.vall v, hi⟩⟩
  have stk_push : ∀ (k : K) (g : Γ k), (⟨k, g⟩ : Σ k, Γ k) ∈ sy →
      StkOk sy (update S k (g :: S k)) := by
    intro k g hgs j x hx
    by_cases hj : j = k
    · subst hj
      simp only [update_self, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hgs
      · exact hs _ x hx
    · rw [update_of_ne hj] at hx; exact hs _ x hx
  have stk_pop : ∀ (k : K) (g : Γ k) (r : List (Γ k)), S k = g :: r → StkOk sy (update S k r) := by
    intro k g r hS j x hx
    by_cases hj : j = k
    · subst hj
      simp only [update_self] at hx
      exact hs _ x (by rw [hS]; exact List.mem_cons_of_mem _ hx)
    · rw [update_of_ne hj] at hx; exact hs _ x hx
  cases ht with
  | push k f q v =>
    obtain rfl := ho
    have hin : TM2.Stmt.push k f q ∈ sts := hg
    refine ⟨mem _ v _ hin (by simp [trsTop]), hC.subs _ hin _ (child_mem_sub_push k f q), ?_⟩
    exact stk_push k (f v) (hC.pushes _ hin _ (List.mem_map.mpr ⟨v, hC.vall v, rfl⟩))
  | peekS k f q v g =>
    obtain ⟨r, hS, rfl⟩ := ho
    have hin : TM2.Stmt.peek k f q ∈ sts := hg
    have hgs : (⟨k, g⟩ : Σ k, Γ k) ∈ sy := hs k g (by rw [hS]; exact List.mem_cons_self ..)
    refine ⟨mem _ v _ hin ?_, ⟨hgs, f, v, hin, rfl⟩, stk_pop k g r hS⟩
    simp only [trsTop, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨g, mem_symsAt.mpr hgs, rfl⟩)
  | peekN k f q v =>
    obtain ⟨hS, rfl⟩ := ho
    have hin : TM2.Stmt.peek k f q ∈ sts := hg
    exact ⟨mem _ v _ hin (by simp [trsTop]), hC.subs _ hin _ (child_mem_sub_peek k f q), hs⟩
  | mid k g s v =>
    obtain rfl := ho
    obtain ⟨hgs, f, v₀, hin, rfl⟩ := hg
    refine ⟨mem _ v₀ _ hin ?_, hC.subs _ hin _ (child_mem_sub_peek k f s), stk_push k g hgs⟩
    simp only [trsTop, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr ⟨g, mem_symsAt.mpr hgs, rfl⟩)
  | popS k f q v g =>
    obtain ⟨r, hS, rfl⟩ := ho
    have hin : TM2.Stmt.pop k f q ∈ sts := hg
    have hgs : (⟨k, g⟩ : Σ k, Γ k) ∈ sy := hs k g (by rw [hS]; exact List.mem_cons_self ..)
    refine ⟨mem _ v _ hin ?_, hC.subs _ hin _ (child_mem_sub_pop k f q), stk_pop k g r hS⟩
    simp only [trsTop, List.mem_cons, List.mem_map]
    exact Or.inr ⟨g, mem_symsAt.mpr hgs, rfl⟩
  | popN k f q v =>
    obtain ⟨hS, rfl⟩ := ho
    have hin : TM2.Stmt.pop k f q ∈ sts := hg
    exact ⟨mem _ v _ hin (by simp [trsTop]), hC.subs _ hin _ (child_mem_sub_pop k f q), hs⟩
  | load a q v =>
    obtain rfl := ho
    have hin : TM2.Stmt.load a q ∈ sts := hg
    exact ⟨mem _ v _ hin (by simp [trsTop]), hC.subs _ hin _ (child_mem_sub_load a q), hs⟩
  | branch f q₁ q₂ v =>
    obtain rfl := ho
    have hin : TM2.Stmt.branch f q₁ q₂ ∈ sts := hg
    exact ⟨mem _ v _ hin (by simp [trsTop]),
      hC.subs _ hin _ (child_mem_sub_branch f q₁ q₂ (f v)), hs⟩
  | goto f v =>
    obtain rfl := ho
    have hin : TM2.Stmt.goto f ∈ sts := hg
    exact ⟨mem _ v _ hin (by simp [trsTop]), hC.roots _, hs⟩
  | halt v =>
    obtain rfl := ho
    have hin : (TM2.Stmt.halt : TM2.Stmt Γ Λ σ) ∈ sts := hg
    exact ⟨mem _ v _ hin (by simp [trsTop]), trivial, hs⟩

/-- Every entry of a chain from a good state on good stacks is in the item list. -/
theorem chain_items (M : Λ → TM2.Stmt Γ Λ σ) {sts vs} {sy : List (Σ k, Γ k)}
    (hC : Closed M sts vs sy) {L m S m' S'} (h : Chain M L m S m' S')
    (hg : Good sts sy m) (hs : StkOk sy S) : ∀ i ∈ L, i ∈ itemsOf M sts vs sy := by
  induction h with
  | nil => intro i hi; cases hi
  | cons ht ho _ ih =>
    obtain ⟨h1, h2, h3⟩ := step_good M hC ht ho hg hs
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h1
    · exact ih h2 h3 i hi

end
end SP107

/-! The concrete lists for a `FinTM2`. -/

namespace SP107
open Turing Function

noncomputable def lsOf (tm : FinTM2) : List tm.Λ := (@Finset.univ tm.Λ tm.ΛFin).toList
noncomputable def vsOf (tm : FinTM2) : List tm.σ := (@Finset.univ tm.σ tm.σFin).toList
noncomputable def stsOf (tm : FinTM2) : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  (lsOf tm).flatMap (fun l => sub (tm.m l))
noncomputable def syOf (tm : FinTM2) : List (Σ k, tm.Γ k) :=
  (@Finset.univ (tm.Γ tm.k₀) tm.Γk₀Fin).toList.map (fun g => (⟨tm.k₀, g⟩ : Σ k, tm.Γ k)) ++
    (stsOf tm).flatMap (pushSyms (vsOf tm))
/-- The item list Δ of the machine. -/
noncomputable def deltaOf (tm : FinTM2) : List (It tm.Γ tm.Λ tm.σ) :=
  itemsOf tm.m (stsOf tm) (vsOf tm) (syOf tm)

theorem closedOf (tm : FinTM2) : Closed tm.m (stsOf tm) (vsOf tm) (syOf tm) where
  roots l := List.mem_flatMap.mpr
    ⟨l, (@Finset.mem_toList _ _ _).mpr (@Finset.mem_univ tm.Λ tm.ΛFin l), self_mem_sub _⟩
  subs s hs r hr := by
    obtain ⟨l, hl, hsl⟩ := List.mem_flatMap.mp hs
    exact List.mem_flatMap.mpr ⟨l, hl, sub_trans hsl r hr⟩
  vall v := (@Finset.mem_toList _ _ _).mpr (@Finset.mem_univ tm.σ tm.σFin v)
  pushes s hs x hx := List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, hx⟩)

theorem initList_stk_k0 (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) :
    (initList tm inp).stk tm.k₀ = inp := by
  simp [initList]

theorem initList_stk_ne (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (k : tm.K) (h : k ≠ tm.k₀) :
    (initList tm inp).stk k = [] := by
  simp [initList, h]

theorem haltList_stk_k1 (tm : FinTM2) (out : List (tm.Γ tm.k₁)) :
    (haltList tm out).stk tm.k₁ = out := by
  simp [haltList]

theorem haltList_stk_ne (tm : FinTM2) (out : List (tm.Γ tm.k₁)) (k : tm.K) (h : k ≠ tm.k₁) :
    (haltList tm out).stk k = [] := by
  simp [haltList, h]

theorem stkOk_init (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) :
    StkOk (syOf tm) (initList tm inp).stk := by
  intro k g hg
  by_cases h : k = tm.k₀
  · subst h
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨g, (@Finset.mem_toList _ _ _).mpr (@Finset.mem_univ _ tm.Γk₀Fin g), rfl⟩)
  · rw [initList_stk_ne tm inp k h] at hg; cases hg

/-- Acceptance within `N` steps gives a transcript whose entries all lie in Δ. -/
theorem acc_delta (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (N : ℕ)
    (h : Nonempty (TM2OutputsInTime tm inp (some out) N)) :
    ∃ L, AccT tm inp out N L ∧ L.length ≤ N * dOf tm ∧ ∀ i ∈ L, i ∈ deltaOf tm := by
  obtain ⟨⟨⟨steps, h⟩, hle⟩⟩ := h
  replace hle : steps ≤ N := hle
  obtain ⟨L, hc, hn, hlen⟩ := chain_of_steps tm.m (dOf tm) (ssz_le_dOf tm) steps (initList tm inp)
    tm.initialState (haltList tm out).stk h
  refine ⟨L, ⟨((chain_iff tm.m L _ _ _ _).mp hc).1, ((chain_iff tm.m L _ _ _ _).mp hc).2,
    by omega⟩, hlen.trans (Nat.mul_le_mul_right _ hle), ?_⟩
  exact chain_items tm.m (closedOf tm) hc ((closedOf tm).roots tm.main) (stkOk_init tm inp)

/-- Every item of Δ is a valid transition instance. -/
theorem tr_of_delta (tm : FinTM2) (i : It tm.Γ tm.Λ tm.σ) (h : i ∈ deltaOf tm) :
    Tr tm.m i.src i.ev i.bd i.tgt := tr_of_mem_itemsOf tm.m _ _ _ i h

end SP107

/-! The checker: alphabets, the instruction machine as a pure function. -/

namespace SP107

/-- Internal symbols: tick, field end, item end, end of string, done mark. -/
inductive Sy | t | f | s | e | x
  deriving DecidableEq

instance : Fintype Sy := Fintype.ofList [.t, .f, .s, .e, .x] (fun y => by cases y <;> simp)

/-- Replay stack symbols: block mark, tick. -/
inductive RS | mk | tk
  deriving DecidableEq

instance : Fintype RS := Fintype.ofList [.mk, .tk] (fun y => by cases y <;> simp)

/-- Actions of the fetch component on the stacks `A`, `B`. -/
inductive A1 | no | ld (y : Sy) | rw | sk | ex (y : Sy) | exrw | fl
  deriving DecidableEq, Fintype

/-- Actions on a replay stack. -/
inductive AR | no | mk | tk | ct | cm | ze | fl
  deriving DecidableEq

instance : Fintype AR :=
  Fintype.ofList [.no, .mk, .tk, .ct, .cm, .ze, .fl] (fun y => by cases y <;> simp)

/-- Actions on the bit-block stack `Rx`. -/
inductive AX | no | qb (b : Bool) | pb (b : Bool) | ze
  deriving DecidableEq, Fintype

/-- Actions of the loader. -/
inductive A6 | no | pc | lw (y : Sy) | fin
  deriving DecidableEq, Fintype

/-- A composite instruction. -/
structure Ins where
  a1 : A1
  a2 : AR
  a3 : AR
  a4 : AR
  a5 : AX
  a6 : A6
  deriving DecidableEq, Fintype

/-- Move one item (up to and including the first `s`) from `A` to `B`. -/
def skipItem : List Sy → List Sy → Option (List Sy × List Sy)
  | [], _ => none
  | y :: A, B => if y = Sy.s then some (A, y :: B) else skipItem A (y :: B)

def a1Step : A1 → List Sy × List Sy → Option (List Sy × List Sy)
  | .no, AB => some AB
  | .ld y, (A, B) => some (A, y :: B)
  | .rw, (A, B) => some (B.reverse ++ A, [])
  | .sk, (A, B) => skipItem A B
  | .ex y, (A, B) =>
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_13
    match A with
    | [] => none
    | y' :: A' => if y' = y then some (A', y :: B) else none
  | .exrw, (A, B) =>
    match A with
    | [] => none
    | y' :: A' => if y' = Sy.s then some ((Sy.s :: B).reverse ++ A', []) else none
  | .fl, _ => none

private theorem wm__gh_jkivilin_6093df1e_13 : True := trivial

def arStep : AR → List RS → Option (List RS)
  | .no, R => some R
  | .mk, R => some (RS.mk :: R)
  | .tk, R => some (RS.tk :: R)
  | .ct, R =>
    match R with
    | RS.tk :: R' => some R'
    | _ => none
  | .cm, R =>
    match R with
    | RS.mk :: R' => some R'
    | _ => none
  | .ze, R =>
    match R with
    | [] => some []
    | _ => none
  | .fl, _ => none

def axStep : AX → List RS → Option (List RS)
  | .no, R => some R
  | .qb false, R => some (RS.mk :: R)
  | .qb true, R => some (RS.tk :: RS.mk :: R)
  | .pb false, R =>
    match R with
    | RS.mk :: R' => some R'
    | _ => none
  | .pb true, R =>
    match R with
    | RS.tk :: RS.mk :: R' => some R'
    | _ => none
  | .ze, R =>
    match R with
    | [] => some []
    | _ => none

/-- State of the stack-pass transducer: field number (0 index, 1 tag, 2 source, 3 stack, 4 op,
5 symbol, 6 boundary, 7 budget, 8 target), whether the entry acts in this pass, the op count,
whether the stack field is still at its first symbol. -/
structure PS where
  fld : Fin 9
  act : Bool
  opc : Fin 4
  kfirst : Bool
  deriving DecidableEq, Fintype

def ps0 : PS := ⟨0, false, 0, false⟩

def fldSucc (i : Fin 9) : Fin 9 := if h : i.val + 1 < 9 then ⟨i.val + 1, h⟩ else i
def opSucc (i : Fin 4) : Fin 4 := if h : i.val + 1 < 4 then ⟨i.val + 1, h⟩ else i

/-- One step of the stack pass: new state, symbol written (if any), action on the pass stack. -/
def pstep (p : PS) : Sy → PS × Option Sy × AR
  | .s => (ps0, some .s, .no)
  | .e => (p, some .e, .no)
  | .x => if p.fld = 3 then (⟨4, false, p.opc, false⟩, some .x, .no) else (p, some .x, .no)
  | .f =>
    if p.fld = 2 then (⟨3, false, p.opc, true⟩, some .f, .no)
    else if p.fld = 3 then
      (if p.kfirst then (⟨4, true, p.opc, false⟩, some .x, .no)
       else (⟨4, false, p.opc, false⟩, some .f, .no))
    else if p.fld = 4 then
      (⟨5, p.act, p.opc, false⟩, some .f,
        if p.act then (if p.opc = 3 then .ze else if p.opc = 1 then .mk else .no) else .no)
    else if p.fld = 5 then
      (⟨6, p.act, p.opc, false⟩, some .f, if p.act ∧ p.opc = 2 then .cm else .no)
    else (⟨fldSucc p.fld, p.act, p.opc, false⟩, some .f, .no)
  | .t =>
    if p.fld = 3 then
      (if p.kfirst then (⟨3, false, p.opc, false⟩, none, .no)
       else (p, some .t, .no))
    else if p.fld = 4 then (⟨4, p.act, opSucc p.opc, false⟩, some .t, .no)
    else if p.fld = 5 then
      (p, some .t,
        if p.act then (if p.opc = 1 then .tk else if p.opc = 2 then .ct else .no) else .no)
    else (p, some .t, .no)

/-- One stack pass over the list `W1`, writing onto `W2` (reversed) with the pass stack `R`. -/
def pass : PS → List Sy → List Sy → List RS → Option (List Sy × List RS)
  | _, [], W2, R => some (W2, R)
  | p, y :: W1, W2, R =>
    match arStep (pstep p y).2.2 R with
    | none => none
    | some R' =>
      pass (pstep p y).1 W1 (match (pstep p y).2.1 with | some z => z :: W2 | none => W2) R'

/-- `c` stack passes; each must leave the pass stack empty. -/
def passes : ℕ → List Sy → Option (List Sy)
  | 0, W => some W
  | c + 1, W =>
    match pass ps0 W [] [] with
    | some (W2, []) => passes c W2.reverse
    | _ => none

/-- Loader state: the transcript being loaded (reversed), the pass counter, and the result of
the passes once they have run. -/
structure LS where
  W2 : List Sy
  C : ℕ
  W1 : List Sy

def a6Step : A6 → LS → Option LS
  | .no, l => some l
  | .pc, l => some { l with C := l.C + 1 }
  | .lw y, l => some { l with W2 := y :: l.W2 }
  | .fin, l =>
    match passes l.C (l.W2.reverse ++ l.W1) with
    | some W => some ⟨[], 0, W⟩
    | none => none

/-- The state of the instruction machine. -/
structure IMS where
  AB : List Sy × List Sy
  R2 : List RS
  R3 : List RS
  Rt : List RS
  Rx : List RS
  L : LS

def ims0 : IMS := ⟨([], []), [], [], [], [], ⟨[], 0, []⟩⟩

def istep (i : Ins) (m : IMS) : Option IMS :=
  (a1Step i.a1 m.AB).bind fun ab =>
  (arStep i.a2 m.R2).bind fun r2 =>
  (arStep i.a3 m.R3).bind fun r3 =>
  (arStep i.a4 m.Rt).bind fun rt =>
  (axStep i.a5 m.Rx).bind fun rx =>
  (a6Step i.a6 m.L).bind fun l => some ⟨ab, r2, r3, rt, rx, l⟩

def imRun : List Ins → IMS → Option IMS
  | [], m => some m
  | i :: is, m => (istep i m).bind (imRun is)

/-- Runs of the single components. -/
def run1 : List A1 → List Sy × List Sy → Option (List Sy × List Sy)
  | [], m => some m
  | i :: is, m => (a1Step i m).bind (run1 is)
def runR : List AR → List RS → Option (List RS)
  | [], m => some m
  | i :: is, m => (arStep i m).bind (runR is)
def runX : List AX → List RS → Option (List RS)
  | [], m => some m
  | i :: is, m => (axStep i m).bind (runX is)
def run6 : List A6 → LS → Option LS
  | [], m => some m
  | i :: is, m => (a6Step i m).bind (run6 is)

/-- The machine succeeds exactly when every component does. -/
theorem imRun_isSome (is : List Ins) : ∀ m : IMS,
    (imRun is m).isSome ↔
      (run1 (is.map Ins.a1) m.AB).isSome ∧ (runR (is.map Ins.a2) m.R2).isSome ∧
      (runR (is.map Ins.a3) m.R3).isSome ∧ (runR (is.map Ins.a4) m.Rt).isSome ∧
      (runX (is.map Ins.a5) m.Rx).isSome ∧ (run6 (is.map Ins.a6) m.L).isSome := by
  induction is with
  | nil => intro m; simp [imRun, run1, runR, runX, run6]
  | cons i is ih =>
    intro m
    simp only [imRun, istep, List.map_cons, run1, runR, runX, run6]
    cases h1 : a1Step i.a1 m.AB <;> cases h2 : arStep i.a2 m.R2 <;>
      cases h3 : arStep i.a3 m.R3 <;> cases h4 : arStep i.a4 m.Rt <;>
      cases h5 : axStep i.a5 m.Rx <;> cases h6 : a6Step i.a6 m.L <;>
      simp [ih]

end SP107

/-! The two transducers: the decoder and the product of the component automata. -/

namespace SP107

/-- The record alphabet: clock ticks, bits of `x`, bits of `u`. -/
abbrev Rc : Type := (Bool ⊕ Bool) ⊕ Bool

/-- Tokens: a clock tick; a bit of `x` with the description symbol it completes, if any; a bit
of `u` with the witness symbol it completes, if any. -/
inductive Tok
  | tt
  | xd (b : Bool) (o : Option Sy)
  | wd (o : Option Sy)
  deriving DecidableEq

def dec2 : Bool → Bool → Sy
  | true, true => .t
  | true, false => .f
  | false, true => .s
  | false, false => .e

/-- Phase of the decoder inside `x`: the leading ones, the description, after its end. -/
inductive XP | ones | body | done
  deriving DecidableEq

instance : Fintype XP := Fintype.ofList [.ones, .body, .done] (fun y => by cases y <;> simp)

structure DS where
  xph : XP
  xh : Option Bool
  wdone : Bool
  wh : Option Bool
  deriving DecidableEq, Fintype

def ds0 : DS := ⟨.ones, none, false, none⟩

def decStep (d : DS) : Rc → DS × Option Tok
  | .inl (.inl _) => (d, some .tt)
  | .inl (.inr b) =>
    match d.xph with
    | .ones => if b then (d, some (.xd b none)) else ({ d with xph := .body }, some (.xd b none))
    | .body =>
      match d.xh with
      | none => ({ d with xh := some b }, some (.xd b none))
      | some b0 =>
        ({ d with xh := none, xph := if dec2 b0 b = .e then .done else .body },
          some (.xd b (some (dec2 b0 b))))
    | .done => (d, some (.xd b none))
  | .inr b =>
    if d.wdone then (d, some (.wd none))
    else
      match d.wh with
      | none => ({ d with wh := some b }, some (.wd none))
      | some b0 =>
        ({ d with wh := none, wdone := decide (dec2 b0 b = .e) }, some (.wd (some (dec2 b0 b))))

/-- Field counter update on a witness symbol. -/
def fldNext (i : Fin 9) : Sy → Fin 9
  | .f => fldSucc i
  | .s => 0
  | _ => i

/-! ### Component 1: fetch -/

inductive Q1 | hdr | lod | idx | idt | clm | fin
  deriving DecidableEq

instance : Fintype Q1 :=
  Fintype.ofList [.hdr, .lod, .idx, .idt, .clm, .fin] (fun y => by cases y <;> simp)

def step1 (q : Q1) : Tok → Q1 × A1
  | .tt => (q, .no)
  | .xd _ none => (q, .no)
  | .wd none => (q, .no)
  | .xd _ (some y) =>
    match q, y with
    | .hdr, .t => (.hdr, .no)
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_14
    | .hdr, .s => (.lod, .no)
    | .lod, .t => (.lod, .ld .t)
    | .lod, .f => (.lod, .ld .f)
    | .lod, .s => (.lod, .ld .s)
    | .lod, .e => (.idx, .rw)
    | q, _ => (q, .fl)
  | .wd (some y) =>
    match q, y with
    | .idx, .t => (.idt, .sk)
    | .idx, .f => (.clm, .no)
    | .idx, .e => (.fin, .no)
    | .idt, .t => (.idt, .sk)
    | .idt, .f => (.clm, .no)
    | .clm, .t => (.clm, .ex .t)
    | .clm, .f => (.clm, .ex .f)
    | .clm, .s => (.idx, .exrw)
    | q, _ => (q, .fl)

/-! ### Component 2: chain -/

structure Q2 where
  fld : Fin 9
  first : Bool
  deriving DecidableEq, Fintype

private theorem wm__gh_jkivilin_6093df1e_14 : True := trivial

def step2 (q : Q2) : Tok → Q2 × AR
  | .wd (some y) =>
    (⟨fldNext q.fld y, if y = .s then false else q.first⟩,
      match y with
      | .t => if q.fld = 2 then (if q.first then .no else .ct)
              else if q.fld = 8 then .tk else .no
      | .f => if q.fld = 2 then (if q.first then .no else .cm)
              else if q.fld = 7 then .mk else .no
      | _ => .no)
  | _ => (q, .no)

/-! ### Component 3: budget -/

def step3 (q : Fin 9) : Tok → Fin 9 × AR
  | .wd (some y) =>
    (fldNext q y,
      match y with
      | .t => if q = 6 then .ct else if q = 7 then .tk else .no
      | _ => .no)
  | _ => (q, .no)

/-! ### Component 4: shape -/

inductive Ph | p0 | p1 | p2 | p3 | p4 | p5 | p6 | done
  deriving DecidableEq

instance : Fintype Ph :=
  Fintype.ofList [.p0, .p1, .p2, .p3, .p4, .p5, .p6, .done] (fun y => by cases y <;> simp)

structure Q4 where
  fld : Fin 9
  tagc : Fin 9
  ph : Ph
  deriving DecidableEq, Fintype

/-- Phase transition on a complete tag: new phase, action on `Rt`, action on `Rx`. -/
def tagT : Ph → ℕ → Ph × AR × AX
  | .p0, 7 => (.p1, .no, .no)
  | .p1, 7 => (.p2, .no, .no)
  | .p2, 3 => (.p2, .ct, .no)
  | .p2, 4 => (.p2, .ct, .no)
  | .p2, 1 => (.p3, .ze, .pb false)
  | .p2, 2 => (.p3, .ze, .pb true)
  | .p2, 0 => (.p4, .ze, .ze)
  | .p2, 5 => (.p5, .ze, .ze)
  | .p3, 1 => (.p3, .no, .pb false)
  | .p3, 2 => (.p3, .no, .pb true)
  | .p3, 0 => (.p4, .no, .ze)
  | .p3, 5 => (.p5, .no, .ze)
  | .p4, 0 => (.p4, .no, .no)
  | .p4, 5 => (.p5, .no, .no)
  | .p5, 6 => (.p6, .no, .no)
  | p, _ => (p, .fl, .no)

def step4 (q : Q4) : Tok → Q4 × AR × AX
  | .tt => (q, .tk, .no)
  | .xd b _ => (q, .no, .qb b)
  | .wd none => (q, .no, .no)
  | .wd (some y) =>
    match y with
    | .t => (if q.fld = 1 then { q with tagc := fldSucc q.tagc } else q, .no, .no)
    | .f =>
      if q.fld = 1 then
        (⟨2, 0, (tagT q.ph q.tagc.val).1⟩, (tagT q.ph q.tagc.val).2.1, (tagT q.ph q.tagc.val).2.2)
      else ({ q with fld := fldSucc q.fld }, .no, .no)
    | .s => ({ q with fld := 0, tagc := 0 }, .no, .no)
    | .e => if q.ph = .p6 then ({ q with ph := .done }, .no, .no) else (q, .fl, .no)
    | .x => (q, .fl, .no)

/-! ### Component 6: loader -/

def step6 (hdr : Bool) : Tok → Bool × A6
  | .xd _ (some y) =>
    match y with
    | .t => (hdr, if hdr then .pc else .no)
    | .s => (false, .no)
    | _ => (hdr, .no)
  | .wd (some y) => (hdr, .lw y)
  | _ => (hdr, .no)

/-! ### The product -/

structure Q where
  q1 : Q1
  q2 : Q2
  q3 : Fin 9
  q4 : Q4
  q6 : Bool
  deriving DecidableEq, Fintype

def q0 : Q := ⟨.hdr, ⟨0, true⟩, 0, ⟨0, 0, .p0⟩, true⟩

def stepQ (q : Q) (k : Tok) : Q × Option Ins :=
  (⟨(step1 q.q1 k).1, (step2 q.q2 k).1, (step3 q.q3 k).1, (step4 q.q4 k).1, (step6 q.q6 k).1⟩,
    some ⟨(step1 q.q1 k).2, (step2 q.q2 k).2, (step3 q.q3 k).2, (step4 q.q4 k).2.1,
      (step4 q.q4 k).2.2, (step6 q.q6 k).2⟩)

def finQ (q : Q) : Option Ins :=
  some ⟨.no, .no, .no, if q.q4.ph = .done then .no else .fl, .no, .fin⟩

/-- Output of a transducer with at most one symbol per step (the library's `fstRun`). -/
def fstRun {Γ₀ Γ₁ S : Type} (δ : S → Γ₀ → S × Option Γ₁) (fin : S → Option Γ₁) :
    S → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l

/-- The record built from the clock output, `x` and `u`. -/
def record (tt x u : List Bool) : List Rc :=
  tt.map (fun b => Sum.inl (Sum.inl b)) ++ x.map (fun b => Sum.inl (Sum.inr b)) ++
    u.map Sum.inr

/-- The tokens of a record. -/
def toks (r : List Rc) : List Tok := fstRun decStep (fun _ => none) ds0 r

/-- The instruction stream of a token list. -/
def stream (ks : List Tok) : List Ins := fstRun stepQ finQ q0 ks

/-- The checker. -/
def V (tt x u : List Bool) : Bool := (imRun (stream (toks (record tt x u))) ims0).isSome

/-! ### Component outputs as functions of the token list -/

def out1 : Q1 → List Tok → List A1
  | _, [] => []
  | q, k :: ks => (step1 q k).2 :: out1 (step1 q k).1 ks
def out2 : Q2 → List Tok → List AR
  | _, [] => []
  | q, k :: ks => (step2 q k).2 :: out2 (step2 q k).1 ks
def out3 : Fin 9 → List Tok → List AR
  | _, [] => []
  | q, k :: ks => (step3 q k).2 :: out3 (step3 q k).1 ks
def out4t : Q4 → List Tok → List AR
  | q, [] => [if q.ph = .done then .no else .fl]
  | q, k :: ks => (step4 q k).2.1 :: out4t (step4 q k).1 ks
def out4x : Q4 → List Tok → List AX
  | _, [] => []
  | q, k :: ks => (step4 q k).2.2 :: out4x (step4 q k).1 ks
def out6 : Bool → List Tok → List A6
  | _, [] => [.fin]
  | q, k :: ks => (step6 q k).2 :: out6 (step6 q k).1 ks

theorem stream_a1 (ks : List Tok) : ∀ q : Q,
    (fstRun stepQ finQ q ks).map Ins.a1 = out1 q.q1 ks ++ [.no] := by
  induction ks with
  | nil => intro q; simp [fstRun, finQ, out1]
  | cons k ks ih => intro q; simp [fstRun, stepQ, out1, ih]
theorem stream_a2 (ks : List Tok) : ∀ q : Q,
    (fstRun stepQ finQ q ks).map Ins.a2 = out2 q.q2 ks ++ [.no] := by
  induction ks with
  | nil => intro q; simp [fstRun, finQ, out2]
  | cons k ks ih => intro q; simp [fstRun, stepQ, out2, ih]
theorem stream_a3 (ks : List Tok) : ∀ q : Q,
    (fstRun stepQ finQ q ks).map Ins.a3 = out3 q.q3 ks ++ [.no] := by
  induction ks with
  | nil => intro q; simp [fstRun, finQ, out3]
  | cons k ks ih => intro q; simp [fstRun, stepQ, out3, ih]
theorem stream_a4 (ks : List Tok) : ∀ q : Q,
    (fstRun stepQ finQ q ks).map Ins.a4 = out4t q.q4 ks := by
  induction ks with
  | nil => intro q; simp [fstRun, finQ, out4t]
  | cons k ks ih => intro q; simp [fstRun, stepQ, out4t, ih]
theorem stream_a5 (ks : List Tok) : ∀ q : Q,
    (fstRun stepQ finQ q ks).map Ins.a5 = out4x q.q4 ks ++ [.no] := by
  induction ks with
  | nil => intro q; simp [fstRun, finQ, out4x]
  | cons k ks ih => intro q; simp [fstRun, stepQ, out4x, ih]
theorem stream_a6 (ks : List Tok) : ∀ q : Q,
    (fstRun stepQ finQ q ks).map Ins.a6 = out6 q.q6 ks := by
  induction ks with
  | nil => intro q; simp [fstRun, finQ, out6]
  | cons k ks ih => intro q; simp [fstRun, stepQ, out6, ih]

end SP107

/-! Numeric items and their strings. -/

namespace SP107

/-- An item with every field a number. -/
structure NI where
  tg : ℕ
  q : ℕ
  k : ℕ
  op : ℕ
  g : ℕ
  bd : ℕ
  bu : ℕ
  q' : ℕ
  deriving DecidableEq, Inhabited

def tks (n : ℕ) : List Sy := List.replicate n Sy.t

def istr (i : NI) : List Sy :=
  tks i.tg ++ Sy.f :: (tks i.q ++ Sy.f :: (tks i.k ++ Sy.f :: (tks i.op ++ Sy.f ::
    (tks i.g ++ Sy.f :: (tks i.bd ++ Sy.f :: (tks i.bu ++ Sy.f :: (tks i.q' ++ [Sy.s])))))))

def enc2 : Sy → List Bool
  | .t => [true, true]
  | .f => [true, false]
  | .s => [false, true]
  | .e => [false, false]
  | .x => [false, false]

def bitsOf (l : List Sy) : List Bool := l.flatMap enc2

/-- The description string: stack count, items, end. -/
def descStr (K : ℕ) (Δ : List NI) : List Sy := tks K ++ Sy.s :: (Δ.flatMap istr ++ [Sy.e])

/-- An entry of the witness: index and the item itself. -/
def entry (Δ : List NI) (i : ℕ) : List Sy := tks i ++ Sy.f :: istr (Δ.getD i default)

/-- The witness string for a list of indices. -/
def witStr (Δ : List NI) (idxs : List ℕ) : List Sy := idxs.flatMap (entry Δ) ++ [Sy.e]

/-- The input `X p i j`. -/
def Xin (p : List Bool) (i j : ℕ) : List Bool :=
  List.replicate p.length true ++ [false] ++ p ++ List.replicate i true ++ [false] ++
    List.replicate j false

end SP107

/-! Tokens of a record, and the effect of a component on a token list. -/

namespace SP107

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_15
/-- Tokens of the bits of `x`, from a decoder phase. -/
def xtk : XP → Option Bool → List Bool → List Tok
  | _, _, [] => []
  | .ones, h, b :: l => .xd b none :: xtk (if b then .ones else .body) h l
  | .body, none, b :: l => .xd b none :: xtk .body (some b) l
  | .body, some b0, b :: l =>
    .xd b (some (dec2 b0 b)) :: xtk (if dec2 b0 b = .e then .done else .body) none l
  | .done, h, b :: l => .xd b none :: xtk .done h l

/-- Tokens of the bits of `u`. -/
def wtk : Bool → Option Bool → List Bool → List Tok
  | _, _, [] => []
  | true, h, _ :: l => .wd none :: wtk true h l
  | false, none, b :: l => .wd none :: wtk false (some b) l
  | false, some b0, b :: l => .wd (some (dec2 b0 b)) :: wtk (decide (dec2 b0 b = .e)) none l

private theorem wm__gh_jkivilin_6093df1e_15 : True := trivial

theorem fst_tt (l : List Bool) (d : DS) (r : List Rc) :
    fstRun decStep (fun _ => none) d (l.map (fun b => Sum.inl (Sum.inl b)) ++ r) =
      List.replicate l.length Tok.tt ++ fstRun decStep (fun _ => none) d r := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, decStep, ih, List.replicate_succ]

theorem fst_x (l : List Bool) : ∀ (d : DS) (r : List Rc),
    ∃ d' : DS, d'.wdone = d.wdone ∧ d'.wh = d.wh ∧
      fstRun decStep (fun _ => none) d (l.map (fun b => Sum.inl (Sum.inr b)) ++ r) =
        xtk d.xph d.xh l ++ fstRun decStep (fun _ => none) d' r := by
  induction l with
  | nil => intro d r; exact ⟨d, rfl, rfl, by simp [xtk]⟩
  | cons b l ih =>
    intro d r
    obtain ⟨xph, xh, wdone, wh⟩ := d
    cases xph with
    | ones =>
      cases b with
      | true =>
        obtain ⟨d', h1, h2, h3⟩ := ih ⟨.ones, xh, wdone, wh⟩ r
        exact ⟨d', h1, h2, by simp [fstRun, decStep, xtk, h3]⟩
      | false =>
        obtain ⟨d', h1, h2, h3⟩ := ih ⟨.body, xh, wdone, wh⟩ r
        exact ⟨d', h1, h2, by simp [fstRun, decStep, xtk, h3]⟩
    | body =>
      cases xh with
      | none =>
        obtain ⟨d', h1, h2, h3⟩ := ih ⟨.body, some b, wdone, wh⟩ r
        exact ⟨d', h1, h2, by simp [fstRun, decStep, xtk, h3]⟩
      | some b0 =>
        obtain ⟨d', h1, h2, h3⟩ :=
          ih ⟨if dec2 b0 b = .e then .done else .body, none, wdone, wh⟩ r
        exact ⟨d', h1, h2, by simp [fstRun, decStep, xtk, h3]⟩
    | done =>
      obtain ⟨d', h1, h2, h3⟩ := ih ⟨.done, xh, wdone, wh⟩ r
      exact ⟨d', h1, h2, by simp [fstRun, decStep, xtk, h3]⟩

theorem fst_w (l : List Bool) : ∀ (d : DS),
    fstRun decStep (fun _ => none) d (l.map Sum.inr) = wtk d.wdone d.wh l := by
  induction l with
  | nil => intro d; simp [fstRun, wtk]
  | cons b l ih =>
    intro d
    obtain ⟨xph, xh, wdone, wh⟩ := d
    cases wdone with
    | true => simp [fstRun, decStep, wtk, ih]
    | false =>
      cases wh with
      | none => simp [fstRun, decStep, wtk, ih]
      | some b0 => simp [fstRun, decStep, wtk, ih]

/-- The tokens of a record: clock ticks, then the tokens of `x`, then those of `u`. -/
theorem toks_record (tt x u : List Bool) :
    toks (record tt x u) =
      List.replicate tt.length Tok.tt ++ (xtk .ones none x ++ wtk false none u) := by
  unfold toks record
  rw [List.append_assoc, fst_tt]
  obtain ⟨d', h1, h2, h3⟩ := fst_x x ds0 (u.map Sum.inr)
  rw [h3, fst_w, h1, h2]
  rfl

/-- The witness symbols decoded from `u`. -/
def wsy : Bool → Option Bool → List Bool → List Sy
  | _, _, [] => []
  | true, _, _ :: _ => []
  | false, none, b :: l => wsy false (some b) l
  | false, some b0, b :: l => dec2 b0 b :: wsy (decide (dec2 b0 b = .e)) none l

/-- The description symbols decoded from `x`. -/
def xsy : XP → Option Bool → List Bool → List Sy
  | _, _, [] => []
  | .ones, h, b :: l => xsy (if b then .ones else .body) h l
  | .body, none, b :: l => xsy .body (some b) l
  | .body, some b0, b :: l => dec2 b0 b :: xsy (if dec2 b0 b = .e then .done else .body) none l
  | .done, _, _ :: _ => []

/-- A component: an automaton over tokens with actions on a resource. -/
structure Comp (Qc Ac Res : Type) where
  step : Qc → Tok → Qc × Ac
  act : Ac → Res → Option Res

/-- The effect of a token list: final automaton state and resource, or failure. -/
def Comp.eff {Qc Ac Res : Type} (c : Comp Qc Ac Res) : Qc × Res → List Tok → Option (Qc × Res)
  | s, [] => some s
  | s, k :: ks => (c.act (c.step s.1 k).2 s.2).bind (fun r' => c.eff ((c.step s.1 k).1, r') ks)

theorem Comp.eff_append {Qc Ac Res : Type} (c : Comp Qc Ac Res) (ks₁ ks₂ : List Tok) :
    ∀ s : Qc × Res, c.eff s (ks₁ ++ ks₂) = (c.eff s ks₁).bind (fun s' => c.eff s' ks₂) := by
  induction ks₁ with
  | nil => intro s; rfl
  | cons k ks ih =>
    intro s
    simp only [List.cons_append, Comp.eff]
    cases c.act (c.step s.1 k).2 s.2 with
    | none => rfl
    | some r' => simp [ih]

/-- The effect of the symbols of a list, each as a witness token. -/
def Comp.effW {Qc Ac Res : Type} (c : Comp Qc Ac Res) (s : Qc × Res) (ys : List Sy) :
    Option (Qc × Res) := c.eff s (ys.map (fun y => Tok.wd (some y)))

/-- The effect of the symbols of a list, each as a description token (the bit is irrelevant for
components that ignore it). -/
def Comp.effX {Qc Ac Res : Type} (c : Comp Qc Ac Res) (s : Qc × Res) (ys : List Sy) :
    Option (Qc × Res) := c.eff s (ys.map (fun y => Tok.xd false (some y)))

theorem Comp.effW_append {Qc Ac Res : Type} (c : Comp Qc Ac Res) (ys₁ ys₂ : List Sy)
    (s : Qc × Res) : c.effW s (ys₁ ++ ys₂) = (c.effW s ys₁).bind (fun s' => c.effW s' ys₂) := by
  unfold Comp.effW; rw [List.map_append, Comp.eff_append]

theorem Comp.effX_append {Qc Ac Res : Type} (c : Comp Qc Ac Res) (ys₁ ys₂ : List Sy)
    (s : Qc × Res) : c.effX s (ys₁ ++ ys₂) = (c.effX s ys₁).bind (fun s' => c.effX s' ys₂) := by
  unfold Comp.effX; rw [List.map_append, Comp.eff_append]

/-- A component on which a token is a no-op. -/
def Comp.Nop {Qc Ac Res : Type} (c : Comp Qc Ac Res) (k : Tok) : Prop :=
  ∀ (q : Qc) (r : Res), (c.step q k).1 = q ∧ c.act (c.step q k).2 r = some r

theorem Comp.eff_nop_cons {Qc Ac Res : Type} (c : Comp Qc Ac Res) (k : Tok) (h : c.Nop k)
    (s : Qc × Res) (ks : List Tok) : c.eff s (k :: ks) = c.eff s ks := by
  obtain ⟨q, r⟩ := s
  simp only [Comp.eff]
  rw [(h q r).2, (h q r).1]; rfl

/-- If witness tokens without a symbol are no-ops, the effect of the tokens of `u` is the effect
of its decoded symbols. -/
theorem Comp.eff_wtk {Qc Ac Res : Type} (c : Comp Qc Ac Res) (h : c.Nop (.wd none))
    (u : List Bool) : ∀ (dn : Bool) (hh : Option Bool) (s : Qc × Res),
      c.eff s (wtk dn hh u) = c.effW s (wsy dn hh u) := by
  induction u with
  | nil => intro dn hh s; cases dn <;> cases hh <;> rfl
  | cons b u ih =>
    intro dn hh s
    cases dn with
    | true =>
      cases hh <;> simp only [wtk, wsy] <;> rw [c.eff_nop_cons _ h, ih] <;>
        cases u <;> simp [wsy, Comp.effW, Comp.eff]
    | false =>
      cases hh with
      | none => simp only [wtk, wsy]; rw [c.eff_nop_cons _ h, ih]
      | some b0 =>
        simp only [wtk, wsy, Comp.effW, List.map_cons, Comp.eff]
        cases c.act (c.step s.1 (Tok.wd (some (dec2 b0 b)))).2 s.2 with
        | none => rfl
        | some r' => simp only [Option.bind_some]; rw [ih]; rfl

end SP107

/-! Component 1 (fetch): success means the witness is a list of genuine entries. -/

namespace SP107

theorem ifp {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

def comp1 : Comp Q1 A1 (List Sy × List Sy) := ⟨step1, a1Step⟩

/-- The item string without its final `s`. -/
def ibody (i : NI) : List Sy :=
  tks i.tg ++ Sy.f :: (tks i.q ++ Sy.f :: (tks i.k ++ Sy.f :: (tks i.op ++ Sy.f ::
    (tks i.g ++ Sy.f :: (tks i.bd ++ Sy.f :: (tks i.bu ++ Sy.f :: tks i.q'))))))

theorem istr_eq (i : NI) : istr i = ibody i ++ [Sy.s] := by
  simp [istr, ibody, List.append_assoc]

/-- Only ticks and field ends. -/
def TF (l : List Sy) : Prop := ∀ y ∈ l, y = Sy.t ∨ y = Sy.f

theorem tf_tks (n : ℕ) : TF (tks n) := by
  intro y hy; exact Or.inl (List.eq_of_mem_replicate hy)

theorem tf_ibody (i : NI) : TF (ibody i) := by
  intro y hy
  simp only [ibody, List.mem_append, List.mem_cons] at hy
  rcases hy with h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h
  all_goals first | exact Or.inr rfl | exact tf_tks _ y h

theorem skipItem_tf (c : List Sy) (hc : TF c) (A B : List Sy) :
    skipItem (c ++ Sy.s :: A) B = some (A, Sy.s :: (c.reverse ++ B)) := by
  induction c generalizing B with
  | nil => simp [skipItem]
  | cons a c ih =>
    have ha : a ≠ Sy.s := by
      rcases hc a (List.mem_cons_self ..) with h | h <;> rw [h] <;> decide
    simp only [List.cons_append, skipItem]
    rw [ifn ha]
    rw [ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))]
    simp

theorem skipItem_istr (i : NI) (A B : List Sy) :
    skipItem (istr i ++ A) B = some (A, (istr i).reverse ++ B) := by
  rw [istr_eq, List.append_assoc, List.singleton_append, skipItem_tf _ (tf_ibody i)]
  simp

/-- The concatenated item strings. -/
def dstr (Δ : List NI) : List Sy := Δ.flatMap istr

theorem dstr_append (P Q : List NI) : dstr (P ++ Q) = dstr P ++ dstr Q := by
  simp [dstr]
theorem dstr_cons (i : NI) (Q : List NI) : dstr (i :: Q) = istr i ++ dstr Q := by
  simp [dstr]

theorem Comp.effW_cons {Qc Ac Res : Type} (c : Comp Qc Ac Res) (s : Qc × Res) (y : Sy)
    (ys : List Sy) : c.effW s (y :: ys) =
      (c.act (c.step s.1 (.wd (some y))).2 s.2).bind
        (fun r' => c.effW ((c.step s.1 (.wd (some y))).1, r') ys) := rfl

theorem Comp.effW_nil {Qc Ac Res : Type} (c : Comp Qc Ac Res) (s : Qc × Res) :
    c.effW s [] = some s := rfl

/-- Matching a claim against the item on top of `A` (completeness). -/
theorem claim_ok (c : List Sy) (hc : TF c) : ∀ (A' B : List Sy),
    comp1.effW (.clm, (c ++ Sy.s :: A', B)) (c ++ [Sy.s]) =
      some (.idx, ((Sy.s :: (c.reverse ++ B)).reverse ++ A', [])) := by
  induction c with
  | nil => intro A' B; simp [Comp.effW_cons, Comp.effW_nil, comp1, step1, a1Step]
  | cons a c ih =>
    intro A' B
    have hc' : TF c := fun y hy => hc y (List.mem_cons_of_mem _ hy)
    rcases hc a (List.mem_cons_self ..) with rfl | rfl
    · simp only [List.cons_append, Comp.effW_cons, comp1, step1, a1Step]
      simp only [ifp, Option.bind_some]
      have := ih hc' A' (Sy.t :: B)
      simp only [comp1] at this
      rw [this]; simp
    · simp only [List.cons_append, Comp.effW_cons, comp1, step1, a1Step]
      simp only [ifp, Option.bind_some]
      have := ih hc' A' (Sy.f :: B)
      simp only [comp1] at this
      rw [this]; simp

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_16
/-- Matching a claim against the item on top of `A` (soundness). -/
theorem claim_sound (c : List Sy) (hc : TF c) : ∀ (A' B r : List Sy) (s' : Q1 × (List Sy × List Sy)),
    comp1.effW (.clm, (c ++ Sy.s :: A', B)) (r ++ [Sy.e]) = some s' →
    ∃ r', r = c ++ Sy.s :: r' ∧
      comp1.effW (.idx, ((Sy.s :: (c.reverse ++ B)).reverse ++ A', [])) (r' ++ [Sy.e]) = some s' := by
  induction c with
  | nil =>
    intro A' B r s' h
    cases r with
    | nil => simp [Comp.effW_cons, comp1, step1, a1Step] at h
    | cons y r =>
      cases y <;> simp [Comp.effW_cons, comp1, step1, a1Step] at h
      exact ⟨r, rfl, by simpa [comp1] using h⟩
  | cons a c ih =>
    intro A' B r s' h
    have hc' : TF c := fun y hy => hc y (List.mem_cons_of_mem _ hy)
    cases r with
    | nil =>
      rcases hc a (List.mem_cons_self ..) with rfl | rfl <;>
        simp [Comp.effW_cons, comp1, step1, a1Step] at h
    | cons y r =>
      rcases hc a (List.mem_cons_self ..) with rfl | rfl
      · cases y <;> simp [Comp.effW_cons, comp1, step1, a1Step] at h
        obtain ⟨r', hr, h'⟩ := ih hc' A' (Sy.t :: B) r s' (by simpa [comp1] using h)
        exact ⟨r', by rw [hr]; rfl, by simpa using h'⟩
      · cases y <;> simp [Comp.effW_cons, comp1, step1, a1Step] at h
        obtain ⟨r', hr, h'⟩ := ih hc' A' (Sy.f :: B) r s' (by simpa [comp1] using h)
        exact ⟨r', by rw [hr]; rfl, by simpa using h'⟩

private theorem wm__gh_jkivilin_6093df1e_16 : True := trivial

theorem tks_succ (n : ℕ) : tks (n + 1) = Sy.t :: tks n := rfl
theorem tks_succ' (n : ℕ) : tks (n + 1) = tks n ++ [Sy.t] := by
  simp [tks, List.replicate_succ']

/-- Skipping `N.length` items. -/
theorem sk_ok : ∀ (N P Sf : List NI) (q : Q1), q = .idx ∨ q = .idt →
    comp1.effW (q, (dstr (N ++ Sf), (dstr P).reverse)) (tks N.length) =
      some (if N = [] then q else .idt, (dstr Sf, (dstr (P ++ N)).reverse)) := by
  intro N
  induction N with
  | nil => intro P Sf q _; simp [tks, Comp.effW_nil]
  | cons it N ih =>
    intro P Sf q hq
    have e1 : comp1.effW (q, (dstr (it :: N ++ Sf), (dstr P).reverse)) (tks (it :: N).length) =
        comp1.effW (.idt, (dstr (N ++ Sf), (dstr (P ++ [it])).reverse)) (tks N.length) := by
      rw [List.length_cons, tks_succ, Comp.effW_cons]
      rcases hq with rfl | rfl <;>
        simp [comp1, step1, a1Step, dstr_cons, skipItem_istr, dstr_append, dstr]
    rw [e1, ih (P ++ [it]) Sf .idt (Or.inr rfl)]
    simp

theorem getD_mid (P Sf : List NI) (it : NI) : (P ++ it :: Sf).getD P.length default = it := by
  simp [List.getD]

/-- One honest entry leaves the fetch component where it was. -/
theorem entry_ok (P Sf : List NI) (it : NI) :
    comp1.effW (.idx, (dstr (P ++ it :: Sf), [])) (entry (P ++ it :: Sf) P.length) =
      some (.idx, (dstr (P ++ it :: Sf), [])) := by
  have h1 := sk_ok P [] (it :: Sf) .idx (Or.inl rfl)
  simp only [dstr, List.flatMap_nil, List.reverse_nil, List.nil_append] at h1
  rw [entry, getD_mid, Comp.effW_append]
  simp only [dstr]
  rw [h1]
  simp only [Option.bind_some]
  have h2 : comp1.effW (if P = [] then Q1.idx else Q1.idt,
      (List.flatMap istr (it :: Sf), (List.flatMap istr P).reverse)) (Sy.f :: istr it) =
      comp1.effW (.clm, (ibody it ++ Sy.s :: dstr Sf, (dstr P).reverse)) (ibody it ++ [Sy.s]) := by
    rw [Comp.effW_cons, istr_eq]
    by_cases hP : P = [] <;> simp [hP, comp1, step1, a1Step, dstr, istr_eq]
  rw [h2, claim_ok _ (tf_ibody it)]
  simp [dstr, istr_eq]

theorem fetch_ok (Δ : List NI) : ∀ idxs : List ℕ, (∀ i ∈ idxs, i < Δ.length) →
    comp1.effW (.idx, (dstr Δ, [])) (idxs.flatMap (entry Δ)) = some (.idx, (dstr Δ, [])) := by
  intro idxs
  induction idxs with
  | nil => intro _; rfl
  | cons i idxs ih =>
    intro h
    have hi : i < Δ.length := h i (List.mem_cons_self ..)
    rw [List.flatMap_cons, Comp.effW_append]
    have e : Δ = Δ.take i ++ Δ[i] :: Δ.drop (i + 1) := by simp
    have hl : (Δ.take i).length = i := by simp; omega
    have := entry_ok (Δ.take i) (Δ.drop (i + 1)) Δ[i]
    rw [← e, hl] at this
    rw [this]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- The fetch component accepts the witness string of valid indices. -/
theorem fetch_wit (Δ : List NI) (idxs : List ℕ) (h : ∀ i ∈ idxs, i < Δ.length) :
    comp1.effW (.idx, (dstr Δ, [])) (witStr Δ idxs) = some (.fin, (dstr Δ, [])) := by
  rw [witStr, Comp.effW_append, fetch_ok Δ idxs h]
  rfl

/-- If the fetch component accepts `w ++ [e]`, then `w` is a list of genuine entries. -/
theorem fetch_sound : ∀ (N : ℕ) (w : List Sy) (P Sf : List NI) (q : Q1)
    (s' : Q1 × (List Sy × List Sy)), w.length ≤ N →
    (q = .idx ∧ P = [] ∨ q = .idt ∧ P ≠ []) →
    comp1.effW (q, (dstr Sf, (dstr P).reverse)) (w ++ [Sy.e]) = some s' →
    ∃ idxs : List ℕ, (∀ i ∈ idxs, i < (P ++ Sf).length) ∧
      tks P.length ++ w = idxs.flatMap (entry (P ++ Sf)) := by
  intro N
  induction N with
  | zero =>
    intro w P Sf q s' hw hq h
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩
    · exact ⟨[], by simp, by simp [tks]⟩
    · simp [Comp.effW_cons, comp1, step1, a1Step] at h
  | succ N ih =>
    intro w P Sf q s' hw hq h
    cases w with
    | nil =>
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩
      · exact ⟨[], by simp, by simp [tks]⟩
      · simp [Comp.effW_cons, comp1, step1, a1Step] at h
    | cons y w =>
      have hw' : w.length ≤ N := by simpa using hw
      cases y with
      | t =>
        cases Sf with
        | nil =>
          rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩ <;>
            simp [Comp.effW_cons, comp1, step1, a1Step, dstr, skipItem] at h
        | cons it Sf =>
          have h' : comp1.effW (.idt, (dstr Sf, (dstr (P ++ [it])).reverse)) (w ++ [Sy.e])
              = some s' := by
            rw [List.cons_append, Comp.effW_cons] at h
            rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩ <;>
              simpa [comp1, step1, a1Step, dstr_cons, skipItem_istr, dstr_append, dstr] using h
          obtain ⟨idxs, h1, h2⟩ := ih w (P ++ [it]) Sf .idt s' hw' (Or.inr ⟨rfl, by simp⟩) h'
          refine ⟨idxs, by simpa using h1, ?_⟩
          rw [List.length_append, List.length_singleton, tks_succ'] at h2
          simpa using h2
      | f =>
        have h0 : comp1.effW (.clm, (dstr Sf, (dstr P).reverse)) (w ++ [Sy.e]) = some s' := by
          rw [List.cons_append, Comp.effW_cons] at h
          rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩ <;> simpa [comp1, step1, a1Step] using h
        cases Sf with
        | nil =>
          cases w with
          | nil => simp [Comp.effW_cons, comp1, step1, a1Step, dstr] at h0
          | cons y w => cases y <;> simp [Comp.effW_cons, comp1, step1, a1Step, dstr] at h0
        | cons it Sf =>
          rw [dstr_cons, istr_eq, List.append_assoc, List.singleton_append] at h0
          obtain ⟨r', hr, h1⟩ := claim_sound _ (tf_ibody it) _ _ w s' h0
          have hlen : r'.length ≤ N := by
            have : w.length = (ibody it).length + 1 + r'.length := by rw [hr]; simp; omega
            omega
          have e : (Sy.s :: ((ibody it).reverse ++ (dstr P).reverse)).reverse ++ dstr Sf
              = dstr (P ++ it :: Sf) := by
            simp [dstr, istr_eq]
          rw [e] at h1
          obtain ⟨idxs, h2, h3⟩ := ih r' [] (P ++ it :: Sf) .idx s' hlen (Or.inl ⟨rfl, rfl⟩)
            (by simpa [dstr] using h1)
          refine ⟨P.length :: idxs, ?_, ?_⟩
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | hi
            · simp
            · simpa using h2 i hi
          · simp only [tks, List.replicate_zero, List.length_nil, List.nil_append] at h3
            rw [List.flatMap_cons, entry, getD_mid, hr, h3, istr_eq]
            simp [tks]
      | s =>
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩ <;>
          simp [Comp.effW_cons, comp1, step1, a1Step] at h
      | e =>
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩
        · cases w with
          | nil => simp [Comp.effW_cons, comp1, step1, a1Step] at h
          | cons y w => cases y <;> simp [Comp.effW_cons, comp1, step1, a1Step] at h
        · simp [Comp.effW_cons, comp1, step1, a1Step] at h
      | x =>
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hP⟩ <;>
          simp [Comp.effW_cons, comp1, step1, a1Step] at h

end SP107

/-! Component 2 (chain): consecutive entries agree on the state between them. -/

namespace SP107

def comp2 : Comp Q2 AR (List RS) := ⟨step2, arStep⟩

/-- An entry: index, then the item. -/
def ent (i : ℕ) (it : NI) : List Sy := tks i ++ Sy.f :: istr it

theorem entry_eq (Δ : List NI) (i : ℕ) : entry Δ i = ent i (Δ.getD i default) := rfl

def rtk (n : ℕ) : List RS := List.replicate n RS.tk

theorem c2_tk_nop (fld : Fin 9) (first : Bool) (h2 : fld ≠ 2) (h8 : fld ≠ 8) (R : List RS) :
    ∀ n, comp2.effW (⟨fld, first⟩, R) (tks n) = some (⟨fld, first⟩, R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, Comp.effW_cons]
    simp only [comp2, step2, fldNext, ifn h2, ifn h8, arStep, Option.bind_some]
    simpa [comp2] using ih

theorem c2_f (fld : Fin 9) (first : Bool) (R : List RS) (ys : List Sy) :
    comp2.effW (⟨fld, first⟩, R) (Sy.f :: ys) =
      (arStep (if fld = 2 then (if first then .no else .cm) else if fld = 7 then .mk else .no) R).bind
        (fun R' => comp2.effW (⟨fldSucc fld, first⟩, R') ys) := by
  rw [Comp.effW_cons]; simp [comp2, step2, fldNext]

theorem fs0 : fldSucc 0 = 1 := by decide
theorem fs1 : fldSucc 1 = 2 := by decide
theorem fs2 : fldSucc 2 = 3 := by decide
theorem fs3 : fldSucc 3 = 4 := by decide
theorem fs4 : fldSucc 4 = 5 := by decide
theorem fs5 : fldSucc 5 = 6 := by decide
theorem fs6 : fldSucc 6 = 7 := by decide
theorem fs7 : fldSucc 7 = 8 := by decide

theorem c2_f7 (first : Bool) (R : List RS) (ys : List Sy) :
    comp2.effW (⟨7, first⟩, R) (Sy.f :: ys) = comp2.effW (⟨8, first⟩, RS.mk :: R) ys := by
  rw [c2_f]; cases first <;> rfl

theorem c2_f2_false (R : List RS) (ys : List Sy) :
    comp2.effW (⟨2, false⟩, RS.mk :: R) (Sy.f :: ys) = comp2.effW (⟨3, false⟩, R) ys := by
  rw [c2_f]; rfl

theorem c2_f2_true (R : List RS) (ys : List Sy) :
    comp2.effW (⟨2, true⟩, R) (Sy.f :: ys) = comp2.effW (⟨3, true⟩, R) ys := by
  rw [c2_f]; rfl

theorem c2_t8 (first : Bool) (R : List RS) (ys : List Sy) :
    comp2.effW (⟨8, first⟩, R) (Sy.t :: ys) = comp2.effW (⟨8, first⟩, RS.tk :: R) ys := by
  rw [Comp.effW_cons]; cases first <;> rfl

theorem c2_s (fld : Fin 9) (first : Bool) (R : List RS) :
    comp2.effW (⟨fld, first⟩, R) [Sy.s] = some (⟨0, false⟩, R) := by
  rw [Comp.effW_cons]; simp [comp2, step2, fldNext, arStep, Comp.effW_nil]

theorem c2_fieldnop (fld : Fin 9) (first : Bool) (h2 : fld ≠ 2) (h8 : fld ≠ 8) (h7 : fld ≠ 7)
    (R : List RS) (n : ℕ) (rest : List Sy) :
    comp2.effW (⟨fld, first⟩, R) (tks n ++ Sy.f :: rest) =
      comp2.effW (⟨fldSucc fld, first⟩, R) rest := by
  rw [Comp.effW_append, c2_tk_nop fld first h2 h8]
  simp only [Option.bind_some]
  rw [c2_f]; simp [ifn h2, ifn h7, arStep]

theorem c2_push (first : Bool) (R : List RS) : ∀ n,
    comp2.effW (⟨8, first⟩, R) (tks n) = some (⟨8, first⟩, rtk n ++ R) := by
  intro n
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, c2_t8, ih]
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_17
    simp [rtk, List.replicate_succ']

/-- The tail of an entry from the stack field on: pushes the block of the target state. -/
theorem c2_tail (first : Bool) (R : List RS) (it : NI) :
    comp2.effW (⟨3, first⟩, R) (tks it.k ++ Sy.f :: (tks it.op ++ Sy.f ::
      (tks it.g ++ Sy.f :: (tks it.bd ++ Sy.f :: (tks it.bu ++ Sy.f :: (tks it.q' ++ [Sy.s]))))))
      = some (⟨0, false⟩, rtk it.q' ++ RS.mk :: R) := by
  rw [c2_fieldnop 3 first (by decide) (by decide) (by decide), fs3,
    c2_fieldnop 4 first (by decide) (by decide) (by decide), fs4,
    c2_fieldnop 5 first (by decide) (by decide) (by decide), fs5,
    c2_fieldnop 6 first (by decide) (by decide) (by decide), fs6]
  rw [Comp.effW_append, c2_tk_nop 7 first (by decide) (by decide)]
  simp only [Option.bind_some]
  rw [c2_f7, Comp.effW_append, c2_push]
  simp only [Option.bind_some]
  rw [c2_s]

/-- The first entry only pushes its target block. -/
theorem c2_entry_first (R : List RS) (i : ℕ) (it : NI) :
    comp2.effW (⟨0, true⟩, R) (ent i it) = some (⟨0, false⟩, rtk it.q' ++ RS.mk :: R) := by
  rw [ent, istr, c2_fieldnop 0 true (by decide) (by decide) (by decide), fs0,
    c2_fieldnop 1 true (by decide) (by decide) (by decide), fs1]
  have h1 : ∀ n, comp2.effW (⟨2, true⟩, R) (tks n) = some (⟨2, true⟩, R) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tks_succ, Comp.effW_cons]
      exact ih
  rw [Comp.effW_append, h1]
  simp only [Option.bind_some]
  rw [c2_f2_true, c2_tail]

private theorem wm__gh_jkivilin_6093df1e_17 : True := trivial

theorem c2_ct_ok (R : List RS) : ∀ n,
    comp2.effW (⟨2, false⟩, rtk n ++ R) (tks n) = some (⟨2, false⟩, R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, Comp.effW_cons]
    simp only [comp2, step2, fldNext, rtk, List.replicate_succ, List.cons_append]
    simp only [arStep, Option.bind_some]
    simpa [comp2, rtk] using ih

theorem c2_ct_sound : ∀ (n : ℕ) (R : List RS) (ys : List Sy) (s' : Q2 × List RS),
    comp2.effW (⟨2, false⟩, R) (tks n ++ ys) = some s' →
    ∃ R', R = rtk n ++ R' ∧ comp2.effW (⟨2, false⟩, R') ys = some s' := by
  intro n
  induction n with
  | zero => intro R ys s' h; exact ⟨R, rfl, by simpa [tks] using h⟩
  | succ n ih =>
    intro R ys s' h
    rw [tks_succ, List.cons_append, Comp.effW_cons] at h
    simp only [comp2, step2, fldNext] at h
    cases R with
    | nil => simp [arStep] at h
    | cons a R =>
      cases a with
      | mk => simp [arStep] at h
      | tk =>
        simp only [arStep, Option.bind_some] at h
        obtain ⟨R', hR, h'⟩ := ih R ys s' (by simpa [comp2] using h)
        exact ⟨R', by rw [hR]; rfl, h'⟩

theorem c2_entry_ok (R : List RS) (i : ℕ) (it : NI) :
    comp2.effW (⟨0, false⟩, rtk it.q ++ RS.mk :: R) (ent i it) =
      some (⟨0, false⟩, rtk it.q' ++ RS.mk :: R) := by
  rw [ent, istr, c2_fieldnop 0 false (by decide) (by decide) (by decide), fs0,
    c2_fieldnop 1 false (by decide) (by decide) (by decide), fs1,
    Comp.effW_append, c2_ct_ok]
  simp only [Option.bind_some]
  rw [c2_f2_false, c2_tail]

/-- A later entry succeeds only if its source block is on top. -/
theorem c2_entry_sound (R : List RS) (i : ℕ) (it : NI) (s' : Q2 × List RS)
    (h : comp2.effW (⟨0, false⟩, R) (ent i it) = some s') :
    ∃ R', R = rtk it.q ++ RS.mk :: R' := by
  rw [ent, istr, c2_fieldnop 0 false (by decide) (by decide) (by decide), fs0,
    c2_fieldnop 1 false (by decide) (by decide) (by decide), fs1] at h
  obtain ⟨R', hR, h'⟩ := c2_ct_sound _ _ _ _ h
  rw [c2_f] at h'
  cases R' with
  | nil => simp [arStep] at h'
  | cons a R'' =>
    cases a with
    | tk => simp [arStep] at h'
    | mk => exact ⟨R'', hR⟩

theorem rtk_mk_inj {a b : ℕ} {X Y : List RS} (h : rtk a ++ RS.mk :: X = rtk b ++ RS.mk :: Y) :
    a = b ∧ X = Y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [rtk] using h
    | succ b => simp [rtk, List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [rtk, List.replicate_succ] at h
    | succ b =>
      simp only [rtk, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih (b := b) h
      exact ⟨by omega, h2⟩

/-- The entries of a list of (index, item) pairs. -/
def ents (E : List (ℕ × NI)) : List Sy := E.flatMap (fun p => ent p.1 p.2)

/-- Consecutive items agree: target of one is the source of the next. -/
def Chn : List NI → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a.q' = b.q ∧ Chn (b :: l)

/-- After the first entry: the stack holds exactly the block of the last target. -/
theorem c2_rest : ∀ (E : List (ℕ × NI)) (a : NI),
    (comp2.effW (⟨0, false⟩, rtk a.q' ++ [RS.mk]) (ents E)).isSome ↔ Chn (a :: E.map Prod.snd) := by
  intro E
  induction E with
  | nil => intro a; simp [ents, Comp.effW_nil, Chn]
  | cons p E ih =>
    intro a
    obtain ⟨i, it⟩ := p
    simp only [ents, List.flatMap_cons, List.map_cons, Chn]
    rw [Comp.effW_append]
    constructor
    · intro h
      cases h1 : comp2.effW (⟨0, false⟩, rtk a.q' ++ [RS.mk]) (ent i it) with
      | none => rw [h1] at h; simp at h
      | some s' =>
        obtain ⟨R', hR⟩ := c2_entry_sound _ i it s' h1
        obtain ⟨hq, rfl⟩ := rtk_mk_inj hR
        rw [hq, c2_entry_ok] at h
        exact ⟨hq, (ih it).mp (by simpa [ents] using h)⟩
    · rintro ⟨hq, hc⟩
      rw [hq, c2_entry_ok]
      simpa [ents] using (ih it).mpr hc

/-- The chain component accepts a transcript exactly when its items are chained. -/
theorem chain_comp_iff (E : List (ℕ × NI)) :
    (comp2.effW (⟨0, true⟩, []) (ents E ++ [Sy.e])).isSome ↔ Chn (E.map Prod.snd) := by
  have he : ∀ s : Q2 × List RS, (comp2.effW s [Sy.e]).isSome := by
    intro s; simp [Comp.effW_cons, comp2, step2, arStep, Comp.effW_nil]
  rw [Comp.effW_append]
  cases E with
  | nil => simp [ents, Comp.effW_nil, Chn, he]
  | cons p E =>
    obtain ⟨i, it⟩ := p
    simp only [ents, List.flatMap_cons, List.map_cons]
    rw [Comp.effW_append, c2_entry_first]
    simp only [Option.bind_some]
    rw [← c2_rest E it]
    cases h : comp2.effW (⟨0, false⟩, rtk it.q' ++ [RS.mk]) (ents E) with
    | none => simp [ents] at h ⊢; simp [h]
    | some s' => simp [ents] at h ⊢; simp [h, he]

end SP107

/-! Component 3 (budget): boundaries never exceed the budget ticks seen so far. -/

namespace SP107

def comp3 : Comp (Fin 9) AR (List RS) := ⟨step3, arStep⟩

theorem c3_tk_nop (fld : Fin 9) (h6 : fld ≠ 6) (h7 : fld ≠ 7) (R : List RS) :
    ∀ n, comp3.effW (fld, R) (tks n) = some (fld, R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, Comp.effW_cons]
    simp only [comp3, step3, fldNext, ifn h6, ifn h7, arStep, Option.bind_some]
    simpa [comp3] using ih

theorem c3_f (fld : Fin 9) (R : List RS) (ys : List Sy) :
    comp3.effW (fld, R) (Sy.f :: ys) = comp3.effW (fldSucc fld, R) ys := by
  rw [Comp.effW_cons]; rfl

theorem c3_fieldnop (fld : Fin 9) (h6 : fld ≠ 6) (h7 : fld ≠ 7) (R : List RS) (n : ℕ)
    (rest : List Sy) :
    comp3.effW (fld, R) (tks n ++ Sy.f :: rest) = comp3.effW (fldSucc fld, R) rest := by
  rw [Comp.effW_append, c3_tk_nop fld h6 h7]
  simp only [Option.bind_some]
  rw [c3_f]

theorem c3_t7 (R : List RS) (ys : List Sy) :
    comp3.effW (7, R) (Sy.t :: ys) = comp3.effW (7, RS.tk :: R) ys := by
  rw [Comp.effW_cons]; rfl

theorem c3_push (R : List RS) : ∀ n, comp3.effW (7, R) (tks n) = some (7, rtk n ++ R) := by
  intro n
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, c3_t7, ih]
    simp [rtk, List.replicate_succ']

theorem c3_s (fld : Fin 9) (R : List RS) : comp3.effW (fld, R) [Sy.s] = some (0, R) := by
  rw [Comp.effW_cons]; rfl

theorem c3_ct_ok (R : List RS) : ∀ n, comp3.effW (6, rtk n ++ R) (tks n) = some (6, R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, Comp.effW_cons]
    exact ih

theorem c3_ct_sound : ∀ (n : ℕ) (R : List RS) (ys : List Sy) (s' : Fin 9 × List RS),
    comp3.effW (6, R) (tks n ++ ys) = some s' →
    ∃ R', R = rtk n ++ R' ∧ comp3.effW (6, R') ys = some s' := by
  intro n
  induction n with
  | zero => intro R ys s' h; exact ⟨R, rfl, by simpa [tks] using h⟩
  | succ n ih =>
    intro R ys s' h
    rw [tks_succ, List.cons_append, Comp.effW_cons] at h
    cases R with
    | nil => simp [comp3, step3, arStep] at h
    | cons a R =>
      cases a with
      | mk => simp [comp3, step3, arStep] at h
      | tk =>
        obtain ⟨R', hR, h'⟩ := ih R ys s' h
        exact ⟨R', by rw [hR]; rfl, h'⟩

theorem c3_fieldnop_last (R : List RS) (n : ℕ) :
    comp3.effW (8, R) (tks n ++ [Sy.s]) = some (0, R) := by
  rw [Comp.effW_append, c3_tk_nop 8 (by decide) (by decide)]
  simp only [Option.bind_some]
  rw [c3_s]

theorem c3_entry_ok (R : List RS) (i : ℕ) (it : NI) :
    comp3.effW (0, rtk it.bd ++ R) (ent i it) = some (0, rtk it.bu ++ R) := by
  rw [ent, istr, c3_fieldnop 0 (by decide) (by decide), fs0,
    c3_fieldnop 1 (by decide) (by decide), fs1,
    c3_fieldnop 2 (by decide) (by decide), fs2,
    c3_fieldnop 3 (by decide) (by decide), fs3,
    c3_fieldnop 4 (by decide) (by decide), fs4,
    c3_fieldnop 5 (by decide) (by decide), fs5,
    Comp.effW_append, c3_ct_ok]
  simp only [Option.bind_some]
  rw [c3_f, fs6, Comp.effW_append, c3_push]
  simp only [Option.bind_some]
  rw [c3_f, fs7, c3_fieldnop_last]

theorem c3_entry_sound (R : List RS) (i : ℕ) (it : NI) (s' : Fin 9 × List RS)
    (h : comp3.effW (0, R) (ent i it) = some s') : ∃ R', R = rtk it.bd ++ R' := by
  rw [ent, istr, c3_fieldnop 0 (by decide) (by decide), fs0,
    c3_fieldnop 1 (by decide) (by decide), fs1,
    c3_fieldnop 2 (by decide) (by decide), fs2,
    c3_fieldnop 3 (by decide) (by decide), fs3,
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_18
    c3_fieldnop 4 (by decide) (by decide), fs4,
    c3_fieldnop 5 (by decide) (by decide), fs5] at h
  obtain ⟨R', hR, -⟩ := c3_ct_sound _ _ _ _ h
  exact ⟨R', hR⟩

/-- The budget condition from `m` ticks in hand. -/
def Bud : ℕ → List NI → Prop
  | _, [] => True
  | m, a :: l => a.bd ≤ m ∧ Bud (m - a.bd + a.bu) l

private theorem wm__gh_jkivilin_6093df1e_18 : True := trivial

theorem rtk_split {m n : ℕ} {R : List RS} (h : rtk m = rtk n ++ R) : n ≤ m ∧ R = rtk (m - n) := by
  have hl := congrArg List.length h
  simp only [rtk, List.length_append, List.length_replicate] at hl
  refine ⟨by omega, ?_⟩
  have : rtk m = rtk n ++ rtk (m - n) := by
    simp only [rtk, ← List.replicate_add]; congr 1; omega
  rw [this] at h
  exact (List.append_cancel_left h).symm

theorem budget_iff : ∀ (E : List (ℕ × NI)) (m : ℕ),
    (comp3.effW (0, rtk m) (ents E ++ [Sy.e])).isSome ↔ Bud m (E.map Prod.snd) := by
  intro E
  induction E with
  | nil => intro m; simp [ents, Comp.effW_cons, comp3, step3, arStep, Comp.effW_nil, Bud]
  | cons p E ih =>
    intro m
    obtain ⟨i, it⟩ := p
    simp only [ents, List.flatMap_cons, List.map_cons, Bud, List.append_assoc]
    rw [Comp.effW_append]
    constructor
    · intro h
      cases h1 : comp3.effW (0, rtk m) (ent i it) with
      | none => rw [h1] at h; simp at h
      | some s' =>
        obtain ⟨R', hR⟩ := c3_entry_sound _ i it s' h1
        obtain ⟨hle, rfl⟩ := rtk_split hR
        rw [hR, c3_entry_ok] at h
        refine ⟨hle, (ih _).mp ?_⟩
        have e : rtk it.bu ++ rtk (m - it.bd) = rtk (m - it.bd + it.bu) := by
          simp only [rtk, ← List.replicate_add]; congr 1; omega
        simpa [ents, e] using h
    · rintro ⟨hle, hb⟩
      have e0 : rtk m = rtk it.bd ++ rtk (m - it.bd) := by
        simp only [rtk, ← List.replicate_add]; congr 1; omega
      have e : rtk it.bu ++ rtk (m - it.bd) = rtk (m - it.bd + it.bu) := by
        simp only [rtk, ← List.replicate_add]; congr 1; omega
      rw [e0, c3_entry_ok, e]
      simpa [ents] using (ih _).mpr hb

end SP107

/-! Component 4 (shape): per entry, one phase transition with its two actions. -/

namespace SP107

/-- Component 4 seen through a projection of its action pair. -/
def comp4 {Ac : Type} (π : AR × AX → Ac) (act : Ac → List RS → Option (List RS)) :
    Comp Q4 Ac (List RS) := ⟨fun q k => ((step4 q k).1, π (step4 q k).2), act⟩

/-- The tag counter after `n` ticks. -/
def sat (n : ℕ) : Fin 9 := fldSucc^[n] 0

theorem step4_t_ne (fld c : Fin 9) (ph : Ph) (h1 : fld ≠ 1) :
    step4 ⟨fld, c, ph⟩ (.wd (some .t)) = (⟨fld, c, ph⟩, .no, .no) := by simp [step4, h1]
theorem step4_t1 (c : Fin 9) (ph : Ph) :
    step4 ⟨1, c, ph⟩ (.wd (some .t)) = (⟨1, fldSucc c, ph⟩, .no, .no) := by simp [step4]
theorem step4_f_ne (fld c : Fin 9) (ph : Ph) (h1 : fld ≠ 1) :
    step4 ⟨fld, c, ph⟩ (.wd (some .f)) = (⟨fldSucc fld, c, ph⟩, .no, .no) := by simp [step4, h1]
theorem step4_f1 (c : Fin 9) (ph : Ph) :
    step4 ⟨1, c, ph⟩ (.wd (some .f)) =
      (⟨2, 0, (tagT ph c.val).1⟩, (tagT ph c.val).2.1, (tagT ph c.val).2.2) := by simp [step4]
theorem step4_s (fld c : Fin 9) (ph : Ph) :
    step4 ⟨fld, c, ph⟩ (.wd (some .s)) = (⟨0, 0, ph⟩, .no, .no) := by simp [step4]

section
variable {Ac : Type} (π : AR × AX → Ac) (act : Ac → List RS → Option (List RS))

theorem c4_cons (q : Q4) (R : List RS) (y : Sy) (ys : List Sy) :
    (comp4 π act).effW (q, R) (y :: ys) =
      (act (π (step4 q (.wd (some y))).2) R).bind
        (fun R' => (comp4 π act).effW ((step4 q (.wd (some y))).1, R') ys) := rfl

theorem c4_tag_f (c : Fin 9) (ph : Ph) (R : List RS) (ys : List Sy) :
    (comp4 π act).effW (⟨1, c, ph⟩, R) (Sy.f :: ys) =
      (act (π (tagT ph c.val).2) R).bind
        (fun R' => (comp4 π act).effW (⟨2, 0, (tagT ph c.val).1⟩, R') ys) := by
  rw [c4_cons, step4_f1]

variable (hno : ∀ R, act (π (.no, .no)) R = some R)
include hno

theorem c4_tk_nop (fld c : Fin 9) (ph : Ph) (h1 : fld ≠ 1) (R : List RS) :
    ∀ n, (comp4 π act).effW (⟨fld, c, ph⟩, R) (tks n) = some (⟨fld, c, ph⟩, R) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, c4_cons, step4_t_ne _ _ _ h1, hno]
    exact ih

theorem c4_f (fld c : Fin 9) (ph : Ph) (h1 : fld ≠ 1) (R : List RS) (ys : List Sy) :
    (comp4 π act).effW (⟨fld, c, ph⟩, R) (Sy.f :: ys) =
      (comp4 π act).effW (⟨fldSucc fld, c, ph⟩, R) ys := by
  rw [c4_cons, step4_f_ne _ _ _ h1, hno]; rfl

theorem c4_fieldnop (fld c : Fin 9) (ph : Ph) (h1 : fld ≠ 1) (R : List RS) (n : ℕ)
    (rest : List Sy) :
    (comp4 π act).effW (⟨fld, c, ph⟩, R) (tks n ++ Sy.f :: rest) =
      (comp4 π act).effW (⟨fldSucc fld, c, ph⟩, R) rest := by
  rw [Comp.effW_append, c4_tk_nop π act hno fld c ph h1]
  simp only [Option.bind_some]
  rw [c4_f π act hno fld c ph h1]

theorem c4_tag_ticks (ph : Ph) (R : List RS) : ∀ (n : ℕ) (c : Fin 9),
    (comp4 π act).effW (⟨1, c, ph⟩, R) (tks n) = some (⟨1, fldSucc^[n] c, ph⟩, R) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    rw [tks_succ, c4_cons, step4_t1, hno]
    exact ih (fldSucc c)

theorem c4_s (fld c : Fin 9) (ph : Ph) (R : List RS) :
    (comp4 π act).effW (⟨fld, c, ph⟩, R) [Sy.s] = some (⟨0, 0, ph⟩, R) := by
  rw [c4_cons, step4_s, hno]; rfl

/-- The effect of one entry: the action of its tag, and the phase transition. -/
theorem c4_entry (ph : Ph) (R : List RS) (i : ℕ) (it : NI) :
    (comp4 π act).effW (⟨0, 0, ph⟩, R) (ent i it) =
      (act (π (tagT ph (sat it.tg).val).2) R).bind
        (fun R' => some (⟨0, 0, (tagT ph (sat it.tg).val).1⟩, R')) := by
  rw [ent, istr, c4_fieldnop π act hno 0 0 ph (by decide), fs0, Comp.effW_append,
    c4_tag_ticks π act hno]
  simp only [Option.bind_some]
  rw [c4_tag_f]
  change (act (π (tagT ph (sat it.tg).val).2) R).bind _ = _
  cases act (π (tagT ph (sat it.tg).val).2) R with
  | none => rfl
  | some R' =>
    simp only [Option.bind_some]
    rw [c4_fieldnop π act hno 2 0 _ (by decide), fs2,
      c4_fieldnop π act hno 3 0 _ (by decide), fs3,
      c4_fieldnop π act hno 4 0 _ (by decide), fs4,
      c4_fieldnop π act hno 5 0 _ (by decide), fs5,
      c4_fieldnop π act hno 6 0 _ (by decide), fs6,
      c4_fieldnop π act hno 7 0 _ (by decide), fs7,
      Comp.effW_append, c4_tk_nop π act hno 8 0 _ (by decide)]
    simp only [Option.bind_some]
    rw [c4_s π act hno]
    rfl

end

theorem fldSucc_val (i : Fin 9) (h : i.val < 8) : (fldSucc i).val = i.val + 1 := by
  simp only [fldSucc]
  split
  · rfl
  · omega

theorem sat_val (n : ℕ) (h : n ≤ 8) : (sat n).val = n := by
  have : ∀ m, m ≤ 8 → (fldSucc^[m] (0 : Fin 9)).val = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply', fldSucc_val _ (by omega), h1]
  exact this n h

/-- The abstract run of the tags on one of the two stacks. -/
def tagRun {Ac : Type} (π : AR × AX → Ac) (act : Ac → List RS → Option (List RS)) :
    Ph → List ℕ → List RS → Option (Ph × List RS)
  | ph, [], R => some (ph, R)
  | ph, n :: ns, R => (act (π (tagT ph n).2) R).bind (fun R' => tagRun π act (tagT ph n).1 ns R')

theorem c4_ents {Ac : Type} (π : AR × AX → Ac) (act : Ac → List RS → Option (List RS))
    (hno : ∀ R, act (π (.no, .no)) R = some R) :
    ∀ (E : List (ℕ × NI)) (ph : Ph) (R : List RS), (∀ p ∈ E, p.2.tg ≤ 8) →
    (comp4 π act).effW (⟨0, 0, ph⟩, R) (ents E) =
      (tagRun π act ph (E.map (fun p => p.2.tg)) R).map (fun s => (⟨0, 0, s.1⟩, s.2)) := by
  intro E
  induction E with
  | nil => intro ph R _; rfl
  | cons p E ih =>
    intro ph R h
    obtain ⟨i, it⟩ := p
    have ht : it.tg ≤ 8 := h (i, it) (List.mem_cons_self ..)
    simp only [ents, List.flatMap_cons, List.map_cons, tagRun]
    rw [Comp.effW_append, c4_entry π act hno, sat_val _ ht]
    cases act (π (tagT ph it.tg).2) R with
    | none => rfl
    | some R' =>
      simp only [Option.bind_some]
      exact ih _ _ (fun p hp => h p (List.mem_cons_of_mem _ hp))

end SP107

/-! The abstract tag run: which tag sequences are accepted. -/

namespace SP107

def inrTag (b : Bool) : ℕ := if b then 4 else 3
def inlTag (b : Bool) : ℕ := if b then 2 else 1
def blk (b : Bool) : List RS := if b then [RS.tk, RS.mk] else [RS.mk]
/-- The bit-block stack holding the bits `l`, first bit on top. -/
def bxs (l : List Bool) : List RS := l.flatMap blk

abbrev runT := tagRun (Ac := AR) Prod.fst arStep
abbrev runXx := tagRun (Ac := AX) Prod.snd axStep

/-- Both stacks accept the tags and the phase ends at `p6`. -/
def Both (ph : Ph) (tags : List ℕ) (Rt Rx : List RS) : Prop :=
  (∃ Rt', runT ph tags Rt = some (.p6, Rt')) ∧ (∃ Rx', runXx ph tags Rx = some (.p6, Rx'))

theorem tagT_big (ph : Ph) (n : ℕ) : tagT ph (n + 8) = (ph, .fl, .no) := by
  cases ph <;> rfl

theorem both_nil (ph : Ph) (Rt Rx : List RS) : Both ph [] Rt Rx ↔ ph = .p6 := by
  simp [Both, tagRun]

theorem both_cons (ph : Ph) (n : ℕ) (ns : List ℕ) (Rt Rx : List RS) :
    Both ph (n :: ns) Rt Rx ↔
      ∃ Rt1 Rx1, arStep (tagT ph n).2.1 Rt = some Rt1 ∧ axStep (tagT ph n).2.2 Rx = some Rx1 ∧
        Both (tagT ph n).1 ns Rt1 Rx1 := by
  unfold Both
  simp only [tagRun]
  cases h1 : arStep (tagT ph n).2.1 Rt <;> cases h2 : axStep (tagT ph n).2.2 Rx <;> simp

theorem both_fl (ph : Ph) (n : ℕ) (ns : List ℕ) (Rt Rx : List RS)
    (h : (tagT ph n).2.1 = .fl) : ¬ Both ph (n :: ns) Rt Rx := by
  rw [both_cons, h]; simp [arStep]

theorem L6 (tags : List ℕ) (Rt Rx : List RS) (h : Both .p6 tags Rt Rx) : tags = [] := by
  cases tags with
  | nil => rfl
  | cons n ns => exact absurd h (both_fl _ _ _ _ _ (by
      rcases Nat.lt_or_ge n 8 with h8 | h8
      · interval_cases n <;> rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8; rw [tagT_big]))

theorem L5 (tags : List ℕ) (Rt Rx : List RS) (h : Both .p5 tags Rt Rx) : tags = [6] := by
  cases tags with
  | nil => simp [both_nil] at h
  | cons n ns =>
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · interval_cases n
      case «6» =>
        rw [both_cons] at h
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_19
        obtain ⟨Rt1, Rx1, -, -, h'⟩ := h
        rw [L6 ns Rt1 Rx1 h']
      all_goals exact absurd h (both_fl _ _ _ _ _ rfl)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
      exact absurd h (both_fl _ _ _ _ _ (by rw [tagT_big]))

private theorem wm__gh_jkivilin_6093df1e_19 : True := trivial

theorem L4 : ∀ (tags : List ℕ) (Rt Rx : List RS), Both .p4 tags Rt Rx →
    ∃ m, tags = List.replicate m 0 ++ [5, 6] := by
  intro tags
  induction tags with
  | nil => intro Rt Rx h; simp [both_nil] at h
  | cons n ns ih =>
    intro Rt Rx h
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · interval_cases n
      case «0» =>
        rw [both_cons] at h
        obtain ⟨Rt1, Rx1, -, -, h'⟩ := h
        obtain ⟨m, hm⟩ := ih Rt1 Rx1 h'
        exact ⟨m + 1, by rw [hm]; rfl⟩
      case «5» =>
        rw [both_cons] at h
        obtain ⟨Rt1, Rx1, -, -, h'⟩ := h
        exact ⟨0, by rw [L5 ns Rt1 Rx1 h']; rfl⟩
      all_goals exact absurd h (both_fl _ _ _ _ _ rfl)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
      exact absurd h (both_fl _ _ _ _ _ (by rw [tagT_big]))

theorem L3 : ∀ (xr : List Bool) (tags : List ℕ) (Rt : List RS), Both .p3 tags Rt (bxs xr) →
    ∃ m, tags = xr.map inlTag ++ (List.replicate m 0 ++ [5, 6]) := by
  intro xr
  induction xr with
  | nil =>
    intro tags Rt h
    cases tags with
    | nil => simp [both_nil] at h
    | cons n ns =>
      rcases Nat.lt_or_ge n 8 with h8 | h8
      · interval_cases n
        case «0» =>
          rw [both_cons] at h
          obtain ⟨Rt1, Rx1, -, -, h'⟩ := h
          obtain ⟨m, hm⟩ := L4 ns Rt1 Rx1 h'
          exact ⟨m + 1, by rw [hm]; rfl⟩
        case «5» =>
          rw [both_cons] at h
          obtain ⟨Rt1, Rx1, -, -, h'⟩ := h
          exact ⟨0, by rw [L5 ns Rt1 Rx1 h']; rfl⟩
        case «1» => rw [both_cons] at h; obtain ⟨_, _, -, h2, -⟩ := h; simp [tagT, bxs, axStep] at h2
        case «2» => rw [both_cons] at h; obtain ⟨_, _, -, h2, -⟩ := h; simp [tagT, bxs, axStep] at h2
        all_goals exact absurd h (both_fl _ _ _ _ _ rfl)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
        exact absurd h (both_fl _ _ _ _ _ (by rw [tagT_big]))
  | cons b xr ih =>
    intro tags Rt h
    cases tags with
    | nil => simp [both_nil] at h
    | cons n ns =>
      rcases Nat.lt_or_ge n 8 with h8 | h8
      · interval_cases n
        case «1» =>
          rw [both_cons] at h
          obtain ⟨Rt1, Rx1, -, h2, h'⟩ := h
          cases b with
          | true => simp [tagT, bxs, blk, axStep] at h2
          | false =>
            have : Rx1 = bxs xr := by simpa [tagT, bxs, blk, axStep] using h2.symm
            subst this
            obtain ⟨m, hm⟩ := ih ns Rt1 h'
            exact ⟨m, by rw [hm]; rfl⟩
        case «2» =>
          rw [both_cons] at h
          obtain ⟨Rt1, Rx1, -, h2, h'⟩ := h
          cases b with
          | false => simp [tagT, bxs, blk, axStep] at h2
          | true =>
            have : Rx1 = bxs xr := by simpa [tagT, bxs, blk, axStep] using h2.symm
            subst this
            obtain ⟨m, hm⟩ := ih ns Rt1 h'
            exact ⟨m, by rw [hm]; rfl⟩
        case «0» =>
          rw [both_cons] at h; obtain ⟨_, _, -, h2, -⟩ := h
          cases b <;> simp [tagT, bxs, blk, axStep] at h2
        case «5» =>
          rw [both_cons] at h; obtain ⟨_, _, -, h2, -⟩ := h
          cases b <;> simp [tagT, bxs, blk, axStep] at h2
        all_goals exact absurd h (both_fl _ _ _ _ _ rfl)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
        exact absurd h (both_fl _ _ _ _ _ (by rw [tagT_big]))

end SP107

namespace SP107

theorem bxs_cons (b : Bool) (l : List Bool) : bxs (b :: l) = blk b ++ bxs l := by
  simp [bxs]

/-- With the clock stack empty, phase `p2` behaves like phase `p3`. -/
theorem p2_to_p3 (tags : List ℕ) (Rx : List RS) (h : Both .p2 tags [] Rx) : Both .p3 tags [] Rx := by
  cases tags with
  | nil => simp [both_nil] at h
  | cons n ns =>
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · interval_cases n
      case «0» =>
        rw [both_cons] at h ⊢
        obtain ⟨Rt1, Rx1, h1, h2, h'⟩ := h
        obtain rfl : Rt1 = [] := by simpa [tagT, arStep] using h1.symm
        exact ⟨[], Rx1, rfl, h2, h'⟩
      case «1» =>
        rw [both_cons] at h ⊢
        obtain ⟨Rt1, Rx1, h1, h2, h'⟩ := h
        obtain rfl : Rt1 = [] := by simpa [tagT, arStep] using h1.symm
        exact ⟨[], Rx1, rfl, h2, h'⟩
      case «2» =>
        rw [both_cons] at h ⊢
        obtain ⟨Rt1, Rx1, h1, h2, h'⟩ := h
        obtain rfl : Rt1 = [] := by simpa [tagT, arStep] using h1.symm
        exact ⟨[], Rx1, rfl, h2, h'⟩
      case «5» =>
        rw [both_cons] at h ⊢
        obtain ⟨Rt1, Rx1, h1, h2, h'⟩ := h
        obtain rfl : Rt1 = [] := by simpa [tagT, arStep] using h1.symm
        exact ⟨[], Rx1, rfl, h2, h'⟩
      case «3» => rw [both_cons] at h; obtain ⟨_, _, h1, -, -⟩ := h; simp [tagT, arStep] at h1
      case «4» => rw [both_cons] at h; obtain ⟨_, _, h1, -, -⟩ := h; simp [tagT, arStep] at h1
      all_goals exact absurd h (both_fl _ _ _ _ _ rfl)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
      exact absurd h (both_fl _ _ _ _ _ (by rw [tagT_big]))

theorem L2 (xr : List Bool) : ∀ (T : ℕ) (tags : List ℕ), Both .p2 tags (rtk T) (bxs xr) →
    ∃ (us : List Bool) (m : ℕ), us.length = T ∧
      tags = us.map inrTag ++ (xr.map inlTag ++ (List.replicate m 0 ++ [5, 6])) := by
  intro T
  induction T with
  | zero =>
    intro tags h
    obtain ⟨m, hm⟩ := L3 xr tags [] (p2_to_p3 tags _ h)
    exact ⟨[], m, rfl, hm⟩
  | succ T ih =>
    intro tags h
    cases tags with
    | nil => simp [both_nil] at h
    | cons n ns =>
      rcases Nat.lt_or_ge n 8 with h8 | h8
      · interval_cases n
        case «3» =>
          rw [both_cons] at h
          obtain ⟨Rt1, Rx1, h1, h2, h'⟩ := h
          obtain rfl : Rt1 = rtk T := by
            simpa [tagT, arStep, rtk, List.replicate_succ] using h1.symm
          obtain rfl : Rx1 = bxs xr := by simpa [tagT, axStep] using h2.symm
          obtain ⟨us, m, hl, hm⟩ := ih ns h'
          exact ⟨false :: us, m, by simp [hl], by rw [hm]; rfl⟩
        case «4» =>
          rw [both_cons] at h
          obtain ⟨Rt1, Rx1, h1, h2, h'⟩ := h
          obtain rfl : Rt1 = rtk T := by
            simpa [tagT, arStep, rtk, List.replicate_succ] using h1.symm
          obtain rfl : Rx1 = bxs xr := by simpa [tagT, axStep] using h2.symm
          obtain ⟨us, m, hl, hm⟩ := ih ns h'
          exact ⟨true :: us, m, by simp [hl], by rw [hm]; rfl⟩
        case «0» =>
          rw [both_cons] at h; obtain ⟨_, _, h1, -, -⟩ := h
          simp [tagT, arStep, rtk, List.replicate_succ] at h1
        case «1» =>
          rw [both_cons] at h; obtain ⟨_, _, h1, -, -⟩ := h
          simp [tagT, arStep, rtk, List.replicate_succ] at h1
        case «2» =>
          rw [both_cons] at h; obtain ⟨_, _, h1, -, -⟩ := h
          simp [tagT, arStep, rtk, List.replicate_succ] at h1
        case «5» =>
          rw [both_cons] at h; obtain ⟨_, _, h1, -, -⟩ := h
          simp [tagT, arStep, rtk, List.replicate_succ] at h1
        all_goals exact absurd h (both_fl _ _ _ _ _ rfl)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
        exact absurd h (both_fl _ _ _ _ _ (by rw [tagT_big]))

theorem L01 (ph : Ph) (hp : ph = .p0 ∨ ph = .p1) (tags : List ℕ) (Rt Rx : List RS)
    (h : Both ph tags Rt Rx) :
    ∃ ns, tags = 7 :: ns ∧ Both (if ph = .p0 then .p1 else .p2) ns Rt Rx := by
  cases tags with
  | nil => rcases hp with rfl | rfl <;> simp [both_nil] at h
  | cons n ns =>
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · interval_cases n
      case «7» =>
        rw [both_cons] at h
        obtain ⟨Rt1, Rx1, h1, h2, h'⟩ := h
        rcases hp with rfl | rfl
        · obtain rfl : Rt1 = Rt := by simpa [tagT, arStep] using h1.symm
          obtain rfl : Rx1 = Rx := by simpa [tagT, axStep] using h2.symm
          exact ⟨ns, rfl, h'⟩
        · obtain rfl : Rt1 = Rt := by simpa [tagT, arStep] using h1.symm
          obtain rfl : Rx1 = Rx := by simpa [tagT, axStep] using h2.symm
          exact ⟨ns, rfl, h'⟩
      all_goals rcases hp with rfl | rfl <;> exact absurd h (both_fl _ _ _ _ _ rfl)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
      exact absurd h (both_fl _ _ _ _ _ (by rw [tagT_big]))

/-- Soundness of the tag check. -/
theorem shape_sound (T : ℕ) (xr : List Bool) (tags : List ℕ)
    (h : Both .p0 tags (rtk T) (bxs xr)) :
    ∃ (us : List Bool) (m : ℕ), us.length = T ∧
      tags = 7 :: 7 :: (us.map inrTag ++ (xr.map inlTag ++ (List.replicate m 0 ++ [5, 6]))) := by
  obtain ⟨ns, rfl, h1⟩ := L01 .p0 (Or.inl rfl) tags _ _ h
  obtain ⟨ns', rfl, h2⟩ := L01 .p1 (Or.inr rfl) ns _ _ h1
  obtain ⟨us, m, hl, hm⟩ := L2 xr T ns' h2
  exact ⟨us, m, hl, by rw [hm]⟩

/-! Completeness. -/

theorem C5 (Rt Rx : List RS) : Both .p5 [6] Rt Rx := by
  rw [both_cons]; exact ⟨Rt, Rx, rfl, rfl, (both_nil _ _ _).mpr rfl⟩

theorem C4 (Rt Rx : List RS) : ∀ m, Both .p4 (List.replicate m 0 ++ [5, 6]) Rt Rx := by
  intro m
  induction m with
  | zero => rw [List.replicate_zero, List.nil_append, both_cons]; exact ⟨Rt, Rx, rfl, rfl, C5 _ _⟩
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, both_cons]; exact ⟨Rt, Rx, rfl, rfl, ih⟩

theorem C3z (Rt : List RS) (m : ℕ) : Both .p3 (List.replicate m 0 ++ [5, 6]) Rt [] := by
  cases m with
  | zero => rw [List.replicate_zero, List.nil_append, both_cons]; exact ⟨Rt, [], rfl, rfl, C5 _ _⟩
  | succ m =>
    rw [List.replicate_succ, List.cons_append, both_cons]; exact ⟨Rt, [], rfl, rfl, C4 _ _ m⟩

theorem C3 (Rt : List RS) (m : ℕ) : ∀ xr : List Bool,
    Both .p3 (xr.map inlTag ++ (List.replicate m 0 ++ [5, 6])) Rt (bxs xr) := by
  intro xr
  induction xr with
  | nil => exact C3z Rt m
  | cons b xr ih =>
    rw [List.map_cons, List.cons_append, both_cons]
    cases b
    · exact ⟨Rt, bxs xr, rfl, rfl, ih⟩
    · exact ⟨Rt, bxs xr, rfl, rfl, ih⟩

theorem C2z (m : ℕ) (xr : List Bool) :
    Both .p2 (xr.map inlTag ++ (List.replicate m 0 ++ [5, 6])) [] (bxs xr) := by
  cases xr with
  | nil =>
    cases m with
    | zero =>
      rw [List.map_nil, List.nil_append, List.replicate_zero, List.nil_append, both_cons]
      exact ⟨[], [], rfl, rfl, C5 _ _⟩
    | succ m =>
      rw [List.map_nil, List.nil_append, List.replicate_succ, List.cons_append, both_cons]
      exact ⟨[], [], rfl, rfl, C4 _ _ m⟩
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_20
  | cons b xr =>
    rw [List.map_cons, List.cons_append, both_cons]
    cases b
    · exact ⟨[], bxs xr, rfl, rfl, C3 _ m xr⟩
    · exact ⟨[], bxs xr, rfl, rfl, C3 _ m xr⟩

private theorem wm__gh_jkivilin_6093df1e_20 : True := trivial

theorem C2 (m : ℕ) (xr : List Bool) : ∀ us : List Bool,
    Both .p2 (us.map inrTag ++ (xr.map inlTag ++ (List.replicate m 0 ++ [5, 6])))
      (rtk us.length) (bxs xr) := by
  intro us
  induction us with
  | nil => exact C2z m xr
  | cons b us ih =>
    rw [List.map_cons, List.cons_append, both_cons]
    cases b
    · exact ⟨rtk us.length, bxs xr, rfl, rfl, ih⟩
    · exact ⟨rtk us.length, bxs xr, rfl, rfl, ih⟩

/-- Completeness of the tag check. -/
theorem shape_ok (us : List Bool) (m : ℕ) (xr : List Bool) :
    Both .p0 (7 :: 7 :: (us.map inrTag ++ (xr.map inlTag ++ (List.replicate m 0 ++ [5, 6]))))
      (rtk us.length) (bxs xr) := by
  rw [both_cons]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [both_cons]
  exact ⟨_, _, rfl, rfl, C2 m xr us⟩

end SP107

/-! Component 6: the stack passes. -/

namespace SP107

/-- A stack pass that also returns the final transducer state. -/
def passS : PS → List Sy → List Sy → List RS → Option (PS × List Sy × List RS)
  | p, [], W2, R => some (p, W2, R)
  | p, y :: W1, W2, R =>
    match arStep (pstep p y).2.2 R with
    | none => none
    | some R' =>
      passS (pstep p y).1 W1 (match (pstep p y).2.1 with | some z => z :: W2 | none => W2) R'

theorem pass_eq (l : List Sy) : ∀ (p : PS) (W : List Sy) (R : List RS),
    pass p l W R = (passS p l W R).map (fun s => (s.2.1, s.2.2)) := by
  induction l with
  | nil => intro p W R; rfl
  | cons y l ih =>
    intro p W R
    simp only [pass, passS]
    cases arStep (pstep p y).2.2 R with
    | none => rfl
    | some R' => exact ih _ _ _

theorem passS_append (l₁ l₂ : List Sy) : ∀ (p : PS) (W : List Sy) (R : List RS),
    passS p (l₁ ++ l₂) W R = (passS p l₁ W R).bind (fun s => passS s.1 l₂ s.2.1 s.2.2) := by
  induction l₁ with
  | nil => intro p W R; rfl
  | cons y l ih =>
    intro p W R
    simp only [List.cons_append, passS]
    cases arStep (pstep p y).2.2 R with
    | none => rfl
    | some R' => exact ih _ _ _

theorem passS_cons (p : PS) (y : Sy) (l W : List Sy) (R : List RS) :
    passS p (y :: l) W R =
      (arStep (pstep p y).2.2 R).bind (fun R' =>
        passS (pstep p y).1 l (match (pstep p y).2.1 with | some z => z :: W | none => W) R') := by
  simp only [passS]
  cases arStep (pstep p y).2.2 R <;> rfl

theorem tks_comm (n : ℕ) (W : List Sy) : tks n ++ Sy.t :: W = Sy.t :: (tks n ++ W) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tks_succ, List.cons_append, ih, List.cons_append]

/-- Copying `n` ticks in a state that copies ticks unchanged. -/
theorem pS_copy (p : PS) (h : pstep p .t = (p, some .t, .no)) (W : List Sy) (R : List RS) :
    ∀ n, passS p (tks n) W R = some (p, tks n ++ W, R) := by
  intro n
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    rw [tks_succ, passS_cons, h]
    simp only [arStep, Option.bind_some]
    rw [ih, tks_comm]
    rfl

theorem pstep_t_gen (fld : Fin 9) (a : Bool) (o : Fin 4) (kf : Bool)
    (h3 : fld ≠ 3) (h4 : fld ≠ 4) (h5 : fld ≠ 5) :
    pstep ⟨fld, a, o, kf⟩ .t = (⟨fld, a, o, kf⟩, some .t, .no) := by
  simp [pstep, h3, h4, h5]

theorem pstep_f_gen (fld : Fin 9) (a : Bool) (o : Fin 4) (kf : Bool)
    (h2 : fld ≠ 2) (h3 : fld ≠ 3) (h4 : fld ≠ 4) (h5 : fld ≠ 5) :
    pstep ⟨fld, a, o, kf⟩ .f = (⟨fldSucc fld, a, o, false⟩, some .f, .no) := by
  simp [pstep, h2, h3, h4, h5]

/-- A field that is copied: fields 0, 1, 6, 7. -/
theorem pS_field (fld : Fin 9) (a : Bool) (o : Fin 4) (kf : Bool)
    (h2 : fld ≠ 2) (h3 : fld ≠ 3) (h4 : fld ≠ 4) (h5 : fld ≠ 5)
    (n : ℕ) (rest W : List Sy) (R : List RS) :
    passS ⟨fld, a, o, kf⟩ (tks n ++ Sy.f :: rest) W R =
      passS ⟨fldSucc fld, a, o, false⟩ rest (Sy.f :: (tks n ++ W)) R := by
  rw [passS_append, pS_copy _ (pstep_t_gen fld a o kf h3 h4 h5)]
  simp only [Option.bind_some]
  rw [passS_cons, pstep_f_gen fld a o kf h2 h3 h4 h5]
  rfl

/-- The source field: its end starts the stack field. -/
theorem pS_q (a : Bool) (o : Fin 4) (n : ℕ) (rest W : List Sy) (R : List RS) :
    passS ⟨2, a, o, false⟩ (tks n ++ Sy.f :: rest) W R =
      passS ⟨3, false, o, true⟩ rest (Sy.f :: (tks n ++ W)) R := by
  rw [passS_append, pS_copy _ (pstep_t_gen 2 a o false (by decide) (by decide) (by decide))]
  simp only [Option.bind_some]
  rw [passS_cons]
  rfl

/-- Status of the stack field of an entry: already done, or `d` more passes to wait. -/
inductive KSt
  | done
  | rem (d : ℕ)
  deriving DecidableEq

def kfS : KSt → List Sy
  | .done => [Sy.x]
  | .rem d => tks d ++ [Sy.f]

def nxtK : KSt → KSt
  | .done => .done
  | .rem 0 => .done
  | .rem (d + 1) => .rem d

/-- The stack field: done stays done; an empty field becomes done and the entry acts; otherwise
the field loses a tick. -/
theorem pS_k (o : Fin 4) (st : KSt) (rest W : List Sy) (R : List RS) :
    passS ⟨3, false, o, true⟩ (kfS st ++ rest) W R =
      passS ⟨4, decide (st = .rem 0), o, false⟩ rest ((kfS (nxtK st)).reverse ++ W) R := by
  cases st with
  | done => simp only [kfS, List.singleton_append, passS_cons]; rfl
  | rem d =>
    cases d with
    | zero => simp only [kfS, tks, List.replicate_zero, List.nil_append, List.singleton_append,
        passS_cons]; rfl
    | succ d =>
      simp only [kfS, nxtK, List.append_assoc, List.singleton_append]
      rw [tks_succ, List.cons_append, passS_cons]
      change passS ⟨3, false, o, false⟩ (tks d ++ Sy.f :: rest) W R = _
      rw [passS_append, pS_copy _ (by simp [pstep])]
      simp only [Option.bind_some]
      rw [passS_cons]
      simp [pstep, arStep, tks]

end SP107

namespace SP107

def opfA (a : Bool) (o : Fin 4) : AR := if a then (if o = 3 then .ze else if o = 1 then .mk else .no) else .no
def gA (a : Bool) (o : Fin 4) : AR := if a then (if o = 1 then .tk else if o = 2 then .ct else .no) else .no
def gfA (a : Bool) (o : Fin 4) : AR := if a ∧ o = 2 then .cm else .no

/-- The actions of one entry on the pass stack. -/
def actsE (a : Bool) (o : Fin 4) (g : ℕ) : List AR := opfA a o :: (List.replicate g (gA a o) ++ [gfA a o])

theorem runR_cons (A : AR) (l : List AR) (R : List RS) :
    runR (A :: l) R = (arStep A R).bind (runR l) := rfl

theorem runR_append (l₁ l₂ : List AR) : ∀ R, runR (l₁ ++ l₂) R = (runR l₁ R).bind (runR l₂) := by
  induction l₁ with
  | nil => intro R; rfl
  | cons A l ih =>
    intro R
    rw [List.cons_append, runR_cons, runR_cons]
    cases arStep A R with
    | none => rfl
    | some R' => exact ih R'

theorem pS_op (a : Bool) (R : List RS) : ∀ (n : ℕ) (o : Fin 4) (W : List Sy),
    passS ⟨4, a, o, false⟩ (tks n) W R = some (⟨4, a, opSucc^[n] o, false⟩, tks n ++ W, R) := by
  intro n
  induction n with
  | zero => intro o W; rfl
  | succ n ih =>
    intro o W
    rw [tks_succ, passS_cons]
    change passS ⟨4, a, opSucc o, false⟩ (tks n) (Sy.t :: W) R = _
    rw [ih, tks_comm]
    rfl

theorem pS_opf (a : Bool) (o : Fin 4) (rest W : List Sy) (R : List RS) :
    passS ⟨4, a, o, false⟩ (Sy.f :: rest) W R =
      (arStep (opfA a o) R).bind (fun R' => passS ⟨5, a, o, false⟩ rest (Sy.f :: W) R') := by
  rw [passS_cons]; rfl

theorem pS_g (a : Bool) (o : Fin 4) : ∀ (n : ℕ) (W : List Sy) (R : List RS),
    passS ⟨5, a, o, false⟩ (tks n) W R =
      (runR (List.replicate n (gA a o)) R).map (fun R' => (⟨5, a, o, false⟩, tks n ++ W, R')) := by
  intro n
  induction n with
  | zero => intro W R; rfl
  | succ n ih =>
    intro W R
    rw [tks_succ, passS_cons, List.replicate_succ, runR_cons]
    change (arStep (gA a o) R).bind _ = _
    cases arStep (gA a o) R with
    | none => rfl
    | some R' =>
      simp only [Option.bind_some]
      change passS ⟨5, a, o, false⟩ (tks n) (Sy.t :: W) R' = _
      rw [ih, tks_comm]
      rfl

theorem pS_gf (a : Bool) (o : Fin 4) (rest W : List Sy) (R : List RS) :
    passS ⟨5, a, o, false⟩ (Sy.f :: rest) W R =
      (arStep (gfA a o) R).bind (fun R' => passS ⟨6, a, o, false⟩ rest (Sy.f :: W) R') := by
  rw [passS_cons]; rfl

theorem pS_tail (a : Bool) (o : Fin 4) (bd bu q' : ℕ) (W : List Sy) (R : List RS) :
    passS ⟨6, a, o, false⟩ (tks bd ++ Sy.f :: (tks bu ++ Sy.f :: (tks q' ++ [Sy.s]))) W R =
      some (ps0, Sy.s :: (tks q' ++ Sy.f :: (tks bu ++ Sy.f :: (tks bd ++ W))), R) := by
  rw [pS_field 6 a o false (by decide) (by decide) (by decide) (by decide), fs6,
    pS_field 7 a o false (by decide) (by decide) (by decide) (by decide), fs7,
    passS_append, pS_copy _ (pstep_t_gen 8 a o false (by decide) (by decide) (by decide))]
  simp only [Option.bind_some]
  rw [passS_cons]
  rfl

/-- An entry with its stack field in a given status. -/
def entS (st : KSt) (i : ℕ) (it : NI) : List Sy :=
  tks i ++ Sy.f :: (tks it.tg ++ Sy.f :: (tks it.q ++ Sy.f :: (kfS st ++ (tks it.op ++ Sy.f ::
    (tks it.g ++ Sy.f :: (tks it.bd ++ Sy.f :: (tks it.bu ++ Sy.f :: (tks it.q' ++ [Sy.s]))))))))

theorem tks_reverse (n : ℕ) : (tks n).reverse = tks n := by simp [tks]

theorem ent_eq_entS (i : ℕ) (it : NI) : ent i it = entS (.rem it.k) i it := by
  simp [ent, istr, entS, kfS]

/-- One entry in a stack pass. -/
theorem pS_entry (st : KSt) (i : ℕ) (it : NI) (W : List Sy) (R : List RS) :
    passS ps0 (entS st i it) W R =
      (runR (actsE (decide (st = .rem 0)) (opSucc^[it.op] 0) it.g) R).map
        (fun R' => (ps0, (entS (nxtK st) i it).reverse ++ W, R')) := by
  rw [entS]
  change passS ⟨0, false, 0, false⟩ _ W R = _
  rw [pS_field 0 false 0 false (by decide) (by decide) (by decide) (by decide), fs0,
    pS_field 1 false 0 false (by decide) (by decide) (by decide) (by decide), fs1,
    pS_q, pS_k, passS_append, pS_op]
  simp only [Option.bind_some]
  rw [pS_opf, actsE, runR_cons]
  cases arStep (opfA (decide (st = KSt.rem 0)) (opSucc^[it.op] 0)) R with
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_21
  | none => rfl
  | some R1 =>
    simp only [Option.bind_some]
    rw [passS_append, pS_g, runR_append]
    cases runR (List.replicate it.g (gA (decide (st = KSt.rem 0)) (opSucc^[it.op] 0))) R1 with
    | none => rfl
    | some R2 =>
      simp only [Option.map_some, Option.bind_some]
      rw [pS_gf, runR_cons]
      cases arStep (gfA (decide (st = KSt.rem 0)) (opSucc^[it.op] 0)) R2 with
      | none => rfl
      | some R3 =>
        simp only [Option.bind_some]
        rw [pS_tail]
        simp [runR, entS, List.reverse_append, tks_reverse]

end SP107

namespace SP107

/-- A transcript with a status for each entry. -/
abbrev TE : Type := List (KSt × ℕ × NI)

private theorem wm__gh_jkivilin_6093df1e_21 : True := trivial

def strT (T : TE) : List Sy := T.flatMap (fun p => entS p.1 p.2.1 p.2.2)
def actsT (T : TE) : List AR :=
  T.flatMap (fun p => actsE (decide (p.1 = .rem 0)) (opSucc^[p.2.2.op] 0) p.2.2.g)
def nxT (T : TE) : TE := T.map (fun p => (nxtK p.1, p.2))

theorem pS_list : ∀ (T : TE) (W : List Sy) (R : List RS),
    passS ps0 (strT T) W R =
      (runR (actsT T) R).map (fun R' => (ps0, (strT (nxT T)).reverse ++ W, R')) := by
  intro T
  induction T with
  | nil => intro W R; rfl
  | cons p T ih =>
    intro W R
    simp only [strT, actsT, nxT, List.flatMap_cons, List.map_cons]
    rw [passS_append, pS_entry, runR_append]
    cases runR (actsE (decide (p.1 = KSt.rem 0)) (opSucc^[p.2.2.op] 0) p.2.2.g) R with
    | none => rfl
    | some R1 =>
      simp only [Option.map_some, Option.bind_some]
      have := ih ((entS (nxtK p.1) p.2.1 p.2.2).reverse ++ W) R1
      simp only [strT, actsT, nxT] at this
      rw [this]
      simp [List.reverse_append]

/-- One whole pass over a transcript followed by the end mark. -/
theorem pass_T (T : TE) :
    pass ps0 (strT T ++ [Sy.e]) [] [] =
      (runR (actsT T) []).map (fun R' => ((strT (nxT T) ++ [Sy.e]).reverse, R')) := by
  rw [pass_eq, passS_append, pS_list]
  cases runR (actsT T) [] with
  | none => rfl
  | some R1 =>
    simp only [Option.map_some, Option.bind_some]
    rw [passS_cons]
    simp [pstep, arStep, passS, List.reverse_append]

theorem passes_T : ∀ (c : ℕ) (T : TE),
    (passes c (strT T ++ [Sy.e])).isSome ↔ ∀ j < c, runR (actsT (nxT^[j] T)) [] = some [] := by
  intro c
  induction c with
  | zero => intro T; simp [passes]
  | succ c ih =>
    intro T
    simp only [passes]
    rw [pass_T]
    constructor
    · intro h j hj
      cases h1 : runR (actsT T) [] with
      | none => rw [h1] at h; simp at h
      | some R1 =>
        rw [h1] at h
        cases R1 with
        | cons a R1 => simp at h
        | nil =>
          simp only [Option.map_some, List.reverse_reverse] at h
          cases j with
          | zero => exact h1
          | succ j =>
            rw [Function.iterate_succ_apply]
            exact (ih (nxT T)).mp h j (by omega)
    · intro h
      have h0 := h 0 (by omega)
      simp only [Function.iterate_zero, id] at h0
      rw [h0]
      simp only [Option.map_some, List.reverse_reverse]
      exact (ih (nxT T)).mpr (fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)

/-- Status of an entry with stack number `k` after `j` passes. -/
def stAt (k j : ℕ) : KSt := if k < j then .done else .rem (k - j)

theorem nxtK_stAt (k j : ℕ) : nxtK (stAt k j) = stAt k (j + 1) := by
  unfold stAt
  by_cases h : k < j
  · rw [ifp h, ifp (by omega)]; rfl
  · rw [ifn h]
    by_cases h2 : k < j + 1
    · rw [ifp h2]
      have : k - j = 0 := by omega
      rw [this]; rfl
    · rw [ifn h2]
      have : k - j = (k - (j + 1)) + 1 := by omega
      rw [this]; rfl

/-- The transcript of the entries `E` after `j` passes. -/
def teAt (E : List (ℕ × NI)) (j : ℕ) : TE := E.map (fun p => (stAt p.2.k j, p.1, p.2))

theorem nxT_teAt (E : List (ℕ × NI)) (j : ℕ) : nxT (teAt E j) = teAt E (j + 1) := by
  simp [nxT, teAt, nxtK_stAt]

theorem iter_teAt (E : List (ℕ × NI)) : ∀ j, nxT^[j] (teAt E 0) = teAt E j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, nxT_teAt]

theorem strT_teAt0 (E : List (ℕ × NI)) : strT (teAt E 0) = ents E := by
  simp only [strT, teAt, ents, List.flatMap_map]
  congr 1
  funext p
  rw [ent_eq_entS]
  simp [stAt]

end SP107

namespace SP107

/-- The pass stack holding the numeric symbols `st`, top first. -/
def encR (st : List ℕ) : List RS := st.flatMap (fun g => rtk g ++ [RS.mk])

theorem encR_cons (g : ℕ) (st : List ℕ) : encR (g :: st) = rtk g ++ RS.mk :: encR st := by
  simp [encR]

theorem encR_eq_nil (st : List ℕ) : encR st = [] ↔ st = [] := by
  cases st with
  | nil => simp [encR]
  | cons g st => simp [encR]

/-- Replaying the items of one stack on a stack of numbers. -/
def repN : List NI → List ℕ → Option (List ℕ)
  | [], st => some st
  | it :: L, st =>
    if it.op = 0 then repN L st
    else if it.op = 1 then repN L (it.g :: st)
    else if it.op = 2 then
      (match st with
       | h :: st' => if h = it.g then repN L st' else none
       | [] => none)
    else
      (match st with
       | [] => repN L []
       | _ :: _ => none)

theorem runR_no (R : List RS) : ∀ n, runR (List.replicate n AR.no) R = some R := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, runR_cons]; exact ih

theorem runR_tk : ∀ (n : ℕ) (R : List RS), runR (List.replicate n AR.tk) R = some (rtk n ++ R) := by
  intro n
  induction n with
  | zero => intro R; rfl
  | succ n ih =>
    intro R
    rw [List.replicate_succ, runR_cons]
    simp only [arStep, Option.bind_some]
    rw [ih]
    simp [rtk, List.replicate_succ']

theorem runR_strip : ∀ (g h : ℕ) (X : List RS),
    runR (List.replicate g AR.ct ++ [AR.cm]) (rtk h ++ RS.mk :: X) = if g = h then some X else none := by
  intro g
  induction g with
  | zero =>
    intro h X
    cases h with
    | zero => rfl
    | succ h => rfl
  | succ g ih =>
    intro h X
    cases h with
    | zero => rfl
    | succ h =>
      rw [List.replicate_succ, List.cons_append, runR_cons]
      simp only [rtk, List.replicate_succ, List.cons_append, arStep, Option.bind_some]
      have := ih h X
      simp only [rtk] at this
      rw [this]
      by_cases hg : g = h <;> simp [hg]

theorem runR_strip_nil (g : ℕ) : runR (List.replicate g AR.ct ++ [AR.cm]) [] = none := by
  cases g <;> rfl

theorem os0 : opSucc 0 = 1 := by decide
theorem os1 : opSucc 1 = 2 := by decide
theorem os2 : opSucc 2 = 3 := by decide

theorem actsE_f (o : Fin 4) (g : ℕ) : actsE false o g = AR.no :: (List.replicate g AR.no ++ [AR.no]) := rfl
theorem actsE_0 (g : ℕ) : actsE true 0 g = AR.no :: (List.replicate g AR.no ++ [AR.no]) := rfl
theorem actsE_1 (g : ℕ) : actsE true 1 g = AR.mk :: (List.replicate g AR.tk ++ [AR.no]) := rfl
theorem actsE_2 (g : ℕ) : actsE true 2 g = AR.no :: (List.replicate g AR.ct ++ [AR.cm]) := rfl
theorem actsE_3 (g : ℕ) : actsE true 3 g = AR.ze :: (List.replicate g AR.no ++ [AR.no]) := rfl

theorem runR_nos (g : ℕ) (R : List RS) : runR (List.replicate g AR.no ++ [AR.no]) R = some R := by
  rw [← List.replicate_succ', runR_no]

theorem actsE_false (o : Fin 4) (g : ℕ) (R : List RS) : runR (actsE false o g) R = some R := by
  rw [actsE_f, runR_cons]
  simp only [arStep, Option.bind_some]
  exact runR_nos g R

/-- The actions of an acting entry, as a function of its op. -/
theorem actsE_true (op g : ℕ) (hop : op ≤ 3) (st : List ℕ) :
    runR (actsE true (opSucc^[op] 0) g) (encR st) =
      (repN [⟨0, 0, 0, op, g, 0, 0, 0⟩] st).map encR := by
  interval_cases op
  · rw [Function.iterate_zero, id, actsE_0, runR_cons]
    simp only [arStep, Option.bind_some]
    rw [runR_nos]; simp [repN]
  · rw [show opSucc^[1] (0 : Fin 4) = 1 from os0, actsE_1, runR_cons]
    simp only [arStep, Option.bind_some]
    rw [runR_append, runR_tk]
    simp [repN, runR, arStep, encR_cons]
  · rw [show opSucc^[2] (0 : Fin 4) = 2 from by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, os0, os1]; rfl,
      actsE_2, runR_cons]
    simp only [arStep, Option.bind_some]
    cases st with
    | nil => rw [show encR [] = [] from rfl, runR_strip_nil]; simp [repN]
    | cons h st =>
      rw [encR_cons, runR_strip]
      by_cases hg : g = h
      · simp [repN, hg]
      · have : ¬ h = g := fun e => hg e.symm
        simp [repN, hg, this]
  · rw [show opSucc^[3] (0 : Fin 4) = 3 from by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        os0, os1, os2]; rfl,
      actsE_3, runR_cons]
    cases st with
    | nil =>
      rw [show encR [] = [] from rfl]
      simp only [arStep, Option.bind_some]
      rw [runR_nos]; simp [repN, encR]
    | cons h st =>
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_22
      have : arStep AR.ze (encR (h :: st)) = none := by
        rw [encR_cons]; cases h <;> rfl
      rw [this]; simp [repN]

end SP107

namespace SP107

private theorem wm__gh_jkivilin_6093df1e_22 : True := trivial

theorem repN_single (it : NI) (st : List ℕ) :
    repN [it] st = repN [⟨0, 0, 0, it.op, it.g, 0, 0, 0⟩] st := by
  simp only [repN]

theorem repN_cons_bind (it : NI) (L : List NI) (st : List ℕ) :
    repN (it :: L) st = (repN [it] st).bind (repN L) := by
  simp only [repN]
  by_cases h0 : it.op = 0
  · simp [h0]
  · by_cases h1 : it.op = 1
    · simp [h1]
    · by_cases h2 : it.op = 2
      · simp only [h2]
        cases st with
        | nil => simp
        | cons h st => by_cases hg : h = it.g <;> simp [hg]
      · simp only [h0, h1, h2, if_false]
        cases st with
        | nil => simp
        | cons h st => simp

theorem stAt_rem0 (k j : ℕ) : stAt k j = .rem 0 ↔ k = j := by
  unfold stAt
  by_cases h : k < j
  · rw [ifp h]; constructor
    · intro h'; cases h'
    · intro h'; omega
  · rw [ifn h]; constructor
    · intro h'; have : k - j = 0 := by injection h'
      omega
    · intro h'; subst h'; simp

/-- The actions of pass `j` are the replay of the items of stack `j`. -/
theorem runR_actsT (j : ℕ) : ∀ (E : List (ℕ × NI)), (∀ p ∈ E, p.2.op ≤ 3) → ∀ st : List ℕ,
    runR (actsT (teAt E j)) (encR st) =
      (repN ((E.map Prod.snd).filter (fun it => it.k = j)) st).map encR := by
  intro E
  induction E with
  | nil => intro _ st; rfl
  | cons p E ih =>
    intro hop st
    have hp : p.2.op ≤ 3 := hop p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hop q (List.mem_cons_of_mem _ hq))
    simp only [actsT, teAt, List.map_cons, List.flatMap_cons]
    rw [runR_append]
    by_cases hk : p.2.k = j
    · have hd : decide (stAt p.2.k j = KSt.rem 0) = true := by
        simp [stAt_rem0, hk]
      have e1 := actsE_true p.2.op p.2.g hp st
      rw [← repN_single] at e1
      rw [hd, e1, List.filter_cons_of_pos (by simp [hk])]
      conv_rhs => rw [repN_cons_bind]
      cases repN [p.2] st with
      | none => rfl
      | some st1 =>
        simp only [Option.map_some, Option.bind_some]
        have := ih' st1
        simp only [actsT, teAt] at this
        exact this
    · have hd : decide (stAt p.2.k j = KSt.rem 0) = false := by
        simp [stAt_rem0, hk]
      rw [hd, actsE_false, List.filter_cons_of_neg (by simp [hk])]
      simp only [Option.bind_some]
      have := ih' st
      simp only [actsT, teAt] at this
      exact this

/-- The stack passes succeed exactly when each stack's items replay from empty to empty. -/
theorem loader_iff (E : List (ℕ × NI)) (K : ℕ) (hop : ∀ p ∈ E, p.2.op ≤ 3) :
    (passes K (ents E ++ [Sy.e])).isSome ↔
      ∀ j < K, repN ((E.map Prod.snd).filter (fun it => it.k = j)) [] = some [] := by
  rw [← strT_teAt0, passes_T]
  constructor
  · intro h j hj
    have := h j hj
    rw [iter_teAt, show ([] : List RS) = encR [] from rfl, runR_actsT j E hop] at this
    cases h1 : repN ((E.map Prod.snd).filter (fun it => it.k = j)) [] with
    | none => rw [h1] at this; simp at this
    | some st =>
      rw [h1] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [show encR [] = [] from rfl, encR_eq_nil] at this
      rw [this]
  · intro h j hj
    rw [iter_teAt, show ([] : List RS) = encR [] from rfl, runR_actsT j E hop, h j hj]
    rfl

end SP107

/-! Assembly, part 1: component runs as effects; the clock and `x` parts of the token list. -/

namespace SP107

def comp6 : Comp Bool A6 LS := ⟨step6, a6Step⟩
abbrev comp4t := comp4 (Ac := AR) Prod.fst arStep
abbrev comp4x := comp4 (Ac := AX) Prod.snd axStep

theorem run1_out1 (ks : List Tok) : ∀ (q : Q1) (r : List Sy × List Sy),
    run1 (out1 q ks) r = (comp1.eff (q, r) ks).map Prod.snd := by
  induction ks with
  | nil => intro q r; rfl
  | cons k ks ih =>
    intro q r
    simp only [out1, run1, Comp.eff, comp1]
    cases a1Step (step1 q k).2 r with
    | none => rfl
    | some r' => exact ih _ _

theorem runR_out2 (ks : List Tok) : ∀ (q : Q2) (r : List RS),
    runR (out2 q ks) r = (comp2.eff (q, r) ks).map Prod.snd := by
  induction ks with
  | nil => intro q r; rfl
  | cons k ks ih =>
    intro q r
    simp only [out2, runR, Comp.eff, comp2]
    cases arStep (step2 q k).2 r with
    | none => rfl
    | some r' => exact ih _ _

theorem runR_out3 (ks : List Tok) : ∀ (q : Fin 9) (r : List RS),
    runR (out3 q ks) r = (comp3.eff (q, r) ks).map Prod.snd := by
  induction ks with
  | nil => intro q r; rfl
  | cons k ks ih =>
    intro q r
    simp only [out3, runR, Comp.eff, comp3]
    cases arStep (step3 q k).2 r with
    | none => rfl
    | some r' => exact ih _ _

theorem runR_out4t (ks : List Tok) : ∀ (q : Q4) (r : List RS),
    runR (out4t q ks) r =
      (comp4t.eff (q, r) ks).bind (fun s => arStep (if s.1.ph = .done then .no else .fl) s.2) := by
  induction ks with
  | nil => intro q r; simp [out4t, runR, Comp.eff]
  | cons k ks ih =>
    intro q r
    simp only [out4t, runR, Comp.eff, comp4]
    cases arStep (step4 q k).2.1 r with
    | none => rfl
    | some r' => exact ih _ _

theorem runX_out4x (ks : List Tok) : ∀ (q : Q4) (r : List RS),
    runX (out4x q ks) r = (comp4x.eff (q, r) ks).map Prod.snd := by
  induction ks with
  | nil => intro q r; rfl
  | cons k ks ih =>
    intro q r
    simp only [out4x, runX, Comp.eff, comp4]
    cases axStep (step4 q k).2.2 r with
    | none => rfl
    | some r' => exact ih _ _

theorem run6_out6 (ks : List Tok) : ∀ (q : Bool) (r : LS),
    run6 (out6 q ks) r = (comp6.eff (q, r) ks).bind (fun s => a6Step .fin s.2) := by
  induction ks with
  | nil => intro q r; simp [out6, run6, Comp.eff]
  | cons k ks ih =>
    intro q r
    simp only [out6, run6, Comp.eff, comp6]
    cases a6Step (step6 q k).2 r with
    | none => rfl
    | some r' => exact ih _ _

theorem run1_snoc (l : List A1) : ∀ r, run1 (l ++ [A1.no]) r = run1 l r := by
  induction l with
  | nil => intro r; rfl
  | cons a l ih => intro r; simp only [List.cons_append, run1]; cases a1Step a r <;> simp [ih]
theorem runR_snoc (l : List AR) : ∀ r, runR (l ++ [AR.no]) r = runR l r := by
  induction l with
  | nil => intro r; rfl
  | cons a l ih => intro r; simp only [List.cons_append, runR]; cases arStep a r <;> simp [ih]
theorem runX_snoc (l : List AX) : ∀ r, runX (l ++ [AX.no]) r = runX l r := by
  induction l with
  | nil => intro r; rfl
  | cons a l ih => intro r; simp only [List.cons_append, runX]; cases axStep a r <;> simp [ih]

/-- A list of no-op tokens has no effect. -/
theorem Comp.eff_nops {Qc Ac Res : Type} (c : Comp Qc Ac Res) (ks : List Tok)
    (h : ∀ k ∈ ks, c.Nop k) (s : Qc × Res) : c.eff s ks = some s := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [c.eff_nop_cons k (h k (List.mem_cons_self ..))]
    exact ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))

/-- Every token of `x` is an `xd` token. -/
theorem xtk_xd (x : List Bool) : ∀ (ph : XP) (h : Option Bool), ∀ k ∈ xtk ph h x, ∃ b o, k = Tok.xd b o := by
  induction x with
  | nil => intro ph h k hk; cases ph <;> cases h <;> simp [xtk] at hk
  | cons b x ih =>
    intro ph h k hk
    cases ph with
    | ones =>
      simp only [xtk, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨_, _, rfl⟩
      · exact ih _ _ k hk
    | body =>
      cases h with
      | none =>
        simp only [xtk, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact ⟨_, _, rfl⟩
        · exact ih _ _ k hk
      | some b0 =>
        simp only [xtk, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact ⟨_, _, rfl⟩
        · exact ih _ _ k hk
    | done =>
      simp only [xtk, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨_, _, rfl⟩
      · exact ih _ _ k hk

/-- If `xd` tokens without a symbol are no-ops and the bit of the others is ignored, the effect
of the tokens of `x` is the effect of its decoded symbols. -/
theorem Comp.eff_xtk {Qc Ac Res : Type} (c : Comp Qc Ac Res) (h0 : ∀ b, c.Nop (.xd b none))
    (hb : ∀ b y q, c.step q (.xd b (some y)) = c.step q (.xd false (some y)))
    (x : List Bool) : ∀ (ph : XP) (hh : Option Bool) (s : Qc × Res),
      c.eff s (xtk ph hh x) = c.effX s (xsy ph hh x) := by
  induction x with
  | nil => intro ph hh s; cases ph <;> cases hh <;> rfl
  | cons b x ih =>
    intro ph hh s
    cases ph with
    | ones => simp only [xtk, xsy]; rw [c.eff_nop_cons _ (h0 b), ih]
    | body =>
      cases hh with
      | none => simp only [xtk, xsy]; rw [c.eff_nop_cons _ (h0 b), ih]
      | some b0 =>
        simp only [xtk, xsy, Comp.effX, List.map_cons, Comp.eff]
        rw [hb]
        cases c.act (c.step s.1 (Tok.xd false (some (dec2 b0 b)))).2 s.2 with
        | none => rfl
        | some r' => simp only [Option.bind_some]; rw [ih]; rfl
    | done =>
      simp only [xtk, xsy]
      rw [c.eff_nop_cons _ (h0 b), ih]
      cases x <;> cases hh <;> simp [xsy, Comp.effX, Comp.eff]

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_23
end SP107

/-! Assembly, part 2: what the clock ticks and the bits of `x` do to each component. -/

namespace SP107

private theorem wm__gh_jkivilin_6093df1e_23 : True := trivial

theorem Comp.effX_cons {Qc Ac Res : Type} (c : Comp Qc Ac Res) (s : Qc × Res) (y : Sy)
    (ys : List Sy) : c.effX s (y :: ys) =
      (c.act (c.step s.1 (.xd false (some y))).2 s.2).bind
        (fun r' => c.effX ((c.step s.1 (.xd false (some y))).1, r') ys) := rfl

/-! ### Component 1 -/

theorem nop1_tt : comp1.Nop .tt := fun _ _ => ⟨rfl, rfl⟩
theorem nop1_xn (b : Bool) : comp1.Nop (.xd b none) := fun _ _ => ⟨rfl, rfl⟩
theorem nop1_wn : comp1.Nop (.wd none) := fun _ _ => ⟨rfl, rfl⟩
theorem bit1 (b : Bool) (y : Sy) (q : Q1) :
    comp1.step q (.xd b (some y)) = comp1.step q (.xd false (some y)) := rfl

theorem c1_hdr (r : List Sy × List Sy) : ∀ n, comp1.effX (.hdr, r) (tks n) = some (.hdr, r) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [tks_succ, Comp.effX_cons]; exact ih

theorem c1_ld : ∀ (l : List Sy), (∀ y ∈ l, y = Sy.t ∨ y = Sy.f ∨ y = Sy.s) → ∀ (A B : List Sy),
    comp1.effX (.lod, (A, B)) l = some (.lod, (A, l.reverse ++ B)) := by
  intro l
  induction l with
  | nil => intro _ A B; rfl
  | cons y l ih =>
    intro h A B
    have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [Comp.effX_cons]
    rcases h y (List.mem_cons_self ..) with rfl | rfl | rfl
    · change comp1.effX (.lod, (A, Sy.t :: B)) l = _; rw [ih']; simp
    · change comp1.effX (.lod, (A, Sy.f :: B)) l = _; rw [ih']; simp
    · change comp1.effX (.lod, (A, Sy.s :: B)) l = _; rw [ih']; simp

theorem dstr_tfs (Δ : List NI) : ∀ y ∈ dstr Δ, y = Sy.t ∨ y = Sy.f ∨ y = Sy.s := by
  intro y hy
  simp only [dstr, List.mem_flatMap] at hy
  obtain ⟨it, -, hy⟩ := hy
  rw [istr_eq, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · rcases tf_ibody it y hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr rfl)

/-- Loading the description puts the item strings on `A`. -/
theorem c1_desc (K : ℕ) (Δ : List NI) :
    comp1.effX (.hdr, ([], [])) (descStr K Δ) = some (.idx, (dstr Δ, [])) := by
  rw [descStr, Comp.effX_append, c1_hdr]
  simp only [Option.bind_some]
  rw [Comp.effX_cons]
  change comp1.effX (.lod, ([], [])) (dstr Δ ++ [Sy.e]) = _
  rw [Comp.effX_append, c1_ld _ (dstr_tfs Δ)]
  simp only [Option.bind_some]
  rw [Comp.effX_cons]
  simp [comp1, step1, a1Step, Comp.effX, Comp.eff]

/-! ### Components 2 and 3 -/

theorem nop2 (k : Tok) (h : ∀ y, k ≠ .wd (some y)) : comp2.Nop k := by
  intro q r
  cases k with
  | tt => exact ⟨rfl, rfl⟩
  | xd b o => exact ⟨rfl, rfl⟩
  | wd o =>
    cases o with
    | none => exact ⟨rfl, rfl⟩
    | some y => exact absurd rfl (h y)

theorem nop3 (k : Tok) (h : ∀ y, k ≠ .wd (some y)) : comp3.Nop k := by
  intro q r
  cases k with
  | tt => exact ⟨rfl, rfl⟩
  | xd b o => exact ⟨rfl, rfl⟩
  | wd o =>
    cases o with
    | none => exact ⟨rfl, rfl⟩
    | some y => exact absurd rfl (h y)

/-! ### Component 4 -/

theorem nop4t_x (b : Bool) (o : Option Sy) : comp4t.Nop (.xd b o) := fun _ _ => ⟨rfl, rfl⟩
theorem nop4t_wn : comp4t.Nop (.wd none) := fun _ _ => ⟨rfl, rfl⟩
theorem nop4x_tt : comp4x.Nop .tt := fun _ _ => ⟨rfl, rfl⟩
theorem nop4x_wn : comp4x.Nop (.wd none) := fun _ _ => ⟨rfl, rfl⟩

theorem c4t_tt (q : Q4) : ∀ (T : ℕ) (R : List RS),
    comp4t.eff (q, R) (List.replicate T Tok.tt) = some (q, rtk T ++ R) := by
  intro T
  induction T with
  | zero => intro R; rfl
  | succ T ih =>
    intro R
    rw [List.replicate_succ]
    change comp4t.eff (q, RS.tk :: R) (List.replicate T Tok.tt) = _
    rw [ih]
    simp [rtk, List.replicate_succ']

theorem bxs_append (l₁ l₂ : List Bool) : bxs (l₁ ++ l₂) = bxs l₁ ++ bxs l₂ := by
  simp [bxs]

theorem axStep_qb (b : Bool) (R : List RS) : axStep (.qb b) R = some (blk b ++ R) := by
  cases b <;> rfl

theorem c4x_x (q : Q4) (x : List Bool) : ∀ (ph : XP) (h : Option Bool) (R : List RS),
    comp4x.eff (q, R) (xtk ph h x) = some (q, bxs x.reverse ++ R) := by
  induction x with
  | nil => intro ph h R; cases ph <;> cases h <;> rfl
  | cons b x ih =>
    intro ph h R
    have key : ∀ (o : Option Sy) (ks : List Tok),
        comp4x.eff (q, R) (Tok.xd b o :: ks) = comp4x.eff (q, blk b ++ R) ks := by
      intro o ks
      change (axStep (.qb b) R).bind _ = _
      rw [axStep_qb]; rfl
    have fin : bxs x.reverse ++ (blk b ++ R) = bxs (b :: x).reverse ++ R := by
      rw [List.reverse_cons, bxs_append]; simp [bxs]
    cases ph with
    | ones => simp only [xtk]; rw [key, ih, fin]
    | body =>
      cases h with
      | none => simp only [xtk]; rw [key, ih, fin]
      | some b0 => simp only [xtk]; rw [key, ih, fin]
    | done => simp only [xtk]; rw [key, ih, fin]

/-! ### Component 6 -/

theorem nop6_tt : comp6.Nop .tt := fun _ _ => ⟨rfl, rfl⟩
theorem nop6_xn (b : Bool) : comp6.Nop (.xd b none) := fun _ _ => ⟨rfl, rfl⟩
theorem nop6_wn : comp6.Nop (.wd none) := fun _ _ => ⟨rfl, rfl⟩
theorem bit6 (b : Bool) (y : Sy) (q : Bool) :
    comp6.step q (.xd b (some y)) = comp6.step q (.xd false (some y)) := rfl

theorem c6_hdr (W2 W1 : List Sy) : ∀ (n C : ℕ),
    comp6.effX (true, ⟨W2, C, W1⟩) (tks n) = some (true, ⟨W2, C + n, W1⟩) := by
  intro n
  induction n with
  | zero => intro C; rfl
  | succ n ih =>
    intro C
    rw [tks_succ, Comp.effX_cons]
    change comp6.effX (true, ⟨W2, C + 1, W1⟩) (tks n) = _
    rw [ih]
    congr 3; omega

theorem c6_rest (L : LS) : ∀ l : List Sy, comp6.effX (false, L) l = some (false, L) := by
  intro l
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [Comp.effX_cons]
    cases y <;> exact ih

/-- Reading the description sets the pass counter to the stack count. -/
theorem c6_desc (K : ℕ) (Δ : List NI) :
    comp6.effX (true, ⟨[], 0, []⟩) (descStr K Δ) = some (false, ⟨[], K, []⟩) := by
  rw [descStr, Comp.effX_append, c6_hdr]
  simp only [Option.bind_some, Nat.zero_add]
  rw [Comp.effX_cons]
  exact c6_rest _ _

/-- Reading the witness loads it. -/
theorem c6_w (h : Bool) (C : ℕ) (W1 : List Sy) : ∀ (w W2 : List Sy),
    comp6.effW (h, ⟨W2, C, W1⟩) w = some (h, ⟨w.reverse ++ W2, C, W1⟩) := by
  intro w
  induction w with
  | nil => intro W2; rfl
  | cons y w ih =>
    intro W2
    rw [Comp.effW_cons]
    change comp6.effW (h, ⟨y :: W2, C, W1⟩) w = _
    rw [ih]
    simp

end SP107

/-! Assembly, part 3: the checker as six conditions on the decoded witness. -/

namespace SP107

theorem ims0_AB : ims0.AB = ([], []) := rfl

/-- The checker accepts exactly when every component accepts the decoded witness. -/
theorem V_eq (K : ℕ) (Δ : List NI) (tt x u : List Bool)
    (hx : xsy .ones none x = descStr K Δ) :
    V tt x u = true ↔
      (comp1.effW (.idx, (dstr Δ, [])) (wsy false none u)).isSome ∧
      (comp2.effW (⟨0, true⟩, []) (wsy false none u)).isSome ∧
      (comp3.effW (0, []) (wsy false none u)).isSome ∧
      ((comp4t.effW (⟨0, 0, .p0⟩, rtk tt.length) (wsy false none u)).bind
        (fun s => arStep (if s.1.ph = .done then .no else .fl) s.2)).isSome ∧
      (comp4x.effW (⟨0, 0, .p0⟩, bxs x.reverse) (wsy false none u)).isSome ∧
      (passes K (wsy false none u)).isSome := by
  unfold V stream
  rw [imRun_isSome, stream_a1, stream_a2, stream_a3, stream_a4, stream_a5, stream_a6,
    run1_snoc, runR_snoc, runR_snoc, runX_snoc, run1_out1, runR_out2, runR_out3, runR_out4t,
    runX_out4x, run6_out6, toks_record]
  have xn : ∀ k ∈ xtk .ones none x, ∀ y, k ≠ Tok.wd (some y) := by
    intro k hk y
    obtain ⟨b, o, rfl⟩ := xtk_xd x _ _ k hk
    simp
  have tn : ∀ k ∈ List.replicate tt.length Tok.tt, ∀ y, k ≠ Tok.wd (some y) := by
    intro k hk y
    rw [List.eq_of_mem_replicate hk]; simp
  -- component 1
  have e1 : comp1.eff (q0.q1, ims0.AB)
      (List.replicate tt.length Tok.tt ++ (xtk .ones none x ++ wtk false none u)) =
      comp1.effW (.idx, (dstr Δ, [])) (wsy false none u) := by
    rw [Comp.eff_append, comp1.eff_nops _ (fun k hk => by
      rw [List.eq_of_mem_replicate hk]; exact nop1_tt)]
    simp only [Option.bind_some]
    rw [Comp.eff_append, comp1.eff_xtk nop1_xn bit1, hx]
    change (comp1.effX (.hdr, ([], [])) (descStr K Δ)).bind _ = _
    rw [c1_desc]
    simp only [Option.bind_some]
    exact comp1.eff_wtk nop1_wn u false none _
  -- component 2
  have e2 : comp2.eff (q0.q2, ims0.R2)
      (List.replicate tt.length Tok.tt ++ (xtk .ones none x ++ wtk false none u)) =
      comp2.effW (⟨0, true⟩, []) (wsy false none u) := by
    rw [Comp.eff_append, comp2.eff_nops _ (fun k hk => nop2 k (tn k hk))]
    simp only [Option.bind_some]
    rw [Comp.eff_append, comp2.eff_nops _ (fun k hk => nop2 k (xn k hk))]
    simp only [Option.bind_some]
    exact comp2.eff_wtk (nop2 _ (by simp)) u false none _
  -- component 3
  have e3 : comp3.eff (q0.q3, ims0.R3)
      (List.replicate tt.length Tok.tt ++ (xtk .ones none x ++ wtk false none u)) =
      comp3.effW (0, []) (wsy false none u) := by
    rw [Comp.eff_append, comp3.eff_nops _ (fun k hk => nop3 k (tn k hk))]
    simp only [Option.bind_some]
    rw [Comp.eff_append, comp3.eff_nops _ (fun k hk => nop3 k (xn k hk))]
    simp only [Option.bind_some]
    exact comp3.eff_wtk (nop3 _ (by simp)) u false none _
  -- component 4, clock stack
  have e4 : comp4t.eff (q0.q4, ims0.Rt)
      (List.replicate tt.length Tok.tt ++ (xtk .ones none x ++ wtk false none u)) =
      comp4t.effW (⟨0, 0, .p0⟩, rtk tt.length) (wsy false none u) := by
    rw [Comp.eff_append]
    change (comp4t.eff (⟨0, 0, .p0⟩, []) _).bind _ = _
    rw [c4t_tt]
    simp only [Option.bind_some, List.append_nil]
    rw [Comp.eff_append, comp4t.eff_nops _ (fun k hk => by
      obtain ⟨b, o, rfl⟩ := xtk_xd x _ _ k hk; exact nop4t_x b o)]
    simp only [Option.bind_some]
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_24
    exact comp4t.eff_wtk nop4t_wn u false none _
  -- component 4, bit stack
  have e5 : comp4x.eff (q0.q4, ims0.Rx)
      (List.replicate tt.length Tok.tt ++ (xtk .ones none x ++ wtk false none u)) =
      comp4x.effW (⟨0, 0, .p0⟩, bxs x.reverse) (wsy false none u) := by
    rw [Comp.eff_append, comp4x.eff_nops _ (fun k hk => by
      rw [List.eq_of_mem_replicate hk]; exact nop4x_tt)]
    simp only [Option.bind_some]
    rw [Comp.eff_append]
    change (comp4x.eff (⟨0, 0, .p0⟩, []) _).bind _ = _
    rw [c4x_x]
    simp only [Option.bind_some, List.append_nil]
    exact comp4x.eff_wtk nop4x_wn u false none _
  -- component 6
  have e6 : (comp6.eff (q0.q6, ims0.L)
      (List.replicate tt.length Tok.tt ++ (xtk .ones none x ++ wtk false none u))).bind
        (fun s => a6Step .fin s.2) = (passes K (wsy false none u)).map (fun W => ⟨[], 0, W⟩) := by
    rw [Comp.eff_append, comp6.eff_nops _ (fun k hk => by
      rw [List.eq_of_mem_replicate hk]; exact nop6_tt)]
    simp only [Option.bind_some]
    rw [Comp.eff_append, comp6.eff_xtk nop6_xn bit6, hx]
    change ((comp6.effX (true, ⟨[], 0, []⟩) (descStr K Δ)).bind _).bind _ = _
    rw [c6_desc]
    simp only [Option.bind_some]
    rw [comp6.eff_wtk nop6_wn u false none _, c6_w]
    simp only [Option.bind_some, a6Step, List.append_nil, List.reverse_reverse]
    cases passes K (wsy false none u) <;> rfl
  rw [e1, e2, e3, e4, e5, e6]
  simp

end SP107

/-! Assembly, part 4: the checker accepts exactly the valid numeric transcripts. -/

namespace SP107

private theorem wm__gh_jkivilin_6093df1e_24 : True := trivial

theorem wsy_true (h : Option Bool) (l : List Bool) : wsy true h l = [] := by
  cases l <;> rfl

/-- The decoded witness has at most one end mark, and it is last. -/
theorem wsy_e (u : List Bool) : ∀ (hh : Option Bool),
    Sy.e ∉ wsy false hh u ∨ ∃ w0, wsy false hh u = w0 ++ [Sy.e] ∧ Sy.e ∉ w0 := by
  induction u with
  | nil => intro hh; left; cases hh <;> simp [wsy]
  | cons b u ih =>
    intro hh
    cases hh with
    | none => simp only [wsy]; exact ih _
    | some b0 =>
      simp only [wsy]
      by_cases he : dec2 b0 b = Sy.e
      · right
        refine ⟨[], ?_, by simp⟩
        rw [he]; simp [wsy_true]
      · have hd : decide (dec2 b0 b = Sy.e) = false := by simp [he]
        rw [hd]
        rcases ih none with h | ⟨w0, h1, h2⟩
        · left; simp [h, Ne.symm he]
        · right
          exact ⟨dec2 b0 b :: w0, by rw [h1]; rfl, by simp [h2, Ne.symm he]⟩

theorem tagT_ne_done (ph : Ph) (n : ℕ) (h : ph ≠ .done) : (tagT ph n).1 ≠ .done := by
  rcases Nat.lt_or_ge n 8 with h8 | h8
  · interval_cases n <;> cases ph <;> first | exact absurd rfl h | decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
    rw [tagT_big]; exact h

theorem step4_ph (q : Q4) (y : Sy) (hy : y ≠ Sy.e) (h : q.ph ≠ .done) :
    (step4 q (.wd (some y))).1.ph ≠ .done := by
  cases y with
  | t => simp only [step4]; split <;> exact h
  | f =>
    simp only [step4]
    split
    · exact tagT_ne_done _ _ h
    · exact h
  | s => exact h
  | e => exact absurd rfl hy
  | x => exact h

/-- Without an end mark the shape automaton never reaches `done`. -/
theorem c4t_no_e : ∀ (w : List Sy) (q : Q4) (R : List RS) (s' : Q4 × List RS), Sy.e ∉ w →
    q.ph ≠ .done → comp4t.effW (q, R) w = some s' → s'.1.ph ≠ .done := by
  intro w
  induction w with
  | nil => intro q R s' _ hq h; cases h; exact hq
  | cons y w ih =>
    intro q R s' he hq h
    rw [c4_cons] at h
    cases h1 : arStep (Prod.fst (step4 q (.wd (some y))).2) R with
    | none => rw [h1] at h; simp at h
    | some R' =>
      rw [h1] at h
      exact ih _ R' s' (fun hm => he (List.mem_cons_of_mem _ hm))
        (step4_ph q y (fun e => he (e ▸ List.mem_cons_self ..)) hq) h

/-- The phase after a list of tags. -/
def phEnd : Ph → List ℕ → Ph
  | ph, [] => ph
  | ph, n :: ns => phEnd (tagT ph n).1 ns

theorem tagRun_ph {Ac : Type} (π : AR × AX → Ac) (act : Ac → List RS → Option (List RS)) :
    ∀ (tags : List ℕ) (ph : Ph) (R : List RS) (s : Ph × List RS),
      tagRun π act ph tags R = some s → s.1 = phEnd ph tags := by
  intro tags
  induction tags with
  | nil => intro ph R s h; cases h; rfl
  | cons n ns ih =>
    intro ph R s h
    simp only [tagRun] at h
    cases h1 : act (π (tagT ph n).2) R with
    | none => rw [h1] at h; simp at h
    | some R' => rw [h1] at h; exact ih _ _ _ h

/-- Well-formed item lists: tags and ops in range. -/
def WF (Δ : List NI) : Prop := ∀ it ∈ Δ, it.tg ≤ 8 ∧ it.op ≤ 3

/-- The numeric acceptance condition on the list of items of a transcript. -/
def NAcc (K T : ℕ) (x : List Bool) (N : List NI) : Prop :=
  Chn N ∧ Bud 0 N ∧ Both .p0 (N.map NI.tg) (rtk T) (bxs x.reverse) ∧
    ∀ j < K, repN (N.filter (fun it => it.k = j)) [] = some []

theorem c4t_e (ph : Ph) (R : List RS) :
    comp4t.effW (⟨0, 0, ph⟩, R) [Sy.e] =
      if ph = .p6 then some (⟨0, 0, .done⟩, R) else none := by
  rw [c4_cons]
  by_cases h : ph = .p6
  · subst h; rfl
  · rw [ifn h]
    simp [step4, h, arStep]

theorem c4x_e (ph : Ph) (R : List RS) : (comp4x.effW (⟨0, 0, ph⟩, R) [Sy.e]).isSome := by
  rw [c4_cons]
  by_cases h : ph = .p6
  · subst h; rfl
  · simp [step4, h, axStep, Comp.effW_nil]

/-- The shape conditions on a transcript, in terms of the abstract tag run. -/
theorem shape_iff (E : List (ℕ × NI)) (hE : ∀ p ∈ E, p.2.tg ≤ 8) (T : ℕ) (xr : List Bool) :
    ((comp4t.effW (⟨0, 0, .p0⟩, rtk T) (ents E ++ [Sy.e])).bind
        (fun s => arStep (if s.1.ph = .done then .no else .fl) s.2)).isSome ∧
      (comp4x.effW (⟨0, 0, .p0⟩, bxs xr) (ents E ++ [Sy.e])).isSome ↔
    Both .p0 (E.map (fun p => p.2.tg)) (rtk T) (bxs xr) := by
  rw [Comp.effW_append, Comp.effW_append,
    c4_ents Prod.fst arStep (fun _ => rfl) E _ _ hE,
    c4_ents Prod.snd axStep (fun _ => rfl) E _ _ hE]
  unfold Both runT runXx
  cases h1 : tagRun Prod.fst arStep .p0 (E.map (fun p => p.2.tg)) (rtk T) with
  | none => simp
  | some s1 =>
    obtain ⟨ph1, R1⟩ := s1
    have hp1 := tagRun_ph _ _ _ _ _ _ h1
    cases h2 : tagRun Prod.snd axStep .p0 (E.map (fun p => p.2.tg)) (bxs xr) with
    | none => simp
    | some s2 =>
      obtain ⟨ph2, R2⟩ := s2
      have hp2 := tagRun_ph _ _ _ _ _ _ h2
      simp only at hp1 hp2
      simp only [Option.map_some, Option.bind_some]
      rw [c4t_e]
      have hx := c4x_e ph2 R2
      by_cases h6 : ph1 = .p6
      · have h6' : ph2 = .p6 := by rw [hp2, ← hp1]; exact h6
        subst h6; subst h6'
        simp [arStep, hx]
      · simp [h6]

end SP107

namespace SP107

theorem getD_mem (Δ : List NI) (i : ℕ) (h : i < Δ.length) : Δ.getD i default ∈ Δ := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- The six conditions on a well-formed witness are the numeric acceptance condition. -/
theorem V_core (K : ℕ) (Δ : List NI) (hΔ : WF Δ) (T : ℕ) (x : List Bool) (idxs : List ℕ)
    (hi : ∀ i ∈ idxs, i < Δ.length) :
    ((comp1.effW (.idx, (dstr Δ, [])) (idxs.flatMap (entry Δ) ++ [Sy.e])).isSome ∧
      (comp2.effW (⟨0, true⟩, []) (idxs.flatMap (entry Δ) ++ [Sy.e])).isSome ∧
      (comp3.effW (0, []) (idxs.flatMap (entry Δ) ++ [Sy.e])).isSome ∧
      ((comp4t.effW (⟨0, 0, .p0⟩, rtk T) (idxs.flatMap (entry Δ) ++ [Sy.e])).bind
        (fun s => arStep (if s.1.ph = .done then .no else .fl) s.2)).isSome ∧
      (comp4x.effW (⟨0, 0, .p0⟩, bxs x.reverse) (idxs.flatMap (entry Δ) ++ [Sy.e])).isSome ∧
      (passes K (idxs.flatMap (entry Δ) ++ [Sy.e])).isSome) ↔
    NAcc K T x (idxs.map (fun i => Δ.getD i default)) := by
  let E : List (ℕ × NI) := idxs.map (fun i => (i, Δ.getD i default))
  have hents : ents E = idxs.flatMap (entry Δ) := by
    simp only [E, ents, List.flatMap_map]
    rfl
  have hsnd : E.map Prod.snd = idxs.map (fun i => Δ.getD i default) := by simp [E]
  have htg : E.map (fun p => p.2.tg) = (idxs.map (fun i => Δ.getD i default)).map NI.tg := by
    simp [E]
  have hE : ∀ p ∈ E, p.2.tg ≤ 8 ∧ p.2.op ≤ 3 := by
    intro p hp
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hp
    exact hΔ _ (getD_mem Δ i (hi i hi'))
  have h1 : (comp1.effW (.idx, (dstr Δ, [])) (idxs.flatMap (entry Δ) ++ [Sy.e])).isSome := by
    have := fetch_wit Δ idxs hi
    rw [witStr] at this
    rw [this]; rfl
  rw [← hents, chain_comp_iff, show ([] : List RS) = rtk 0 from rfl, budget_iff,
    ← and_assoc (a := Option.isSome _) (b := Option.isSome _) (c := Option.isSome (passes _ _)),
    shape_iff E (fun p hp => (hE p hp).1), loader_iff E K (fun p hp => (hE p hp).2), hsnd, htg]
  rw [hents] at *
  unfold NAcc
  constructor
  · rintro ⟨-, h2, h3, h4, h5⟩; exact ⟨h2, h3, h4, h5⟩
  · rintro ⟨h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-- **The checker accepts exactly the valid numeric transcripts.** -/
theorem V_iff (K : ℕ) (Δ : List NI) (hΔ : WF Δ) (tt x u : List Bool)
    (hx : xsy .ones none x = descStr K Δ) :
    V tt x u = true ↔
      ∃ idxs : List ℕ, wsy false none u = witStr Δ idxs ∧ (∀ i ∈ idxs, i < Δ.length) ∧
        NAcc K tt.length x (idxs.map (fun i => Δ.getD i default)) := by
  rw [V_eq K Δ tt x u hx]
  constructor
  · intro h
    have h4 := h.2.2.2.1
    have hw : ∃ w0, wsy false none u = w0 ++ [Sy.e] := by
      rcases wsy_e u none with hne | ⟨w0, h1, -⟩
      · exfalso
        cases h5 : comp4t.effW (⟨0, 0, .p0⟩, rtk tt.length) (wsy false none u) with
        | none => rw [h5] at h4; simp at h4
        | some s' =>
          rw [h5] at h4
          have := c4t_no_e _ _ _ s' hne (by decide) h5
          simp [this, arStep] at h4
      · exact ⟨w0, h1⟩
    obtain ⟨w0, hw0⟩ := hw
    rw [hw0] at h
    have h1 := h.1
    cases h6 : comp1.effW (.idx, (dstr Δ, [])) (w0 ++ [Sy.e]) with
    | none => rw [h6] at h1; simp at h1
    | some s' =>
      obtain ⟨idxs, hi, hidx⟩ := fetch_sound w0.length w0 [] Δ .idx s' le_rfl
        (Or.inl ⟨rfl, rfl⟩) (by simpa [dstr] using h6)
      simp only [tks, List.length_nil, List.replicate_zero, List.nil_append] at hidx hi
      refine ⟨idxs, by rw [hw0, hidx, witStr], hi, ?_⟩
      rw [hidx] at h
      exact (V_core K Δ hΔ tt.length x idxs hi).mp h
  · rintro ⟨idxs, hw, hi, hacc⟩
    rw [hw, witStr]
    exact (V_core K Δ hΔ tt.length x idxs hi).mpr hacc

end SP107

/-! Numbering the states, stacks and symbols of a machine; its numeric item list. -/

namespace SP107
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_25
open Turing

section
attribute [local instance] Classical.propDecidable

variable (tm : FinTM2)

/-- The stacks, in a fixed order. -/
noncomputable def ksOf : List tm.K := (@Finset.univ tm.K tm.kFin).toList
noncomputable def numK (k : tm.K) : ℕ := (ksOf tm).idxOf k

private theorem wm__gh_jkivilin_6093df1e_25 : True := trivial

theorem mem_ksOf (k : tm.K) : k ∈ ksOf tm :=
  (@Finset.mem_toList _ _ _).mpr (@Finset.mem_univ tm.K tm.kFin k)

theorem numK_lt (k : tm.K) : numK tm k < (ksOf tm).length := List.idxOf_lt_length_of_mem (mem_ksOf tm k)

theorem numK_inj {k k' : tm.K} (h : numK tm k = numK tm k') : k = k' :=
  (List.idxOf_inj (mem_ksOf tm k)).mp h

/-- The symbols of stack `k` that can occur, in a fixed order. -/
noncomputable def gsOf (k : tm.K) : List (tm.Γ k) := symsAt k (syOf tm)
noncomputable def numG (k : tm.K) (g : tm.Γ k) : ℕ := (gsOf tm k).idxOf g

theorem numG_inj {k : tm.K} {g g' : tm.Γ k} (hg : g ∈ gsOf tm k) (h : numG tm k g = numG tm k g') :
    g = g' := (List.idxOf_inj hg).mp h

def startMS : MS tm.Γ tm.Λ tm.σ := .run (tm.m tm.main) tm.initialState
def finalMS : MS tm.Γ tm.Λ tm.σ := .halted tm.initialState

/-- All micro-states that occur. -/
noncomputable def msOf : List (MS tm.Γ tm.Λ tm.σ) :=
  startMS tm :: finalMS tm :: (deltaOf tm).flatMap (fun i => [i.src, i.tgt])
noncomputable def numQ (m : MS tm.Γ tm.Λ tm.σ) : ℕ := (msOf tm).idxOf m

theorem numQ_inj {m m' : MS tm.Γ tm.Λ tm.σ} (hm : m ∈ msOf tm) (h : numQ tm m = numQ tm m') :
    m = m' := (List.idxOf_inj hm).mp h

theorem src_mem_msOf {i : It tm.Γ tm.Λ tm.σ} (h : i ∈ deltaOf tm) : i.src ∈ msOf tm :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, h, by simp⟩))
theorem tgt_mem_msOf {i : It tm.Γ tm.Λ tm.σ} (h : i ∈ deltaOf tm) : i.tgt ∈ msOf tm :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, h, by simp⟩))
theorem start_mem_msOf : startMS tm ∈ msOf tm := List.mem_cons_self ..
theorem final_mem_msOf : finalMS tm ∈ msOf tm := List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- Stack number, op and symbol number of an event. -/
noncomputable def evN : Ev tm.Γ → ℕ × ℕ × ℕ
  | .push k g => (numK tm k, 1, numG tm k g)
  | .pop k g => (numK tm k, 2, numG tm k g)
  | .popE k => (numK tm k, 3, 0)
  | .nop => (0, 0, 0)

/-- The numeric item of a transition instance. -/
noncomputable def nItem (i : It tm.Γ tm.Λ tm.σ) : NI :=
  ⟨if i.tgt = finalMS tm then 5 else 0, numQ tm i.src, (evN tm i.ev).1, (evN tm i.ev).2.1,
    (evN tm i.ev).2.2, if i.bd then 1 else 0, 0, numQ tm i.tgt⟩

end

/-- Tag of an initial push of a pair symbol. -/
def initTag : Bool ⊕ Bool → ℕ
  | .inl false => 1
  | .inl true => 2
  | .inr false => 3
  | .inr true => 4

section
attribute [local instance] Classical.propDecidable
variable (c : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ)

noncomputable def bonusI : NI := ⟨7, numQ c.tm (startMS c.tm), 0, 0, 0, 0, a, numQ c.tm (startMS c.tm)⟩
noncomputable def initI (s : Bool ⊕ Bool) : NI :=
  ⟨initTag s, numQ c.tm (startMS c.tm), numK c.tm c.tm.k₀, 1,
    numG c.tm c.tm.k₀ (c.inputAlphabet.invFun s), 0, a, numQ c.tm (startMS c.tm)⟩
noncomputable def cleanI : NI :=
  ⟨6, numQ c.tm (finalMS c.tm), numK c.tm c.tm.k₁, 2,
    numG c.tm c.tm.k₁ (c.outputAlphabet.invFun true), 0, 0, numQ c.tm (finalMS c.tm)⟩

/-- The numeric item list of the machine: six special items, then its transition instances. -/
noncomputable def deltaN : List NI :=
  [bonusI c a, initI c a (.inl false), initI c a (.inl true), initI c a (.inr false),
    initI c a (.inr true), cleanI c] ++ (deltaOf c.tm).map (nItem c.tm)

theorem evN_op_le (e : Ev c.tm.Γ) : (evN c.tm e).2.1 ≤ 3 := by
  cases e <;> simp [evN]

theorem wf_deltaN : WF (deltaN c a) := by
  intro it hit
  simp only [deltaN, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, -, rfl⟩
  · simp [bonusI]
  · simp [initI, initTag]
  · simp [initI, initTag]
  · simp [initI, initTag]
  · simp [initI, initTag]
  · simp [cleanI]
  · refine ⟨?_, evN_op_le c _⟩
    simp only [nItem]; split <;> omega

end
end SP107

/-! Replaying real events on a stack and replaying their numeric items agree. -/

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable
variable (tm : FinTM2)

/-- A numeric item carries the stack number, op and symbol number of an event. -/
def RelE (it : NI) (e : Ev tm.Γ) : Prop := (it.k, it.op, it.g) = evN tm e

/-- The symbol pushed by an event is among the numbered ones. -/
def EvOk : Ev tm.Γ → Prop
  | .push k g => g ∈ gsOf tm k
  | _ => True

theorem repN_cons_ne (it : NI) (L : List NI) (j : ℕ) (h : it.k ≠ j) :
    (it :: L).filter (fun i => i.k = j) = L.filter (fun i => i.k = j) := by
  rw [List.filter_cons_of_neg (by simpa using h)]

theorem repN_cons_eq (it : NI) (L : List NI) (j : ℕ) (h : it.k = j) :
    (it :: L).filter (fun i => i.k = j) = it :: L.filter (fun i => i.k = j) := by
  rw [List.filter_cons_of_pos (by simpa using h)]

theorem repN_op0 (it : NI) (L : List NI) (st : List ℕ) (h : it.op = 0) :
    repN (it :: L) st = repN L st := by simp [repN, h]
theorem repN_op1 (it : NI) (L : List NI) (st : List ℕ) (h : it.op = 1) :
    repN (it :: L) st = repN L (it.g :: st) := by simp [repN, h]
theorem repN_op2_cons (it : NI) (L : List NI) (hd : ℕ) (st : List ℕ) (h : it.op = 2) :
    repN (it :: L) (hd :: st) = if hd = it.g then repN L st else none := by simp [repN, h]
theorem repN_op2_nil (it : NI) (L : List NI) (h : it.op = 2) : repN (it :: L) [] = none := by
  simp [repN, h]
theorem repN_op3_nil (it : NI) (L : List NI) (h : it.op = 3) : repN (it :: L) [] = repN L [] := by
  simp [repN, h]
theorem repN_op3_cons (it : NI) (L : List NI) (hd : ℕ) (st : List ℕ) (h : it.op = 3) :
    repN (it :: L) (hd :: st) = none := by simp [repN, h]

/-- Real replay gives numeric replay. -/
theorem repN_of_repK (k : tm.K) : ∀ (Nl : List NI) (es : List (Ev tm.Γ)),
    List.Forall₂ (RelE tm) Nl es → ∀ (st st' : List (tm.Γ k)), RepK k es st st' →
    repN (Nl.filter (fun i => i.k = numK tm k)) (st.map (numG tm k)) =
      some (st'.map (numG tm k)) := by
  intro Nl es hf
  induction hf with
  | nil => intro st st' h; cases h; rfl
  | @cons it e Nl es hr _ ih =>
    intro st st' h
    obtain ⟨st1, h1, h2⟩ := repK_cons h
    have ih' := ih st1 st' h2
    cases e with
    | push k' g =>
      obtain ⟨hk, ho, hg⟩ : it.k = numK tm k' ∧ it.op = 1 ∧ it.g = numG tm k' g := by
        simpa [RelE, evN] using hr
      by_cases hkk : k' = k
      · subst hkk
        have : st1 = g :: st := by simpa [evK] using h1
        subst this
        rw [repN_cons_eq _ _ _ hk, repN_op1 _ _ _ ho, hg]
        exact ih'
      · have : st1 = st := by simpa [evK, hkk] using h1
        subst this
        rw [repN_cons_ne _ _ _ (by rw [hk]; exact fun e => hkk (numK_inj tm e))]
        exact ih'
    | pop k' g =>
      obtain ⟨hk, ho, hg⟩ : it.k = numK tm k' ∧ it.op = 2 ∧ it.g = numG tm k' g := by
        simpa [RelE, evN] using hr
      by_cases hkk : k' = k
      · subst hkk
        have : st = g :: st1 := by simpa [evK] using h1
        subst this
        rw [repN_cons_eq _ _ _ hk, List.map_cons, repN_op2_cons _ _ _ _ ho, hg, ifp rfl]
        exact ih'
      · have : st1 = st := by simpa [evK, hkk] using h1
        subst this
        rw [repN_cons_ne _ _ _ (by rw [hk]; exact fun e => hkk (numK_inj tm e))]
        exact ih'
    | popE k' =>
      obtain ⟨hk, ho, -⟩ : it.k = numK tm k' ∧ it.op = 3 ∧ it.g = 0 := by
        simpa [RelE, evN] using hr
      by_cases hkk : k' = k
      · subst hkk
        obtain ⟨rfl, rfl⟩ : st = [] ∧ st1 = [] := by simpa [evK] using h1
        rw [repN_cons_eq _ _ _ hk, List.map_nil, repN_op3_nil _ _ ho]
        exact ih'
      · have : st1 = st := by simpa [evK, hkk] using h1
        subst this
        rw [repN_cons_ne _ _ _ (by rw [hk]; exact fun e => hkk (numK_inj tm e))]
        exact ih'
    | nop =>
      obtain ⟨hk, ho, -⟩ : it.k = 0 ∧ it.op = 0 ∧ it.g = 0 := by
        simpa [RelE, evN] using hr
      have : st1 = st := by simpa [evK] using h1
      subst this
      by_cases h0 : it.k = numK tm k
      · rw [repN_cons_eq _ _ _ h0, repN_op0 _ _ _ ho]; exact ih'
      · rw [repN_cons_ne _ _ _ h0]; exact ih'

/-- Numeric replay gives real replay, when all symbols are numbered. -/
theorem repK_of_repN (k : tm.K) : ∀ (Nl : List NI) (es : List (Ev tm.Γ)),
    List.Forall₂ (RelE tm) Nl es → (∀ e ∈ es, EvOk tm e) →
    ∀ (st : List (tm.Γ k)) (r : List ℕ), (∀ g ∈ st, g ∈ gsOf tm k) →
    repN (Nl.filter (fun i => i.k = numK tm k)) (st.map (numG tm k)) = some r →
    ∃ st', RepK k es st st' ∧ r = st'.map (numG tm k) := by
  intro Nl es hf
  induction hf with
  | nil => intro _ st r _ h; exact ⟨st, RepK.nil _, by simpa [repN] using h.symm⟩
  | @cons it e Nl es hr _ ih =>
    intro hok st r hst h
    have ih' := ih (fun e he => hok e (List.mem_cons_of_mem _ he))
    have hok0 := hok e (List.mem_cons_self ..)
    cases e with
    | push k' g =>
      obtain ⟨hk, ho, hg⟩ : it.k = numK tm k' ∧ it.op = 1 ∧ it.g = numG tm k' g := by
        simpa [RelE, evN] using hr
      by_cases hkk : k' = k
      · subst hkk
        rw [repN_cons_eq _ _ _ hk, repN_op1 _ _ _ ho, hg] at h
        obtain ⟨st', h1, h2⟩ := ih' (g :: st) r (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hok0
          · exact hst x hx) h
        exact ⟨st', RepK.cons (by simp [evK]) h1, h2⟩
      · rw [repN_cons_ne _ _ _ (by rw [hk]; exact fun e => hkk (numK_inj tm e))] at h
        obtain ⟨st', h1, h2⟩ := ih' st r hst h
        exact ⟨st', RepK.cons (by simp [evK, hkk]) h1, h2⟩
    | pop k' g =>
      obtain ⟨hk, ho, hg⟩ : it.k = numK tm k' ∧ it.op = 2 ∧ it.g = numG tm k' g := by
        simpa [RelE, evN] using hr
      by_cases hkk : k' = k
      · subst hkk
        rw [repN_cons_eq _ _ _ hk] at h
        cases st with
        | nil => rw [List.map_nil, repN_op2_nil _ _ ho] at h; cases h
        | cons g' st1 =>
          rw [List.map_cons, repN_op2_cons _ _ _ _ ho, hg] at h
          by_cases hgg : numG tm k' g' = numG tm k' g
          · rw [ifp hgg] at h
            have : g' = g := numG_inj tm (hst g' (List.mem_cons_self ..)) hgg
            subst this
            obtain ⟨st', h1, h2⟩ := ih' st1 r (fun x hx => hst x (List.mem_cons_of_mem _ hx)) h
            exact ⟨st', RepK.cons (by simp [evK]) h1, h2⟩
          · rw [ifn hgg] at h; cases h
      · rw [repN_cons_ne _ _ _ (by rw [hk]; exact fun e => hkk (numK_inj tm e))] at h
        obtain ⟨st', h1, h2⟩ := ih' st r hst h
        exact ⟨st', RepK.cons (by simp [evK, hkk]) h1, h2⟩
    | popE k' =>
      obtain ⟨hk, ho, -⟩ : it.k = numK tm k' ∧ it.op = 3 ∧ it.g = 0 := by
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_26
        simpa [RelE, evN] using hr
      by_cases hkk : k' = k
      · subst hkk
        rw [repN_cons_eq _ _ _ hk] at h
        cases st with
        | nil =>
          rw [List.map_nil, repN_op3_nil _ _ ho] at h
          obtain ⟨st', h1, h2⟩ := ih' [] r (by simp) (by simpa using h)
          exact ⟨st', RepK.cons (by simp [evK]) h1, h2⟩
        | cons g' st1 => rw [List.map_cons, repN_op3_cons _ _ _ _ ho] at h; cases h
      · rw [repN_cons_ne _ _ _ (by rw [hk]; exact fun e => hkk (numK_inj tm e))] at h
        obtain ⟨st', h1, h2⟩ := ih' st r hst h
        exact ⟨st', RepK.cons (by simp [evK, hkk]) h1, h2⟩
    | nop =>
      obtain ⟨hk, ho, -⟩ : it.k = 0 ∧ it.op = 0 ∧ it.g = 0 := by
        simpa [RelE, evN] using hr
      by_cases h0 : it.k = numK tm k
      · rw [repN_cons_eq _ _ _ h0, repN_op0 _ _ _ ho] at h
        obtain ⟨st', h1, h2⟩ := ih' st r hst h
        exact ⟨st', RepK.cons (by simp [evK]) h1, h2⟩
      · rw [repN_cons_ne _ _ _ h0] at h
        obtain ⟨st', h1, h2⟩ := ih' st r hst h
        exact ⟨st', RepK.cons (by simp [evK]) h1, h2⟩

end
end SP107

/-! Soundness, part 1: classifying numeric items by tag. -/

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable
variable (c : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ)

private theorem wm__gh_jkivilin_6093df1e_26 : True := trivial

theorem nItem_tg (i : It c.tm.Γ c.tm.Λ c.tm.σ) :
    (nItem c.tm i).tg = if i.tgt = finalMS c.tm then 5 else 0 := rfl

/-- The items of the numeric list, by tag. -/
theorem classify (it : NI) (h : it ∈ deltaN c a) :
    (it.tg = 7 → it = bonusI c a) ∧
    (it.tg = 1 → it = initI c a (.inl false)) ∧ (it.tg = 2 → it = initI c a (.inl true)) ∧
    (it.tg = 3 → it = initI c a (.inr false)) ∧ (it.tg = 4 → it = initI c a (.inr true)) ∧
    (it.tg = 6 → it = cleanI c) ∧
    (it.tg = 0 → ∃ i ∈ deltaOf c.tm, it = nItem c.tm i) ∧
    (it.tg = 5 → ∃ i ∈ deltaOf c.tm, it = nItem c.tm i ∧ i.tgt = finalMS c.tm) := by
  simp only [deltaN, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  · simp [bonusI]
  · simp [initI, initTag]
  · simp [initI, initTag]
  · simp [initI, initTag]
  · simp [initI, initTag]
  · simp [cleanI]
  · rw [nItem_tg]
    by_cases hf : i.tgt = finalMS c.tm
    · simp only [hf, if_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      exact fun _ => ⟨i, hi, rfl, hf⟩
    · simp only [hf, if_false]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
      exact fun _ => ⟨i, hi, rfl⟩

theorem inr_items : ∀ (us : List Bool) (Nr : List NI), (∀ it ∈ Nr, it ∈ deltaN c a) →
    Nr.map NI.tg = us.map inrTag → Nr = us.map (fun b => initI c a (.inr b)) := by
  intro us
  induction us with
  | nil => intro Nr _ h; simpa using h
  | cons b us ih =>
    intro Nr hm h
    cases Nr with
    | nil => simp at h
    | cons it Nr =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hc := classify c a it (hm it (List.mem_cons_self ..))
      rw [List.map_cons, ih Nr (fun x hx => hm x (List.mem_cons_of_mem _ hx)) h.2]
      congr 1
      cases b
      · exact hc.2.2.2.1 (by rw [h.1]; rfl)
      · exact hc.2.2.2.2.1 (by rw [h.1]; rfl)

theorem inl_items : ∀ (xs : List Bool) (Nl : List NI), (∀ it ∈ Nl, it ∈ deltaN c a) →
    Nl.map NI.tg = xs.map inlTag → Nl = xs.map (fun b => initI c a (.inl b)) := by
  intro xs
  induction xs with
  | nil => intro Nl _ h; simpa using h
  | cons b xs ih =>
    intro Nl hm h
    cases Nl with
    | nil => simp at h
    | cons it Nl =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hc := classify c a it (hm it (List.mem_cons_self ..))
      rw [List.map_cons, ih Nl (fun x hx => hm x (List.mem_cons_of_mem _ hx)) h.2]
      congr 1
      cases b
      · exact hc.2.1 (by rw [h.1]; rfl)
      · exact hc.2.2.1 (by rw [h.1]; rfl)

theorem norm_items : ∀ (m : ℕ) (Nn : List NI), (∀ it ∈ Nn, it ∈ deltaN c a) →
    Nn.map NI.tg = List.replicate m 0 →
    ∃ L : List (It c.tm.Γ c.tm.Λ c.tm.σ), (∀ i ∈ L, i ∈ deltaOf c.tm) ∧ Nn = L.map (nItem c.tm) := by
  intro m
  induction m with
  | zero => intro Nn _ h; exact ⟨[], by simp, by simpa using h⟩
  | succ m ih =>
    intro Nn hm h
    cases Nn with
    | nil => simp [List.replicate_succ] at h
    | cons it Nn =>
      simp only [List.map_cons, List.replicate_succ, List.cons.injEq] at h
      obtain ⟨i, hi, rfl⟩ := (classify c a it (hm it (List.mem_cons_self ..))).2.2.2.2.2.2.1 h.1
      obtain ⟨L, hL, rfl⟩ := ih Nn (fun x hx => hm x (List.mem_cons_of_mem _ hx)) h.2
      exact ⟨i :: L, by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact hL j hj, rfl⟩

/-- A list of items of the numeric list with the tags of a valid shape is the honest layout. -/
theorem decompose (x us : List Bool) (m : ℕ) (N : List NI) (hm : ∀ it ∈ N, it ∈ deltaN c a)
    (ht : N.map NI.tg =
      7 :: 7 :: (us.map inrTag ++ (x.reverse.map inlTag ++ (List.replicate m 0 ++ [5, 6])))) :
    ∃ (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) (ih : It c.tm.Γ c.tm.Λ c.tm.σ),
      (∀ i ∈ L, i ∈ deltaOf c.tm) ∧ ih ∈ deltaOf c.tm ∧ ih.tgt = finalMS c.tm ∧
      N = bonusI c a :: bonusI c a :: (us.map (fun b => initI c a (.inr b)) ++
        (x.reverse.map (fun b => initI c a (.inl b)) ++
          ((L ++ [ih]).map (nItem c.tm) ++ [cleanI c]))) := by
  obtain ⟨n1, N1, rfl, h1, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨n2, N2, rfl, h2, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨Nr, N3, rfl, hr, ht⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨Nl, N4, rfl, hl, ht⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨Nn, N5, rfl, hn, ht⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨nh, N6, rfl, h5, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨nc, N7, rfl, h6, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain rfl : N7 = [] := by simpa using ht
  have m1 := (classify c a n1 (hm n1 (by simp))).1 h1
  have m2 := (classify c a n2 (hm n2 (by simp))).1 h2
  have mr := inr_items c a us Nr (fun it hit => hm it (by simp [hit])) hr
  have ml := inl_items c a x.reverse Nl (fun it hit => hm it (by simp [hit])) hl
  obtain ⟨L, hL, mn⟩ := norm_items c a m Nn (fun it hit => hm it (by simp [hit])) hn
  obtain ⟨ih, hih, mh, hfin⟩ := (classify c a nh (hm nh (by simp))).2.2.2.2.2.2.2 h5
  have mc := (classify c a nc (hm nc (by simp))).2.2.2.2.2.1 h6
  refine ⟨L, ih, hL, hih, hfin, ?_⟩
  rw [m1, m2, mr, ml, mn, mh, mc]
  simp

end
end SP107

/-! Soundness, part 2: links, pushed symbols, the budget sum, replay helpers. -/

namespace SP107
open Turing

/-- The chain condition starting from a given state number. -/
def ChnQ : ℕ → List NI → Prop
  | _, [] => True
  | q, a :: l => q = a.q ∧ ChnQ a.q' l

theorem chn_cons (p : NI) : ∀ l : List NI, Chn (p :: l) ↔ ChnQ p.q' l := by
  intro l
  induction l generalizing p with
  | nil => simp [Chn, ChnQ]
  | cons b l ih => simp only [Chn, ChnQ]; rw [ih]

/-- The state number reached after a list of items. -/
def endQ : ℕ → List NI → ℕ
  | q, [] => q
  | _, a :: l => endQ a.q' l

theorem chnQ_append : ∀ (l₁ l₂ : List NI) (q : ℕ),
    ChnQ q (l₁ ++ l₂) ↔ ChnQ q l₁ ∧ ChnQ (endQ q l₁) l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ q; simp [ChnQ, endQ]
  | cons a l ih => intro l₂ q; simp only [List.cons_append, ChnQ, endQ]; rw [ih]; tauto

theorem endQ_const (cq : ℕ) : ∀ l : List NI, (∀ it ∈ l, it.q' = cq) → endQ cq l = cq := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [endQ]
    rw [h a (List.mem_cons_self ..)]
    exact ih (fun it hit => h it (List.mem_cons_of_mem _ hit))

theorem bud_sum : ∀ (l : List NI) (m : ℕ), Bud m l →
    (l.map NI.bd).sum ≤ m + (l.map NI.bu).sum := by
  intro l
  induction l with
  | nil => intro m _; simp
  | cons a l ih =>
    intro m h
    obtain ⟨h1, h2⟩ := h
    have := ih _ h2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- If the remaining boundaries fit in the ticks in hand, the budget condition holds. -/
theorem bud_of_sum : ∀ (l : List NI) (m : ℕ), (l.map NI.bd).sum ≤ m → Bud m l := by
  intro l
  induction l with
  | nil => intro m _; trivial
  | cons a l ih =>
    intro m h
    simp only [List.map_cons, List.sum_cons] at h
    exact ⟨by omega, ih _ (by omega)⟩

section
variable {K : Type} [DecidableEq K] {Γ : K → Type}

theorem repK_append (k : K) : ∀ (e₁ e₂ : List (Ev Γ)) (a c : List (Γ k)),
    RepK k (e₁ ++ e₂) a c ↔ ∃ b, RepK k e₁ a b ∧ RepK k e₂ b c := by
  intro e₁
  induction e₁ with
  | nil =>
    intro e₂ a c
    constructor
    · intro h; exact ⟨a, RepK.nil _, h⟩
    · rintro ⟨b, h1, h2⟩; rw [repK_nil h1] at h2; exact h2
  | cons e es ih =>
    intro e₂ a c
    constructor
    · intro h
      obtain ⟨b, h1, h2⟩ := repK_cons h
      obtain ⟨b', h3, h4⟩ := (ih e₂ b c).mp h2
      exact ⟨b', RepK.cons h1 h3, h4⟩
    · rintro ⟨b, h1, h2⟩
      obtain ⟨b', h3, h4⟩ := repK_cons h1
      exact RepK.cons h3 ((ih e₂ b' c).mpr ⟨b, h4, h2⟩)

/-- Pushes on stack `k₀`, seen from `k₀`. -/
theorem repK_pushes_same {A : Type} (k₀ : K) (f : A → Γ k₀) : ∀ (l : List A) (st st' : List (Γ k₀)),
    RepK k₀ (l.map (fun s => Ev.push k₀ (f s))) st st' ↔ st' = l.reverse.map f ++ st := by
  intro l
  induction l with
  | nil =>
    intro st st'
    constructor
    · intro h; simpa using repK_nil h
    · intro h; simp at h; subst h; exact RepK.nil _
  | cons s l ih =>
    intro st st'
    constructor
    · intro h
      obtain ⟨b, h1, h2⟩ := repK_cons h
      have : b = f s :: st := by simpa [evK] using h1
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_27
      subst this
      rw [(ih _ _).mp h2]; simp
    · intro h
      refine RepK.cons (st' := f s :: st) (by simp [evK]) ((ih _ _).mpr ?_)
      rw [h]; simp

/-- Pushes on stack `k₀`, seen from another stack. -/
theorem repK_pushes_ne {A : Type} (k₀ k : K) (hk : k₀ ≠ k) (f : A → Γ k₀) :
    ∀ (l : List A) (st st' : List (Γ k)),
    RepK k (l.map (fun s => Ev.push k₀ (f s))) st st' ↔ st' = st := by
  intro l
  induction l with
  | nil =>
    intro st st'
    constructor
    · intro h; exact repK_nil h
    · intro h; subst h; exact RepK.nil _
  | cons s l ih =>
    intro st st'
    constructor
    · intro h
      obtain ⟨b, h1, h2⟩ := repK_cons h
      have : b = st := by simpa [evK, hk] using h1
      subst this
      exact (ih _ _).mp h2
    · intro h
      exact RepK.cons (st' := st) (by simp [evK, hk]) ((ih _ _).mpr h)

private theorem wm__gh_jkivilin_6093df1e_27 : True := trivial

theorem repK_nop (k : K) (es : List (Ev Γ)) (st st' : List (Γ k)) :
    RepK k (Ev.nop :: es) st st' ↔ RepK k es st st' := by
  constructor
  · intro h
    obtain ⟨b, h1, h2⟩ := repK_cons h
    have : b = st := by simpa [evK] using h1
    subst this; exact h2
  · intro h; exact RepK.cons (st' := st) (by simp [evK]) h

end
end SP107

/-! Soundness, part 3: an accepted numeric transcript gives an accepting run. -/

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable

/-- The micro-state reached after a list of entries. -/
def endM {K : Type} {Γ : K → Type} {Λ σ : Type} : MS Γ Λ σ → List (It Γ Λ σ) → MS Γ Λ σ
  | m, [] => m
  | _, i :: L => endM i.tgt L

theorem endM_snoc {K : Type} {Γ : K → Type} {Λ σ : Type} (ih : It Γ Λ σ) :
    ∀ (L : List (It Γ Λ σ)) (m : MS Γ Λ σ), endM m (L ++ [ih]) = ih.tgt := by
  intro L
  induction L with
  | nil => intro m; rfl
  | cons i L ih' => intro m; exact ih' _

theorem linked_of_chnQ (tm : FinTM2) : ∀ (L : List (It tm.Γ tm.Λ tm.σ)) (m : MS tm.Γ tm.Λ tm.σ),
    m ∈ msOf tm → (∀ i ∈ L, i ∈ deltaOf tm) → ChnQ (numQ tm m) (L.map (nItem tm)) →
    Linked tm.m L m (endM m L) := by
  intro L
  induction L with
  | nil => intro m _ _ _; exact Linked.nil _
  | cons i L ih =>
    intro m hm hL h
    have hi := hL i (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := h
    have : m = i.src := numQ_inj tm hm h1
    subst this
    have htr := tr_of_delta tm i hi
    obtain ⟨src, ev, bd, tgt⟩ := i
    exact Linked.cons htr (ih tgt (tgt_mem_msOf tm hi)
      (fun j hj => hL j (List.mem_cons_of_mem _ hj)) h2)

theorem gs_k0 (tm : FinTM2) (g : tm.Γ tm.k₀) : g ∈ gsOf tm tm.k₀ :=
  mem_symsAt.mpr (List.mem_append_left _ (List.mem_map.mpr
    ⟨g, (@Finset.mem_toList _ _ _).mpr (@Finset.mem_univ _ tm.Γk₀Fin g), rfl⟩))

theorem evOk_of_delta (tm : FinTM2) (i : It tm.Γ tm.Λ tm.σ) (h : i ∈ deltaOf tm) :
    EvOk tm i.ev := by
  simp only [deltaOf, itemsOf, List.mem_flatMap] at h
  obtain ⟨s, hs, v, hv, hi⟩ := h
  cases s with
  | push k f q =>
    simp only [trsTop, List.mem_singleton] at hi
    subst hi
    exact mem_symsAt.mpr ((closedOf tm).pushes _ hs _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  | peek k f q =>
    simp only [trsTop, List.mem_cons, List.mem_append, List.mem_map] at hi
    rcases hi with rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · trivial
    · trivial
    · exact hg
  | pop k f q =>
    simp only [trsTop, List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨g, hg, rfl⟩ <;> trivial
  | load a q => simp only [trsTop, List.mem_singleton] at hi; subst hi; trivial
  | branch f q₁ q₂ => simp only [trsTop, List.mem_singleton] at hi; subst hi; trivial
  | goto f => simp only [trsTop, List.mem_singleton] at hi; subst hi; trivial
  | halt => simp only [trsTop, List.mem_singleton] at hi; subst hi; trivial

theorem forall2_maps {A B C : Type} (R : B → C → Prop) (f : A → B) (g : A → C)
    (h : ∀ a, R (f a) (g a)) : ∀ l : List A, List.Forall₂ R (l.map f) (l.map g) := by
  intro l
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (h a) ih

theorem sum_bd_nItem (tm : FinTM2) : ∀ L : List (It tm.Γ tm.Λ tm.σ),
    ((L.map (nItem tm)).map NI.bd).sum = nbd L := by
  intro L
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, nbd_cons, ih]
    rfl

theorem sum_bu_nItem (tm : FinTM2) : ∀ L : List (It tm.Γ tm.Λ tm.σ),
    ((L.map (nItem tm)).map NI.bu).sum = 0 := by
  intro L
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

end
end SP107

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable
variable (c : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ)

/-- The real events behind the honest layout. -/
noncomputable def evsOf (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) : List (Ev c.tm.Γ) :=
  Ev.nop :: Ev.nop :: (us.map (fun b => Ev.push c.tm.k₀ (c.inputAlphabet.invFun (.inr b))) ++
    (x.reverse.map (fun b => Ev.push c.tm.k₀ (c.inputAlphabet.invFun (.inl b))) ++
      (L.map (fun i => i.ev) ++ [Ev.pop c.tm.k₁ (c.outputAlphabet.invFun true)])))

/-- The honest layout of numeric items. -/
noncomputable def layout (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) : List NI :=
  bonusI c a :: bonusI c a :: (us.map (fun b => initI c a (.inr b)) ++
    (x.reverse.map (fun b => initI c a (.inl b)) ++ (L.map (nItem c.tm) ++ [cleanI c])))

theorem layout_rel (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) :
    List.Forall₂ (RelE c.tm) (layout c a x us L) (evsOf c x us L) := by
  refine List.Forall₂.cons rfl (List.Forall₂.cons rfl ?_)
  refine List.rel_append (forall2_maps (RelE c.tm) (fun b => initI c a (.inr b))
    (fun b => Ev.push c.tm.k₀ (c.inputAlphabet.invFun (.inr b))) (fun _ => rfl) us) ?_
  refine List.rel_append (forall2_maps (RelE c.tm) (fun b => initI c a (.inl b))
    (fun b => Ev.push c.tm.k₀ (c.inputAlphabet.invFun (.inl b))) (fun _ => rfl) x.reverse) ?_
  refine List.rel_append ?_ (List.Forall₂.cons rfl List.Forall₂.nil)
  have := forall2_maps (RelE c.tm) (nItem c.tm) (fun i => i.ev) (fun _ => rfl) L
  exact this

theorem evsOf_ok (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ))
    (hL : ∀ i ∈ L, i ∈ deltaOf c.tm) : ∀ e ∈ evsOf c x us L, EvOk c.tm e := by
  intro e he
  simp only [evsOf, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
  · trivial
  · trivial
  · exact gs_k0 c.tm _
  · exact gs_k0 c.tm _
  · exact evOk_of_delta c.tm i (hL i hi)
  · trivial

/-- The input of the machine for `x` and the witness `u'`. -/
noncomputable def inpOf (x u' : List Bool) : List (c.tm.Γ c.tm.k₀) :=
  (x.map Sum.inl ++ u'.map Sum.inr).map c.inputAlphabet.invFun

/-- Replaying the honest events on stack `k` from empty to empty is replaying the run from the
initial to the final stacks. -/
theorem repK_layout (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) (k : c.tm.K) :
    RepK k (evsOf c x us L) [] [] ↔
      RepK k (L.map (fun i => i.ev)) ((initList c.tm (inpOf c x us.reverse)).stk k)
        ((haltList c.tm [c.outputAlphabet.invFun true]).stk k) := by
  unfold evsOf
  rw [repK_nop, repK_nop]
  have hfin : ∀ b : List (c.tm.Γ k),
      RepK k [Ev.pop c.tm.k₁ (c.outputAlphabet.invFun true)] b [] ↔
        b = (haltList c.tm [c.outputAlphabet.invFun true]).stk k := by
    intro b
    by_cases hk1 : c.tm.k₁ = k
    · subst hk1
      rw [haltList_stk_k1]
      constructor
      · intro h
        obtain ⟨b', h1, h2⟩ := repK_cons h
        have e := repK_nil h2
        subst e
        simpa [evK] using h1
      · intro h; subst h
        exact RepK.cons (st' := []) (by simp [evK]) (RepK.nil _)
    · rw [haltList_stk_ne _ _ _ (fun e => hk1 e.symm)]
      constructor
      · intro h
        obtain ⟨b', h1, h2⟩ := repK_cons h
        have e := repK_nil h2
        subst e
        have h1' : ([] : List (c.tm.Γ k)) = b := by simpa [evK, hk1] using h1
        exact h1'.symm
      · intro h; subst h
        exact RepK.cons (st' := []) (by simp [evK, hk1]) (RepK.nil _)
  by_cases hk0 : c.tm.k₀ = k
  · subst hk0
    have hinit : (initList c.tm (inpOf c x us.reverse)).stk c.tm.k₀ =
        x.reverse.reverse.map (fun b => c.inputAlphabet.invFun (.inl b)) ++
          (us.reverse.map (fun b => c.inputAlphabet.invFun (.inr b)) ++ []) := by
      rw [initList_stk_k0]; simp [inpOf, Function.comp_def]
    rw [hinit]
    constructor
    · intro h
      obtain ⟨b1, h1, h2⟩ := (repK_append _ _ _ _ _).mp h
      obtain ⟨b2, h3, h4⟩ := (repK_append _ _ _ _ _).mp h2
      obtain ⟨b3, h5, h6⟩ := (repK_append _ _ _ _ _).mp h4
      rw [repK_pushes_same] at h1 h3
      subst h1; subst h3
      rw [hfin] at h6
      subst h6
      exact h5
    · intro h
      refine (repK_append _ _ _ _ _).mpr ⟨_, (repK_pushes_same _ _ _ _ _).mpr rfl, ?_⟩
      refine (repK_append _ _ _ _ _).mpr ⟨_, (repK_pushes_same _ _ _ _ _).mpr rfl, ?_⟩
      exact (repK_append _ _ _ _ _).mpr ⟨_, h, (hfin _).mpr rfl⟩
  · rw [initList_stk_ne _ _ _ (fun e => hk0 e.symm)]
    constructor
    · intro h
      obtain ⟨b1, h1, h2⟩ := (repK_append _ _ _ _ _).mp h
      obtain ⟨b2, h3, h4⟩ := (repK_append _ _ _ _ _).mp h2
      obtain ⟨b3, h5, h6⟩ := (repK_append _ _ _ _ _).mp h4
      rw [repK_pushes_ne _ _ hk0] at h1 h3
      subst h1; subst h3
      rw [hfin] at h6
      subst h6
      exact h5
    · intro h
      refine (repK_append _ _ _ _ _).mpr ⟨_, (repK_pushes_ne _ _ hk0 _ _ _ _).mpr rfl, ?_⟩
      refine (repK_append _ _ _ _ _).mpr ⟨_, (repK_pushes_ne _ _ hk0 _ _ _ _).mpr rfl, ?_⟩
      exact (repK_append _ _ _ _ _).mpr ⟨_, h, (hfin _).mpr rfl⟩

end
end SP107

/-! The honest layout is numerically accepted exactly when the entries are an accepting
transcript. -/
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_28

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable
variable (c : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ)

private theorem wm__gh_jkivilin_6093df1e_28 : True := trivial

theorem chnQ_const (cq : ℕ) : ∀ l : List NI, (∀ it ∈ l, it.q = cq ∧ it.q' = cq) → ChnQ cq l := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons b l ih =>
    intro h
    have hb := h b (List.mem_cons_self ..)
    refine ⟨hb.1.symm, ?_⟩
    rw [hb.2]
    exact ih (fun it hit => h it (List.mem_cons_of_mem _ hit))

theorem bud_prefix : ∀ (l r : List NI) (m : ℕ), (∀ it ∈ l, it.bd = 0) →
    (Bud m (l ++ r) ↔ Bud (m + (l.map NI.bu).sum) r) := by
  intro l
  induction l with
  | nil => intro r m _; simp
  | cons b l ih =>
    intro r m h
    have hb := h b (List.mem_cons_self ..)
    simp only [List.cons_append, Bud, List.map_cons, List.sum_cons]
    rw [ih r _ (fun it hit => h it (List.mem_cons_of_mem _ hit)), hb]
    simp only [Nat.zero_le, true_and, Nat.sub_zero]
    rw [Nat.add_assoc]

/-- The prefix of the layout: the two bonus items and the initial pushes. -/
noncomputable def prefixL (x us : List Bool) : List NI :=
  bonusI c a :: bonusI c a :: (us.map (fun b => initI c a (.inr b)) ++
    x.reverse.map (fun b => initI c a (.inl b)))

theorem layout_eq (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) :
    layout c a x us L = prefixL c a x us ++ (L.map (nItem c.tm) ++ [cleanI c]) := by
  simp [layout, prefixL]

theorem prefix_q (x us : List Bool) : ∀ it ∈ prefixL c a x us,
    it.q = numQ c.tm (startMS c.tm) ∧ it.q' = numQ c.tm (startMS c.tm) ∧ it.bd = 0 ∧ it.bu = a := by
  intro it hit
  simp only [prefixL, List.mem_cons, List.mem_append, List.mem_map] at hit
  rcases hit with rfl | rfl | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem prefix_bu (x us : List Bool) :
    ((prefixL c a x us).map NI.bu).sum = a * (x.length + us.length + 2) := by
  have h : (prefixL c a x us).map NI.bu = List.replicate (prefixL c a x us).length a := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hb
    exact (prefix_q c a x us it hit).2.2.2
  rw [h, List.sum_replicate]
  simp only [prefixL, List.length_cons, List.length_append, List.length_map, List.length_reverse,
    smul_eq_mul]
  ring

theorem chnQ_of_linked (tm : FinTM2) : ∀ (L : List (It tm.Γ tm.Λ tm.σ)) (m m' : MS tm.Γ tm.Λ tm.σ),
    Linked tm.m L m m' →
    ChnQ (numQ tm m) (L.map (nItem tm)) ∧ endQ (numQ tm m) (L.map (nItem tm)) = numQ tm m' := by
  intro L m m' h
  induction h with
  | nil => exact ⟨trivial, rfl⟩
  | cons _ _ ih => exact ⟨⟨rfl, ih.1⟩, ih.2⟩

/-- In a linked list of entries ending in a halted state, the list is nonempty, the last entry
has that target, and no earlier entry has a halted target. -/
theorem linked_split (tm : FinTM2) : ∀ (L : List (It tm.Γ tm.Λ tm.σ)) (m : MS tm.Γ tm.Λ tm.σ)
    (v : tm.σ), Linked tm.m L m (.halted v) → (∀ v', m ≠ .halted v') →
    ∃ L0 il, L = L0 ++ [il] ∧ il.tgt = .halted v ∧ ∀ i ∈ L0, ∀ v', i.tgt ≠ .halted v' := by
  intro L
  induction L with
  | nil => intro m v h hm; cases h; exact absurd rfl (hm v)
  | cons i L ih =>
    intro m v h hm
    cases h with
    | cons ht hl =>
      rename_i e b m1
      cases L with
      | nil =>
        cases hl
        exact ⟨[], _, rfl, rfl, by simp⟩
      | cons j L =>
        have hm1 : ∀ v', m1 ≠ .halted v' := by
          intro v' hv
          subst hv
          cases hl with
          | cons ht' _ => cases ht'
        obtain ⟨L0, il, hL, hil, hall⟩ := ih m1 v hl hm1
        refine ⟨_ :: L0, il, by rw [hL]; rfl, hil, ?_⟩
        intro i' hi' v'
        rcases List.mem_cons.mp hi' with rfl | hi'
        · exact hm1 v'
        · exact hall i' hi' v'

end
end SP107

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable
variable (c : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ)

theorem ksOf_nodup (tm : FinTM2) : (ksOf tm).Nodup := Finset.nodup_toList _

theorem sum_bd_layout (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) :
    ((layout c a x us L).map NI.bd).sum = nbd L := by
  have h0 : ((prefixL c a x us).map NI.bd).sum = 0 := by
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hb
    exact (prefix_q c a x us it hit).2.2.1
  rw [layout_eq, List.map_append, List.sum_append, h0, List.map_append, List.sum_append,
    sum_bd_nItem]
  simp [cleanI]

theorem sum_bu_layout (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) :
    ((layout c a x us L).map NI.bu).sum = a * (x.length + us.length + 2) := by
  rw [layout_eq, List.map_append, List.sum_append, prefix_bu, List.map_append, List.sum_append,
    sum_bu_nItem]
  simp [cleanI]

/-- Numeric acceptance of the layout gives an accepting transcript. -/
theorem acc_of_layout (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ))
    (ih : It c.tm.Γ c.tm.Λ c.tm.σ) (hL : ∀ i ∈ L ++ [ih], i ∈ deltaOf c.tm)
    (hfin : ih.tgt = finalMS c.tm)
    (h : NAcc (ksOf c.tm).length us.length x (layout c a x us (L ++ [ih]))) :
    AccT c.tm (inpOf c x us.reverse) [c.outputAlphabet.invFun true]
      (a * (x.length + us.length + 1) + a) (L ++ [ih]) := by
  obtain ⟨hchn, hbud, -, hrep⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · -- links
    have hq := prefix_q c a x us
    have e1 : layout c a x us (L ++ [ih]) = bonusI c a ::
        ((prefixL c a x us).tail ++ ((L ++ [ih]).map (nItem c.tm) ++ [cleanI c])) := by
      rw [layout_eq]; rfl
    rw [e1, chn_cons, chnQ_append] at hchn
    have hend : endQ (bonusI c a).q' (prefixL c a x us).tail = numQ c.tm (startMS c.tm) :=
      endQ_const _ _ (fun it hit => (hq it (List.mem_of_mem_tail hit)).2.1)
    rw [hend, chnQ_append] at hchn
    have := linked_of_chnQ c.tm (L ++ [ih]) (startMS c.tm) (start_mem_msOf c.tm) hL hchn.2.1
    rw [endM_snoc, hfin] at this
    exact this
  · -- stacks
    intro k
    have hk := hrep (numK c.tm k) (numK_lt c.tm k)
    obtain ⟨st', h1, h2⟩ := repK_of_repN c.tm k _ _ (layout_rel c a x us (L ++ [ih]))
      (evsOf_ok c x us (L ++ [ih]) hL) [] [] (by simp) hk
    have : st' = [] := by simpa using h2.symm
    subst this
    exact (repK_layout c x us (L ++ [ih]) k).mp h1
  · -- step budget
    have := bud_sum _ 0 hbud
    rw [sum_bd_layout, sum_bu_layout] at this
    have e : a * (x.length + us.length + 2) = a * (x.length + us.length + 1) + a := by ring
    omega

/-- An accepting transcript gives numeric acceptance of the layout. -/
theorem layout_of_acc (x us : List Bool) (L' : List (It c.tm.Γ c.tm.Λ c.tm.σ))
    (hL : ∀ i ∈ L', i ∈ deltaOf c.tm)
    (h : AccT c.tm (inpOf c x us.reverse) [c.outputAlphabet.invFun true]
      (a * (x.length + us.length + 1) + a) L') :
    NAcc (ksOf c.tm).length us.length x (layout c a x us L') := by
  obtain ⟨hl, hr, hn⟩ := h
  obtain ⟨L, ih, rfl, hfin, hmid⟩ := linked_split c.tm L' _ _ hl (fun v' hv => by cases hv)
  have hq := prefix_q c a x us
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- chain
    have e1 : layout c a x us (L ++ [ih]) = bonusI c a ::
        ((prefixL c a x us).tail ++ ((L ++ [ih]).map (nItem c.tm) ++ [cleanI c])) := by
      rw [layout_eq]; rfl
    rw [e1, chn_cons, chnQ_append]
    have hend : endQ (bonusI c a).q' (prefixL c a x us).tail = numQ c.tm (startMS c.tm) :=
      endQ_const _ _ (fun it hit => (hq it (List.mem_of_mem_tail hit)).2.1)
    refine ⟨chnQ_const _ _ (fun it hit =>
      ⟨(hq it (List.mem_of_mem_tail hit)).1, (hq it (List.mem_of_mem_tail hit)).2.1⟩), ?_⟩
    rw [hend, chnQ_append]
    obtain ⟨h1, h2⟩ := chnQ_of_linked c.tm _ _ _ hl
    refine ⟨h1, ?_⟩
    have h2' : endQ (numQ c.tm (startMS c.tm)) ((L ++ [ih]).map (nItem c.tm)) =
        numQ c.tm (finalMS c.tm) := h2
    rw [h2']
    exact ⟨rfl, trivial⟩
  · -- budget
    rw [layout_eq, bud_prefix _ _ _ (fun it hit => (hq it hit).2.2.1), prefix_bu]
    apply bud_of_sum
    rw [List.map_append, List.sum_append, sum_bd_nItem]
    have e : a * (x.length + us.length + 2) = a * (x.length + us.length + 1) + a := by ring
    simp only [cleanI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · -- shape
    have htags : (layout c a x us (L ++ [ih])).map NI.tg =
        7 :: 7 :: (us.map inrTag ++ (x.reverse.map inlTag ++
          (List.replicate L.length 0 ++ [5, 6]))) := by
      have hLt : (L.map (nItem c.tm)).map NI.tg = List.replicate L.length 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp, ?_⟩
        intro b hb
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hit
        rw [nItem_tg]
        exact ifn (hmid i hi c.tm.initialState)
      have hr' : (us.map (fun b => initI c a (.inr b))).map NI.tg = us.map inrTag := by
        rw [List.map_map]; apply List.map_congr_left; intro b _; cases b <;> rfl
      have hl' : (x.reverse.map (fun b => initI c a (.inl b))).map NI.tg = x.reverse.map inlTag := by
        rw [List.map_map]; apply List.map_congr_left; intro b _; cases b <;> rfl
      simp only [layout, List.map_cons, List.map_append, hr', hl', hLt, List.map_nil,
        List.append_assoc]
      have h5 : (nItem c.tm ih).tg = 5 := by rw [nItem_tg]; exact ifp hfin
      rw [h5]
      rfl
    rw [htags]
    exact shape_ok us L.length x.reverse
  · -- stacks
    intro j hj
    have hjk : numK c.tm ((ksOf c.tm)[j]) = j := (ksOf_nodup c.tm).idxOf_getElem j hj
    have := repN_of_repK c.tm ((ksOf c.tm)[j]) _ _ (layout_rel c a x us (L ++ [ih])) [] []
      ((repK_layout c x us (L ++ [ih]) _).mpr (hr _))
    rw [hjk] at this
    simpa using this

end
end SP107

/-! Numeric acceptance of some index list ⟺ an accepting transcript exists. -/

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable
variable (c : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ)

/-- Soundness: a numerically accepted index list gives a witness and an accepting transcript. -/
theorem nacc_sound (x : List Bool) (T : ℕ) (idxs : List ℕ)
    (hi : ∀ i ∈ idxs, i < (deltaN c a).length)
    (h : NAcc (ksOf c.tm).length T x (idxs.map (fun i => (deltaN c a).getD i default))) :
    ∃ u' : List Bool, u'.length = T ∧ ∃ L, AccT c.tm (inpOf c x u')
      [c.outputAlphabet.invFun true] (a * (x.length + T + 1) + a) L := by
  have hm : ∀ it ∈ idxs.map (fun i => (deltaN c a).getD i default), it ∈ deltaN c a := by
    intro it hit
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hit
    exact getD_mem _ i (hi i hi')
  obtain ⟨us, m, hus, htags⟩ := shape_sound T x.reverse _ h.2.2.1
  obtain ⟨L, ih, hL, hih, hfin, hN⟩ := decompose c a x us m _ hm htags
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_29
  subst hus
  rw [hN] at h
  have hL' : ∀ i ∈ L ++ [ih], i ∈ deltaOf c.tm := by
    intro i hi'
    rcases List.mem_append.mp hi' with h1 | h1
    · exact hL i h1
    · rw [List.mem_singleton.mp h1]; exact hih
  exact ⟨us.reverse, by simp, L ++ [ih], acc_of_layout c a x us L ih hL' hfin h⟩

/-- The indices of the honest layout. -/
noncomputable def idxsOf (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) : List ℕ :=
  0 :: 0 :: (us.map (fun b => if b then 4 else 3) ++ (x.reverse.map (fun b => if b then 2 else 1) ++
    (L.map (fun i => 6 + (deltaOf c.tm).idxOf i) ++ [5])))

private theorem wm__gh_jkivilin_6093df1e_29 : True := trivial

theorem deltaN_length : (deltaN c a).length = 6 + (deltaOf c.tm).length := by
  simp [deltaN]; omega

theorem getD_real (i : It c.tm.Γ c.tm.Λ c.tm.σ) (hi : i ∈ deltaOf c.tm) :
    (deltaN c a).getD (6 + (deltaOf c.tm).idxOf i) default = nItem c.tm i := by
  have hlt : (deltaOf c.tm).idxOf i < (deltaOf c.tm).length := List.idxOf_lt_length_of_mem hi
  unfold deltaN
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp [List.getElem_idxOf]

theorem idxsOf_lt (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ))
    (hL : ∀ i ∈ L, i ∈ deltaOf c.tm) : ∀ i ∈ idxsOf c x us L, i < (deltaN c a).length := by
  intro i hi
  rw [deltaN_length]
  simp only [idxsOf, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩ | ⟨j, hj, rfl⟩ | rfl
  · omega
  · omega
  · cases b <;> simp <;> omega
  · cases b <;> simp <;> omega
  · have := List.idxOf_lt_length_of_mem (hL j hj); omega
  · omega

theorem idxsOf_map (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ))
    (hL : ∀ i ∈ L, i ∈ deltaOf c.tm) :
    (idxsOf c x us L).map (fun i => (deltaN c a).getD i default) = layout c a x us L := by
  have h1 : us.map ((fun i => (deltaN c a).getD i default) ∘ (fun b => if b then 4 else 3)) =
      us.map (fun b => initI c a (.inr b)) := by
    apply List.map_congr_left; intro b _; cases b <;> rfl
  have h2 : x.reverse.map ((fun i => (deltaN c a).getD i default) ∘ (fun b => if b then 2 else 1)) =
      x.reverse.map (fun b => initI c a (.inl b)) := by
    apply List.map_congr_left; intro b _; cases b <;> rfl
  have h3 : L.map ((fun i => (deltaN c a).getD i default) ∘
      (fun i => 6 + (deltaOf c.tm).idxOf i)) = L.map (nItem c.tm) := by
    apply List.map_congr_left; intro i hi; exact getD_real c a i (hL i hi)
  simp only [idxsOf, layout, List.map_cons, List.map_append, List.map_map, h1, h2, h3, List.map_nil]
  rfl

theorem idxsOf_length (x us : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ)) :
    (idxsOf c x us L).length = us.length + x.length + L.length + 3 := by
  simp [idxsOf]; omega

/-- Completeness: an accepting transcript inside Δ gives a numerically accepted index list. -/
theorem nacc_complete (x u' : List Bool) (L : List (It c.tm.Γ c.tm.Λ c.tm.σ))
    (hL : ∀ i ∈ L, i ∈ deltaOf c.tm)
    (h : AccT c.tm (inpOf c x u') [c.outputAlphabet.invFun true]
      (a * (x.length + u'.length + 1) + a) L) :
    NAcc (ksOf c.tm).length u'.length x
      ((idxsOf c x u'.reverse L).map (fun i => (deltaN c a).getD i default)) := by
  rw [idxsOf_map c a x u'.reverse L hL]
  have := layout_of_acc c a x u'.reverse L hL (by simpa using h)
  simpa using this

end
end SP107

/-! Bit strings: decoding the description from `x` and the witness from `u`. -/

namespace SP107

/-- Ticks, field ends and item ends only. -/
def TFS (l : List Sy) : Prop := ∀ y ∈ l, y = Sy.t ∨ y = Sy.f ∨ y = Sy.s

theorem bitsOf_cons (y : Sy) (l : List Sy) : bitsOf (y :: l) = enc2 y ++ bitsOf l := by
  simp [bitsOf]

theorem bitsOf_length (l : List Sy) : (bitsOf l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [bitsOf_cons, List.length_append, ih]; cases y <;> simp [enc2] <;> omega

theorem xsy_done (h : Option Bool) (l : List Bool) : xsy .done h l = [] := by
  cases l <;> rfl

theorem xsy_ones (r : List Bool) : ∀ m, xsy .ones none (List.replicate m true ++ false :: r) =
    xsy .body none r := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append]; exact ih

theorem xsy_bits (r : List Bool) : ∀ s0 : List Sy, TFS s0 →
    xsy .body none (bitsOf (s0 ++ [Sy.e]) ++ r) = s0 ++ [Sy.e] := by
  intro s0
  induction s0 with
  | nil => intro _; simp [bitsOf, enc2, xsy, dec2, xsy_done]
  | cons y l ih =>
    intro h
    have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.cons_append, bitsOf_cons]
    rcases h y (List.mem_cons_self ..) with rfl | rfl | rfl
    · change Sy.t :: xsy .body none (bitsOf (l ++ [Sy.e]) ++ r) = _
      rw [ih']
    · change Sy.f :: xsy .body none (bitsOf (l ++ [Sy.e]) ++ r) = _
      rw [ih']
    · change Sy.s :: xsy .body none (bitsOf (l ++ [Sy.e]) ++ r) = _
      rw [ih']

theorem wsy_bits (r : List Bool) : ∀ w0 : List Sy, TFS w0 →
    wsy false none (bitsOf (w0 ++ [Sy.e]) ++ r) = w0 ++ [Sy.e] := by
  intro w0
  induction w0 with
  | nil => intro _; simp [bitsOf, enc2, wsy, dec2, wsy_true]
  | cons y l ih =>
    intro h
    have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.cons_append, bitsOf_cons]
    rcases h y (List.mem_cons_self ..) with rfl | rfl | rfl
    · change Sy.t :: wsy false none (bitsOf (l ++ [Sy.e]) ++ r) = _
      rw [ih']
    · change Sy.f :: wsy false none (bitsOf (l ++ [Sy.e]) ++ r) = _
      rw [ih']
    · change Sy.s :: wsy false none (bitsOf (l ++ [Sy.e]) ++ r) = _
      rw [ih']

theorem tfs_tks (n : ℕ) : TFS (tks n) := fun y hy => Or.inl (List.eq_of_mem_replicate hy)

theorem tfs_append {l₁ l₂ : List Sy} (h₁ : TFS l₁) (h₂ : TFS l₂) : TFS (l₁ ++ l₂) := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact h₁ y h
  · exact h₂ y h

theorem tfs_istr (it : NI) : TFS (istr it) := by
  intro y hy
  rw [istr_eq, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · rcases tf_ibody it y hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr rfl)

theorem tfs_entries (Δ : List NI) (idxs : List ℕ) : TFS (idxs.flatMap (entry Δ)) := by
  intro y hy
  obtain ⟨i, -, hy⟩ := List.mem_flatMap.mp hy
  simp only [entry, List.mem_append, List.mem_cons] at hy
  rcases hy with h | rfl | h
  · exact tfs_tks _ y h
  · exact Or.inr (Or.inl rfl)
  · exact tfs_istr _ y h

/-- The description is recovered from `X p i j` when `p` starts with its bits. -/
theorem xsy_Xin (K : ℕ) (Δ : List NI) (pad : List Bool) (i j : ℕ) :
    xsy .ones none (Xin (bitsOf (descStr K Δ) ++ pad) i j) = descStr K Δ := by
  have hd : descStr K Δ = (tks K ++ Sy.s :: dstr Δ) ++ [Sy.e] := by simp [descStr, dstr]
  have ht : TFS (tks K ++ Sy.s :: dstr Δ) := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact tfs_tks _ y h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Or.inr rfl)
      · exact dstr_tfs Δ y h
  have hX : Xin (bitsOf (descStr K Δ) ++ pad) i j =
      List.replicate (bitsOf (descStr K Δ) ++ pad).length true ++ false ::
        (bitsOf (descStr K Δ) ++ (pad ++ (List.replicate i true ++ false :: List.replicate j false))) := by
    simp [Xin]
  rw [hX, xsy_ones, hd, xsy_bits _ _ ht]

/-- The witness string is recovered from its bits followed by any padding. -/
theorem wsy_wit (Δ : List NI) (idxs : List ℕ) (pad : List Bool) :
    wsy false none (bitsOf (witStr Δ idxs) ++ pad) = witStr Δ idxs := by
  rw [witStr, wsy_bits _ _ (tfs_entries Δ idxs)]

/-- A bound on the length of any entry with a valid index. -/
def entBound (Δ : List NI) : ℕ := Δ.length + 1 + (Δ.map (fun it => (istr it).length)).sum

theorem entry_length_le (Δ : List NI) (i : ℕ) (hi : i < Δ.length) :
    (entry Δ i).length ≤ entBound Δ := by
  have hmem := getD_mem Δ i hi
  have : (istr (Δ.getD i default)).length ≤ (Δ.map (fun it => (istr it).length)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  simp only [entry, entBound, List.length_append, List.length_cons, tks, List.length_replicate]
  omega

theorem witStr_length_le (Δ : List NI) : ∀ idxs : List ℕ, (∀ i ∈ idxs, i < Δ.length) →
    (witStr Δ idxs).length ≤ idxs.length * entBound Δ + 1 := by
  intro idxs h
  have : (idxs.flatMap (entry Δ)).length ≤ idxs.length * entBound Δ := by
    induction idxs with
    | nil => simp
    | cons i idxs ih =>
      have h1 := entry_length_le Δ i (h i (List.mem_cons_self ..))
      have h2 := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  simp only [witStr, List.length_append, List.length_singleton]
  omega

end SP107

/-! The pure core: for `x = X p i j`, a witness of length `B` accepted by the checker exists
exactly when the machine accepts `x` with some witness of length `T` within its time bound. -/

namespace SP107
open Turing

section
attribute [local instance] Classical.propDecidable
variable (c : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ)

/-- The number of stacks of the machine. -/
noncomputable def KOf : ℕ := (ksOf c.tm).length

/-- Witness symbols per unit of `n + T + 1`. -/
noncomputable def wLen : ℕ := (3 + 2 * a * dOf c.tm) * entBound (deltaN c a)

/-- Length of the description string. -/
noncomputable def dLen : ℕ := (descStr (KOf c) (deltaN c a)).length

/-- The machine-dependent part of the verifier's running time, per unit of `n + T + 1`. -/
noncomputable def qLen : ℕ :=
  (dLen c a + wLen c a + 1) * (dLen c a + 2) + (wLen c a + 3) +
    dLen c a * (2 * (wLen c a + 1) + 3)

/-- Padding length of the program string. -/
noncomputable def padLen : ℕ := 2 * (wLen c a + 1) + qLen c a

/-- The program string of the machine: its description, then padding. -/
noncomputable def pOf : List Bool :=
  bitsOf (descStr (KOf c) (deltaN c a)) ++ List.replicate (padLen c a) false

theorem padLen_le : padLen c a ≤ (pOf c a).length := by
  simp [pOf]

theorem xsy_pOf (i j : ℕ) :
    xsy .ones none (Xin (pOf c a) i j) = descStr (KOf c) (deltaN c a) := xsy_Xin _ _ _ _ _

/-- Completeness with the size of the decoded witness. -/
theorem core_mpr (i j : ℕ) (u' : List Bool)
    (hrun : Nonempty (TM2OutputsInTime c.tm (inpOf c (Xin (pOf c a) i j) u')
      (some [c.outputAlphabet.invFun true])
      (a * ((Xin (pOf c a) i j).length + u'.length + 1) + a))) :
    ∃ u : List Bool,
      u.length = ((pOf c a).length + 1) * ((Xin (pOf c a) i j).length + u'.length + 1) ∧
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_30
      V (List.replicate u'.length true) (Xin (pOf c a) i j) u = true ∧
      (wsy false none u).length ≤ wLen c a * ((Xin (pOf c a) i j).length + u'.length + 1) + 1 := by
  have hx := xsy_pOf c a i j
  obtain ⟨L, hacc, hlen, hL⟩ := acc_delta _ _ _ _ hrun
  have hi := idxsOf_lt c a (Xin (pOf c a) i j) u'.reverse L hL
  have hnacc := nacc_complete c a _ u' L hL hacc
  have hw := witStr_length_le (deltaN c a) _ hi
  rw [idxsOf_length, List.length_reverse] at hw
  have harith :
      (witStr (deltaN c a) (idxsOf c (Xin (pOf c a) i j) u'.reverse L)).length ≤
        wLen c a * ((Xin (pOf c a) i j).length + u'.length + 1) + 1 ∧
      2 * (witStr (deltaN c a) (idxsOf c (Xin (pOf c a) i j) u'.reverse L)).length ≤
        ((pOf c a).length + 1) * ((Xin (pOf c a) i j).length + u'.length + 1) := by
    have hp := padLen_le c a
    unfold padLen at hp
    generalize qLen c a = Qq at hp
    unfold wLen at hp ⊢
    generalize (witStr (deltaN c a) (idxsOf c (Xin (pOf c a) i j) u'.reverse L)).length = wl at hw ⊢
    generalize (Xin (pOf c a) i j).length = n at hw hlen ⊢
    generalize u'.length = T at hw hlen ⊢
    generalize L.length = ll at hw hlen
    generalize (pOf c a).length = pl at hp ⊢
    generalize entBound (deltaN c a) = E at hw hp ⊢
    generalize dOf c.tm = d at hlen hp ⊢
    have hs : 1 ≤ n + T + 1 := by omega
    have h1 : ll ≤ 2 * a * d * (n + T + 1) := by
      have : (a * (n + T + 1) + a) * d ≤ 2 * a * d * (n + T + 1) := by nlinarith
      omega
    have h2 : T + n + ll + 3 ≤ (3 + 2 * a * d) * (n + T + 1) := by nlinarith
    have h3 : (T + n + ll + 3) * E ≤ (3 + 2 * a * d) * (n + T + 1) * E :=
      Nat.mul_le_mul_right _ h2
    have e : (3 + 2 * a * d) * (n + T + 1) * E = (3 + 2 * a * d) * E * (n + T + 1) := by ring
    rw [e] at h3
    have hb : wl ≤ (3 + 2 * a * d) * E * (n + T + 1) + 1 := by omega
    refine ⟨hb, ?_⟩
    have h4 : 2 * ((3 + 2 * a * d) * E + 1) * (n + T + 1) ≤ (pl + 1) * (n + T + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  obtain ⟨hbound, hfit⟩ := harith
  refine ⟨bitsOf (witStr (deltaN c a) (idxsOf c (Xin (pOf c a) i j) u'.reverse L)) ++
    List.replicate (((pOf c a).length + 1) * ((Xin (pOf c a) i j).length + u'.length + 1) -
      2 * (witStr (deltaN c a) (idxsOf c (Xin (pOf c a) i j) u'.reverse L)).length) false,
    ?_, ?_, ?_⟩
  · rw [List.length_append, bitsOf_length, List.length_replicate]; omega
  · refine (V_iff (KOf c) (deltaN c a) (wf_deltaN c a) _ _ _ hx).mpr
      ⟨_, wsy_wit _ _ _, hi, ?_⟩
    rw [List.length_replicate]
    exact hnacc
  · rw [wsy_wit]; exact hbound

/-- Soundness: an accepted witness gives an accepting run of the machine. -/
theorem core_mp (i j T : ℕ) (u : List Bool)
    (hV : V (List.replicate T true) (Xin (pOf c a) i j) u = true) :
    ∃ u' : List Bool, u'.length = T ∧ Nonempty (TM2OutputsInTime c.tm
      (inpOf c (Xin (pOf c a) i j) u') (some [c.outputAlphabet.invFun true])
      (a * ((Xin (pOf c a) i j).length + T + 1) + a)) := by
  obtain ⟨idxs, -, hi, hacc⟩ :=
    (V_iff (KOf c) (deltaN c a) (wf_deltaN c a) _ _ u (xsy_pOf c a i j)).mp hV
  rw [List.length_replicate] at hacc
  obtain ⟨u', hu', L, hL⟩ := nacc_sound c a _ T idxs hi hacc
  exact ⟨u', hu', (acc_iff _ _ _ _).mpr ⟨L, hL⟩⟩

private theorem wm__gh_jkivilin_6093df1e_30 : True := trivial

theorem core (i j T : ℕ) :
    (∃ u : List Bool, u.length = ((pOf c a).length + 1) * ((Xin (pOf c a) i j).length + T + 1) ∧
      V (List.replicate T true) (Xin (pOf c a) i j) u = true) ↔
    ∃ u' : List Bool, u'.length = T ∧ Nonempty (TM2OutputsInTime c.tm
      (inpOf c (Xin (pOf c a) i j) u') (some [c.outputAlphabet.invFun true])
      (a * ((Xin (pOf c a) i j).length + T + 1) + a)) := by
  constructor
  · rintro ⟨u, -, hV⟩
    exact core_mp c a i j T u hV
  · rintro ⟨u', hu', hrun⟩
    subst hu'
    obtain ⟨u, h1, h2, -⟩ := core_mpr c a i j u' hrun
    exact ⟨u, h1, h2⟩

end
end SP107

/-! The instruction machine as a TM2 program. -/

namespace SP107
open Turing

/-- The stacks: instructions, the two description stacks, four replay stacks, the two transcript
stacks, the pass counter, the pass stack, the output. -/
inductive IK | I | A | B | R2 | R3 | Rt | Rx | W1 | W2 | C | Rp | O
  deriving DecidableEq

instance : Fintype IK :=
  Fintype.ofList [.I, .A, .B, .R2, .R3, .Rt, .Rx, .W1, .W2, .C, .Rp, .O]
    (fun y => by cases y <;> simp)

@[reducible] def IΓ : IK → Type
  | .I => Ins
  | .A => Sy
  | .B => Sy
  | .R2 => RS
  | .R3 => RS
  | .Rt => RS
  | .Rx => RS
  | .W1 => Sy
  | .W2 => Sy
  | .C => Unit
  | .Rp => RS
  | .O => Bool

/-- The labels. -/
inductive IL | main | rw | sk | m2 | rv | po | pi | cl
  deriving DecidableEq

instance : Fintype IL :=
  Fintype.ofList [.main, .rw, .sk, .m2, .rv, .po, .pi, .cl] (fun y => by cases y <;> simp)

/-- The internal state: current instruction, last symbol popped, whether everything succeeded so
far, the pass transducer state, whether the cleanup round popped something. -/
structure ISt where
  ins : Option Ins
  sym : Option Sy
  ok : Bool
  ps : PS
  got : Bool
  deriving DecidableEq, Fintype

def ist0 : ISt := ⟨none, none, true, ps0, false⟩

abbrev IStmt := TM2.Stmt IΓ IL ISt

def insD : Ins := ⟨.no, .no, .no, .no, .no, .no⟩

/-- Whether the symbol popped from a replay stack is what the action expects. -/
def arChk : AR → Option RS → Bool
  | .ct, some .tk => true
  | .cm, some .mk => true
  | .ze, none => true
  | _, _ => false

/-- Code for one action on a replay stack `k` (with `IΓ k = RS`). -/
def arCode (k : IK) (hk : IΓ k = RS) (sel : ISt → AR) (next : IStmt) : IStmt :=
  .branch (fun s => decide (sel s = .mk ∨ sel s = .tk))
    (.push k (fun s => hk ▸ (if sel s = .mk then RS.mk else RS.tk)) next)
    (.branch (fun s => decide (sel s = .ct ∨ sel s = .cm ∨ sel s = .ze))
      (.pop k (fun s o => { s with ok := s.ok && arChk (sel s) (hk ▸ o) }) next)
      (.load (fun s => if sel s = .fl then { s with ok := false } else s) next))

/-- Code for one action on the bit-block stack. -/
def axCode (sel : ISt → AX) (next : IStmt) : IStmt :=
  .branch (fun s => decide (sel s = .qb false))
    (.push .Rx (fun _ => RS.mk) next)
    (.branch (fun s => decide (sel s = .qb true))
      (.push .Rx (fun _ => RS.mk) (.push .Rx (fun _ => RS.tk) next))
      (.branch (fun s => decide (sel s = .pb false))
        (.pop .Rx (fun s o => { s with ok := s.ok && decide (o = some RS.mk) }) next)
        (.branch (fun s => decide (sel s = .pb true))
          (.pop .Rx (fun s o => { s with ok := s.ok && decide (o = some RS.tk) })
            (.pop .Rx (fun s o => { s with ok := s.ok && decide (o = some RS.mk) }) next))
          (.branch (fun s => decide (sel s = .ze))
            (.pop .Rx (fun s o => { s with ok := s.ok && decide (o = none) }) next)
            next))))

def curI (s : ISt) : Ins := s.ins.getD insD

/-- The symbol of a loader push. -/
def lwSym : A6 → Sy
  | .lw y => y
  | _ => .t

/-- Code for the single-step loader actions. -/
def a6Code (next : IStmt) : IStmt :=
  .branch (fun s => decide ((curI s).a6 = .pc))
    (.push .C (fun _ => ()) next)
    (.branch (fun s => decide (∃ y, (curI s).a6 = .lw y))
      (.push .W2 (fun s => lwSym (curI s).a6) next)
      next)

/-- The symbol of a fetch push or comparison. -/
def a1Sym : A1 → Sy
  | .ld y => y
  | .ex y => y
  | _ => .s

/-- Code for the fetch action: single steps inline, loops by a jump. -/
def a1Code : IStmt :=
  .branch (fun s => decide (∃ y, (curI s).a1 = .ld y))
    (.push .B (fun s => a1Sym (curI s).a1) (.goto fun _ => .m2))
    (.branch (fun s => decide (∃ y, (curI s).a1 = .ex y))
      (.pop .A (fun s o => { s with ok := s.ok && decide (o = some (a1Sym (curI s).a1)) })
        (.push .B (fun s => a1Sym (curI s).a1) (.goto fun _ => .m2)))
      (.branch (fun s => decide ((curI s).a1 = .exrw))
        (.pop .A (fun s o => { s with ok := s.ok && decide (o = some Sy.s) })
          (.push .B (fun _ => Sy.s) (.goto fun s => if s.ok then .rw else .m2)))
        (.branch (fun s => decide ((curI s).a1 = .rw))
          (.goto fun _ => .rw)
          (.branch (fun s => decide ((curI s).a1 = .sk))
            (.goto fun _ => .sk)
            (.load (fun s => if (curI s).a1 = .fl then { s with ok := false } else s)
              (.goto fun _ => .m2))))))

/-- The program of the instruction machine. -/
def imProg : IL → IStmt
  | .main =>
    .pop .I (fun s o => { s with ins := o, ok := true })
      (.branch (fun s => s.ins.isNone)
        (.goto fun _ => .cl)
        (arCode .R2 rfl (fun s => (curI s).a2)
          (arCode .R3 rfl (fun s => (curI s).a3)
            (arCode .Rt rfl (fun s => (curI s).a4)
              (axCode (fun s => (curI s).a5)
                (a6Code a1Code))))))
  | .rw =>
    .pop .B (fun s o => { s with sym := o })
      (.branch (fun s => s.sym.isSome)
        (.push .A (fun s => s.sym.getD .t) (.goto fun _ => .rw))
        (.goto fun _ => .m2))
  | .sk =>
    .pop .A (fun s o => { s with sym := o })
      (.branch (fun s => s.sym.isSome)
        (.push .B (fun s => s.sym.getD .t)
          (.goto fun s => if s.sym = some Sy.s then .m2 else .sk))
        (.load (fun s => { s with ok := false }) (.goto fun _ => .m2)))
  | .m2 =>
    .branch (fun s => s.ok)
      (.branch (fun s => decide ((curI s).a6 = .fin))
        (.goto fun _ => .rv)
        (.goto fun _ => .main))
      (.goto fun _ => .cl)
  | .rv =>
    .pop .W2 (fun s o => { s with sym := o })
      (.branch (fun s => s.sym.isSome)
        (.push .W1 (fun s => s.sym.getD .t) (.goto fun _ => .rv))
        (.goto fun _ => .po))
  | .po =>
    .pop .C (fun s o => { s with got := o.isSome, ps := ps0 })
      (.branch (fun s => s.got)
        (.load (fun s => { s with got := false }) (.goto fun _ => .pi))
        (.goto fun _ => .main))
  | .pi =>
    .pop .W1 (fun s o => { s with sym := o })
      (.branch (fun s => s.sym.isSome)
        (arCode .Rp rfl (fun s => (pstep s.ps (s.sym.getD .t)).2.2)
          (.branch (fun s => (pstep s.ps (s.sym.getD .t)).2.1.isSome)
            (.push .W2 (fun s => ((pstep s.ps (s.sym.getD .t)).2.1).getD .t)
              (.load (fun s => { s with ps := (pstep s.ps (s.sym.getD .t)).1 })
                (.goto fun s => if s.ok then .pi else .cl)))
            (.load (fun s => { s with ps := (pstep s.ps (s.sym.getD .t)).1 })
              (.goto fun s => if s.ok then .pi else .cl))))
        (.pop .Rp (fun s o => { s with ok := s.ok && o.isNone })
          (.goto fun s => if s.ok then .rv else .cl)))
  | .cl =>
    .pop .I (fun s o => { s with got := o.isSome })
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_31
    (.pop .A (fun s o => { s with got := s.got || o.isSome })
    (.pop .B (fun s o => { s with got := s.got || o.isSome })
    (.pop .R2 (fun s o => { s with got := s.got || o.isSome })
    (.pop .R3 (fun s o => { s with got := s.got || o.isSome })
    (.pop .Rt (fun s o => { s with got := s.got || o.isSome })
    (.pop .Rx (fun s o => { s with got := s.got || o.isSome })
    (.pop .W1 (fun s o => { s with got := s.got || o.isSome })
    (.pop .W2 (fun s o => { s with got := s.got || o.isSome })
    (.pop .C (fun s o => { s with got := s.got || o.isSome })
    (.pop .Rp (fun s o => { s with got := s.got || o.isSome })
      (.branch (fun s => s.got)
        (.goto fun _ => .cl)
        (.push .O (fun s => s.ok) (.load (fun _ => ist0) .halt)))))))))))))

/-- The instruction machine. -/
def imM : FinTM2 where
  K := IK
  k₀ := .I
  k₁ := .O
  Γ := IΓ
  Λ := IL
  main := .main
  σ := ISt
  initialState := ist0
  Γk₀Fin := inferInstanceAs (Fintype Ins)
  m := imProg

end SP107

/-! Run of the instruction machine, part 1: the code blocks. -/

namespace SP107
open Turing

/-- What the code for a replay action does: whether it succeeded, and the stack afterwards. -/
def arExec : AR → List RS → Bool × List RS
  | .no, R => (true, R)
  | .mk, R => (true, RS.mk :: R)
  | .tk, R => (true, RS.tk :: R)
  | .ct, R => (decide (R.head? = some RS.tk), R.tail)
  | .cm, R => (decide (R.head? = some RS.mk), R.tail)
  | .ze, R => (decide (R.head? = none), R.tail)
  | .fl, R => (false, R)

private theorem wm__gh_jkivilin_6093df1e_31 : True := trivial

theorem arExec_true (a : AR) (R : List RS) (h : (arExec a R).1 = true) :
    arStep a R = some (arExec a R).2 := by
  cases a <;> first
    | rfl
    | (cases R with
       | nil => simp [arExec] at h ⊢ <;> rfl
       | cons r R => cases r <;> simp [arExec] at h ⊢ <;> rfl)

theorem arExec_false (a : AR) (R : List RS) (h : (arExec a R).1 = false) : arStep a R = none := by
  cases a <;> first
    | (simp [arExec] at h; done)
    | rfl
    | (cases R with
       | nil => simp [arExec] at h ⊢ <;> rfl
       | cons r R => cases r <;> simp [arExec] at h ⊢ <;> rfl)

theorem arCode_R2 (sel : ISt → AR) (next : IStmt) (s : ISt) (S : ∀ k, List (IΓ k)) :
    TM2.stepAux (arCode .R2 rfl sel next) s S =
      TM2.stepAux next { s with ok := s.ok && (arExec (sel s) (S .R2)).1 }
        (Function.update S .R2 (arExec (sel s) (S .R2)).2) := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  unfold arCode
  cases h : sel ⟨ins, sym, ok, ps, got⟩ <;>
    simp [TM2.stepAux, h, arExec, arChk, Function.update_eq_self] <;>
    (cases hS : S .R2 with
     | nil => simp [hS]
     | cons r R => cases r <;> simp [hS])

theorem arCode_R3 (sel : ISt → AR) (next : IStmt) (s : ISt) (S : ∀ k, List (IΓ k)) :
    TM2.stepAux (arCode .R3 rfl sel next) s S =
      TM2.stepAux next { s with ok := s.ok && (arExec (sel s) (S .R3)).1 }
        (Function.update S .R3 (arExec (sel s) (S .R3)).2) := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  unfold arCode
  cases h : sel ⟨ins, sym, ok, ps, got⟩ <;>
    simp [TM2.stepAux, h, arExec, arChk, Function.update_eq_self] <;>
    (cases hS : S .R3 with
     | nil => simp [hS]
     | cons r R => cases r <;> simp [hS])

theorem arCode_Rt (sel : ISt → AR) (next : IStmt) (s : ISt) (S : ∀ k, List (IΓ k)) :
    TM2.stepAux (arCode .Rt rfl sel next) s S =
      TM2.stepAux next { s with ok := s.ok && (arExec (sel s) (S .Rt)).1 }
        (Function.update S .Rt (arExec (sel s) (S .Rt)).2) := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  unfold arCode
  cases h : sel ⟨ins, sym, ok, ps, got⟩ <;>
    simp [TM2.stepAux, h, arExec, arChk, Function.update_eq_self] <;>
    (cases hS : S .Rt with
     | nil => simp [hS]
     | cons r R => cases r <;> simp [hS])

theorem arCode_Rp (sel : ISt → AR) (next : IStmt) (s : ISt) (S : ∀ k, List (IΓ k)) :
    TM2.stepAux (arCode .Rp rfl sel next) s S =
      TM2.stepAux next { s with ok := s.ok && (arExec (sel s) (S .Rp)).1 }
        (Function.update S .Rp (arExec (sel s) (S .Rp)).2) := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  unfold arCode
  cases h : sel ⟨ins, sym, ok, ps, got⟩ <;>
    simp [TM2.stepAux, h, arExec, arChk, Function.update_eq_self] <;>
    (cases hS : S .Rp with
     | nil => simp [hS]
     | cons r R => cases r <;> simp [hS])

end SP107

namespace SP107
open Turing

/-- What the code for a bit-block action does. -/
def axExec : AX → List RS → Bool × List RS
  | .no, R => (true, R)
  | .qb false, R => (true, RS.mk :: R)
  | .qb true, R => (true, RS.tk :: RS.mk :: R)
  | .pb false, R => (decide (R.head? = some RS.mk), R.tail)
  | .pb true, R => (decide (R.head? = some RS.tk) && decide (R.tail.head? = some RS.mk), R.tail.tail)
  | .ze, R => (decide (R.head? = none), R.tail)

theorem axExec_true (a : AX) (R : List RS) (h : (axExec a R).1 = true) :
    axStep a R = some (axExec a R).2 := by
  rcases a with _ | b | b | _
  · rfl
  · cases b <;> rfl
  · cases b
    · cases R with
      | nil => simp [axExec] at h
      | cons r R => cases r <;> simp [axExec] at h ⊢ <;> rfl
    · cases R with
      | nil => simp [axExec] at h
      | cons r R =>
        cases r
        · simp [axExec] at h
        · cases R with
          | nil => simp [axExec] at h
          | cons r' R => cases r' <;> simp [axExec] at h ⊢ <;> rfl
  · cases R with
    | nil => rfl
    | cons r R => simp [axExec] at h

theorem axExec_false (a : AX) (R : List RS) (h : (axExec a R).1 = false) : axStep a R = none := by
  rcases a with _ | b | b | _
  · simp [axExec] at h
  · cases b <;> simp [axExec] at h
  · cases b
    · cases R with
      | nil => rfl
      | cons r R => cases r <;> simp [axExec] at h ⊢ <;> rfl
    · cases R with
      | nil => rfl
      | cons r R =>
        cases r
        · rfl
        · cases R with
          | nil => rfl
          | cons r' R => cases r' <;> simp [axExec] at h ⊢ <;> rfl
  · cases R with
    | nil => simp [axExec] at h
    | cons r R => rfl

theorem axCode_spec (sel : ISt → AX) (next : IStmt) (s : ISt) (S : ∀ k, List (IΓ k)) :
    TM2.stepAux (axCode sel next) s S =
      TM2.stepAux next { s with ok := s.ok && (axExec (sel s) (S .Rx)).1 }
        (Function.update S .Rx (axExec (sel s) (S .Rx)).2) := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  unfold axCode
  rcases h : sel ⟨ins, sym, ok, ps, got⟩ with _ | b | b | _
  · simp [TM2.stepAux, h, axExec, Function.update_eq_self]
  · cases b <;> simp [TM2.stepAux, h, axExec]
  · cases b
    · simp [TM2.stepAux, h, axExec]
    · simp [TM2.stepAux, h, axExec, Bool.and_assoc]
  · simp [TM2.stepAux, h, axExec]

/-- The stacks after the single-step loader actions. -/
def a6Stk (a : A6) (S : ∀ k, List (IΓ k)) : ∀ k, List (IΓ k) :=
  match a with
  | .pc => Function.update S .C (() :: S .C)
  | .lw y => Function.update S .W2 (y :: S .W2)
  | _ => S

theorem a6Code_spec (next : IStmt) (s : ISt) (S : ∀ k, List (IΓ k)) :
    TM2.stepAux (a6Code next) s S = TM2.stepAux next s (a6Stk (curI s).a6 S) := by
  unfold a6Code
  cases h : (curI s).a6 <;> simp [TM2.stepAux, h, a6Stk, lwSym]

end SP107

/-! Run of the instruction machine, part 2: the stacks as a record; the main label. -/

namespace SP107
open Turing

/-- The twelve stacks. -/
structure SK where
  I : List Ins
  A : List Sy
  B : List Sy
  R2 : List RS
  R3 : List RS
  Rt : List RS
  Rx : List RS
  W1 : List Sy
  W2 : List Sy
  C : List Unit
  Rp : List RS
  O : List Bool

/-- The stacks as a function of the stack name. -/
def SK.f (σ : SK) : ∀ k, List (IΓ k)
  | .I => σ.I
  | .A => σ.A
  | .B => σ.B
  | .R2 => σ.R2
  | .R3 => σ.R3
  | .Rt => σ.Rt
  | .Rx => σ.Rx
  | .W1 => σ.W1
  | .W2 => σ.W2
  | .C => σ.C
  | .Rp => σ.Rp
  | .O => σ.O

@[simp] theorem SK.f_I (σ : SK) : σ.f .I = σ.I := rfl
@[simp] theorem SK.f_A (σ : SK) : σ.f .A = σ.A := rfl
@[simp] theorem SK.f_B (σ : SK) : σ.f .B = σ.B := rfl
@[simp] theorem SK.f_R2 (σ : SK) : σ.f .R2 = σ.R2 := rfl
@[simp] theorem SK.f_R3 (σ : SK) : σ.f .R3 = σ.R3 := rfl
@[simp] theorem SK.f_Rt (σ : SK) : σ.f .Rt = σ.Rt := rfl
@[simp] theorem SK.f_Rx (σ : SK) : σ.f .Rx = σ.Rx := rfl
@[simp] theorem SK.f_W1 (σ : SK) : σ.f .W1 = σ.W1 := rfl
@[simp] theorem SK.f_W2 (σ : SK) : σ.f .W2 = σ.W2 := rfl
@[simp] theorem SK.f_C (σ : SK) : σ.f .C = σ.C := rfl
@[simp] theorem SK.f_Rp (σ : SK) : σ.f .Rp = σ.Rp := rfl
@[simp] theorem SK.f_O (σ : SK) : σ.f .O = σ.O := rfl
@[simp] theorem SK.upd_I (σ : SK) (v : List Ins) :
    Function.update σ.f .I v = ({ σ with I := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_A (σ : SK) (v : List Sy) :
    Function.update σ.f .A v = ({ σ with A := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_B (σ : SK) (v : List Sy) :
    Function.update σ.f .B v = ({ σ with B := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_R2 (σ : SK) (v : List RS) :
    Function.update σ.f .R2 v = ({ σ with R2 := v } : SK).f := by
  funext k; cases k <;> rfl
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_32
@[simp] theorem SK.upd_R3 (σ : SK) (v : List RS) :
    Function.update σ.f .R3 v = ({ σ with R3 := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_Rt (σ : SK) (v : List RS) :
    Function.update σ.f .Rt v = ({ σ with Rt := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_Rx (σ : SK) (v : List RS) :
    Function.update σ.f .Rx v = ({ σ with Rx := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_W1 (σ : SK) (v : List Sy) :
    Function.update σ.f .W1 v = ({ σ with W1 := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_W2 (σ : SK) (v : List Sy) :
    Function.update σ.f .W2 v = ({ σ with W2 := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_C (σ : SK) (v : List Unit) :
    Function.update σ.f .C v = ({ σ with C := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_Rp (σ : SK) (v : List RS) :
    Function.update σ.f .Rp v = ({ σ with Rp := v } : SK).f := by
  funext k; cases k <;> rfl
@[simp] theorem SK.upd_O (σ : SK) (v : List Bool) :
    Function.update σ.f .O v = ({ σ with O := v } : SK).f := by
  funext k; cases k <;> rfl

/-- The configuration after the fetch action. -/
def a1Out (a : A1) (s : ISt) (σ : SK) : TM2.Cfg IΓ IL ISt :=
  match a with
  | .no => ⟨some .m2, s, σ.f⟩
  | .ld y => ⟨some .m2, s, ({ σ with B := y :: σ.B } : SK).f⟩
  | .ex y => ⟨some .m2, { s with ok := s.ok && decide (σ.A.head? = some y) },
      ({ σ with A := σ.A.tail, B := y :: σ.B } : SK).f⟩
  | .exrw => ⟨some (if s.ok && decide (σ.A.head? = some Sy.s) then .rw else .m2),
      { s with ok := s.ok && decide (σ.A.head? = some Sy.s) },
      ({ σ with A := σ.A.tail, B := Sy.s :: σ.B } : SK).f⟩
  | .rw => ⟨some .rw, s, σ.f⟩
  | .sk => ⟨some .sk, s, σ.f⟩
  | .fl => ⟨some .m2, { s with ok := false }, σ.f⟩

private theorem wm__gh_jkivilin_6093df1e_32 : True := trivial

theorem a1Code_spec (s : ISt) (σ : SK) :
    TM2.stepAux a1Code s σ.f = a1Out (curI s).a1 s σ := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  unfold a1Code
  cases h : (curI ⟨ins, sym, ok, ps, got⟩).a1 with
  | exrw =>
    have h' : (ins.getD insD).a1 = A1.exrw := h
    cases ok <;>
      (cases hA : σ.A with
       | nil => simp [TM2.stepAux, h', a1Out, curI, hA]
       | cons y A => cases y <;> simp [TM2.stepAux, h', a1Out, curI, hA])
  | _ => simp [TM2.stepAux, h, a1Out, a1Sym, curI] <;> simp_all [curI]

/-- The stacks after the single-step loader actions, as a record. -/
def a6SK (a : A6) (σ : SK) : SK :=
  match a with
  | .pc => { σ with C := () :: σ.C }
  | .lw y => { σ with W2 := y :: σ.W2 }
  | _ => σ

theorem a6Stk_f (a : A6) (σ : SK) : a6Stk a σ.f = (a6SK a σ).f := by
  cases a <;> simp [a6Stk, a6SK]

end SP107

namespace SP107
open Turing

/-- The record of stacks after the inline part of an instruction. -/
def inlSK (i : Ins) (I' : List Ins) (σ : SK) : SK :=
  a6SK i.a6 ⟨I', σ.A, σ.B, (arExec i.a2 σ.R2).2, (arExec i.a3 σ.R3).2, (arExec i.a4 σ.Rt).2,
    (axExec i.a5 σ.Rx).2, σ.W1, σ.W2, σ.C, σ.Rp, σ.O⟩

/-- Whether the inline replay actions of an instruction all succeed. -/
def inlOk (i : Ins) (σ : SK) : Bool :=
  (arExec i.a2 σ.R2).1 && (arExec i.a3 σ.R3).1 && (arExec i.a4 σ.Rt).1 && (axExec i.a5 σ.Rx).1

/-- One step from the main label with an instruction on the input stack. -/
theorem main_step (s : ISt) (σ : SK) (i : Ins) (I' : List Ins) (hI : σ.I = i :: I') :
    TM2.stepAux (imProg .main) s σ.f =
      a1Out i.a1 ⟨some i, s.sym, inlOk i σ, s.ps, s.got⟩ (inlSK i I' σ) := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  simp only [imProg, TM2.stepAux, SK.f_I, hI, List.head?_cons, List.tail_cons, SK.upd_I,
    Option.isNone_some, Bool.cond_false]
  rw [arCode_R2]
  simp only [SK.f_R2, SK.upd_R2]
  rw [arCode_R3]
  simp only [SK.f_R3, SK.upd_R3]
  rw [arCode_Rt]
  simp only [SK.f_Rt, SK.upd_Rt]
  rw [axCode_spec]
  simp only [SK.f_Rx, SK.upd_Rx]
  rw [a6Code_spec, a6Stk_f, a1Code_spec]
  simp [curI, inlOk, inlSK, Bool.and_assoc]

/-- One step from the main label at the end of the input. -/
theorem main_nil (s : ISt) (σ : SK) (hI : σ.I = []) :
    TM2.stepAux (imProg .main) s σ.f = ⟨some .cl, { s with ins := none, ok := true }, σ.f⟩ := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  have e : ({ σ with I := [] } : SK) = σ := by cases σ; simp_all
  simp [imProg, TM2.stepAux, hI, e]

end SP107

/-! Run of the instruction machine, part 3: the simple loops. -/

namespace SP107
open Turing

abbrev ICfg := TM2.Cfg IΓ IL ISt

/-- `c'` is reached from `c` in exactly `n` steps. -/
def Reach (n : ℕ) (c c' : ICfg) : Prop :=
  (flip bind (TM2.step imProg))^[n] (some c) = some c'

theorem Reach.refl (c : ICfg) : Reach 0 c c := rfl

theorem Reach.trans {a b : ℕ} {x y z : ICfg} (h₁ : Reach a x y) (h₂ : Reach b y z) :
    Reach (a + b) x z := by
  unfold Reach at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Reach.step (l : IL) (s : ISt) (S : ∀ k, List (IΓ k)) :
    Reach 1 ⟨some l, s, S⟩ (TM2.stepAux (imProg l) s S) := rfl

/-- The rewind loop: move `B` onto `A`. -/
theorem rw_loop : ∀ (b : List Sy) (s : ISt) (σ : SK), σ.B = b →
    Reach (b.length + 1) ⟨some .rw, s, σ.f⟩
      ⟨some .m2, { s with sym := none }, ({ σ with A := b.reverse ++ σ.A, B := [] } : SK).f⟩ := by
  intro b
  induction b with
  | nil =>
    intro s σ hB
    have e : TM2.stepAux (imProg .rw) s σ.f =
        ⟨some .m2, { s with sym := none }, ({ σ with A := [].reverse ++ σ.A, B := [] } : SK).f⟩ := by
      simp [imProg, TM2.stepAux, hB]
    rw [← e]; exact Reach.step _ _ _
  | cons y b ih =>
    intro s σ hB
    have e : TM2.stepAux (imProg .rw) s σ.f =
        ⟨some .rw, { s with sym := some y }, ({ σ with A := y :: σ.A, B := b } : SK).f⟩ := by
      simp [imProg, TM2.stepAux, hB]
    have h1 : Reach 1 ⟨some .rw, s, σ.f⟩
        ⟨some .rw, { s with sym := some y }, ({ σ with A := y :: σ.A, B := b } : SK).f⟩ := by
      rw [← e]; exact Reach.step _ _ _
    have h2 := ih { s with sym := some y } ({ σ with A := y :: σ.A, B := b } : SK) rfl
    have := h1.trans h2
    rw [List.length_cons, Nat.add_comm]
    simpa using this

/-- The transcript rewind loop: move `W2` onto `W1`, then go to the pass counter. -/
theorem rv_loop : ∀ (b : List Sy) (s : ISt) (σ : SK), σ.W2 = b →
    Reach (b.length + 1) ⟨some .rv, s, σ.f⟩
      ⟨some .po, { s with sym := none }, ({ σ with W1 := b.reverse ++ σ.W1, W2 := [] } : SK).f⟩ := by
  intro b
  induction b with
  | nil =>
    intro s σ hB
    have e : TM2.stepAux (imProg .rv) s σ.f =
        ⟨some .po, { s with sym := none }, ({ σ with W1 := [].reverse ++ σ.W1, W2 := [] } : SK).f⟩ := by
      simp [imProg, TM2.stepAux, hB]
    rw [← e]; exact Reach.step _ _ _
  | cons y b ih =>
    intro s σ hB
    have e : TM2.stepAux (imProg .rv) s σ.f =
        ⟨some .rv, { s with sym := some y }, ({ σ with W1 := y :: σ.W1, W2 := b } : SK).f⟩ := by
      simp [imProg, TM2.stepAux, hB]
    have h1 : Reach 1 ⟨some .rv, s, σ.f⟩
        ⟨some .rv, { s with sym := some y }, ({ σ with W1 := y :: σ.W1, W2 := b } : SK).f⟩ := by
      rw [← e]; exact Reach.step _ _ _
    have h2 := ih { s with sym := some y } ({ σ with W1 := y :: σ.W1, W2 := b } : SK) rfl
    have := h1.trans h2
    rw [List.length_cons, Nat.add_comm]
    simpa using this

/-- The skip loop when an item end is found. -/
theorem sk_loop_some : ∀ (A : List Sy) (s : ISt) (σ : SK) (A' B' : List Sy), σ.A = A →
    skipItem A σ.B = some (A', B') →
    ∃ n, n ≤ A.length ∧ Reach n ⟨some .sk, s, σ.f⟩
      ⟨some .m2, { s with sym := some Sy.s }, ({ σ with A := A', B := B' } : SK).f⟩ := by
  intro A
  induction A with
  | nil => intro s σ A' B' _ h; simp [skipItem] at h
  | cons y A ih =>
    intro s σ A' B' hA h
    by_cases hy : y = Sy.s
    · subst hy
      simp only [skipItem, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : TM2.stepAux (imProg .sk) s σ.f =
          ⟨some .m2, { s with sym := some Sy.s }, ({ σ with A := A, B := Sy.s :: σ.B } : SK).f⟩ := by
        simp [imProg, TM2.stepAux, hA]
      exact ⟨1, by simp, by rw [← e]; exact Reach.step _ _ _⟩
    · simp only [skipItem, ifn hy] at h
      have e : TM2.stepAux (imProg .sk) s σ.f =
          ⟨some .sk, { s with sym := some y }, ({ σ with A := A, B := y :: σ.B } : SK).f⟩ := by
        simp [imProg, TM2.stepAux, hA, hy]
      have h1 : Reach 1 ⟨some .sk, s, σ.f⟩
          ⟨some .sk, { s with sym := some y }, ({ σ with A := A, B := y :: σ.B } : SK).f⟩ := by
        rw [← e]; exact Reach.step _ _ _
      obtain ⟨n, hn, h2⟩ := ih { s with sym := some y } ({ σ with A := A, B := y :: σ.B } : SK)
        A' B' rfl h
      exact ⟨1 + n, by simp; omega, by simpa using h1.trans h2⟩

/-- The skip loop when the stack runs out: failure. -/
theorem sk_loop_none : ∀ (A : List Sy) (s : ISt) (σ : SK), σ.A = A → skipItem A σ.B = none →
    ∃ σ' : SK, σ'.O = σ.O ∧ Reach (A.length + 1) ⟨some .sk, s, σ.f⟩
      ⟨some .m2, { s with sym := none, ok := false }, σ'.f⟩ := by
  intro A
  induction A with
  | nil =>
    intro s σ hA _
    have e : TM2.stepAux (imProg .sk) s σ.f =
        ⟨some .m2, { s with sym := none, ok := false }, ({ σ with A := [] } : SK).f⟩ := by
      simp [imProg, TM2.stepAux, hA]
    exact ⟨{ σ with A := [] }, rfl, by rw [← e]; exact Reach.step _ _ _⟩
  | cons y A ih =>
    intro s σ hA h
    by_cases hy : y = Sy.s
    · subst hy; simp [skipItem] at h
    · simp only [skipItem, ifn hy] at h
      have e : TM2.stepAux (imProg .sk) s σ.f =
          ⟨some .sk, { s with sym := some y }, ({ σ with A := A, B := y :: σ.B } : SK).f⟩ := by
        simp [imProg, TM2.stepAux, hA, hy]
      have h1 : Reach 1 ⟨some .sk, s, σ.f⟩
          ⟨some .sk, { s with sym := some y }, ({ σ with A := A, B := y :: σ.B } : SK).f⟩ := by
        rw [← e]; exact Reach.step _ _ _
      obtain ⟨σ', hI, h2⟩ := ih { s with sym := some y } ({ σ with A := A, B := y :: σ.B } : SK)
        rfl h
      refine ⟨σ', hI, ?_⟩
      have := h1.trans h2
      rw [List.length_cons, Nat.add_comm]
      simpa [Nat.add_comm] using this

end SP107

/-! Run of the instruction machine, part 4: the dispatch label, the pass loop, the cleanup. -/

namespace SP107
open Turing

theorem m2_step (s : ISt) (σ : SK) :
    TM2.stepAux (imProg .m2) s σ.f =
      ⟨some (if s.ok then (if (curI s).a6 = .fin then .rv else .main) else .cl), s, σ.f⟩ := by
  cases hok : s.ok <;> by_cases hf : (curI s).a6 = .fin <;> simp [imProg, TM2.stepAux, hok, hf]

theorem po_step_nil (s : ISt) (σ : SK) (hC : σ.C = []) :
    TM2.stepAux (imProg .po) s σ.f = ⟨some .main, { s with got := false, ps := ps0 }, σ.f⟩ := by
  have e : ({ σ with C := [] } : SK) = σ := by cases σ; simp_all
  simp [imProg, TM2.stepAux, hC, e]

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_33
private theorem wm__gh_jkivilin_6093df1e_33 : True := trivial

theorem po_step_cons (s : ISt) (σ : SK) (C' : List Unit) (hC : σ.C = () :: C') :
    TM2.stepAux (imProg .po) s σ.f =
      ⟨some .pi, { s with got := false, ps := ps0 }, ({ σ with C := C' } : SK).f⟩ := by
  simp [imProg, TM2.stepAux, hC]

/-- One step of the pass loop on a symbol. -/
theorem pi_step_cons (s : ISt) (σ : SK) (y : Sy) (W : List Sy) (hW : σ.W1 = y :: W) :
    TM2.stepAux (imProg .pi) s σ.f =
      ⟨some (if s.ok && (arExec (pstep s.ps y).2.2 σ.Rp).1 then .pi else .cl),
        { s with sym := some y, ok := s.ok && (arExec (pstep s.ps y).2.2 σ.Rp).1,
                 ps := (pstep s.ps y).1 },
        ({ σ with W1 := W, Rp := (arExec (pstep s.ps y).2.2 σ.Rp).2,
                  W2 := (match (pstep s.ps y).2.1 with | some z => z :: σ.W2 | none => σ.W2) } : SK).f⟩ := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  simp only [imProg, TM2.stepAux, SK.f_W1, hW, List.head?_cons, List.tail_cons, SK.upd_W1,
    Option.isSome_some, cond_true]
  rw [arCode_Rp]
  simp only [SK.f_Rp, SK.upd_Rp, Option.getD_some]
  cases ho : (pstep ps y).2.1 <;> simp [TM2.stepAux, ho]

/-- The end of a pass: the pass stack must be empty. -/
theorem pi_step_nil (s : ISt) (σ : SK) (hW : σ.W1 = []) :
    TM2.stepAux (imProg .pi) s σ.f =
      ⟨some (if s.ok && σ.Rp.head?.isNone then .rv else .cl),
        { s with sym := none, ok := s.ok && σ.Rp.head?.isNone },
        ({ σ with W1 := [], Rp := σ.Rp.tail } : SK).f⟩ := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  simp [imProg, TM2.stepAux, hW]

end SP107

namespace SP107
open Turing

/-- The stacks after one step of the pass loop on the symbol `y`. -/
def piSK (s : ISt) (σ : SK) (y : Sy) (W : List Sy) : SK :=
  ⟨σ.I, σ.A, σ.B, σ.R2, σ.R3, σ.Rt, σ.Rx, W,
    (match (pstep s.ps y).2.1 with | some z => z :: σ.W2 | none => σ.W2), σ.C,
    (arExec (pstep s.ps y).2.2 σ.Rp).2, σ.O⟩

/-- The pass loop when the pass succeeds. -/
theorem pi_loop_some : ∀ (W : List Sy) (s : ISt) (σ : SK) (p' : PS) (W2' : List Sy) (R' : List RS),
    σ.W1 = W → s.ok = true → passS s.ps W σ.W2 σ.Rp = some (p', W2', R') →
    ∃ s' : ISt, s'.ok = true ∧ s'.ins = s.ins ∧
      Reach W.length ⟨some .pi, s, σ.f⟩
        ⟨some .pi, s', ({ σ with W1 := [], W2 := W2', Rp := R' } : SK).f⟩ := by
  intro W
  induction W with
  | nil =>
    intro s σ p' W2' R' hW hok h
    simp only [passS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have e : ({ σ with W1 := [], W2 := σ.W2, Rp := σ.Rp } : SK) = σ := by cases σ; simp_all
    exact ⟨s, hok, rfl, by rw [e]; exact Reach.refl _⟩
  | cons y W ih =>
    intro s σ p' W2' R' hW hok h
    rw [passS_cons] at h
    cases hx : (arExec (pstep s.ps y).2.2 σ.Rp).1 with
    | false => rw [arExec_false _ _ hx] at h; simp at h
    | true =>
      rw [arExec_true _ _ hx] at h
      simp only [Option.bind_some] at h
      have e := pi_step_cons s σ y W hW
      rw [hok, hx] at e
      simp only [Bool.and_self, ite_true] at e
      have h1 := Reach.step .pi s σ.f
      rw [e] at h1
      obtain ⟨s', hs1, hs2, h2⟩ := ih ({ s with sym := some y, ok := true, ps := (pstep s.ps y).1 } : ISt)
        (piSK s σ y W) p' W2' R' rfl rfl h
      refine ⟨s', hs1, hs2, ?_⟩
      have := h1.trans h2
      rw [List.length_cons, Nat.add_comm]
      exact this

/-- The pass loop when the pass fails: the cleanup label is reached with the failure flag. -/
theorem pi_loop_none : ∀ (W : List Sy) (s : ISt) (σ : SK), σ.W1 = W → s.ok = true →
    passS s.ps W σ.W2 σ.Rp = none →
    ∃ (n : ℕ) (s' : ISt) (σ' : SK), s'.ok = false ∧ σ'.O = σ.O ∧
      Reach n ⟨some .pi, s, σ.f⟩ ⟨some .cl, s', σ'.f⟩ := by
  intro W
  induction W with
  | nil => intro s σ _ _ h; simp [passS] at h
  | cons y W ih =>
    intro s σ hW hok h
    rw [passS_cons] at h
    have e := pi_step_cons s σ y W hW
    have h1 := Reach.step .pi s σ.f
    rw [e] at h1
    cases hx : (arExec (pstep s.ps y).2.2 σ.Rp).1 with
    | false =>
      rw [hok, hx] at h1
      simp only [Bool.and_false, Bool.false_eq_true, ite_false] at h1
      exact ⟨1, ({ s with sym := some y, ok := false, ps := (pstep s.ps y).1 } : ISt),
        (piSK s σ y W), rfl, rfl, h1⟩
    | true =>
      rw [arExec_true _ _ hx] at h
      simp only [Option.bind_some] at h
      rw [hok, hx] at h1
      simp only [Bool.and_self, ite_true] at h1
      obtain ⟨n, s', σ', hs, hO, h2⟩ := ih ({ s with sym := some y, ok := true, ps := (pstep s.ps y).1 } : ISt)
        (piSK s σ y W) rfl rfl h
      exact ⟨1 + n, s', σ', hs, hO, h1.trans h2⟩

theorem passS_length : ∀ (W : List Sy) (p : PS) (W2 : List Sy) (R : List RS) (r : PS × List Sy × List RS),
    passS p W W2 R = some r → r.2.1.length ≤ W.length + W2.length := by
  intro W
  induction W with
  | nil => intro p W2 R r h; simp only [passS, Option.some.injEq] at h; subst h; simp
  | cons y W ih =>
    intro p W2 R r h
    rw [passS_cons] at h
    cases hx : arStep (pstep p y).2.2 R with
    | none => rw [hx] at h; simp at h
    | some R' =>
      rw [hx] at h
      have := ih _ _ _ r h
      cases ho : (pstep p y).2.1 <;> simp only [ho, List.length_cons] at this ⊢ <;> omega

end SP107

namespace SP107
open Turing

theorem SK.eta_C_W1 (σ : SK) : ({ σ with C := σ.C, W1 := σ.W1 } : SK) = σ := by cases σ; rfl

/-- The passes: from the pass-counter label, `c` stack passes. -/
theorem po_loop : ∀ (c : ℕ) (s : ISt) (σ : SK), σ.C = List.replicate c () → σ.W2 = [] →
    σ.Rp = [] → s.ok = true →
    (∀ W', passes c σ.W1 = some W' → ∃ (n : ℕ) (s' : ISt), n ≤ c * (2 * σ.W1.length + 3) + 1 ∧
        Reach n ⟨some .po, s, σ.f⟩ ⟨some .main, s', ({ σ with C := [], W1 := W' } : SK).f⟩) ∧
    (passes c σ.W1 = none → ∃ (n : ℕ) (s' : ISt) (σ' : SK), s'.ok = false ∧ σ'.O = σ.O ∧
        Reach n ⟨some .po, s, σ.f⟩ ⟨some .cl, s', σ'.f⟩) := by
  intro c
  induction c with
  | zero =>
    intro s σ hC hW2 hRp hok
    have hC' : σ.C = [] := by simpa using hC
    have h1 := Reach.step .po s σ.f
    rw [po_step_nil s σ hC'] at h1
    refine ⟨?_, by simp [passes]⟩
    intro W' hW'
    simp only [passes, Option.some.injEq] at hW'
    subst hW'
    have e : ({ σ with C := [], W1 := σ.W1 } : SK) = σ := by rw [← hC']
    have h1' : Reach 1 ⟨some .po, s, σ.f⟩ ⟨some .main, ({ s with got := false, ps := ps0 } : ISt),
        ({ σ with C := [], W1 := σ.W1 } : SK).f⟩ := by rw [e]; exact h1
    exact ⟨1, _, by omega, h1'⟩
  | succ c ih =>
    intro s σ hC hW2 hRp hok
    have hC' : σ.C = () :: List.replicate c () := by rw [hC, List.replicate_succ]
    have h1 := Reach.step .po s σ.f
    rw [po_step_cons s σ _ hC'] at h1
    -- the pass itself
    have hpass : pass ps0 σ.W1 [] [] = (passS ps0 σ.W1 [] []).map (fun r => (r.2.1, r.2.2)) :=
      pass_eq _ _ _ _
    cases hp : passS ps0 σ.W1 [] [] with
    | none =>
      refine ⟨fun W' hW' => by simp [passes, hpass, hp] at hW', fun _ => ?_⟩
      obtain ⟨n, s', σ', hs, hO, h2⟩ := pi_loop_none σ.W1
        ({ s with got := false, ps := ps0 } : ISt)
        ({ σ with C := List.replicate c () } : SK) rfl hok (by simpa [hW2, hRp] using hp)
      exact ⟨1 + n, s', σ', hs, hO, h1.trans h2⟩
    | some r =>
      obtain ⟨p', W2', R'⟩ := r
      obtain ⟨s2, hs2, -, h2⟩ := pi_loop_some σ.W1
        ({ s with got := false, ps := ps0 } : ISt)
        ({ σ with C := List.replicate c () } : SK) p' W2' R' rfl hok
        (by simpa [hW2, hRp] using hp)
      have hlen := passS_length _ _ _ _ _ hp
      simp only [List.length_nil, Nat.add_zero] at hlen
      have h3 := Reach.step .pi s2
        ({ σ with C := List.replicate c (), W1 := [], W2 := W2', Rp := R' } : SK).f
      rw [pi_step_nil _ _ rfl, hs2] at h3
      cases R' with
      | cons r R'' =>
        refine ⟨fun W' hW' => by simp [passes, hpass, hp] at hW', fun _ => ?_⟩
        simp only [List.head?_cons, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
          ite_false] at h3
        exact ⟨_, ({ s2 with sym := none, ok := false } : ISt),
          ({ σ with C := List.replicate c (), W1 := [], W2 := W2', Rp := R'' } : SK), rfl, rfl,
          (h1.trans h2).trans h3⟩
      | nil =>
        simp only [List.head?_nil, Option.isNone_none, Bool.and_self, ite_true, List.tail_nil] at h3
        have h4 := rv_loop W2' ({ s2 with sym := none, ok := true } : ISt)
          ({ σ with C := List.replicate c (), W1 := [], W2 := W2', Rp := [] } : SK) rfl
        obtain ⟨ihs, ihn⟩ := ih ({ s2 with sym := none, ok := true } : ISt)
          ({ σ with C := List.replicate c (), W1 := W2'.reverse ++ [], W2 := [], Rp := [] } : SK)
          rfl rfl rfl rfl
        have hps : passes (c + 1) σ.W1 = passes c (W2'.reverse ++ []) := by
          simp [passes, hpass, hp]
        refine ⟨?_, ?_⟩
        · intro W' hW'
          rw [hps] at hW'
          obtain ⟨n, s', hn, h5⟩ := ihs W' hW'
          refine ⟨1 + σ.W1.length + 1 + (W2'.length + 1) + n, s', ?_, ?_⟩
          · simp only [List.append_nil, List.length_reverse] at hn
            have : c * (2 * W2'.length + 3) ≤ c * (2 * σ.W1.length + 3) :=
              Nat.mul_le_mul_left _ (by omega)
            rw [Nat.succ_mul]
            omega
          · have e2 : ({ σ with C := [], W1 := W', W2 := [], Rp := [] } : SK) =
                ({ σ with C := [], W1 := W' } : SK) := by
              cases σ; simp_all
            rw [← e2]
            exact (((h1.trans h2).trans h3).trans h4).trans h5
        · intro hnone
          rw [hps] at hnone
          obtain ⟨n, s', σ', hs, hO, h5⟩ := ihn hnone
          exact ⟨_, s', σ', hs, hO, (((h1.trans h2).trans h3).trans h4).trans h5⟩

end SP107

/-! Run of the instruction machine, part 5: the cleanup. -/

namespace SP107
open Turing

/-- Every stack but the output loses its top symbol. -/
def SK.tl (σ : SK) : SK :=
  ⟨σ.I.tail, σ.A.tail, σ.B.tail, σ.R2.tail, σ.R3.tail, σ.Rt.tail, σ.Rx.tail, σ.W1.tail, σ.W2.tail, σ.C.tail, σ.Rp.tail, σ.O⟩

/-- Some stack other than the output is nonempty. -/
def SK.got (σ : SK) : Bool :=
  σ.I.head?.isSome || σ.A.head?.isSome || σ.B.head?.isSome || σ.R2.head?.isSome || σ.R3.head?.isSome || σ.Rt.head?.isSome || σ.Rx.head?.isSome || σ.W1.head?.isSome || σ.W2.head?.isSome || σ.C.head?.isSome || σ.Rp.head?.isSome

/-- Total size of the stacks other than the output. -/
def SK.size (σ : SK) : ℕ :=
  σ.I.length + σ.A.length + σ.B.length + σ.R2.length + σ.R3.length + σ.Rt.length + σ.Rx.length + σ.W1.length + σ.W2.length + σ.C.length + σ.Rp.length

theorem cl_step (s : ISt) (σ : SK) :
    TM2.stepAux (imProg .cl) s σ.f =
      if σ.got then ⟨some .cl, { s with got := true }, σ.tl.f⟩
      else ⟨none, ist0, ({ σ.tl with O := s.ok :: σ.O } : SK).f⟩ := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  cases hg : σ.got
  · simp only [SK.got, Bool.or_eq_false_iff] at hg
    simp [imProg, TM2.stepAux, SK.tl, hg]
  · simp only [imProg, TM2.stepAux, SK.f_I, SK.f_A, SK.f_B, SK.f_R2, SK.f_R3, SK.f_Rt, SK.f_Rx,
      SK.f_W1, SK.f_W2, SK.f_C, SK.f_Rp, SK.upd_I, SK.upd_A, SK.upd_B, SK.upd_R2, SK.upd_R3,
      SK.upd_Rt, SK.upd_Rx, SK.upd_W1, SK.upd_W2, SK.upd_C, SK.upd_Rp]
    have hg' : (σ.I.head?.isSome || σ.A.head?.isSome || σ.B.head?.isSome || σ.R2.head?.isSome || σ.R3.head?.isSome || σ.Rt.head?.isSome || σ.Rx.head?.isSome || σ.W1.head?.isSome || σ.W2.head?.isSome || σ.C.head?.isSome || σ.Rp.head?.isSome) = true := hg
    simp [hg', SK.tl]

theorem head_isSome_false {α : Type} (l : List α) (h : l.head?.isSome = false) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => simp at h

theorem SK.got_false (σ : SK) (h : σ.got = false) :
    σ.tl = ⟨[], [], [], [], [], [], [], [], [], [], [], σ.O⟩ := by
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_34
  simp only [SK.got, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  simp [SK.tl, head_isSome_false _ h1, head_isSome_false _ h2, head_isSome_false _ h3,
    head_isSome_false _ h4, head_isSome_false _ h5, head_isSome_false _ h6,
    head_isSome_false _ h7, head_isSome_false _ h8, head_isSome_false _ h9,
    head_isSome_false _ h10, head_isSome_false _ h11]

private theorem wm__gh_jkivilin_6093df1e_34 : True := trivial

theorem tail_len {α : Type} (l : List α) : l.tail.length ≤ l.length := by
  cases l <;> simp

theorem tail_len_lt {α : Type} (l : List α) (h : l.head?.isSome = true) :
    l.tail.length + 1 = l.length := by
  cases l with
  | nil => simp at h
  | cons a l => simp

theorem SK.got_true (σ : SK) (h : σ.got = true) : σ.tl.size < σ.size := by
  simp only [SK.got, Bool.or_eq_true] at h
  simp only [SK.tl, SK.size]
  have tI := tail_len σ.I
  have tA := tail_len σ.A
  have tB := tail_len σ.B
  have tR2 := tail_len σ.R2
  have tR3 := tail_len σ.R3
  have tRt := tail_len σ.Rt
  have tRx := tail_len σ.Rx
  have tW1 := tail_len σ.W1
  have tW2 := tail_len σ.W2
  have tC := tail_len σ.C
  have tRp := tail_len σ.Rp
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  all_goals (have := tail_len_lt _ h; omega)

/-- The final configuration: only the output stack is nonempty. -/
theorem haltList_imM (b : Bool) :
    haltList imM [b] = ⟨none, ist0, (⟨[], [], [], [], [], [], [], [], [], [], [], [b]⟩ : SK).f⟩ := by
  rw [PEqualNP.Library.Machines.haltList_eq]
  congr 1
  funext k; cases k <;> rfl

/-- The cleanup loop: every stack is emptied and the verdict is written. -/
theorem cl_loop : ∀ (N : ℕ) (s : ISt) (σ : SK), σ.size ≤ N → σ.O = [] →
    ∃ n, n ≤ N + 1 ∧ Reach n ⟨some .cl, s, σ.f⟩ (haltList imM [s.ok]) := by
  intro N
  induction N with
  | zero =>
    intro s σ hN hO
    have hg : σ.got = false := by
      by_contra hne
      have := σ.got_true (by simpa using hne)
      omega
    have h1 := Reach.step .cl s σ.f
    rw [cl_step, hg, σ.got_false hg, hO] at h1
    rw [haltList_imM]
    exact ⟨1, by omega, h1⟩
  | succ N ih =>
    intro s σ hN hO
    have h1 := Reach.step .cl s σ.f
    rw [cl_step] at h1
    cases hg : σ.got with
    | false =>
      rw [hg, σ.got_false hg, hO] at h1
      rw [haltList_imM]
      exact ⟨1, by omega, h1⟩
    | true =>
      rw [hg] at h1
      have := σ.got_true hg
      obtain ⟨n, hn, h2⟩ := ih ({ s with got := true } : ISt) σ.tl (by omega) hO
      exact ⟨1 + n, by omega, h1.trans h2⟩

end SP107

/-! Run of the instruction machine, part 6: one instruction. -/

namespace SP107
open Turing

/-- The stacks of the machine for a state of the pure instruction machine. -/
def skOf (I : List Ins) (m : IMS) : SK :=
  ⟨I, m.AB.1, m.AB.2, m.R2, m.R3, m.Rt, m.Rx, m.L.W1, m.L.W2, List.replicate m.L.C (), [], []⟩

/-- Whether the inline replay actions succeed, on a pure state. -/
def inlOkM (i : Ins) (m : IMS) : Bool :=
  (arExec i.a2 m.R2).1 && (arExec i.a3 m.R3).1 && (arExec i.a4 m.Rt).1 && (axExec i.a5 m.Rx).1

theorem inlOk_skOf (i : Ins) (I : List Ins) (m : IMS) : inlOk i (skOf I m) = inlOkM i m := rfl

/-- One instruction of the pure machine, split into the inline part, the fetch action and the
loader action. -/
theorem istep_eq (i : Ins) (m : IMS) :
    istep i m =
      if inlOkM i m then
        (a1Step i.a1 m.AB).bind (fun ab => (a6Step i.a6 m.L).map (fun l =>
          (⟨ab, (arExec i.a2 m.R2).2, (arExec i.a3 m.R3).2, (arExec i.a4 m.Rt).2,
            (axExec i.a5 m.Rx).2, l⟩ : IMS)))
      else none := by
  unfold istep inlOkM
  cases h2 : (arExec i.a2 m.R2).1 <;> cases h3 : (arExec i.a3 m.R3).1 <;>
    cases h4 : (arExec i.a4 m.Rt).1 <;> cases h5 : (axExec i.a5 m.Rx).1 <;>
    cases h1 : a1Step i.a1 m.AB <;>
    simp [h1, arExec_true, arExec_false, axExec_true, axExec_false, h2, h3, h4, h5] <;>
    (cases a6Step i.a6 m.L <;> rfl)

/-- Whether a fetch action runs a loop. -/
def a1c : A1 → ℕ
  | .rw => 1
  | .sk => 1
  | .exrw => 1
  | _ => 0

/-- From the configuration after the fetch action to the dispatch label, when everything has
succeeded so far. -/
theorem a1_run (i : Ins) (s : ISt) (σ : SK) (hok : s.ok = true) :
    (∀ ab, a1Step i.a1 (σ.A, σ.B) = some ab → ∃ (n : ℕ) (s' : ISt),
        n ≤ a1c i.a1 * (σ.A.length + σ.B.length + 2) ∧ s'.ok = true ∧ s'.ins = s.ins ∧
        Reach n (a1Out i.a1 s σ) ⟨some .m2, s', ({ σ with A := ab.1, B := ab.2 } : SK).f⟩) ∧
    (a1Step i.a1 (σ.A, σ.B) = none → ∃ (n : ℕ) (s' : ISt) (σ' : SK), s'.ok = false ∧ σ'.O = σ.O ∧
        Reach n (a1Out i.a1 s σ) ⟨some .m2, s', σ'.f⟩) := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  obtain ⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ := σ
  simp only at hok
  subst hok
  cases h : i.a1 with
  | no =>
    refine ⟨fun ab hab => ?_, fun hn => by simp [a1Step] at hn⟩
    simp only [a1Step, Option.some.injEq] at hab; subst hab
    exact ⟨0, (⟨ins, sym, true, ps, got⟩ : ISt), Nat.zero_le _, rfl, rfl, Reach.refl _⟩
  | ld y =>
    refine ⟨fun ab hab => ?_, fun hn => by simp [a1Step] at hn⟩
    simp only [a1Step, Option.some.injEq] at hab; subst hab
    exact ⟨0, (⟨ins, sym, true, ps, got⟩ : ISt), Nat.zero_le _, rfl, rfl, Reach.refl _⟩
  | ex y =>
    cases A with
    | nil =>
      refine ⟨fun ab hab => by simp [a1Step] at hab, fun _ => ?_⟩
      have e : a1Out (.ex y) (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, [], B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) =
            ⟨some .m2, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, [], y :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK).f⟩ := by simp [a1Out]
      exact ⟨0, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, [], y :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK), rfl, rfl,
        by rw [e]; exact Reach.refl _⟩
    | cons y' A' =>
      by_cases hy : y' = y
      · subst hy
        refine ⟨fun ab hab => ?_, fun hn => by simp [a1Step] at hn⟩
        simp only [a1Step, ite_true, Option.some.injEq] at hab; subst hab
        have e : a1Out (.ex y') (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, y' :: A', B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) =
            ⟨some .m2, (⟨ins, sym, true, ps, got⟩ : ISt), (⟨I, A', y' :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK).f⟩ := by simp [a1Out]
        exact ⟨0, (⟨ins, sym, true, ps, got⟩ : ISt), Nat.zero_le _, rfl, rfl, by rw [e]; exact Reach.refl _⟩
      · refine ⟨fun ab hab => by simp [a1Step, hy] at hab, fun _ => ?_⟩
        have e : a1Out (.ex y) (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, y' :: A', B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) =
            ⟨some .m2, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, A', y :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK).f⟩ := by simp [a1Out, hy]
        exact ⟨0, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, A', y :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK), rfl, rfl,
          by rw [e]; exact Reach.refl _⟩
  | exrw =>
    cases A with
    | nil =>
      refine ⟨fun ab hab => by simp [a1Step] at hab, fun _ => ?_⟩
      have e : a1Out (.exrw) (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, [], B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) =
            ⟨some .m2, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, [], Sy.s :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK).f⟩ := by simp [a1Out]
      exact ⟨0, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, [], Sy.s :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK), rfl, rfl,
        by rw [e]; exact Reach.refl _⟩
    | cons y' A' =>
      by_cases hy : y' = Sy.s
      · subst hy
        refine ⟨fun ab hab => ?_, fun hn => by simp [a1Step] at hn⟩
        simp only [a1Step, ite_true, Option.some.injEq] at hab; subst hab
        have e : a1Out (.exrw) (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, Sy.s :: A', B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) =
            ⟨some .rw, (⟨ins, sym, true, ps, got⟩ : ISt), (⟨I, A', Sy.s :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK).f⟩ := by simp [a1Out]
        have h1 := rw_loop (Sy.s :: B) (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, A', Sy.s :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) rfl
        exact ⟨(Sy.s :: B).length + 1, (⟨ins, none, true, ps, got⟩ : ISt),
          by simp only [a1c, List.length_cons]; omega, rfl, rfl, by rw [e]; exact h1⟩
      · refine ⟨fun ab hab => by simp [a1Step, hy] at hab, fun _ => ?_⟩
        have e : a1Out (.exrw) (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, y' :: A', B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) =
            ⟨some .m2, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, A', Sy.s :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK).f⟩ := by simp [a1Out, hy]
        exact ⟨0, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, A', Sy.s :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK), rfl, rfl,
          by rw [e]; exact Reach.refl _⟩
  | rw =>
    refine ⟨fun ab hab => ?_, fun hn => by simp [a1Step] at hn⟩
    simp only [a1Step, Option.some.injEq] at hab; subst hab
    have h1 := rw_loop B (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) rfl
    exact ⟨B.length + 1, (⟨ins, none, true, ps, got⟩ : ISt), by simp only [a1c]; omega, rfl, rfl, h1⟩
  | sk =>
    refine ⟨fun ab hab => ?_, fun hn => ?_⟩
    · obtain ⟨A', B'⟩ := ab
      obtain ⟨n, hn, h1⟩ := sk_loop_some A (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) A' B' rfl
        (by simpa [a1Step] using hab)
      exact ⟨n, (⟨ins, (some Sy.s), true, ps, got⟩ : ISt), by simp only [a1c]; omega, rfl, rfl, h1⟩
    · obtain ⟨σ', hO, h1⟩ := sk_loop_none A (⟨ins, sym, true, ps, got⟩ : ISt) (⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) rfl
        (by simpa [a1Step] using hn)
      exact ⟨_, (⟨ins, none, false, ps, got⟩ : ISt), σ', rfl, hO, h1⟩
  | fl =>
    refine ⟨fun ab hab => by simp [a1Step] at hab, fun _ => ?_⟩
    exact ⟨0, (⟨ins, sym, false, ps, got⟩ : ISt), (⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK), rfl, rfl, Reach.refl _⟩

end SP107

namespace SP107
open Turing

theorem inlSK_O (i : Ins) (I' : List Ins) (σ : SK) : (inlSK i I' σ).O = σ.O := by
  unfold inlSK; cases i.a6 <;> rfl
theorem inlSK_A (i : Ins) (I' : List Ins) (σ : SK) : (inlSK i I' σ).A = σ.A := by
  unfold inlSK; cases i.a6 <;> rfl
theorem inlSK_B (i : Ins) (I' : List Ins) (σ : SK) : (inlSK i I' σ).B = σ.B := by
  unfold inlSK; cases i.a6 <;> rfl

/-- From the configuration after the fetch action to the dispatch label, after a failure. -/
theorem a1_run_fail (i : Ins) (s : ISt) (σ : SK) (hok : s.ok = false) :
    ∃ (n : ℕ) (s' : ISt) (σ' : SK), s'.ok = false ∧ σ'.O = σ.O ∧
      Reach n (a1Out i.a1 s σ) ⟨some .m2, s', σ'.f⟩ := by
  obtain ⟨ins, sym, ok, ps, got⟩ := s
  obtain ⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ := σ
  simp only at hok
  subst hok
  cases h : i.a1 with
  | no => exact ⟨0, _, ⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩, rfl, rfl, Reach.refl _⟩
  | ld y => exact ⟨0, _, ⟨I, A, y :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩, rfl, rfl, Reach.refl _⟩
  | ex y =>
    exact ⟨0, ⟨ins, sym, false, ps, got⟩, ⟨I, A.tail, y :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩,
      rfl, rfl, Reach.refl _⟩
  | exrw =>
    exact ⟨0, ⟨ins, sym, false, ps, got⟩, ⟨I, A.tail, Sy.s :: B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩,
      rfl, rfl, Reach.refl _⟩
  | rw =>
    have h1 := rw_loop B (⟨ins, sym, false, ps, got⟩ : ISt)
      (⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) rfl
    exact ⟨_, ⟨ins, none, false, ps, got⟩, ⟨I, B.reverse ++ A, [], R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩,
      rfl, rfl, h1⟩
  | sk =>
    cases hs : skipItem A B with
    | none =>
      obtain ⟨σ', hO, h1⟩ := sk_loop_none A (⟨ins, sym, false, ps, got⟩ : ISt)
        (⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) rfl hs
      exact ⟨_, ⟨ins, none, false, ps, got⟩, σ', rfl, hO, h1⟩
    | some ab =>
      obtain ⟨n, -, h1⟩ := sk_loop_some A (⟨ins, sym, false, ps, got⟩ : ISt)
        (⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩ : SK) ab.1 ab.2 rfl hs
      exact ⟨n, ⟨ins, some Sy.s, false, ps, got⟩,
        ⟨I, ab.1, ab.2, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩, rfl, rfl, h1⟩
  | fl => exact ⟨0, _, ⟨I, A, B, R2, R3, Rt, Rx, W1, W2, C, Rp, O⟩, rfl, rfl, Reach.refl _⟩

/-- From the dispatch label after a failure: the cleanup label. -/
theorem m2_fail (s : ISt) (σ : SK) (hok : s.ok = false) :
    Reach 1 ⟨some .m2, s, σ.f⟩ ⟨some .cl, s, σ.f⟩ := by
  have h := Reach.step .m2 s σ.f
  rw [m2_step, hok] at h
  exact h

end SP107

namespace SP107
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_35
open Turing

/-- The stacks after the inline part and the fetch action, before the loader action. -/
def midSK (i : Ins) (I' : List Ins) (m : IMS) (ab : List Sy × List Sy) : SK :=
  ⟨I', ab.1, ab.2, (arExec i.a2 m.R2).2, (arExec i.a3 m.R3).2, (arExec i.a4 m.Rt).2,
    (axExec i.a5 m.Rx).2, m.L.W1, m.L.W2, List.replicate m.L.C (), [], []⟩

/-- The pure state after an instruction whose loader action gave `l`. -/
def nextM (i : Ins) (m : IMS) (ab : List Sy × List Sy) (l : LS) : IMS :=
  ⟨ab, (arExec i.a2 m.R2).2, (arExec i.a3 m.R3).2, (arExec i.a4 m.Rt).2, (axExec i.a5 m.Rx).2, l⟩

private theorem wm__gh_jkivilin_6093df1e_35 : True := trivial

theorem mid_eq (i : Ins) (I' : List Ins) (m : IMS) (ab : List Sy × List Sy) :
    ({ inlSK i I' (skOf (i :: I') m) with A := ab.1, B := ab.2 } : SK) =
      a6SK i.a6 (midSK i I' m ab) := by
  unfold inlSK
  cases i.a6 <;> rfl

theorem tail_simple (i : Ins) (I' : List Ins) (m : IMS) (ab : List Sy × List Sy)
    (hfin : i.a6 ≠ .fin) :
    ∃ l, a6Step i.a6 m.L = some l ∧ a6SK i.a6 (midSK i I' m ab) = skOf I' (nextM i m ab l) := by
  cases h : i.a6 with
  | no => exact ⟨m.L, rfl, rfl⟩
  | pc => exact ⟨{ m.L with C := m.L.C + 1 }, rfl, rfl⟩
  | lw y => exact ⟨{ m.L with W2 := y :: m.L.W2 }, rfl, rfl⟩
  | fin => exact absurd h hfin

/-- The final loader action: rewind the transcript and run the passes. -/
theorem tail_fin (i : Ins) (I' : List Ins) (m : IMS) (ab : List Sy × List Sy) (s : ISt)
    (hok : s.ok = true) :
    (∀ W, passes m.L.C (m.L.W2.reverse ++ m.L.W1) = some W → ∃ (n : ℕ) (s' : ISt),
        n ≤ m.L.W2.length + 1 + (m.L.C * (2 * (m.L.W2.length + m.L.W1.length) + 3) + 1) ∧
        Reach n ⟨some .rv, s, (midSK i I' m ab).f⟩
          ⟨some .main, s', (skOf I' (nextM i m ab ⟨[], 0, W⟩)).f⟩) ∧
    (passes m.L.C (m.L.W2.reverse ++ m.L.W1) = none → ∃ (n : ℕ) (s' : ISt) (σ' : SK),
        s'.ok = false ∧ σ'.O = [] ∧
        Reach n ⟨some .rv, s, (midSK i I' m ab).f⟩ ⟨some .cl, s', σ'.f⟩) := by
  have h1 := rv_loop m.L.W2 s (midSK i I' m ab) rfl
  obtain ⟨hs, hn⟩ := po_loop m.L.C ({ s with sym := none } : ISt)
    ({ midSK i I' m ab with W1 := m.L.W2.reverse ++ m.L.W1, W2 := [] } : SK) rfl rfl rfl hok
  refine ⟨fun W hW => ?_, fun hnone => ?_⟩
  · obtain ⟨n, s', hle, h2⟩ := hs W hW
    refine ⟨m.L.W2.length + 1 + n, s', ?_, h1.trans h2⟩
    simp only [List.length_append, List.length_reverse] at hle
    omega
  · obtain ⟨n, s', σ', hs', hO, h2⟩ := hn hnone
    exact ⟨_, s', σ', hs', hO, h1.trans h2⟩

end SP107

namespace SP107
open Turing

/-- A bound on the number of steps of one instruction. -/
def icost (i : Ins) (m : IMS) : ℕ :=
  a1c i.a1 * (m.AB.1.length + m.AB.2.length + 2) + 2 +
    (if i.a6 = .fin then
      m.L.W2.length + 2 + m.L.C * (2 * (m.L.W2.length + m.L.W1.length) + 3)
    else 0)

theorem istep_some (i : Ins) (m m' : IMS) (h : istep i m = some m') :
    inlOkM i m = true ∧ ∃ ab l, a1Step i.a1 m.AB = some ab ∧ a6Step i.a6 m.L = some l ∧
      m' = nextM i m ab l := by
  rw [istep_eq] at h
  cases hin : inlOkM i m with
  | false => rw [hin] at h; simp at h
  | true =>
    rw [hin] at h
    simp only [ite_true] at h
    cases h1 : a1Step i.a1 m.AB with
    | none => rw [h1] at h; simp at h
    | some ab =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h6 : a6Step i.a6 m.L with
      | none => rw [h6] at h; simp at h
      | some l =>
        rw [h6] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨rfl, ab, l, rfl, rfl, h.symm⟩

theorem istep_none (i : Ins) (m : IMS) (h : istep i m = none) :
    inlOkM i m = false ∨ a1Step i.a1 m.AB = none ∨
      (inlOkM i m = true ∧ ∃ ab, a1Step i.a1 m.AB = some ab ∧ a6Step i.a6 m.L = none) := by
  rw [istep_eq] at h
  cases hin : inlOkM i m with
  | false => exact Or.inl rfl
  | true =>
    rw [hin] at h
    simp only [ite_true] at h
    cases h1 : a1Step i.a1 m.AB with
    | none => exact Or.inr (Or.inl rfl)
    | some ab =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h6 : a6Step i.a6 m.L with
      | none => exact Or.inr (Or.inr ⟨rfl, ab, rfl, rfl⟩)
      | some l => rw [h6] at h; simp at h

/-- The first part of an instruction, up to the dispatch label, when all goes well. -/
theorem ins_head (i : Ins) (I' : List Ins) (m : IMS) (s : ISt) (ab : List Sy × List Sy)
    (hin : inlOkM i m = true) (h1 : a1Step i.a1 m.AB = some ab) :
    ∃ (n : ℕ) (s' : ISt), n ≤ a1c i.a1 * (m.AB.1.length + m.AB.2.length + 2) + 1 ∧ s'.ok = true ∧
      s'.ins = some i ∧
      Reach n ⟨some .main, s, (skOf (i :: I') m).f⟩
        ⟨some .m2, s', (a6SK i.a6 (midSK i I' m ab)).f⟩ := by
  have h0 := Reach.step .main s (skOf (i :: I') m).f
  rw [main_step s _ i I' rfl, inlOk_skOf, hin] at h0
  obtain ⟨hsome, -⟩ := a1_run i ⟨some i, s.sym, true, s.ps, s.got⟩
    (inlSK i I' (skOf (i :: I') m)) rfl
  have hAB : ((inlSK i I' (skOf (i :: I') m)).A, (inlSK i I' (skOf (i :: I') m)).B) = m.AB := by
    rw [inlSK_A, inlSK_B]; rfl
  rw [hAB] at hsome
  obtain ⟨n, s', hn, hs1, hs2, h2⟩ := hsome ab h1
  rw [mid_eq] at h2
  rw [inlSK_A, inlSK_B] at hn
  exact ⟨1 + n, s', by simp only [skOf] at hn; omega, hs1, hs2, h0.trans h2⟩

/-- The first part of an instruction when the inline part or the fetch action fails. -/
theorem ins_head_fail (i : Ins) (I' : List Ins) (m : IMS) (s : ISt)
    (h : inlOkM i m = false ∨ a1Step i.a1 m.AB = none) :
    ∃ (n : ℕ) (s' : ISt) (σ' : SK), s'.ok = false ∧ σ'.O = [] ∧
      Reach n ⟨some .main, s, (skOf (i :: I') m).f⟩ ⟨some .cl, s', σ'.f⟩ := by
  have h0 := Reach.step .main s (skOf (i :: I') m).f
  rw [main_step s _ i I' rfl, inlOk_skOf] at h0
  have hO : (inlSK i I' (skOf (i :: I') m)).O = [] := by rw [inlSK_O]; rfl
  cases hin : inlOkM i m with
  | false =>
    rw [hin] at h0
    obtain ⟨n, s', σ', hs, hO', h1⟩ := a1_run_fail i ⟨some i, s.sym, false, s.ps, s.got⟩
      (inlSK i I' (skOf (i :: I') m)) rfl
    exact ⟨_, s', σ', hs, hO'.trans hO, (h0.trans h1).trans (m2_fail s' σ' hs)⟩
  | true =>
    rw [hin] at h0
    have h1 : a1Step i.a1 m.AB = none := by
      rcases h with h | h
      · rw [hin] at h; cases h
      · exact h
    obtain ⟨-, hnone⟩ := a1_run i ⟨some i, s.sym, true, s.ps, s.got⟩
      (inlSK i I' (skOf (i :: I') m)) rfl
    have hAB : ((inlSK i I' (skOf (i :: I') m)).A, (inlSK i I' (skOf (i :: I') m)).B) = m.AB := by
      rw [inlSK_A, inlSK_B]; rfl
    rw [hAB] at hnone
    obtain ⟨n, s', σ', hs, hO', h2⟩ := hnone h1
    exact ⟨_, s', σ', hs, hO'.trans hO, (h0.trans h2).trans (m2_fail s' σ' hs)⟩

end SP107

namespace SP107
open Turing

/-- **One instruction**: if the pure machine steps to `m'`, the TM2 returns to the main label with
the stacks of `m'`; if the pure machine fails, the TM2 reaches the cleanup label with the
failure flag. -/
theorem ins_run (i : Ins) (I' : List Ins) (m : IMS) (s : ISt) :
    (∀ m', istep i m = some m' → ∃ (n : ℕ) (s' : ISt), n ≤ icost i m ∧
        Reach n ⟨some .main, s, (skOf (i :: I') m).f⟩ ⟨some .main, s', (skOf I' m').f⟩) ∧
    (istep i m = none → ∃ (n : ℕ) (s' : ISt) (σ' : SK), s'.ok = false ∧ σ'.O = [] ∧
        Reach n ⟨some .main, s, (skOf (i :: I') m).f⟩ ⟨some .cl, s', σ'.f⟩) := by
  constructor
  · intro m' hm'
    obtain ⟨hin, ab, l, h1, h6, rfl⟩ := istep_some i m m' hm'
    obtain ⟨n, s1, hn, hs1, hins, hr⟩ := ins_head i I' m s ab hin h1
    have hm := Reach.step .m2 s1 (a6SK i.a6 (midSK i I' m ab)).f
    have hc : curI s1 = i := by simp [curI, hins]
    rw [m2_step, hs1, hc] at hm
    by_cases hfin : i.a6 = .fin
    · simp only [hfin, ite_true] at hm
      rw [hfin] at h6
      simp only [a6Step] at h6
      cases hp : passes m.L.C (m.L.W2.reverse ++ m.L.W1) with
      | none => rw [hp] at h6; simp at h6
      | some W =>
        rw [hp] at h6
        simp only [Option.some.injEq] at h6
        subst h6
        obtain ⟨n2, s2, hn2, h2⟩ := (tail_fin i I' m ab s1 hs1).1 W hp
        refine ⟨n + 1 + n2, s2, ?_, ?_⟩
        · simp only [icost, hfin, ite_true]; omega
        · have e : a6SK A6.fin (midSK i I' m ab) = midSK i I' m ab := rfl
          rw [hfin, e] at hr
          rw [e] at hm
          exact (hr.trans hm).trans h2
    · simp only [hfin, ite_false, ite_true] at hm
      obtain ⟨l', hl', he⟩ := tail_simple i I' m ab hfin
      rw [h6] at hl'
      simp only [Option.some.injEq] at hl'
      subst hl'
      rw [he] at hr hm
      exact ⟨n + 1, s1, by simp only [icost]; omega, hr.trans hm⟩
  · intro hnone
    rcases istep_none i m hnone with h | h | ⟨hin, ab, h1, h6⟩
    · exact ins_head_fail i I' m s (Or.inl h)
    · exact ins_head_fail i I' m s (Or.inr h)
    · obtain ⟨n, s1, hn, hs1, hins, hr⟩ := ins_head i I' m s ab hin h1
      have hm := Reach.step .m2 s1 (a6SK i.a6 (midSK i I' m ab)).f
      have hc : curI s1 = i := by simp [curI, hins]
      rw [m2_step, hs1, hc] at hm
      have hfin : i.a6 = .fin := by
        cases h : i.a6 with
        | fin => rfl
        | no => rw [h] at h6; simp [a6Step] at h6
        | pc => rw [h] at h6; simp [a6Step] at h6
        | lw y => rw [h] at h6; simp [a6Step] at h6
      simp only [hfin, ite_true] at hm
      rw [hfin] at h6
      simp only [a6Step] at h6
      cases hp : passes m.L.C (m.L.W2.reverse ++ m.L.W1) with
      | some W => rw [hp] at h6; simp at h6
      | none =>
        obtain ⟨n2, s2, σ2, hs2, hO2, h2⟩ := (tail_fin i I' m ab s1 hs1).2 hp
        have e : a6SK A6.fin (midSK i I' m ab) = midSK i I' m ab := rfl
        rw [hfin, e] at hr
        rw [e] at hm
        exact ⟨_, s2, σ2, hs2, hO2, (hr.trans hm).trans h2⟩

end SP107

/-! Run of the instruction machine, part 7: the whole stream. -/

namespace SP107
open Turing

/-- A bound on the number of steps for a list of instructions. -/
def lcost : List Ins → IMS → ℕ
  | [], _ => 0
  | i :: l, m => icost i m + (match istep i m with | some m' => lcost l m' | none => 0)

theorem list_run : ∀ (l : List Ins) (m : IMS) (s : ISt),
    (∀ m', imRun l m = some m' → ∃ (n : ℕ) (s' : ISt), n ≤ lcost l m ∧
        Reach n ⟨some .main, s, (skOf l m).f⟩ ⟨some .main, s', (skOf [] m').f⟩) ∧
    (imRun l m = none → ∃ (n : ℕ) (s' : ISt) (σ' : SK), s'.ok = false ∧ σ'.O = [] ∧
        Reach n ⟨some .main, s, (skOf l m).f⟩ ⟨some .cl, s', σ'.f⟩) := by
  intro l
  induction l with
  | nil =>
    intro m s
    refine ⟨fun m' h => ?_, fun h => by simp [imRun] at h⟩
    simp only [imRun, Option.some.injEq] at h
    subst h
    exact ⟨0, s, by simp [lcost], Reach.refl _⟩
  | cons i l ih =>
    intro m s
    obtain ⟨hs, hn⟩ := ins_run i l m s
    cases h1 : istep i m with
    | none =>
      refine ⟨fun m' h => by simp [imRun, h1] at h, fun _ => hn h1⟩
    | some m1 =>
      obtain ⟨n1, s1, hn1, hr1⟩ := hs m1 h1
      obtain ⟨ihs, ihn⟩ := ih m1 s1
      refine ⟨fun m' h => ?_, fun h => ?_⟩
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_36
      · have h' : imRun l m1 = some m' := by simpa [imRun, h1] using h
        obtain ⟨n2, s2, hn2, hr2⟩ := ihs m' h'
        exact ⟨n1 + n2, s2, by simp only [lcost, h1]; omega, hr1.trans hr2⟩
      · have h' : imRun l m1 = none := by simpa [imRun, h1] using h
        obtain ⟨n2, s2, σ2, hs2, hO2, hr2⟩ := ihn h'
        exact ⟨n1 + n2, s2, σ2, hs2, hO2, hr1.trans hr2⟩

private theorem wm__gh_jkivilin_6093df1e_36 : True := trivial

theorem initList_imM (l : List Ins) :
    initList imM l = ⟨some .main, ist0, (skOf l ims0).f⟩ := by
  refine (PEqualNP.Library.Machines.initList_eq imM l).trans ?_
  congr 1
  funext k; cases k <;> rfl

/-- **The instruction machine decides whether the pure run succeeds**, and on success it does so
within the cost bound plus the cleanup. -/
theorem imM_run (l : List Ins) :
    ∃ n, (flip bind (TM2.step imM.m))^[n] (some (initList imM l)) =
        some (haltList imM [decide ((imRun l ims0).isSome)]) ∧
      ∀ m', imRun l ims0 = some m' → n ≤ lcost l ims0 + (skOf [] m').size + 2 := by
  obtain ⟨hs, hn⟩ := list_run l ims0 ist0
  rw [initList_imM]
  cases h : imRun l ims0 with
  | none =>
    obtain ⟨n, s', σ', hs', hO, hr⟩ := hn h
    obtain ⟨n2, -, hr2⟩ := cl_loop σ'.size s' σ' le_rfl hO
    rw [hs'] at hr2
    exact ⟨n + n2, hr.trans hr2, fun m' hm' => by cases hm'⟩
  | some m' =>
    obtain ⟨n, s', hle, hr⟩ := hs m' h
    have h1 := Reach.step .main s' (skOf [] m').f
    rw [main_nil s' _ rfl] at h1
    obtain ⟨n2, hn2, hr2⟩ := cl_loop (skOf [] m').size ({ s' with ins := none, ok := true } : ISt)
      (skOf [] m') le_rfl rfl
    refine ⟨n + 1 + n2, (hr.trans h1).trans hr2, ?_⟩
    intro m'' hm''
    simp only [Option.some.injEq] at hm''
    subst hm''
    omega

end SP107

/-! Cost accounting for the instruction machine. -/

namespace SP107

def abS (m : IMS) : ℕ := m.AB.1.length + m.AB.2.length
def wS (m : IMS) : ℕ := m.L.W1.length + m.L.W2.length

def ldc : A1 → ℕ
  | .ld _ => 1
  | _ => 0
def lwc : A6 → ℕ
  | .lw _ => 1
  | _ => 0
def pcc : A6 → ℕ
  | .pc => 1
  | _ => 0
def finc : A6 → ℕ
  | .fin => 1
  | _ => 0

theorem skipItem_len : ∀ (A B A' B' : List Sy), skipItem A B = some (A', B') →
    A'.length + B'.length = A.length + B.length := by
  intro A
  induction A with
  | nil => intro B A' B' h; simp [skipItem] at h
  | cons y A ih =>
    intro B A' B' h
    by_cases hy : y = Sy.s
    · subst hy
      simp only [skipItem, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp; omega
    · simp only [skipItem, ifn hy] at h
      have := ih _ _ _ h
      simp only [List.length_cons] at this ⊢
      omega

theorem a1Step_len (a : A1) (AB ab : List Sy × List Sy) (h : a1Step a AB = some ab) :
    ab.1.length + ab.2.length ≤ AB.1.length + AB.2.length + ldc a := by
  obtain ⟨A, B⟩ := AB
  cases a with
  | no => simp only [a1Step, Option.some.injEq] at h; subst h; simp [ldc]
  | ld y => simp only [a1Step, Option.some.injEq] at h; subst h; simp [ldc]; omega
  | rw => simp only [a1Step, Option.some.injEq] at h; subst h; simp [ldc]; omega
  | sk =>
    obtain ⟨A', B'⟩ := ab
    have := skipItem_len A B A' B' h
    simp only [ldc]; omega
  | ex y =>
    cases A with
    | nil => simp [a1Step] at h
    | cons y' A' =>
      by_cases hy : y' = y
      · simp only [a1Step, hy, ite_true, Option.some.injEq] at h; subst h; simp [ldc]; omega
      · simp [a1Step, hy] at h
  | exrw =>
    cases A with
    | nil => simp [a1Step] at h
    | cons y' A' =>
      by_cases hy : y' = Sy.s
      · simp only [a1Step, hy, ite_true, Option.some.injEq] at h; subst h; simp [ldc]; omega
      · simp [a1Step, hy] at h
  | fl => simp [a1Step] at h

theorem pass_len (W : List Sy) (r : List Sy × List RS) (h : pass ps0 W [] [] = some r) :
    r.1.length ≤ W.length := by
  rw [pass_eq] at h
  cases hp : passS ps0 W [] [] with
  | none => rw [hp] at h; simp at h
  | some q =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have := passS_length _ _ _ _ _ hp
    simpa using this

theorem passes_len : ∀ (c : ℕ) (W W' : List Sy), passes c W = some W' → W'.length ≤ W.length := by
  intro c
  induction c with
  | zero => intro W W' h; simp only [passes, Option.some.injEq] at h; subst h; exact le_rfl
  | succ c ih =>
    intro W W' h
    simp only [passes] at h
    cases hp : pass ps0 W [] [] with
    | none => rw [hp] at h; simp at h
    | some r =>
      obtain ⟨W2, R⟩ := r
      rw [hp] at h
      cases R with
      | cons a R => simp at h
      | nil =>
        have h1 := pass_len W _ hp
        have h2 := ih _ _ h
        simp only [List.length_reverse] at h2
        exact h2.trans h1

theorem a6Step_len (a : A6) (l l' : LS) (h : a6Step a l = some l') :
    l'.W1.length + l'.W2.length ≤ l.W1.length + l.W2.length + lwc a ∧ l'.C ≤ l.C + pcc a := by
  cases a with
  | no => simp only [a6Step, Option.some.injEq] at h; subst h; simp [lwc, pcc]
  | pc => simp only [a6Step, Option.some.injEq] at h; subst h; simp [lwc, pcc]
  | lw y => simp only [a6Step, Option.some.injEq] at h; subst h; simp [lwc, pcc]; omega
  | fin =>
    simp only [a6Step] at h
    cases hp : passes l.C (l.W2.reverse ++ l.W1) with
    | none => rw [hp] at h; simp at h
    | some W =>
      rw [hp] at h
      simp only [Option.some.injEq] at h
      subst h
      have := passes_len _ _ _ hp
      simp only [List.length_append, List.length_reverse] at this
      simp [lwc, pcc]; omega

/-- How the three sizes grow in one instruction. -/
theorem istep_grow (i : Ins) (m m' : IMS) (h : istep i m = some m') :
    abS m' ≤ abS m + ldc i.a1 ∧ wS m' ≤ wS m + lwc i.a6 ∧ m'.L.C ≤ m.L.C + pcc i.a6 := by
  obtain ⟨-, ab, l, h1, h6, rfl⟩ := istep_some i m m' h
  have ha := a1Step_len _ _ _ h1
  have hl := a6Step_len _ _ _ h6
  exact ⟨ha, hl.1, hl.2⟩

end SP107

namespace SP107

def nloop (l : List Ins) : ℕ := (l.map (fun i => a1c i.a1)).sum
def nld (l : List Ins) : ℕ := (l.map (fun i => ldc i.a1)).sum
def nlw (l : List Ins) : ℕ := (l.map (fun i => lwc i.a6)).sum
def npc (l : List Ins) : ℕ := (l.map (fun i => pcc i.a6)).sum
def nfin (l : List Ins) : ℕ := (l.map (fun i => finc i.a6)).sum

theorem icost_le (i : Ins) (m : IMS) :
    icost i m ≤ a1c i.a1 * (abS m + 2) + 2 + finc i.a6 * (wS m + 2 + m.L.C * (2 * wS m + 3)) := by
  unfold icost abS wS
  cases h : i.a6 with
  | fin =>
    simp only [ite_true, finc, Nat.one_mul]
    have e : 2 * (m.L.W2.length + m.L.W1.length) + 3 = 2 * (m.L.W1.length + m.L.W2.length) + 3 := by
      omega
    rw [e]; omega
  | no => simp [finc]
  | pc => simp [finc]
  | lw y => simp [finc]

/-- The cost of a stream in terms of its counters and the sizes at its start. -/
theorem lcost_le : ∀ (l : List Ins) (m : IMS),
    lcost l m ≤ 2 * l.length + nloop l * (abS m + nld l + 2) +
      nfin l * (wS m + nlw l + 2 + (m.L.C + npc l) * (2 * (wS m + nlw l) + 3)) := by
  intro l
  induction l with
  | nil => intro m; simp [lcost]
  | cons i l ih =>
    intro m
    have hi := icost_le i m
    simp only [lcost, nloop, nld, nlw, npc, nfin, List.map_cons, List.sum_cons, List.length_cons]
    change _ ≤ 2 * (l.length + 1) + (a1c i.a1 + nloop l) * (abS m + (ldc i.a1 + nld l) + 2) +
      (finc i.a6 + nfin l) * (wS m + (lwc i.a6 + nlw l) + 2 +
        (m.L.C + (pcc i.a6 + npc l)) * (2 * (wS m + (lwc i.a6 + nlw l)) + 3))
    obtain ⟨X, hX⟩ : ∃ X, X = abS m + (ldc i.a1 + nld l) + 2 := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (m.L.C + (pcc i.a6 + npc l)) * (2 * (wS m + (lwc i.a6 + nlw l)) + 3) :=
      ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = wS m + (lwc i.a6 + nlw l) + 2 + Z := ⟨_, rfl⟩
    rw [← hX, ← hZ, ← hY, Nat.add_mul, Nat.add_mul]
    have t4 : a1c i.a1 * (abS m + 2) ≤ a1c i.a1 * X := Nat.mul_le_mul_left _ (by omega)
    have t5 : m.L.C * (2 * wS m + 3) ≤ Z := by
      rw [hZ]; exact Nat.mul_le_mul (by omega) (by omega)
    have t6 : finc i.a6 * (wS m + 2 + m.L.C * (2 * wS m + 3)) ≤ finc i.a6 * Y :=
      Nat.mul_le_mul_left _ (by omega)
    cases h1 : istep i m with
    | none => simp only []; omega
    | some m' =>
      obtain ⟨g1, g2, g3⟩ := istep_grow i m m' h1
      have h2 := ih m'
      have t1 : nloop l * (abS m' + nld l + 2) ≤ nloop l * X := Nat.mul_le_mul_left _ (by omega)
      have t2 : (m'.L.C + npc l) * (2 * (wS m' + nlw l) + 3) ≤ Z := by
        rw [hZ]; exact Nat.mul_le_mul (by omega) (by omega)
      have t3 : nfin l * (wS m' + nlw l + 2 + (m'.L.C + npc l) * (2 * (wS m' + nlw l) + 3)) ≤
          nfin l * Y := Nat.mul_le_mul_left _ (by omega)
      simp only []
      omega

end SP107

namespace SP107

theorem arExec_len (a : AR) (R : List RS) : (arExec a R).2.length ≤ R.length + 1 := by
  cases a <;> simp [arExec] <;> omega

theorem axExec_len (a : AX) (R : List RS) : (axExec a R).2.length ≤ R.length + 2 := by
  rcases a with _ | b | b | _
  · simp [axExec]
  · cases b <;> simp [axExec]
  · cases b <;> simp [axExec] <;> omega
  · simp [axExec]; omega

theorem ldc_le (a : A1) : ldc a ≤ 1 := by cases a <;> simp [ldc]
theorem lwc_le (a : A6) : lwc a ≤ 1 := by cases a <;> simp [lwc]
theorem pcc_le (a : A6) : pcc a ≤ 1 := by cases a <;> simp [pcc]

/-- Total size of the stacks of a pure state. -/
def mS (m : IMS) : ℕ :=
  m.AB.1.length + m.AB.2.length + m.R2.length + m.R3.length + m.Rt.length + m.Rx.length +
    m.L.W1.length + m.L.W2.length + m.L.C

theorem skOf_size (m : IMS) : (skOf [] m).size = mS m := by
  simp [skOf, SK.size, mS]

theorem istep_size (i : Ins) (m m' : IMS) (h : istep i m = some m') : mS m' ≤ mS m + 8 := by
-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_37
  obtain ⟨-, ab, l, h1, h6, rfl⟩ := istep_some i m m' h
  have ha := a1Step_len _ _ _ h1
  have hl := a6Step_len _ _ _ h6
  have := ldc_le i.a1
  have := lwc_le i.a6
  have := pcc_le i.a6
  have := arExec_len i.a2 m.R2
  have := arExec_len i.a3 m.R3
  have := arExec_len i.a4 m.Rt
  have := axExec_len i.a5 m.Rx
  simp only [mS, nextM]
  omega

private theorem wm__gh_jkivilin_6093df1e_37 : True := trivial

theorem imRun_size : ∀ (l : List Ins) (m m' : IMS), imRun l m = some m' →
    mS m' ≤ mS m + 8 * l.length := by
  intro l
  induction l with
  | nil => intro m m' h; simp only [imRun, Option.some.injEq] at h; subst h; simp
  | cons i l ih =>
    intro m m' h
    simp only [imRun] at h
    cases h1 : istep i m with
    | none => rw [h1] at h; simp at h
    | some m1 =>
      rw [h1] at h
      have := istep_size i m m1 h1
      have := ih m1 m' h
      simp only [List.length_cons]
      omega

/-- Tokens carrying a description symbol, and tokens carrying a witness symbol. -/
def xsT : Tok → ℕ
  | .xd _ (some _) => 1
  | _ => 0
def wsT : Tok → ℕ
  | .wd (some _) => 1
  | _ => 0

theorem step1_counts (q : Q1) (k : Tok) :
    a1c (step1 q k).2 ≤ xsT k + wsT k ∧ ldc (step1 q k).2 ≤ xsT k := by
  rcases k with _ | ⟨b, _ | y⟩ | _ | y
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · cases q <;> cases y <;> simp [step1, a1c, ldc, xsT, wsT]
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · cases q <;> cases y <;> simp [step1, a1c, ldc, xsT, wsT]

theorem step6_counts (h : Bool) (k : Tok) :
    lwc (step6 h k).2 ≤ wsT k ∧ pcc (step6 h k).2 ≤ xsT k ∧ finc (step6 h k).2 = 0 := by
  rcases k with _ | ⟨b, _ | y⟩ | _ | y
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  · cases h <;> cases y <;> simp [step6, lwc, pcc, finc, xsT, wsT]
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  · simp [step6, lwc, pcc, finc, xsT, wsT]

theorem out1_counts (ks : List Tok) : ∀ q : Q1,
    ((out1 q ks).map a1c).sum ≤ (ks.map xsT).sum + (ks.map wsT).sum ∧
      ((out1 q ks).map ldc).sum ≤ (ks.map xsT).sum := by
  induction ks with
  | nil => intro q; simp [out1]
  | cons k ks ih =>
    intro q
    obtain ⟨h1, h2⟩ := step1_counts q k
    obtain ⟨h3, h4⟩ := ih (step1 q k).1
    simp only [out1, List.map_cons, List.sum_cons]
    constructor <;> omega

theorem out6_counts (ks : List Tok) : ∀ h : Bool,
    ((out6 h ks).map lwc).sum ≤ (ks.map wsT).sum ∧ ((out6 h ks).map pcc).sum ≤ (ks.map xsT).sum ∧
      ((out6 h ks).map finc).sum = 1 := by
  induction ks with
  | nil => intro h; simp [out6, lwc, pcc, finc]
  | cons k ks ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := step6_counts h k
    obtain ⟨h4, h5, h6⟩ := ih (step6 h k).1
    simp only [out6, List.map_cons, List.sum_cons]
    refine ⟨by omega, by omega, by omega⟩

end SP107

namespace SP107

theorem xtk_counts (x : List Bool) : ∀ (ph : XP) (h : Option Bool),
    ((xtk ph h x).map xsT).sum = (xsy ph h x).length ∧ ((xtk ph h x).map wsT).sum = 0 ∧
      (xtk ph h x).length = x.length := by
  induction x with
  | nil => intro ph h; cases ph <;> cases h <;> simp [xtk, xsy]
  | cons b x ih =>
    intro ph h
    cases ph with
    | ones =>
      obtain ⟨h1, h2, h3⟩ := ih (if b then .ones else .body) h
      simp [xtk, xsy, xsT, wsT, h1, h2, h3]
    | body =>
      cases h with
      | none =>
        obtain ⟨h1, h2, h3⟩ := ih .body (some b)
        simp [xtk, xsy, xsT, wsT, h1, h2, h3]
      | some b0 =>
        obtain ⟨h1, h2, h3⟩ := ih (if dec2 b0 b = .e then .done else .body) none
        simp [xtk, xsy, xsT, wsT, h1, h2, h3]; omega
    | done =>
      obtain ⟨h1, h2, h3⟩ := ih .done h
      rw [xsy_done] at h1
      simp [xtk, xsy_done, xsT, wsT, h1, h2, h3]

theorem wtk_counts (u : List Bool) : ∀ (dn : Bool) (h : Option Bool),
    ((wtk dn h u).map wsT).sum = (wsy dn h u).length ∧ ((wtk dn h u).map xsT).sum = 0 ∧
      (wtk dn h u).length = u.length := by
  induction u with
  | nil => intro dn h; cases dn <;> cases h <;> simp [wtk, wsy]
  | cons b u ih =>
    intro dn h
    cases dn with
    | true =>
      obtain ⟨h1, h2, h3⟩ := ih true h
      rw [wsy_true] at h1
      simp [wtk, wsy_true, xsT, wsT, h1, h2, h3]
    | false =>
      cases h with
      | none =>
        obtain ⟨h1, h2, h3⟩ := ih false (some b)
        simp [wtk, wsy, xsT, wsT, h1, h2, h3]
      | some b0 =>
        obtain ⟨h1, h2, h3⟩ := ih (decide (dec2 b0 b = .e)) none
        simp [wtk, wsy, xsT, wsT, h1, h2, h3]; omega

/-- Counts of the tokens of a record. -/
theorem toks_counts (tt x u : List Bool) :
    ((toks (record tt x u)).map xsT).sum = (xsy .ones none x).length ∧
    ((toks (record tt x u)).map wsT).sum = (wsy false none u).length ∧
    (toks (record tt x u)).length = tt.length + x.length + u.length := by
  rw [toks_record]
  obtain ⟨a1, a2, a3⟩ := xtk_counts x .ones none
  obtain ⟨b1, b2, b3⟩ := wtk_counts u false none
  have t1 : ((List.replicate tt.length Tok.tt).map xsT).sum = 0 := by
    apply List.sum_eq_zero; intro n hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
    rw [List.eq_of_mem_replicate hk]; rfl
  have t2 : ((List.replicate tt.length Tok.tt).map wsT).sum = 0 := by
    apply List.sum_eq_zero; intro n hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
    rw [List.eq_of_mem_replicate hk]; rfl
  simp only [List.map_append, List.sum_append, List.length_append, List.length_replicate,
    a1, a2, a3, b1, b2, b3, t1, t2]
  omega

theorem stream_length (ks : List Tok) : ∀ q : Q, (fstRun stepQ finQ q ks).length = ks.length + 1 := by
  induction ks with
  | nil => intro q; simp [fstRun, finQ]
  | cons k ks ih => intro q; simp [fstRun, stepQ, ih]

/-- Counters of the instruction stream of a token list. -/
theorem stream_counts (ks : List Tok) :
    nloop (stream ks) ≤ (ks.map xsT).sum + (ks.map wsT).sum ∧
    nld (stream ks) ≤ (ks.map xsT).sum ∧ nlw (stream ks) ≤ (ks.map wsT).sum ∧
    npc (stream ks) ≤ (ks.map xsT).sum ∧ nfin (stream ks) = 1 := by
  have e1 : ∀ f : A1 → ℕ, ((stream ks).map (fun i => f i.a1)).sum =
      (((stream ks).map Ins.a1).map f).sum := by intro f; rw [List.map_map]; rfl
  have e6 : ∀ f : A6 → ℕ, ((stream ks).map (fun i => f i.a6)).sum =
      (((stream ks).map Ins.a6).map f).sum := by intro f; rw [List.map_map]; rfl
  obtain ⟨c1, c2⟩ := out1_counts ks q0.q1
  obtain ⟨c3, c4, c5⟩ := out6_counts ks q0.q6
  unfold nloop nld nlw npc nfin
  rw [e1, e1, e6, e6, e6]
  unfold stream
  rw [stream_a1, stream_a6]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, a1c, ldc]
  exact ⟨by omega, by omega, c3, c4, c5⟩

/-- The number of steps of the instruction machine on the stream of a token list, when the pure
run succeeds. -/
theorem stream_cost (ks : List Tok) (m' : IMS) (h : imRun (stream ks) ims0 = some m') :
    lcost (stream ks) ims0 + (skOf [] m').size + 2 ≤
      10 * (ks.length + 1) + 2 +
        ((ks.map xsT).sum + (ks.map wsT).sum) * ((ks.map xsT).sum + 2) +
        ((ks.map wsT).sum + 2 + (ks.map xsT).sum * (2 * (ks.map wsT).sum + 3)) := by
  have h1 := lcost_le (stream ks) ims0
  have h2 := imRun_size _ _ _ h
  obtain ⟨c1, c2, c3, c4, c5⟩ := stream_counts ks
  have hl : (stream ks).length = ks.length + 1 := stream_length ks q0
  rw [skOf_size]
  have z1 : abS ims0 = 0 := rfl
  have z2 : wS ims0 = 0 := rfl
  have z3 : ims0.L.C = 0 := rfl
  have z4 : mS ims0 = 0 := rfl
  rw [z1, z2, z3, c5, hl] at h1
  rw [z4, hl] at h2
  simp only [Nat.zero_add, Nat.one_mul] at h1
  have t1 : nloop (stream ks) * (nld (stream ks) + 2) ≤
      ((ks.map xsT).sum + (ks.map wsT).sum) * ((ks.map xsT).sum + 2) :=
    Nat.mul_le_mul c1 (by omega)
  have t2 : npc (stream ks) * (2 * nlw (stream ks) + 3) ≤
      (ks.map xsT).sum * (2 * (ks.map wsT).sum + 3) := Nat.mul_le_mul c4 (by omega)
  omega

end SP107

/-! The back end: decoder, product automaton and instruction machine composed. -/

namespace SP107
open Turing PEqualNP.Library.Machines

deriving instance Fintype for Tok

theorem fstRun_lib {Γ₀ Γ₁ S : Type} (δ : S → Γ₀ → S × Option Γ₁) (fin : S → Option Γ₁) (l : List Γ₀) :
    ∀ q : S, PEqualNP.Library.Machines.fstRun δ fin q l = SP107.fstRun δ fin q l := by
  induction l with
  | nil => intro q; rfl
  | cons a l ih => intro q; simp [PEqualNP.Library.Machines.fstRun, SP107.fstRun, ih]

/-- The decoder as a machine. -/
def tr1 : FinTM2 :=
  trM (fun (q : DS) (a : Rc) => ((decStep q a).1, (decStep q a).2, (none : Option Tok)))
    (fun _ => none) ds0 (some Tok.tt)

/-- The product automaton as a machine. -/
def tr2 : FinTM2 :=
  trM (fun (q : Q) (k : Tok) => ((stepQ q k).1, (stepQ q k).2, (none : Option Ins)))
    finQ q0 (some insD)

theorem tr1_run (r : List Rc) :
    (flip bind (TM2.step tr1.m))^[2 * r.length + 3] (some (initList tr1 r)) =
      some (haltList tr1 (toks r)) := by
  have h := trM_run (fun (q : DS) (a : Rc) => ((decStep q a).1, (decStep q a).2, (none : Option Tok)))
    (fun _ => none) ds0 (some Tok.tt) (fun _ => by simp) r
  have e2 : fstRun2 (fun (q : DS) (a : Rc) => ((decStep q a).1, (decStep q a).2, (none : Option Tok)))
      (fun _ => none) ds0 r = toks r := by
    rw [← fstRun_eq_fstRun2 decStep (fun _ => none) ds0 r, fstRun_lib]; rfl
  have e : r.length + 1 + 1 + (r.length + 1) = 2 * r.length + 3 := by omega
  refine (congrArg (fun n => (flip bind (TM2.step tr1.m))^[n] (some (initList tr1 r))) e.symm).trans
    (h.trans ?_)
  exact congrArg (fun l => some (haltList tr1 l)) e2

theorem tr2_run (ks : List Tok) :
    (flip bind (TM2.step tr2.m))^[2 * ks.length + 3] (some (initList tr2 ks)) =
      some (haltList tr2 (stream ks)) := by
  have h := trM_run (fun (q : Q) (k : Tok) => ((stepQ q k).1, (stepQ q k).2, (none : Option Ins)))
    finQ q0 (some insD) (fun _ => by simp) ks
  have e2 : fstRun2 (fun (q : Q) (k : Tok) => ((stepQ q k).1, (stepQ q k).2, (none : Option Ins)))
      finQ q0 ks = stream ks := by
    rw [← fstRun_eq_fstRun2 stepQ finQ q0 ks, fstRun_lib]; rfl
  have e : ks.length + 1 + 1 + (ks.length + 1) = 2 * ks.length + 3 := by omega
  refine (congrArg (fun n => (flip bind (TM2.step tr2.m))^[n] (some (initList tr2 ks))) e.symm).trans
    (h.trans ?_)
  exact congrArg (fun l => some (haltList tr2 l)) e2

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_38
/-- Decoder then product automaton. -/
def tr12 : FinTM2 := comp tr1 tr2 (fun k => k) (some Tok.tt)

/-- The back end: record ↦ verdict. -/
def backM : FinTM2 := comp tr12 imM (fun i => i) (some insD)

private theorem wm__gh_jkivilin_6093df1e_38 : True := trivial

theorem toks_length (r : List Rc) : (toks r).length = r.length := by
  have : ∀ (d : DS), (fstRun decStep (fun _ => none) d r).length = r.length := by
    induction r with
    | nil => intro d; rfl
    | cons a r ih =>
      intro d
      rcases a with (b | b) | b <;> simp [fstRun, decStep, ih] <;> (repeat' split) <;> simp [ih] <;>
        omega
  exact this ds0

/-- The back end decides the checker's condition on a record. -/
theorem back_run (r : List Rc) :
    ∃ n, (flip bind (TM2.step backM.m))^[n] (some (initList backM r)) =
        some (haltList backM [decide ((imRun (stream (toks r)) ims0).isSome)]) ∧
      ∀ m', imRun (stream (toks r)) ims0 = some m' →
        n ≤ 8 * r.length + 12 + (lcost (stream (toks r)) ims0 + (skOf [] m').size + 2) := by
  obtain ⟨n3, h3, hb3⟩ := imM_run (stream (toks r))
  have h2' : (flip bind (TM2.step tr2.m))^[2 * (toks r).length + 3]
      (some (initList tr2 (List.map (fun k : Tok => k) (toks r)))) =
      some (haltList tr2 (stream (toks r))) :=
    (congrArg (fun l => (flip bind (TM2.step tr2.m))^[2 * (toks r).length + 3]
      (some (initList tr2 l))) (List.map_id' (toks r))).trans (tr2_run (toks r))
  obtain ⟨n12, hn12, -, h12⟩ := comp_run (M1 := tr1) (M2 := tr2) (fun k => k) (some Tok.tt)
    (fun h => by simp at h) r (toks r) (stream (toks r)) _ _ (tr1_run r) h2'
  have h3' : (flip bind (TM2.step imM.m))^[n3]
      (some (initList imM (List.map (fun i : Ins => i) (stream (toks r))))) =
      some (haltList imM [decide ((imRun (stream (toks r)) ims0).isSome)]) :=
    (congrArg (fun l => (flip bind (TM2.step imM.m))^[n3] (some (initList imM l)))
      (List.map_id' (stream (toks r)))).trans h3
  obtain ⟨n, hn, -, h⟩ := comp_run (M1 := tr12) (M2 := imM) (fun i => i) (some insD)
    (fun h => by simp at h) r (stream (toks r)) _ n12 n3 h12 h3'
  refine ⟨n, h, fun m' hm' => ?_⟩
  have hb := hb3 m' hm'
  have hl : (stream (toks r)).length = r.length + 1 := by
    rw [show stream (toks r) = fstRun stepQ finQ q0 (toks r) from rfl, stream_length, toks_length]
  have hn12' : n12 ≤ 2 * r.length + 3 + (2 * (toks r).length + 2) + (2 * (toks r).length + 3) := hn12
  have hn' : n ≤ n12 + (2 * (stream (toks r)).length + 2) + n3 := hn
  rw [toks_length] at hn12'
  rw [hl] at hn'
  omega

end SP107

/-! The front end: the clock paired with the input, then with the witness. -/

namespace SP107
open Turing PEqualNP.Library.Machines

/-- Duplicate a binary string into a pair. -/
def dupM : FinTM2 :=
  tp (fun b : Bool => some (Sum.inl b : Bool ⊕ Bool)) (fun b : Bool => some (Sum.inr b))
    (some (Sum.inl true))

theorem dup_run (x : List Bool) :
    (flip bind (TM2.step dupM.m))^[4 * x.length + 4] (some (initList dupM x)) =
      some (haltList dupM (Gen.gpair (x, x))) := by
  have h := tp_run (fun b : Bool => some (Sum.inl b : Bool ⊕ Bool)) (fun b : Bool => some (Sum.inr b))
    (some (Sum.inl true)) (fun h => by simp at h) (fun h => by simp at h) x
  have e : x.length + 1 + (x.length + 1) + (x.length + 1) + (x.length + 1) = 4 * x.length + 4 := by
    omega
  have e2 : List.filterMap (fun b : Bool => some (Sum.inl b : Bool ⊕ Bool)) x ++
      List.filterMap (fun b : Bool => some (Sum.inr b : Bool ⊕ Bool)) x = Gen.gpair (x, x) := by
    simp [Gen.gpair, List.filterMap_eq_map']
  refine (congrArg (fun n => (flip bind (TM2.step dupM.m))^[n] (some (initList dupM x))) e.symm).trans
    (h.trans ?_)
  exact congrArg (fun l => some (haltList dupM l)) e2

variable (M : FinTM2) (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

/-- The clock machine run on the first component. -/
def fcM : FinTM2 := Gen.firstM M Bool e₀ e₁

/-- The clock paired with its input. -/
def clkM : FinTM2 := comp dupM (fcM M e₀ e₁) (fun y => y) (some (Sum.inl true))

/-- The record machine: the clock paired with the input, then the witness. -/
def recM : FinTM2 := Gen.firstM (clkM M e₀ e₁) Bool (fun b : Bool => b) (fun y : Bool ⊕ Bool => y)

theorem clk_run (x : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ) (tt : List Bool)
    (hM : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m))
    (hm : m.map e₁ = tt) :
    ∃ n, n ≤ s + 12 * x.length + 2 * m.length + 11 ∧
      (flip bind (TM2.step (clkM M e₀ e₁).m))^[n] (some (initList (clkM M e₀ e₁) x)) =
        some (haltList (clkM M e₀ e₁) (Gen.gpair (tt, x))) := by
  obtain ⟨n2, hn2, h2⟩ := Gen.first_run (C := Bool) e₀ e₁ x x m s hM
  rw [hm] at h2
  have h2' : (flip bind (TM2.step (fcM M e₀ e₁).m))^[n2]
      (some (initList (fcM M e₀ e₁) (List.map (fun y : Bool ⊕ Bool => y) (Gen.gpair (x, x))))) =
      some (haltList (fcM M e₀ e₁) (Gen.gpair (tt, x))) :=
    (congrArg (fun l => (flip bind (TM2.step (fcM M e₀ e₁).m))^[n2]
      (some (initList (fcM M e₀ e₁) l))) (List.map_id' (Gen.gpair (x, x)))).trans h2
  obtain ⟨n, hn, -, h⟩ := comp_run (M1 := dupM) (M2 := fcM M e₀ e₁) (fun y => y)
    (some (Sum.inl true)) (fun h => by simp at h) x (Gen.gpair (x, x)) _ _ n2 (dup_run x) h2'
  refine ⟨n, ?_, h⟩
  have hl : (Gen.gpair (x, x)).length = 2 * x.length := by simp [Gen.gpair]; omega
  have hn' : n ≤ 4 * x.length + 4 + (2 * (Gen.gpair (x, x)).length + 2) + n2 := hn
  rw [hl] at hn'
  omega

theorem record_gpair (tt x u : List Bool) :
    Gen.gpair (Gen.gpair (tt, x), u) = record tt x u := by
  simp [Gen.gpair, record, List.map_append, List.map_map, Function.comp_def]

theorem rec_run (x u : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ) (tt : List Bool)
    (hM : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m))
    (hm : m.map e₁ = tt) :
    ∃ n, n ≤ s + 16 * x.length + 2 * m.length + 2 * tt.length + 2 * u.length + 16 ∧
      (flip bind (TM2.step (recM M e₀ e₁).m))^[n]
          (some (initList (recM M e₀ e₁) (Gen.gpair (x, u)))) =
        some (haltList (recM M e₀ e₁) (record tt x u)) := by
  obtain ⟨n1, hn1, h1⟩ := clk_run M e₀ e₁ x m s tt hM hm
  have h1' : (flip bind (TM2.step (clkM M e₀ e₁).m))^[n1]
      (some (initList (clkM M e₀ e₁) (List.map (fun b : Bool => b) x))) =
      some (haltList (clkM M e₀ e₁) (Gen.gpair (tt, x))) :=
    (congrArg (fun l => (flip bind (TM2.step (clkM M e₀ e₁).m))^[n1]
      (some (initList (clkM M e₀ e₁) l))) (List.map_id' x)).trans h1
  obtain ⟨n, hn, h⟩ := Gen.first_run (M := clkM M e₀ e₁) (C := Bool) (fun b : Bool => b)
    (fun y : Bool ⊕ Bool => y) x u (Gen.gpair (tt, x)) n1 h1'
  refine ⟨n, ?_, ?_⟩
  · have hl : (Gen.gpair (tt, x)).length = tt.length + x.length := by simp [Gen.gpair]
    have hn' : n ≤ n1 + 2 * x.length + 2 * u.length + 2 * (Gen.gpair (tt, x)).length + 5 := hn
    rw [hl] at hn'
    omega
  · refine h.trans ?_
    exact congrArg (fun l => some (haltList (recM M e₀ e₁) l))
      ((congrArg (fun l => Gen.gpair (l, u)) (List.map_id' (Gen.gpair (tt, x)))).trans
        (record_gpair tt x u))

end SP107

/-! The whole verifier machine. -/

namespace SP107
open Turing PEqualNP.Library.Machines

variable (M : FinTM2) (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

/-- The verifier: record machine, then the back end. -/
def uM : FinTM2 := comp (recM M e₀ e₁) backM (fun y => y) (some (Sum.inl (Sum.inl true)))

theorem record_length (tt x u : List Bool) : (record tt x u).length = tt.length + x.length + u.length := by
  simp [record]; omega

/-- **The verifier machine computes the checker**, and when the checker accepts it does so within
a bound that is linear in the input plus terms depending only on the numbers of description and
witness symbols. -/
theorem uM_run (x u : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ) (tt : List Bool)
    (hM : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m))
    (hm : m.map e₁ = tt) :
    ∃ n, (flip bind (TM2.step (uM M e₀ e₁).m))^[n]
          (some (initList (uM M e₀ e₁) (Gen.gpair (x, u)))) =
        some (haltList (uM M e₀ e₁) [V tt x u]) ∧
      (V tt x u = true →
        n ≤ s + 2 * m.length + 22 * tt.length + 36 * x.length + 22 * u.length + 44 +
          ((xsy .ones none x).length + (wsy false none u).length) * ((xsy .ones none x).length + 2) +
          ((wsy false none u).length + 2 +
            (xsy .ones none x).length * (2 * (wsy false none u).length + 3))) := by
  obtain ⟨n1, hn1, h1⟩ := rec_run M e₀ e₁ x u m s tt hM hm
  obtain ⟨n2, h2, hb2⟩ := back_run (record tt x u)
  have h2' : (flip bind (TM2.step backM.m))^[n2]
      (some (initList backM (List.map (fun y : Rc => y) (record tt x u)))) =
      some (haltList backM [V tt x u]) := by
    refine (congrArg (fun l => (flip bind (TM2.step backM.m))^[n2] (some (initList backM l)))
      (List.map_id' (record tt x u))).trans (h2.trans ?_)
    have : decide ((imRun (stream (toks (record tt x u))) ims0).isSome = true) = V tt x u := by
      simp [V]
    exact congrArg (fun b => some (haltList backM [b])) this
  obtain ⟨n, hn, -, h⟩ := comp_run (M1 := recM M e₀ e₁) (M2 := backM) (fun y => y)
    (some (Sum.inl (Sum.inl true))) (fun h => by simp at h) (Gen.gpair (x, u)) (record tt x u)
    [V tt x u] n1 n2 h1 h2'
  refine ⟨n, h, fun hV => ?_⟩
  have hsome : ∃ m', imRun (stream (toks (record tt x u))) ims0 = some m' := by
    unfold V at hV
    exact Option.isSome_iff_exists.mp hV
  obtain ⟨m', hm'⟩ := hsome
  have hb := hb2 m' hm'
  have hc := stream_cost (toks (record tt x u)) m' hm'
  obtain ⟨c1, c2, c3⟩ := toks_counts tt x u
  rw [c1, c2, c3] at hc
  have hn' : n ≤ n1 + (2 * (record tt x u).length + 2) + n2 := hn
  rw [record_length] at hn' hb
  omega

end SP107

/-! The final assembly. -/

namespace SP107
open Turing

/-- A deterministic run reaches at most one halted configuration. -/
theorem iter_halt_unique {α : Type} (f : α → Option α) {a b : ℕ} {x h₁ h₂ : α}
    (ha : (flip bind f)^[a] (some x) = some h₁) (hb : (flip bind f)^[b] (some x) = some h₂)
    (e₁ : f h₁ = none) (e₂ : f h₂ = none) : h₁ = h₂ := by
  have key : ∀ (a b : ℕ) (h₁ h₂ : α), a ≤ b → (flip bind f)^[a] (some x) = some h₁ →
      (flip bind f)^[b] (some x) = some h₂ → f h₁ = none → h₁ = h₂ := by
    intro a b h₁ h₂ hab ha hb e₁
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm, Function.iterate_add_apply, ha] at hb
    cases k with
    | zero => simpa using hb
    | succ k =>
      rw [Function.iterate_succ_apply] at hb
      have : flip bind f (some h₁) = none := e₁
      rw [this, iter_none] at hb
      cases hb
  rcases le_total a b with h | h
  · exact key a b h₁ h₂ h ha hb e₁
  · exact (key b a h₂ h₁ h hb ha e₂).symm

/-- The time bound, as arithmetic. -/
theorem time_arith (n s ml T nx lu pl xs ws c W D Qq : ℕ)
    (hn : n ≤ s + 2 * ml + 22 * T + 36 * nx + 22 * lu + 44 +
      (xs + ws) * (xs + 2) + (ws + 2 + xs * (2 * ws + 3)))
    (hs : s ≤ c * T + c) (hml : ml = T) (hlu : lu = (pl + 1) * (nx + T + 1))
    (hxs : xs = D) (hws : ws ≤ W * (nx + T + 1) + 1)
    (hQ : Qq = (D + W + 1) * (D + 2) + (W + 3) + D * (2 * (W + 1) + 3))
    (hpl : 2 * (W + 1) + Qq ≤ pl) :
    n ≤ (c + 200) * ((pl + 1) * (nx + T + 1) + 1) := by
  subst hxs hlu
  rw [hml] at hn
  obtain ⟨S, hS⟩ : ∃ S, S = nx + T + 1 := ⟨_, rfl⟩
  rw [← hS] at hws hn ⊢
  have hS1 : 1 ≤ S := by omega
  have hBS : S ≤ (pl + 1) * S := Nat.le_mul_of_pos_left _ (by omega)
  have a1 : xs + ws ≤ (xs + W + 1) * S := by nlinarith
  have m1 : (xs + ws) * (xs + 2) ≤ (xs + W + 1) * (xs + 2) * S := by
    calc (xs + ws) * (xs + 2) ≤ (xs + W + 1) * S * (xs + 2) := Nat.mul_le_mul_right _ a1
      _ = (xs + W + 1) * (xs + 2) * S := by ring
  have m2 : ws + 2 ≤ (W + 3) * S := by nlinarith
  have a3 : 2 * ws + 3 ≤ (2 * (W + 1) + 3) * S := by nlinarith
  have m3 : xs * (2 * ws + 3) ≤ xs * (2 * (W + 1) + 3) * S := by
    calc xs * (2 * ws + 3) ≤ xs * ((2 * (W + 1) + 3) * S) := Nat.mul_le_mul_left _ a3
      _ = xs * (2 * (W + 1) + 3) * S := by ring
  have hQS : Qq * S ≤ pl * S := Nat.mul_le_mul_right _ (by omega)
  have eQ : Qq * S = (xs + W + 1) * (xs + 2) * S + (W + 3) * S + xs * (2 * (W + 1) + 3) * S := by
    rw [hQ]; ring
  have hcT : c * T ≤ c * ((pl + 1) * S) := Nat.mul_le_mul_left _ (by omega)
  have e1 : (c + 200) * ((pl + 1) * S + 1) = c * ((pl + 1) * S) + c + 200 * ((pl + 1) * S) + 200 := by
    ring
  have e2 : (pl + 1) * S = pl * S + S := by ring
  rw [e1]
  omega

-- github.com/jkivilin/pequalnp-related-findings · universal-verifier/UniversalVerifier.lean · wm__gh_jkivilin_6093df1e_39
end SP107

namespace SP107
open Turing PEqualNP.Library PEqualNP.Library.Machines

private theorem wm__gh_jkivilin_6093df1e_39 : True := trivial

theorem map_refl_inv {γ : Type} (l : List γ) : List.map (Equiv.refl γ).invFun l = l := by simp

/-- The verifier as a bundled machine with identity alphabets. -/
def uAux (M : FinTM2) (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    TM2ComputableAux (Bool ⊕ Bool) Bool where
  tm := uM M e₀ e₁
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem haltList_inj (tm : FinTM2) (l₁ l₂ : List (tm.Γ tm.k₁))
    (h : haltList tm l₁ = haltList tm l₂) : l₁ = l₂ := by
  have := congrArg (fun c : tm.Cfg => c.stk tm.k₁) h
  simpa [haltList_stk_k1] using this

/-- The statement for one language and one pair `i, j`. -/
theorem main_core (t : ℕ → ℕ) (c : ℕ)
    (ct : TM2ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (t x.length) true))
    (hct : ∀ n, ct.time n ≤ c * t n + c)
    (Mc : TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ) (L : Language Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔ ∃ u : List Bool, u.length = t x.length ∧
      Nonempty (TM2OutputsInTime Mc.tm ((encodePair (x, u)).map Mc.inputAlphabet.invFun)
        (some ((Computability.encodeBool true).map Mc.outputAlphabet.invFun))
        (a * (x.length + t x.length + 1) + a)))
    (i j : ℕ) :
    Xin (pOf Mc a) i j ∈ L ↔ ∃ u : List Bool,
      u.length = ((pOf Mc a).length + 1) *
        ((Xin (pOf Mc a) i j).length + t (Xin (pOf Mc a) i j).length + 1) ∧
      Nonempty (TM2OutputsInTime (uAux ct.tm ct.inputAlphabet.invFun ct.outputAlphabet).tm
        ((encodePair (Xin (pOf Mc a) i j, u)).map
          (uAux ct.tm ct.inputAlphabet.invFun ct.outputAlphabet).inputAlphabet.invFun)
        (some ((Computability.encodeBool true).map
          (uAux ct.tm ct.inputAlphabet.invFun ct.outputAlphabet).outputAlphabet.invFun))
        ((c + 200) * (((pOf Mc a).length + 1) *
          ((Xin (pOf Mc a) i j).length + t (Xin (pOf Mc a) i j).length + 1) + 1))) := by
  obtain ⟨x, hx⟩ : ∃ x, x = Xin (pOf Mc a) i j := ⟨_, rfl⟩
  rw [← hx]
  obtain ⟨T, hT⟩ : ∃ T, T = t x.length := ⟨_, rfl⟩
  rw [← hT]
  -- the clock on x
  have rc := ct.outputsFun x
  have hM : (flip bind (TM2.step ct.tm.m))^[rc.steps]
      (some (initList ct.tm (x.map ct.inputAlphabet.invFun))) =
      some (haltList ct.tm ((List.replicate (t x.length) true).map ct.outputAlphabet.invFun)) :=
    rc.evals_in_steps
  have hm : ((List.replicate (t x.length) true).map ct.outputAlphabet.invFun).map ct.outputAlphabet =
      List.replicate T true := by
    rw [List.map_map, hT]
    conv_rhs => rw [← List.map_id (List.replicate (t x.length) true)]
    exact List.map_congr_left fun y _ => ct.outputAlphabet.right_inv y
  have hU := fun u => uM_run ct.tm ct.inputAlphabet.invFun ct.outputAlphabet x u _ rc.steps
    (List.replicate T true) hM hm
  rw [hL x, ← hT]
  constructor
  · rintro ⟨u', hu', hr'⟩
    subst hu'
    rw [hx] at hr'
    obtain ⟨u, hlen, hV, hws⟩ := core_mpr Mc a i j u' hr'
    rw [← hx] at hlen hV hws
    obtain ⟨n, hn, hb⟩ := hU u
    refine ⟨u, hlen, ⟨⟨⟨n, ?_⟩, ?_⟩⟩⟩
    · rw [hV] at hn
      refine (congrArg (fun l => (flip bind (TM2.step (uM ct.tm ct.inputAlphabet.invFun
        ct.outputAlphabet).m))^[n] (some (initList (uM ct.tm ct.inputAlphabet.invFun
        ct.outputAlphabet) l))) (map_refl_inv (encodePair (x, u)))).trans (hn.trans ?_)
      exact congrArg (fun l => some (haltList (uM ct.tm ct.inputAlphabet.invFun
        ct.outputAlphabet) l)) (map_refl_inv (Computability.encodeBool true)).symm
    · have hxs : (xsy .ones none x).length = dLen Mc a := by rw [hx, xsy_pOf]; rfl
      have hpl := padLen_le Mc a
      have hbb := hb hV
      rw [hxs] at hbb
      simp only [List.length_replicate] at hbb
      exact time_arith n rc.steps _ u'.length x.length u.length (pOf Mc a).length (dLen Mc a) _ c
        (wLen Mc a) (dLen Mc a) (qLen Mc a) hbb
        (by have := rc.steps_le_m; have := hct x.length; rw [← hT] at this; omega)
        (by rw [List.length_map, List.length_replicate]; exact hT.symm) hlen rfl hws rfl hpl
  · rintro ⟨u, -, ⟨run⟩⟩
    obtain ⟨n, hn, -⟩ := hU u
    have hrun : (flip bind (TM2.step (uM ct.tm ct.inputAlphabet.invFun ct.outputAlphabet).m))^[run.steps]
        (some (initList (uM ct.tm ct.inputAlphabet.invFun ct.outputAlphabet) (Gen.gpair (x, u)))) =
        some (haltList (uM ct.tm ct.inputAlphabet.invFun ct.outputAlphabet) [true]) := by
      refine (congrArg (fun l => (flip bind (TM2.step (uM ct.tm ct.inputAlphabet.invFun
        ct.outputAlphabet).m))^[run.steps] (some (initList (uM ct.tm ct.inputAlphabet.invFun
        ct.outputAlphabet) l))) (map_refl_inv (encodePair (x, u))).symm).trans
        (run.evals_in_steps.trans ?_)
      exact congrArg (fun l => some (haltList (uM ct.tm ct.inputAlphabet.invFun
        ct.outputAlphabet) l)) (map_refl_inv (Computability.encodeBool true))
    have huniq := iter_halt_unique _ hrun hn rfl rfl
    have hV : V (List.replicate T true) x u = true := by
      have := haltList_inj _ _ _ huniq
      exact (List.cons.inj this).1.symm
    rw [hx] at hV
    obtain ⟨u', hu', hr⟩ := core_mp Mc a i j T u hV
    rw [← hx] at hr
    exact ⟨u', hu', hr⟩

end SP107

namespace SP107
open Turing

/-- **Hub task 4f5ed7ec1b2f**: the linear-time universal nondeterministic verifier. -/
theorem universal_verifier : let C := fun t : ℕ → ℕ => {L : Language Bool | ∃ (M : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool) (a : ℕ), ∀ x : List Bool, x ∈ L ↔ ∃ u : List Bool, u.length = t x.length ∧ Nonempty (Turing.TM2OutputsInTime M.tm ((PEqualNP.Library.encodePair (x, u)).map M.inputAlphabet.invFun) (some ((Computability.encodeBool true).map M.outputAlphabet.invFun)) (a * (x.length + t x.length + 1) + a))}; ∀ t : ℕ → ℕ, (∃ c : ℕ, PEqualNP.Library.ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x) (fun x : List Bool => List.replicate (t x.length) true) (fun n : ℕ => c * t n + c)) → Monotone t → (∀ n : ℕ, 1 ≤ t n) → (∀ n : ℕ, t n ≤ 2 ^ n) → let X := fun (p : List Bool) (i j : ℕ) => List.replicate p.length true ++ [false] ++ p ++ List.replicate i true ++ [false] ++ List.replicate j false; let B := fun (p : List Bool) (n : ℕ) => (p.length + 1) * (n + t n + 1); ∃ (U : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool) (b : ℕ), let A := fun (p x : List Bool) => ∃ u : List Bool, u.length = B p x.length ∧ Nonempty (Turing.TM2OutputsInTime U.tm ((PEqualNP.Library.encodePair (x, u)).map U.inputAlphabet.invFun) (some ((Computability.encodeBool true).map U.outputAlphabet.invFun)) (b * (B p x.length + 1))); ∀ L ∈ C t, ∃ p : List Bool, ∀ i j : ℕ, (X p i j ∈ L ↔ A p (X p i j)) := by
  intro C t ht hmono h1 h2 X B
  obtain ⟨c, ct, hct⟩ := ht
  refine ⟨uAux ct.tm ct.inputAlphabet.invFun ct.outputAlphabet, c + 200, ?_⟩
  intro A L hL
  obtain ⟨Mc, a, hLM⟩ := hL
  exact ⟨pOf Mc a, fun i j => main_core t c ct hct Mc a L hLM i j⟩

end SP107

-- End of universal-verifier/UniversalVerifier.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_6093df1e
