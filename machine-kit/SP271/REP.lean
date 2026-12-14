/- Ported from pequalnp-related-findings, tm2-combinators/REP.lean (ours, Apache-2.0): imports and namespaces changed only. -/
import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import SP271.Run

/-
  tm2-combinators/REP.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f42cc985.
-/

/-!
# Repeating a machine

For a machine `M` computing `g` on binary strings, `repM M e₀ d₀ e₁` reads `k` ones, a zero
and a string `y`, and writes `g^[k] y`. The stacks and the embedding of `M` are those of the
block-map machine (`BM.lean`); the loop is the one of `Library/Machines/Iter`, with the input
over one alphabet and the time summed over the rounds.

1. `l1`: the ones go to the counter `C`; after the zero, `l1b` moves the rest to `T`.
2. `l2`: move `T` to the input stack of `M` (order restored), then `l3`.
3. `l3`: pop `C`. A symbol: run `M`. Empty: go to `l5`.
4. `l4` (where a halted `M` lands): move the output of `M` to `T`, then `l2`.
5. `l5`: move the input stack of `M` to `T`. `l6`: move `T` to `O` and halt.
-/

namespace SP271.REP

open Turing SP271.Machines

/-- The four extra stacks. -/
inductive BX
  | I | C | T | O
  deriving DecidableEq

instance : Fintype BX :=
  Fintype.ofList [BX.I, BX.C, BX.T, BX.O] (fun x => by cases x <;> simp)

/-- The six extra labels. -/
inductive BL
  | l1 | l1b | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq

instance : Fintype BL :=
  Fintype.ofList [BL.l1, BL.l1b, BL.l2, BL.l3, BL.l4, BL.l5, BL.l6] (fun x => by cases x <;> simp)

variable (M : FinTM2)

/-- Stack alphabets of the composite. -/
@[reducible] def BΓ : M.K ⊕ BX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr _ => Bool

/-- Labels of the composite. -/
abbrev BΛ : Type := M.Λ ⊕ BL

/-- Internal state of the composite: that of `M` and one symbol in transit. -/
abbrev Bσ : Type := M.σ × Option Bool

variable {M}

/-- A statement of `M` inside the composite. Halting becomes a jump to `l4`. -/
def trB : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (BΓ M) (BΛ M) (Bσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trB q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trB q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trB q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trB q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trB q₁) (trB q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr BL.l4)

variable (M)

/-- The program of the composite. -/
def repProg (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) :
    BΛ M → TM2.Stmt (BΓ M) (BΛ M) (Bσ M)
  | Sum.inl l => trB (M.m l)
  | Sum.inr BL.l1 =>
    .pop (Sum.inr BX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => s.2.getD false)
          (.push (Sum.inr BX.C) (fun _ => true) (.goto fun _ => Sum.inr BL.l1))
          (.goto fun _ => Sum.inr BL.l1b))
        (.goto fun _ => Sum.inr BL.l2))
  | Sum.inr BL.l1b =>
    .pop (Sum.inr BX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr BX.T) (fun s => s.2.getD false) (.goto fun _ => Sum.inr BL.l1b))
        (.goto fun _ => Sum.inr BL.l2))
  | Sum.inr BL.l2 =>
    .pop (Sum.inr BX.T) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (s.2.getD false)) (.goto fun _ => Sum.inr BL.l2))
        (.goto fun _ => Sum.inr BL.l3))
  | Sum.inr BL.l3 =>
    .pop (Sum.inr BX.C) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.goto fun _ => Sum.inl M.main)
        (.goto fun _ => Sum.inr BL.l5))
  | Sum.inr BL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map e₁))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr BX.T) (fun s => s.2.getD false) (.goto fun _ => Sum.inr BL.l4))
        (.goto fun _ => Sum.inr BL.l2))
  | Sum.inr BL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o => (s.1, o.map d₀))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr BX.T) (fun s => s.2.getD false) (.goto fun _ => Sum.inr BL.l5))
        (.goto fun _ => Sum.inr BL.l6))
  | Sum.inr BL.l6 =>
    .pop (Sum.inr BX.T) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr BX.O) (fun s => s.2.getD false) (.goto fun _ => Sum.inr BL.l6))
        .halt)

/-- The composite machine. -/
def repM (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ BX
    k₀ := Sum.inr BX.I
    k₁ := Sum.inr BX.O
    Γ := BΓ M
    Λ := BΛ M
    main := Sum.inr BL.l1
    σ := Bσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := repProg M e₀ d₀ e₁ }

variable {M}

/-- All stacks of the composite: those of `M`, then `I`, `C`, `T`, `O`. -/
def bstk (S : ∀ k, List (M.Γ k)) (i cn t o : List Bool) : ∀ k, List (BΓ M k)
  | Sum.inl k => S k
  | Sum.inr BX.I => i
  | Sum.inr BX.C => cn
  | Sum.inr BX.T => t
  | Sum.inr BX.O => o

section bstk

variable (S : ∀ k, List (M.Γ k)) (i cn t o : List Bool)

@[simp] theorem bstk_M (k : M.K) : bstk S i cn t o (Sum.inl k) = S k := rfl
@[simp] theorem bstk_I : bstk S i cn t o (Sum.inr BX.I) = i := rfl
@[simp] theorem bstk_C : bstk S i cn t o (Sum.inr BX.C) = cn := rfl
@[simp] theorem bstk_T : bstk S i cn t o (Sum.inr BX.T) = t := rfl
@[simp] theorem bstk_O : bstk S i cn t o (Sum.inr BX.O) = o := rfl

theorem bstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (bstk S i cn t o) (Sum.inl k) x = bstk (Function.update S k x) i cn t o := by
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

theorem bstk_set_I (i' : List Bool) :
    Function.update (bstk S i cn t o) (Sum.inr BX.I) i' = bstk S i' cn t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem bstk_set_C (cn' : List Bool) :
    Function.update (bstk S i cn t o) (Sum.inr BX.C) cn' = bstk S i cn' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem bstk_set_T (t' : List Bool) :
    Function.update (bstk S i cn t o) (Sum.inr BX.T) t' = bstk S i cn t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem bstk_set_O (o' : List Bool) :
    Function.update (bstk S i cn t o) (Sum.inr BX.O) o' = bstk S i cn t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end bstk

/-- Configurations of the composite. -/
abbrev BCfg (M : FinTM2) : Type := TM2.Cfg (BΓ M) (BΛ M) (Bσ M)

/-- A configuration of `M` inside the composite; a halted `M` stands at `l4`. -/
def embB (b : Option Bool) (i cn t o : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : BCfg M :=
  ⟨some (c.l.elim (Sum.inr BL.l4) Sum.inl), (c.var, b), bstk c.stk i cn t o⟩

theorem simB (b : Option Bool) (i cn t o : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trB q) ((v, b) : Bσ M) (bstk S i cn t o) =
      embB b i cn t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← bstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← bstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trB, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem stepB (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
    (b : Option Bool) (i cn t o : List Bool)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (repProg M e₀ d₀ e₁) (embB b i cn t o c) = some (embB b i cn t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simB b i cn t o (M.m l) v S)

theorem bstk_nil : (bstk (fun _ => []) [] [] [] [] : ∀ k, List (BΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl

theorem bstk_nil_I (i : List Bool) :
    (bstk (fun _ => []) i [] [] [] : ∀ k, List (BΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (BΓ M k)) (Sum.inr BX.I) i :=
  (bstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [bstk_nil])

theorem bstk_nil_O (o : List Bool) :
-- github.com/jkivilin/pequalnp-related-findings · tm2-combinators/REP.lean · wm__gh_jkivilin_f42cc985_1
    (bstk (fun _ => []) [] [] [] o : ∀ k, List (BΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (BΓ M k)) (Sum.inr BX.O) o :=
  (bstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [bstk_nil])

/-! ## Running the composite -/

theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

private theorem wm__gh_jkivilin_f42cc985_1 : True := trivial

theorem upd_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] := by
  funext j
  by_cases h : j = k
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]

section run

variable (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)

local notation "stp" => flip bind (TM2.step (repProg M e₀ d₀ e₁))

variable (v : M.σ) (S : ∀ k, List (M.Γ k))

/-! ### `l1`, `l1b`: read the counter and the string -/

theorem r1_true (b : Option Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l1), (v, b), bstk S (true :: i) cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l1), (v, some true), bstk S i (true :: cn) t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_I, bstk_set_C]

theorem r1_false (b : Option Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l1), (v, b), bstk S (false :: i) cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l1b), (v, some false), bstk S i cn t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_I]

theorem rloop1 (i t o : List Bool) : ∀ (k : ℕ) (cn : List Bool) (b : Option Bool),
    (stp)^[k + 1]
        (some (⟨some (Sum.inr BL.l1), (v, b),
          bstk S (List.replicate k true ++ false :: i) cn t o⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l1b), (v, some false),
        bstk S i (List.replicate k true ++ cn) t o⟩ := by
  intro k
  induction k with
  | zero => intro cn b; exact r1_false e₀ d₀ e₁ v S b i cn t o
  | succ k ih =>
    intro cn b
    rw [Function.iterate_succ_apply]
    have e : stp (some (⟨some (Sum.inr BL.l1), (v, b),
        bstk S (true :: (List.replicate k true ++ false :: i)) cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l1), (v, some true),
          bstk S (List.replicate k true ++ false :: i) (true :: cn) t o⟩ :=
      r1_true e₀ d₀ e₁ v S b _ cn t o
    show (stp)^[k + 1] (stp (some (⟨some (Sum.inr BL.l1), (v, b),
      bstk S (true :: (List.replicate k true ++ false :: i)) cn t o⟩ : BCfg M))) = _
    rw [e, ih]
    simp [List.replicate_succ']

theorem r1b_cons (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l1b), (v, b), bstk S (a :: i) cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l1b), (v, some a), bstk S i cn (a :: t) o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_I, bstk_set_T]

theorem r1b_nil (b : Option Bool) (cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l1b), (v, b), bstk S [] cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l2), (v, none), bstk S [] cn t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_I]

theorem rloop1b (cn o : List Bool) : ∀ (i t : List Bool) (b : Option Bool),
    (stp)^[i.length + 1]
        (some (⟨some (Sum.inr BL.l1b), (v, b), bstk S i cn t o⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l2), (v, none), bstk S [] cn (i.reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro t b; exact r1b_nil e₀ d₀ e₁ v S b cn t o
  | cons a i ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp (some (⟨some (Sum.inr BL.l1b), (v, b), bstk S (a :: i) cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l1b), (v, some a), bstk S i cn (a :: t) o⟩ :=
      r1b_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]
    simp

/-! ### `l2`: load the input stack of `M` -/

theorem r2_cons (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn (a :: t) o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l2), (v, some a),
        bstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_T, bstk_set_M]

theorem r2_nil (b : Option Bool) (i cn o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn [] o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l3), (v, none), bstk S i cn [] o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_T]

theorem rloop2 (i cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option Bool),
    (stp)^[t.length + 1]
        (some (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn t o⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l3), (v, none),
        bstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) i cn [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact r2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn (a :: t) o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l2), (v, some a),
          bstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      r2_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]
    simp

/-! ### `l3`: the head of the main loop -/

theorem r3_cons (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l3), (v, b), bstk S i (a :: cn) t o⟩ : BCfg M) =
      some ⟨some (Sum.inl M.main), (v, some a), bstk S i cn t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_C]

theorem r3_nil (b : Option Bool) (i t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l3), (v, b), bstk S i [] t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l5), (v, none), bstk S i [] t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_C]

/-! ### `l4`: the output of `M` goes to the temporary stack -/

theorem r4_cons (b : Option Bool) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l4), (v, b), bstk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          BCfg M) =
      some ⟨some (Sum.inr BL.l4), (v, some (e₁ y)),
        bstk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_T, bstk_set_M]

theorem r4_nil (b : Option Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l4), (v, b), bstk (Function.update S M.k₁ []) i cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l2), (v, none), bstk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_M]

theorem rloop4 (i cn o : List Bool) : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option Bool),
    (stp)^[m.length + 1]
        (some (⟨some (Sum.inr BL.l4), (v, b), bstk (Function.update S M.k₁ m) i cn t o⟩ :
          BCfg M)) =
      some ⟨some (Sum.inr BL.l2), (v, none),
        bstk (Function.update S M.k₁ []) i cn ((m.map e₁).reverse ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact r4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr BL.l4), (v, b),
          bstk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l4), (v, some (e₁ y)),
          bstk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      r4_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]
    simp

/-! ### `l5`, `l6`: the final value leaves the input stack of `M` -/

theorem r5_cons (b : Option Bool) (y : M.Γ M.k₀) (m : List (M.Γ M.k₀)) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l5), (v, b), bstk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          BCfg M) =
      some ⟨some (Sum.inr BL.l5), (v, some (d₀ y)),
        bstk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_T, bstk_set_M]

theorem r5_nil (b : Option Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l5), (v, b), bstk (Function.update S M.k₀ []) i cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l6), (v, none), bstk (Function.update S M.k₀ []) i cn t o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_M]

theorem rloop5 (i cn o : List Bool) : ∀ (m : List (M.Γ M.k₀)) (t : List Bool) (b : Option Bool),
    (stp)^[m.length + 1]
        (some (⟨some (Sum.inr BL.l5), (v, b), bstk (Function.update S M.k₀ m) i cn t o⟩ :
          BCfg M)) =
      some ⟨some (Sum.inr BL.l6), (v, none),
        bstk (Function.update S M.k₀ []) i cn ((m.map d₀).reverse ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact r5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr BL.l5), (v, b),
          bstk (Function.update S M.k₀ (y :: m)) i cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l5), (v, some (d₀ y)),
          bstk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      r5_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]
    simp

theorem r6_cons (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l6), (v, b), bstk S i cn (a :: t) o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l6), (v, some a), bstk S i cn t (a :: o)⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_T, bstk_set_O]

theorem r6_nil (b : Option Bool) (i cn o : List Bool) :
    TM2.step (repProg M e₀ d₀ e₁)
        (⟨some (Sum.inr BL.l6), (v, b), bstk S i cn [] o⟩ : BCfg M) =
      some ⟨none, (v, none), bstk S i cn [] o⟩ := by
  simp [TM2.step, repProg, TM2.stepAux, bstk_set_T]

theorem rloop6 (i cn : List Bool) : ∀ (t o : List Bool) (b : Option Bool),
    (stp)^[t.length + 1]
        (some (⟨some (Sum.inr BL.l6), (v, b), bstk S i cn t o⟩ : BCfg M)) =
      some ⟨none, (v, none), bstk S i cn [] (t.reverse ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact r6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp (some (⟨some (Sum.inr BL.l6), (v, b), bstk S i cn (a :: t) o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l6), (v, some a), bstk S i cn t (a :: o)⟩ :=
      r6_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]
    simp

end run

section main

variable (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
-- github.com/jkivilin/pequalnp-related-findings · tm2-combinators/REP.lean · wm__gh_jkivilin_f42cc985_2

local notation "stp" => flip bind (TM2.step (repProg M e₀ d₀ e₁))

/-- One round: pop the counter, run `M`, move its output back to its input stack. -/
theorem round_run (z : List Bool) (s : ℕ) (m : List (M.Γ M.k₁))
    (hrun : (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m))
    (cn o : List Bool) (b : Option Bool) :
    (stp)^[m.length + 1 + (m.length + 1 + (s + 1))]
        (some (⟨some (Sum.inr BL.l3), (M.initialState, b),
          bstk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (true :: cn) [] o⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l3), (M.initialState, none),
        bstk (Function.update (fun _ => []) M.k₀ ((m.map e₁).map e₀)) [] cn [] o⟩ := by
  have q1 : stp (some (⟨some (Sum.inr BL.l3), (M.initialState, b),
      bstk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (true :: cn) [] o⟩ : BCfg M)) =
      some ⟨some (Sum.inl M.main), (M.initialState, some true),
        bstk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] o⟩ :=
    r3_cons e₀ d₀ e₁ M.initialState _ b true [] cn [] o
  have q2 := simulate (TM2.step M.m) (TM2.step (repProg M e₀ d₀ e₁))
    (embB (some true) [] cn [] o) (stepB e₀ d₀ e₁ (some true) [] cn [] o) s _ _ hrun
  have e2a : embB (some true) [] cn [] o (initList M (z.map e₀)) =
      (⟨some (Sum.inl M.main), (M.initialState, some true),
        bstk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] o⟩ : BCfg M) := by
    rw [initList_eq]; rfl
  have e2b : embB (some true) [] cn [] o (haltList M m) =
      (⟨some (Sum.inr BL.l4), (M.initialState, some true),
        bstk (Function.update (fun _ => []) M.k₁ m) [] cn [] o⟩ : BCfg M) := by
    rw [haltList_eq]; rfl
  rw [e2a, e2b] at q2
  have q3 := rloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn o m [] (some true)
  rw [upd_nil, List.append_nil] at q3
  have q4 := rloop2 e₀ d₀ e₁ M.initialState [] cn o (m.map e₁).reverse (fun _ => []) none
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] at q4
  exact iter_trans _ (iter_trans _ (iter_trans (TM2.step (repProg M e₀ d₀ e₁)) (a := 1) q1 q2)
    q3) q4

/-- The cost of `k` rounds from `z`. -/
def rcost (tG : List Bool → ℕ) (g : List Bool → List Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | k + 1, z => tG z + 2 * (g z).length + 3 + rcost tG g k (g z)

/-- All rounds. -/
theorem rounds_run (g : List Bool → List Bool) (tG : List Bool → ℕ)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ tG z ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (o : List Bool) : ∀ (k : ℕ) (z : List Bool) (b : Option Bool),
    ∃ (n : ℕ) (b' : Option Bool), n ≤ rcost tG g k z ∧
      (stp)^[n] (some (⟨some (Sum.inr BL.l3), (M.initialState, b),
          bstk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (List.replicate k true) []
            o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l3), (M.initialState, b'),
          bstk (Function.update (fun _ => []) M.k₀ ((g^[k] z).map e₀)) [] [] [] o⟩
  | 0, z, b => ⟨0, b, Nat.zero_le _, rfl⟩
  | k + 1, z, b => by
    obtain ⟨s, m, hs, hr, hm⟩ := hrun z
    have q1 := round_run e₀ d₀ e₁ z s m hr (List.replicate k true) o b
    rw [hm] at q1
    obtain ⟨n, b', hn, q2⟩ := rounds_run g tG hrun o k (g z) none
    have hml : m.length = (g z).length := by rw [← hm, List.length_map]
    refine ⟨n + (m.length + 1 + (m.length + 1 + (s + 1))), b', ?_, ?_⟩
    · show _ ≤ tG z + 2 * (g z).length + 3 + rcost tG g k (g z)
      omega
    · rw [Function.iterate_succ_apply]
      exact iter_trans _ q1 q2

/-- The run of the composite: `k` ones, a zero and `y` give `g^[k] y`. -/
theorem rep_run (hd : ∀ a, d₀ (e₀ a) = a) (g : List Bool → List Bool) (tG : List Bool → ℕ)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ tG z ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (k : ℕ) (y : List Bool) :
    ∃ n, n ≤ rcost tG g k y + k + 2 * y.length + 2 * (g^[k] y).length + 6 ∧
      (stp)^[n] (some (initList (repM M e₀ d₀ e₁) (List.replicate k true ++ false :: y))) =
        some (haltList (repM M e₀ d₀ e₁) (g^[k] y)) := by
  have e0 : initList (repM M e₀ d₀ e₁) (List.replicate k true ++ false :: y) =
      (⟨some (Sum.inr BL.l1), (M.initialState, none),
        bstk (fun _ => []) (List.replicate k true ++ false :: y) [] [] []⟩ : BCfg M) := by
    rw [bstk_nil_I]
    exact initList_eq (repM M e₀ d₀ e₁) _
  have e1 : haltList (repM M e₀ d₀ e₁) (g^[k] y) =
      (⟨none, (M.initialState, none), bstk (fun _ => []) [] [] [] (g^[k] y)⟩ : BCfg M) := by
    rw [bstk_nil_O]
    exact haltList_eq (repM M e₀ d₀ e₁) _
  have q1 := rloop1 e₀ d₀ e₁ M.initialState (fun _ => []) y [] [] k [] none
  rw [List.append_nil] at q1
  have q2 := rloop1b e₀ d₀ e₁ M.initialState (fun _ => []) (List.replicate k true) [] y []
    (some false)
  rw [List.append_nil] at q2
  have q3 := rloop2 e₀ d₀ e₁ M.initialState [] (List.replicate k true) [] y.reverse
    (fun _ => []) none
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at q3
  obtain ⟨n, b', hn, q4⟩ := rounds_run e₀ d₀ e₁ g tG hrun [] k y none
  have q5 : stp (some (⟨some (Sum.inr BL.l3), (M.initialState, b'),
      bstk (Function.update (fun _ => []) M.k₀ ((g^[k] y).map e₀)) [] [] [] []⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l5), (M.initialState, none),
        bstk (Function.update (fun _ => []) M.k₀ ((g^[k] y).map e₀)) [] [] [] []⟩ :=
    r3_nil e₀ d₀ e₁ M.initialState _ b' [] [] []
  have q6 := rloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] ((g^[k] y).map e₀) [] none
  have hdd : ((g^[k] y).map e₀).map d₀ = g^[k] y := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g^[k] y)]
    exact List.map_congr_left fun a _ => hd a
  rw [upd_nil, hdd, List.append_nil, List.length_map] at q6
  have q7 := rloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] (g^[k] y).reverse [] none
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at q7
  rw [e0, e1]
  have qa := iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4
  have qb := iter_trans _ (iter_trans _ (iter_trans (TM2.step (repProg M e₀ d₀ e₁)) (b := 1)
    qa q5) q6) q7
  exact ⟨_, by omega, qb⟩

/-- The cost of `k` rounds from `a`, on an encoded domain. -/
def rcostE {α : Type} (enc : α → List Bool) (f : α → α) (tG : α → ℕ) : ℕ → α → ℕ
  | 0, _ => 0
  | k + 1, a => tG a + 2 * (enc (f a)).length + 3 + rcostE enc f tG k (f a)

/-- All rounds, on an encoded domain. -/
theorem rounds_runE {α : Type} (enc : α → List Bool) (f : α → α) (tG : α → ℕ)
    (hrun : ∀ a : α, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ tG a ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M ((enc a).map e₀))) = some (haltList M m) ∧
        m.map e₁ = enc (f a))
    (o : List Bool) : ∀ (k : ℕ) (a : α) (b : Option Bool),
    ∃ (n : ℕ) (b' : Option Bool), n ≤ rcostE enc f tG k a ∧
      (stp)^[n] (some (⟨some (Sum.inr BL.l3), (M.initialState, b),
          bstk (Function.update (fun _ => []) M.k₀ ((enc a).map e₀)) [] (List.replicate k true) []
            o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l3), (M.initialState, b'),
          bstk (Function.update (fun _ => []) M.k₀ ((enc (f^[k] a)).map e₀)) [] [] [] o⟩
  | 0, a, b => ⟨0, b, Nat.zero_le _, rfl⟩
  | k + 1, a, b => by
    obtain ⟨s, m, hs, hr, hm⟩ := hrun a
    have q1 := round_run e₀ d₀ e₁ (enc a) s m hr (List.replicate k true) o b
    rw [hm] at q1
    obtain ⟨n, b', hn, q2⟩ := rounds_runE enc f tG hrun o k (f a) none
    have hml : m.length = (enc (f a)).length := by rw [← hm, List.length_map]
    refine ⟨n + (m.length + 1 + (m.length + 1 + (s + 1))), b', ?_, ?_⟩
    · show _ ≤ tG a + 2 * (enc (f a)).length + 3 + rcostE enc f tG k (f a)
      omega
    · rw [Function.iterate_succ_apply]
      exact iter_trans _ q1 q2

/-- The run of the composite on an encoded domain. -/
theorem rep_runE (hd : ∀ a, d₀ (e₀ a) = a) {α : Type} (enc : α → List Bool) (f : α → α)
    (tG : α → ℕ)
    (hrun : ∀ a : α, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ tG a ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M ((enc a).map e₀))) = some (haltList M m) ∧
        m.map e₁ = enc (f a))
    (k : ℕ) (x : α) :
    ∃ n, n ≤ rcostE enc f tG k x + k + 2 * (enc x).length + 2 * (enc (f^[k] x)).length + 6 ∧
      (stp)^[n] (some (initList (repM M e₀ d₀ e₁) (List.replicate k true ++ false :: enc x))) =
        some (haltList (repM M e₀ d₀ e₁) (enc (f^[k] x))) := by
  have e0 : initList (repM M e₀ d₀ e₁) (List.replicate k true ++ false :: enc x) =
      (⟨some (Sum.inr BL.l1), (M.initialState, none),
        bstk (fun _ => []) (List.replicate k true ++ false :: enc x) [] [] []⟩ : BCfg M) := by
    rw [bstk_nil_I]
    exact initList_eq (repM M e₀ d₀ e₁) _
  have e1 : haltList (repM M e₀ d₀ e₁) (enc (f^[k] x)) =
      (⟨none, (M.initialState, none), bstk (fun _ => []) [] [] [] (enc (f^[k] x))⟩ : BCfg M) := by
    rw [bstk_nil_O]
    exact haltList_eq (repM M e₀ d₀ e₁) _
  have q1 := rloop1 e₀ d₀ e₁ M.initialState (fun _ => []) (enc x) [] [] k [] none
  rw [List.append_nil] at q1
  have q2 := rloop1b e₀ d₀ e₁ M.initialState (fun _ => []) (List.replicate k true) [] (enc x) []
    (some false)
  rw [List.append_nil] at q2
  have q3 := rloop2 e₀ d₀ e₁ M.initialState [] (List.replicate k true) [] (enc x).reverse
    (fun _ => []) none
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at q3
  obtain ⟨n, b', hn, q4⟩ := rounds_runE e₀ d₀ e₁ enc f tG hrun [] k x none
  have q5 : stp (some (⟨some (Sum.inr BL.l3), (M.initialState, b'),
      bstk (Function.update (fun _ => []) M.k₀ ((enc (f^[k] x)).map e₀)) [] [] [] []⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l5), (M.initialState, none),
        bstk (Function.update (fun _ => []) M.k₀ ((enc (f^[k] x)).map e₀)) [] [] [] []⟩ :=
    r3_nil e₀ d₀ e₁ M.initialState _ b' [] [] []
  have q6 := rloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] ((enc (f^[k] x)).map e₀) [] none
  have hdd : ((enc (f^[k] x)).map e₀).map d₀ = enc (f^[k] x) := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (enc (f^[k] x))]
    exact List.map_congr_left fun a _ => hd a
  rw [upd_nil, hdd, List.append_nil, List.length_map] at q6
  have q7 := rloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] (enc (f^[k] x)).reverse [] none
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at q7
  rw [e0, e1]
  have qa := iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4
  have qb := iter_trans _ (iter_trans _ (iter_trans (TM2.step (repProg M e₀ d₀ e₁)) (b := 1)
    qa q5) q6) q7
  exact ⟨_, by omega, qb⟩

end main

/-- Repeating a machine, as a statement of the house: if `g` is computed within `tG z` steps
on `z`, then `(k, y) ↦ g^[k] y`, on the input `k` ones, a zero, `y`, is computed within the
sum of the round costs plus a linear term. -/
theorem repeatM (g : List Bool → List Bool) (tG : List Bool → ℕ)
    (hG : PEqualNP.CircuitLowerBounds.ComputableWithin (fun w : List Bool => w)
      (fun w : List Bool => w) g tG) :
    PEqualNP.CircuitLowerBounds.ComputableWithin
      (fun p : ℕ × List Bool => List.replicate p.1 true ++ false :: p.2)
      (fun x : List Bool => x) (fun p => g^[p.1] p.2)
      (fun p => rcost tG g p.1 p.2 + p.1 + 2 * p.2.length + 2 * (g^[p.1] p.2).length + 6) := by
  obtain ⟨c, hc⟩ := hG
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)), s ≤ tG z ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    obtain ⟨r⟩ := hc z
    refine ⟨r.steps, List.map c.outputAlphabet.invFun (g z), r.steps_le_m, r.evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key := fun p : ℕ × List Bool => rep_run e₀ d₀ e₁ hd g tG hrun p.1 p.2
  refine ⟨⟨repM c.tm e₀ d₀ e₁, Equiv.refl _, Equiv.refl _⟩, fun p => ⟨{
    steps := Classical.choose (key p)
    evals_in_steps := by
      have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
        fun γ l => by simp
      exact (congrArg (fun l => (flip bind (TM2.step (repProg c.tm e₀ d₀ e₁)))^[
        Classical.choose (key p)] (some (initList (repM c.tm e₀ d₀ e₁) l)))
        (hm _ (List.replicate p.1 true ++ false :: p.2))).trans
        ((Classical.choose_spec (key p)).2.trans
        (congrArg (fun l => some (haltList (repM c.tm e₀ d₀ e₁) l))
          (hm _ (g^[p.1] p.2)).symm))
    steps_le_m := (Classical.choose_spec (key p)).1 }⟩⟩

/-- Repeating a machine on an encoded domain: if `f` is computed within `tG a` steps on
`enc a`, then `(k, a) ↦ f^[k] a`, on the input `k` ones, a zero, `enc a`, is computed within
the sum of the round costs plus a linear term. -/
theorem repeatE {α : Type} (enc : α → List Bool) (f : α → α) (tG : α → ℕ)
    (hG : PEqualNP.CircuitLowerBounds.ComputableWithin enc enc f tG) :
    PEqualNP.CircuitLowerBounds.ComputableWithin
      (fun p : ℕ × α => List.replicate p.1 true ++ false :: enc p.2)
      enc (fun p => f^[p.1] p.2)
      (fun p => rcostE enc f tG p.1 p.2 + p.1 + 2 * (enc p.2).length
        + 2 * (enc (f^[p.1] p.2)).length + 6) := by
  obtain ⟨c, hc⟩ := hG
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ a : α, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)), s ≤ tG a ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm ((enc a).map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = enc (f a) := by
    intro a
    obtain ⟨r⟩ := hc a
    refine ⟨r.steps, List.map c.outputAlphabet.invFun (enc (f a)), r.steps_le_m,
      r.evals_in_steps, ?_⟩
-- github.com/jkivilin/pequalnp-related-findings · tm2-combinators/REP.lean · wm__gh_jkivilin_f42cc985_3
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (enc (f a))]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key := fun p : ℕ × α => rep_runE e₀ d₀ e₁ hd enc f tG hrun p.1 p.2
  refine ⟨⟨repM c.tm e₀ d₀ e₁, Equiv.refl _, Equiv.refl _⟩, fun p => ⟨{
    steps := Classical.choose (key p)
    evals_in_steps := by
      have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
        fun γ l => by simp
      exact (congrArg (fun l => (flip bind (TM2.step (repProg c.tm e₀ d₀ e₁)))^[
        Classical.choose (key p)] (some (initList (repM c.tm e₀ d₀ e₁) l)))
        (hm _ (List.replicate p.1 true ++ false :: enc p.2))).trans
        ((Classical.choose_spec (key p)).2.trans
        (congrArg (fun l => some (haltList (repM c.tm e₀ d₀ e₁) l))
          (hm _ (enc (f^[p.1] p.2))).symm))
    steps_le_m := (Classical.choose_spec (key p)).1 }⟩⟩

end SP271.REP

#print axioms SP271.REP.stepB
#print axioms SP271.REP.rloop1
#print axioms SP271.REP.rloop6
#print axioms SP271.REP.repeatM
#print axioms SP271.REP.repeatE

-- End of tm2-combinators/REP.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f42cc985
