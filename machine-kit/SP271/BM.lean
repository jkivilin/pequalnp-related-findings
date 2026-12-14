/- Ported from pequalnp-related-findings, tm2-combinators/BM.lean (ours, Apache-2.0): imports and namespaces changed only. -/
import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import SP271.Run

/-
  tm2-combinators/BM.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bed3d518.
-/

/-!
# The block-map machine

For a machine `M` computing `G` on binary strings, `bmapM M e₀ e₁` reads a sequence of frames
(a payload bit `b` as `true b`, the end of a frame as `false false`) and writes the
concatenation of `G` of the payloads. It has the stacks of `M` and four more: the input `I`,
an accumulator `C` (the output so far, reversed), a temporary stack `T` and the output `O`.

1. `l1`: pop `I`. Empty: go to `l5`. `true`: go to `l1b`. `false`: go to `l1c`.
2. `l1b`: pop the payload bit to `T`, back to `l1`. `l1c`: pop the second `false`, go to `l2`.
3. `l2`: move `T` to the input stack of `M` (order restored), then run `M`.
4. `l4` (where a halted `M` lands): move the output of `M` to `C`, then back to `l1`.
5. `l5`: move `C` to `O` and halt.

The template is `Library/Machines/Iter`.
-/

namespace SP271.BM

open Turing SP271.Machines

/-- The four extra stacks. -/
inductive BX
  | I | C | T | O
  deriving DecidableEq

instance : Fintype BX :=
  Fintype.ofList [BX.I, BX.C, BX.T, BX.O] (fun x => by cases x <;> simp)

/-- The six extra labels. -/
inductive BL
  | l1 | l1b | l1c | l2 | l4 | l5
  deriving DecidableEq

instance : Fintype BL :=
  Fintype.ofList [BL.l1, BL.l1b, BL.l1c, BL.l2, BL.l4, BL.l5] (fun x => by cases x <;> simp)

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
def bmProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    BΛ M → TM2.Stmt (BΓ M) (BΛ M) (Bσ M)
  | Sum.inl l => trB (M.m l)
  | Sum.inr BL.l1 =>
    .pop (Sum.inr BX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => s.2.getD false)
          (.goto fun _ => Sum.inr BL.l1b)
          (.goto fun _ => Sum.inr BL.l1c))
        (.goto fun _ => Sum.inr BL.l5))
  | Sum.inr BL.l1b =>
    .pop (Sum.inr BX.I) (fun s o => (s.1, o))
      (.push (Sum.inr BX.T) (fun s => s.2.getD false) (.goto fun _ => Sum.inr BL.l1))
  | Sum.inr BL.l1c =>
    .pop (Sum.inr BX.I) (fun s o => (s.1, o)) (.goto fun _ => Sum.inr BL.l2)
  | Sum.inr BL.l2 =>
    .pop (Sum.inr BX.T) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (s.2.getD false)) (.goto fun _ => Sum.inr BL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr BL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map e₁))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr BX.C) (fun s => s.2.getD false) (.goto fun _ => Sum.inr BL.l4))
        (.goto fun _ => Sum.inr BL.l1))
  | Sum.inr BL.l5 =>
    .pop (Sum.inr BX.C) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr BX.O) (fun s => s.2.getD false) (.goto fun _ => Sum.inr BL.l5))
        .halt)

/-- The composite machine. -/
def bmapM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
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
    m := bmProg M e₀ e₁ }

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

theorem stepB (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)
    (b : Option Bool) (i cn t o : List Bool)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (bmProg M e₀ e₁) (embB b i cn t o c) = some (embB b i cn t o c') := by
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
    (bstk (fun _ => []) [] [] [] o : ∀ k, List (BΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (BΓ M k)) (Sum.inr BX.O) o :=
  (bstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [bstk_nil])

/-! ## Running the composite -/

theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
-- github.com/jkivilin/pequalnp-related-findings · tm2-combinators/BM.lean · wm__gh_jkivilin_bed3d518_1
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

section run

variable (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

local notation "stp" => flip bind (TM2.step (bmProg M e₀ e₁))

variable (v : M.σ) (S : ∀ k, List (M.Γ k))

/-- A frame: every payload bit after a `true`, then `false false`. -/
def frame (w : List Bool) : List Bool := w.flatMap (fun b => [true, b]) ++ [false, false]

private theorem wm__gh_jkivilin_bed3d518_1 : True := trivial

theorem frame_nil : frame [] = [false, false] := rfl

theorem frame_cons (a : Bool) (w : List Bool) : frame (a :: w) = true :: a :: frame w := rfl

/-! ### `l1`, `l1b`, `l1c`: read a frame -/

theorem b1_true (b : Option Bool) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l1), (v, b), bstk S (true :: i) cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l1b), (v, some true), bstk S i cn t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_I]

theorem b1_false (b : Option Bool) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l1), (v, b), bstk S (false :: i) cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l1c), (v, some false), bstk S i cn t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_I]

theorem b1_nil (b : Option Bool) (cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l1), (v, b), bstk S [] cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l5), (v, none), bstk S [] cn t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_I]

theorem b1b (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l1b), (v, b), bstk S (a :: i) cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l1), (v, some a), bstk S i cn (a :: t) o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_I, bstk_set_T]

theorem b1c (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l1c), (v, b), bstk S (a :: i) cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l2), (v, some a), bstk S i cn t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_I]

theorem bloop1 (i cn o : List Bool) : ∀ (w t : List Bool) (b : Option Bool),
    (stp)^[2 * w.length + 2]
        (some (⟨some (Sum.inr BL.l1), (v, b), bstk S (frame w ++ i) cn t o⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l2), (v, some false), bstk S i cn (w.reverse ++ t) o⟩ := by
  intro w
  induction w with
  | nil =>
    intro t b
    have e1 : stp (some (⟨some (Sum.inr BL.l1), (v, b),
        bstk S (false :: false :: i) cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l1c), (v, some false), bstk S (false :: i) cn t o⟩ :=
      b1_false e₀ e₁ v S b (false :: i) cn t o
    have e2 : stp (some (⟨some (Sum.inr BL.l1c), (v, some false),
        bstk S (false :: i) cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l2), (v, some false), bstk S i cn t o⟩ :=
      b1c e₀ e₁ v S (some false) false i cn t o
    show (stp)^[2] (some (⟨some (Sum.inr BL.l1), (v, b),
      bstk S (false :: false :: i) cn t o⟩ : BCfg M)) = _
    rw [Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2]
    rfl
  | cons a w ih =>
    intro t b
    have e1 : stp (some (⟨some (Sum.inr BL.l1), (v, b),
        bstk S (true :: a :: (frame w ++ i)) cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l1b), (v, some true), bstk S (a :: (frame w ++ i)) cn t o⟩ :=
      b1_true e₀ e₁ v S b (a :: (frame w ++ i)) cn t o
    have e2 : stp (some (⟨some (Sum.inr BL.l1b), (v, some true),
        bstk S (a :: (frame w ++ i)) cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l1), (v, some a), bstk S (frame w ++ i) cn (a :: t) o⟩ :=
      b1b e₀ e₁ v S (some true) a (frame w ++ i) cn t o
    rw [show 2 * (a :: w).length + 2 = (2 * w.length + 2) + 1 + 1 by
      rw [List.length_cons]; ring]
    show (stp)^[2 * w.length + 2 + 1 + 1] (some (⟨some (Sum.inr BL.l1), (v, b),
      bstk S (true :: a :: (frame w ++ i)) cn t o⟩ : BCfg M)) = _
    rw [Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, ih]
    simp

/-! ### `l2`: load the input stack of `M` -/

theorem b2_cons (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn (a :: t) o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l2), (v, some a),
        bstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_T, bstk_set_M]

theorem b2_nil (b : Option Bool) (i cn o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn [] o⟩ : BCfg M) =
      some ⟨some (Sum.inl M.main), (v, none), bstk S i cn [] o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_T]

theorem bloop2 (i cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option Bool),
    (stp)^[t.length + 1]
        (some (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn t o⟩ : BCfg M)) =
      some ⟨some (Sum.inl M.main), (v, none),
        bstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) i cn [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact b2_nil e₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr BL.l2), (v, b), bstk S i cn (a :: t) o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l2), (v, some a),
          bstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      b2_cons e₀ e₁ v S b a i cn t o
    rw [e, ih]
    simp

/-! ### `l5`: write the output -/

theorem b5_cons (b : Option Bool) (a : Bool) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l5), (v, b), bstk S i (a :: cn) t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l5), (v, some a), bstk S i cn t (a :: o)⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_C, bstk_set_O]

theorem b5_nil (b : Option Bool) (i t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l5), (v, b), bstk S i [] t o⟩ : BCfg M) =
      some ⟨none, (v, none), bstk S i [] t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_C]

theorem bloop5 (i t : List Bool) : ∀ (cn o : List Bool) (b : Option Bool),
    (stp)^[cn.length + 1]
        (some (⟨some (Sum.inr BL.l5), (v, b), bstk S i cn t o⟩ : BCfg M)) =
      some ⟨none, (v, none), bstk S i [] t (cn.reverse ++ o)⟩ := by
  intro cn
  induction cn with
  | nil => intro o b; exact b5_nil e₀ e₁ v S b i t o
  | cons a cn ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr BL.l5), (v, b), bstk S i (a :: cn) t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l5), (v, some a), bstk S i cn t (a :: o)⟩ :=
      b5_cons e₀ e₁ v S b a i cn t o
    rw [e, ih]
    simp

/-! ### `l4`: the output of `M` goes to the accumulator -/

theorem b4_cons (b : Option Bool) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l4), (v, b), bstk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          BCfg M) =
      some ⟨some (Sum.inr BL.l4), (v, some (e₁ y)),
        bstk (Function.update S M.k₁ m) i (e₁ y :: cn) t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_C, bstk_set_M]

theorem b4_nil (b : Option Bool) (i cn t o : List Bool) :
    TM2.step (bmProg M e₀ e₁)
        (⟨some (Sum.inr BL.l4), (v, b), bstk (Function.update S M.k₁ []) i cn t o⟩ : BCfg M) =
      some ⟨some (Sum.inr BL.l1), (v, none), bstk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, bmProg, TM2.stepAux, bstk_set_M]

theorem bloop4 (i t o : List Bool) : ∀ (m : List (M.Γ M.k₁)) (cn : List Bool) (b : Option Bool),
    (stp)^[m.length + 1]
        (some (⟨some (Sum.inr BL.l4), (v, b), bstk (Function.update S M.k₁ m) i cn t o⟩ :
          BCfg M)) =
      some ⟨some (Sum.inr BL.l1), (v, none),
        bstk (Function.update S M.k₁ []) i ((m.map e₁).reverse ++ cn) t o⟩ := by
  intro m
  induction m with
  | nil => intro cn b; exact b4_nil e₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro cn b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : stp
        (some (⟨some (Sum.inr BL.l4), (v, b),
          bstk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l4), (v, some (e₁ y)),
          bstk (Function.update S M.k₁ m) i (e₁ y :: cn) t o⟩ :=
      b4_cons e₀ e₁ v S b y m i cn t o
    rw [e, ih]
    simp

/-! ### One block, and all blocks -/

theorem upd_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] := by
  funext j
  by_cases h : j = k
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]

/-- One block: read the frame, run `M`, move its output to the accumulator. -/
theorem block_run (w : List Bool) (s : ℕ) (m : List (M.Γ M.k₁))
    (hrun : (flip bind (TM2.step M.m))^[s] (some (initList M (w.map e₀))) = some (haltList M m))
    (i cn o : List Bool) (b : Option Bool) :
    (stp)^[m.length + 1 + (s + (w.length + 1 + (2 * w.length + 2)))]
        (some (⟨some (Sum.inr BL.l1), (M.initialState, b),
          bstk (fun _ => []) (frame w ++ i) cn [] o⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l1), (M.initialState, none),
        bstk (fun _ => []) i ((m.map e₁).reverse ++ cn) [] o⟩ := by
  have q1 := bloop1 e₀ e₁ M.initialState (fun _ => []) i cn o w [] b
  rw [List.append_nil] at q1
  have q2 := bloop2 e₀ e₁ M.initialState i cn o w.reverse (fun _ => []) (some false)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at q2
  have q3 := simulate (TM2.step M.m) (TM2.step (bmProg M e₀ e₁)) (embB none i cn [] o)
    (stepB e₀ e₁ none i cn [] o) s _ _ hrun
  have e3a : embB none i cn [] o (initList M (w.map e₀)) =
      (⟨some (Sum.inl M.main), (M.initialState, none),
        bstk (Function.update (fun _ => []) M.k₀ (w.map e₀)) i cn [] o⟩ : BCfg M) := by
    rw [initList_eq]; rfl
  have e3b : embB none i cn [] o (haltList M m) =
      (⟨some (Sum.inr BL.l4), (M.initialState, none),
        bstk (Function.update (fun _ => []) M.k₁ m) i cn [] o⟩ : BCfg M) := by
    rw [haltList_eq]; rfl
  rw [e3a, e3b] at q3
  have q4 := bloop4 e₀ e₁ M.initialState (fun _ => []) i [] o m cn none
  rw [upd_nil] at q4
  exact iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4

/-- The cost of the blocks: for each, three passes over the payload, the run of `M`, and its
output. -/
def cost (tG : List Bool → ℕ) (G : List Bool → List Bool) (ws : List (List Bool)) : ℕ :=
  (ws.map (fun w => 3 * w.length + tG w + (G w).length + 4)).sum

/-- All blocks. -/
theorem blocks_run (G : List Bool → List Bool) (tG : List Bool → ℕ)
    (hrun : ∀ w : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ tG w ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (w.map e₀))) = some (haltList M m) ∧
        m.map e₁ = G w)
    (o : List Bool) : ∀ (ws : List (List Bool)) (cn : List Bool) (b : Option Bool),
    ∃ (n : ℕ) (b' : Option Bool), n ≤ cost tG G ws ∧
      (stp)^[n] (some (⟨some (Sum.inr BL.l1), (M.initialState, b),
          bstk (fun _ => []) (ws.flatMap frame) cn [] o⟩ : BCfg M)) =
        some ⟨some (Sum.inr BL.l1), (M.initialState, b'),
          bstk (fun _ => []) [] ((ws.flatMap G).reverse ++ cn) [] o⟩
  | [], cn, b => ⟨0, b, Nat.zero_le _, rfl⟩
  | w :: ws, cn, b => by
    obtain ⟨s, m, hs, hr, hm⟩ := hrun w
-- github.com/jkivilin/pequalnp-related-findings · tm2-combinators/BM.lean · wm__gh_jkivilin_bed3d518_2
    have q1 := block_run e₀ e₁ w s m hr (ws.flatMap frame) cn o b
    obtain ⟨n, b', hn, q2⟩ := blocks_run G tG hrun o ws ((m.map e₁).reverse ++ cn) none
    refine ⟨n + (m.length + 1 + (s + (w.length + 1 + (2 * w.length + 2)))), b', ?_, ?_⟩
    · have hml : m.length = (G w).length := by rw [← hm, List.length_map]
      show _ ≤ ((w :: ws).map (fun w => 3 * w.length + tG w + (G w).length + 4)).sum
      rw [List.map_cons, List.sum_cons]
      unfold cost at hn
      omega
    · rw [List.flatMap_cons]
      have := iter_trans _ q1 q2
      rw [hm] at this
      rw [List.flatMap_cons, List.reverse_append, List.append_assoc]
      exact this

/-- The run of the composite on a sequence of frames. -/
theorem bmap_run (G : List Bool → List Bool) (tG : List Bool → ℕ)
    (hrun : ∀ w : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ tG w ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (w.map e₀))) = some (haltList M m) ∧
        m.map e₁ = G w)
    (ws : List (List Bool)) :
    ∃ n, n ≤ cost tG G ws + (ws.flatMap G).length + 2 ∧
      (stp)^[n] (some (initList (bmapM M e₀ e₁) (ws.flatMap frame))) =
        some (haltList (bmapM M e₀ e₁) (ws.flatMap G)) := by
  obtain ⟨n, b', hn, q1⟩ := blocks_run e₀ e₁ G tG hrun [] ws [] none
  rw [List.append_nil] at q1
  have e0 : initList (bmapM M e₀ e₁) (ws.flatMap frame) =
      (⟨some (Sum.inr BL.l1), (M.initialState, none),
        bstk (fun _ => []) (ws.flatMap frame) [] [] []⟩ : BCfg M) := by
    rw [bstk_nil_I]
    exact initList_eq (bmapM M e₀ e₁) _
  have q2 : stp (some (⟨some (Sum.inr BL.l1), (M.initialState, b'),
      bstk (fun _ => []) [] (ws.flatMap G).reverse [] []⟩ : BCfg M)) =
      some ⟨some (Sum.inr BL.l5), (M.initialState, none),
        bstk (fun _ => []) [] (ws.flatMap G).reverse [] []⟩ :=
    b1_nil e₀ e₁ M.initialState (fun _ => []) b' _ [] []
  have q3 := bloop5 e₀ e₁ M.initialState (fun _ => []) [] [] (ws.flatMap G).reverse [] none
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at q3
  have e1 : haltList (bmapM M e₀ e₁) (ws.flatMap G) =
      (⟨none, (M.initialState, none), bstk (fun _ => []) [] [] [] (ws.flatMap G)⟩ : BCfg M) := by
    rw [bstk_nil_O]
    exact haltList_eq (bmapM M e₀ e₁) _
  rw [e0, e1]
  have q12 := iter_trans (TM2.step (bmProg M e₀ e₁)) (a := n) (b := 1) q1 q2
  refine ⟨(ws.flatMap G).length + 1 + (1 + n), by omega, iter_trans _ q12 q3⟩

end run

/-- The block-map machine as a statement of the house: if `G` is computed within `tG w` steps
on the payload `w`, then the map of `G` over a sequence of frames is computed within the sum
of the block costs, the output length and 2. -/
theorem blockMap (G : List Bool → List Bool) (tG : List Bool → ℕ)
    (hG : PEqualNP.CircuitLowerBounds.ComputableWithin (fun w : List Bool => w)
      (fun w : List Bool => w) G tG) :
    PEqualNP.CircuitLowerBounds.ComputableWithin
      (fun ws : List (List Bool) => ws.flatMap frame) (fun x : List Bool => x)
      (fun ws => ws.flatMap G)
      (fun ws => cost tG G ws + (ws.flatMap G).length + 2) := by
  obtain ⟨c, hc⟩ := hG
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  have hrun : ∀ w : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)), s ≤ tG w ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (w.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = G w := by
    intro w
    obtain ⟨r⟩ := hc w
    refine ⟨r.steps, List.map c.outputAlphabet.invFun (G w), r.steps_le_m, r.evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (G w)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key := fun ws => bmap_run e₀ e₁ G tG hrun ws
  refine ⟨⟨bmapM c.tm e₀ e₁, Equiv.refl _, Equiv.refl _⟩, fun ws => ⟨{
    steps := Classical.choose (key ws)
    evals_in_steps := by
      have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
        fun γ l => by simp
      exact (congrArg (fun l => (flip bind (TM2.step (bmProg c.tm e₀ e₁)))^[
        Classical.choose (key ws)] (some (initList (bmapM c.tm e₀ e₁) l)))
        (hm _ (ws.flatMap frame))).trans ((Classical.choose_spec (key ws)).2.trans
        (congrArg (fun l => some (haltList (bmapM c.tm e₀ e₁) l))
          (hm _ (ws.flatMap G)).symm))
    steps_le_m := (Classical.choose_spec (key ws)).1 }⟩⟩


end SP271.BM

#print axioms SP271.BM.stepB
#print axioms SP271.BM.bloop1
#print axioms SP271.BM.bloop2
#print axioms SP271.BM.bloop5
#print axioms SP271.BM.bmap_run
#print axioms SP271.BM.blockMap

-- End of tm2-combinators/BM.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bed3d518
