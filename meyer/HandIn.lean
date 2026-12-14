import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.Classes
import PEqualNP.Defs.CircuitLowerBounds

/-
  meyer/HandIn.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_2cb50f54.
-/

-- ===== PEqualNP.Defs.TimeAlt =====
section

/-!
# Time classes up to constants, alternation in verifier form, and the fixed-pair link

Definitions for the conditional steps of the evasion chain. Read by the red team as drafts
(`reviews/attack-defs-2026-11-22.md`, last section) before they were placed here.

* `DTIMEO t`: deterministic time `K * t + K` for some `K` (no linear speedup is proved for the
  machine model, so classes are read up to constants).
* `NLIN a`: nondeterministic linear time in verifier form; the witness bound `a * |x|` is carried
  inside the relation.
* `Alt j s P`: `j` alternating blocks of length exactly `s`, the leading block existential.
  `Alt 0` is degenerate: use `j ≥ 1`.
* `SigmaV j T`: `j` alternations of blocks of length exactly `T |x|`, then a linear-time check.
* `Constructible T`: monotone, at least the identity, unary pad writable in time `c * T + c`.
* `HLint c`, `FP3 p q`: the hard link in integer-exponent form and its fixed-pair form at three
  alternations. These are HYPOTHESES of conditional statements; neither is proved.
* `rootUp v x`: the ceiling of the `v`-th root of `x`; `Coll u v`: nondeterministic linear time
  inside deterministic time of order `n^(u/v)`.
-/

namespace PEqualNP.Library

/-- D3. `i` alternating blocks of length exactly `s`, the leading block existential. -/
def Alt : ℕ → ℕ → (List Bool → Prop) → Prop
  | 0, _, P => P []
  | i + 1, s, P => ∃ y : List Bool, y.length = s ∧ ¬ Alt i s (fun w => ¬ P (y ++ w))

end PEqualNP.Library

end

-- ===== PEqualNP.Defs.MetaComplexity =====
section

/-!
# Definitions of the meta-complexity program

The ruling behind this file is `MetaComplexity/README.md`. Boolean circuits, their size,
`SIZE s` and P/poly are those of the circuit lower bounds program
(`PEqualNP.Defs.CircuitLowerBounds`): straight-line programs, size the number of gates. This
module adds the thin layer the meta-complexity program needs on top of them:

* "the function `f` on `n` inputs has a circuit of size at most `s`", for circuits of AND, OR
  and NOT gates of fan-in at most two, exactly the circuits `SIZE` counts;
* truth tables, and the minimum circuit size problem `MCSP` as a language over `Bool`;
* the two combinatorial conditions on a natural property, largeness and usefulness.

Nothing here speaks of machines. A statement that needs both sides (for example "MCSP is in
NP") uses `PEqualNP.Library.NP` and `PEqualNP.MetaComplexity.MCSP` together.
-/

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

end PEqualNP.MetaComplexity

end

-- ===== PEqualNP.Defs.MetaComplexityMinimal =====
section

/-!
# Minimal circuits and the last-gate problem, for the meta-complexity program

Circuits, their size and `FanInTwo` are those of `PEqualNP.Defs.CircuitLowerBounds` and
`PEqualNP.Defs.MetaComplexity`. This module adds: the function a circuit computes on `n`
inputs, minimal circuits, near-minimal circuits (at most one gate above the minimum), and the
two sides of the last-gate problem: given a near-minimal circuit, is it minimal. Nothing here
speaks of machines or of an encoding of circuits as strings.
-/

namespace PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

end PEqualNP.MetaComplexity

end

-- ===== PEqualNP.Defs.MetaComplexityLgp =====
section

/-!
# The last-gate problem as a promise problem in P, for the meta-complexity program

An instance of the last-gate problem is a pair `(n, C)`: a number of inputs and a circuit
(`PEqualNP.Defs.MetaComplexityMinimal`). This module writes an instance as a binary string
(`encodeLgp`: `n` in unary, then the gates, then the output index) and states that the problem
is in P as a promise problem (`LgpInP`): some polynomial-time test separates the two sides
`LgpYes` and `LgpNo`; on every other instance its answer is free. The number of inputs is in
unary on purpose: a large `n` with a small circuit is not a short instance.
-/

namespace PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

/-- The binary code of a gate operation: AND is `[false, false]`, OR is `[false, true]`, NOT is
`[true, false]`, MOD `m` is `[true, true, false]` followed by `encodeNat m`, and MAJORITY is
`[true, true, true]`. -/
def encodeGateOp : GateOp → List Bool
  | GateOp.and => [false, false]
  | GateOp.or => [false, true]
  | GateOp.not => [true, false]
  | GateOp.mod m => [true, true, false] ++ encodeNat m
  | GateOp.maj => [true, true, true]

/-- The binary code of a gate: the code of its operation, then the list of the wire indices it
reads, each in binary (`encodeList encodeNat`). -/
def encodeGate (g : Gate) : List Bool :=
  encodeGateOp g.op ++ encodeList encodeNat g.inputs

/-- The binary code of an instance `(n, C)` of the last-gate problem: `n` in unary (`n` times
`true`, then `false`), then the list of the gates of `C`, then the index of its output wire in
binary. -/
def encodeLgp (p : ℕ × Circuit) : List Bool :=
  List.replicate p.1 true ++ false :: (encodeList encodeGate p.2.gates ++ encodeNat p.2.output)

end PEqualNP.MetaComplexity

end

-- ===== PEqualNP.Defs.ProofComplexity =====
section

/-!
# Definitions of the proof complexity program

The ruling behind this file is `ProofComplexity/README.md`. The pinned Mathlib has no
propositional proof system with a notion of proof length, so the thin layer is here:

* literals, clauses, sets of clauses (CNF formulas) and satisfaction by an assignment;
* the resolution rule, resolution derivations and refutations, with length and width read
  off the list of clauses;
* the pigeonhole formulas `PHP m n`.

Variables are the elements of an arbitrary type `V`. An assignment is a function `V → Bool`.
-/

namespace PEqualNP.ProofComplexity

/-- A literal: a variable with a sign. `(v, true)` is the variable `v`, `(v, false)` is its
negation. -/
abbrev Literal (V : Type) : Type := V × Bool

/-- A clause: a finite set of literals, read as their disjunction. The empty clause is `∅`. -/
abbrev Clause (V : Type) : Type := Finset (Literal V)

/-- The resolution rule: `R` is the resolvent of `C` and `D` on some variable `v` that occurs
positively in `C` and negatively in `D`. The resolvent is `C` without `v` together with `D`
without the negation of `v`. There is no weakening rule. -/
def IsResolvent {V : Type} [DecidableEq V] (C D R : Clause V) : Prop :=
  ∃ v : V, (v, true) ∈ C ∧ (v, false) ∈ D ∧ R = C.erase (v, true) ∪ D.erase (v, false)

/-- `IsDerivation F π`: the list `π` is a resolution derivation from the clauses `F`, written
NEWEST CLAUSE FIRST. Each clause of the list is a clause of `F`, or the resolvent of two
clauses that stand after it in the list (so were derived before it). The number of lines of
the derivation is `π.length`. -/
inductive IsDerivation {V : Type} [DecidableEq V] (F : Set (Clause V)) :
    List (Clause V) → Prop
  | nil : IsDerivation F []
  | ax {π : List (Clause V)} {C : Clause V} :
      IsDerivation F π → C ∈ F → IsDerivation F (C :: π)
  | res {π : List (Clause V)} {C D R : Clause V} :
      IsDerivation F π → C ∈ π → D ∈ π → IsResolvent C D R → IsDerivation F (R :: π)

end PEqualNP.ProofComplexity

end

-- ===== PEqualNP.Defs.Search =====
section

/-!
# Definitions of the P = NP algorithm search: CNF formulas and SAT

The ruling behind this file is `Search/README.md`. The pinned Mathlib has no CNF formulas and
no satisfiability problem outside the internals of a tactic, so they are defined here, as
plainly as possible.

* A variable is a natural number. A literal is a variable and a polarity: `(i, true)` is the
  variable `i`, `(i, false)` its negation.
* A clause is a list of literals (their disjunction); a CNF formula is a list of clauses
  (their conjunction). The empty clause is false; the empty formula is true.
* An assignment gives every variable a truth value.
* SAT is the language of the binary strings that encode a satisfiable CNF formula, under
  `encodeCNF` below. A string that encodes no formula is not in SAT.
-/

namespace PEqualNP.Search

/-- A literal: a variable (a natural number) and a polarity, `true` for the variable itself,
`false` for its negation. -/
abbrev Literal : Type := ℕ × Bool

/-- A clause: the disjunction of its literals. -/
abbrev Clause : Type := List Literal

/-- A CNF formula: the conjunction of its clauses. -/
abbrev CNF : Type := List Clause

/-- An assignment of a truth value to every variable. -/
abbrev Assignment : Type := ℕ → Bool

/-- The value of a literal under an assignment: true when the variable's value equals the
literal's polarity. -/
def Literal.eval (σ : Assignment) (l : Literal) : Bool :=
  σ l.1 == l.2

/-! ## Resolution over parities, Res(lin) over F2

The proof system in which the unsatisfiable runs of a CDCL solver over parities live (candidate 3
of this program). A line is a disjunction of linear equations over F2 on the variables `Fin n`.
Rules: an axiom (a clause of the formula, each literal `(v, b)` read as the equation `v = b`),
resolution on one linear form, and semantic weakening (from one earlier line, any line it
implies). Semantic weakening makes the system at least as strong as the syntactic variants in
the literature, so a lower bound on it is at least as strong. -/

/-- A linear equation over F2: the variables in the set sum to the bit (`true` is 1). -/
abbrev LinEq (n : ℕ) : Type := Finset (Fin n) × Bool

/-- The assignment `a` satisfies the equation `e`: an odd number of the variables of `e` are
true exactly when the right-hand side of `e` is `true`. -/
def LinEq.Holds {n : ℕ} (a : Fin n → Bool) (e : LinEq n) : Prop :=
  (e.1.filter fun i => a i = true).card % 2 = 1 ↔ e.2 = true

/-- A linear clause: the disjunction of its equations. The empty linear clause is false. -/
abbrev LinClause (n : ℕ) : Type := List (LinEq n)

/-- The assignment `a` satisfies the linear clause `C`: it satisfies some equation of `C`. -/
def LinClause.Holds {n : ℕ} (a : Fin n → Bool) (C : LinClause n) : Prop :=
  ∃ e ∈ C, LinEq.Holds a e

/-- `IsResLinDerivation F π`: the list `π` of linear clauses is a Res(lin) derivation from the
clauses `F`, written NEWEST LINE FIRST. Each line is an axiom (it has exactly the equations
`{v} = b` for the literals `(v, b)` of some clause of `F`), or the resolvent of two earlier
lines `e :: C` and `e' :: D` whose first equations have the same variable set and different
right-hand sides (the resolvent is `C ++ D`), or implied by one earlier line. -/
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_1
inductive IsResLinDerivation {n : ℕ} (F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) :
    List (LinClause n) → Prop
  | nil : IsResLinDerivation F []
  | ax {π : List (LinClause n)} {L : LinClause n} (C : PEqualNP.ProofComplexity.Clause (Fin n)) :
      IsResLinDerivation F π → C ∈ F → (∀ e, e ∈ L ↔ ∃ l ∈ C, e = ({l.1}, l.2)) →
      IsResLinDerivation F (L :: π)
  | res {π : List (LinClause n)} {e e' : LinEq n} {C D : LinClause n} :
      IsResLinDerivation F π → (e :: C) ∈ π → (e' :: D) ∈ π → e.1 = e'.1 → e.2 ≠ e'.2 →
      IsResLinDerivation F ((C ++ D) :: π)
  | weaken {π : List (LinClause n)} {C D : LinClause n} :
      IsResLinDerivation F π → C ∈ π → (∀ a : Fin n → Bool, LinClause.Holds a C → LinClause.Holds a D) →
      IsResLinDerivation F (D :: π)

end PEqualNP.Search

end

-- ===== PEqualNP.Defs.UniformTemplate =====
section

/-!
  The run of a uniform template (notes/strat-eq/contest/uniform-template.md, with the second
  reader's fixings): graphs nonempty, labelled 0..n-1 in order; the clock is the written number of
  rules times n^r rounds; the answer is yes iff the last rule holds of every r-tuple after the last
  round. An r-tuple over n vertices is a number t < n^r (variable a is base-n digit a-1); a relation
  is a bitmask over the n^r tuples; a graph on n vertices is a mask over the pairs u < v, bit
  `pairIdx u v`, so every labelled graph is one mask m < 2^(n(n-1)/2). `rightTo N r T` compares
  T's answer with three-colourability on every graph with 1..N vertices; it is a Bool closed by
  kernel evaluation. `WellFormed r ordered T` is the grammar: variables 1..r, AND/OR/NOT/EXISTS
  of earlier rules, PREV of any rule, the order only when `ordered`, a nonempty list.
-/

namespace PEqualNP.UniformTemplate

private theorem wm__gh_jkivilin_2cb50f54_1 : True := trivial

inductive Rule where
  | E (a b : Nat)        -- E(x_a, x_b)
  | eq (a b : Nat)       -- x_a = x_b
  | lt (a b : Nat)       -- x_a < x_b   (ordered templates only)
  | and (i k : Nat)      -- W_i AND W_k  (i, k earlier rules of this round, 1-based)
  | or (i k : Nat)       -- W_i OR W_k
  | ex (a i : Nat)       -- EXISTS x_a W_i
  | not (i : Nat)        -- NOT W_i
  | prev (i : Nat)       -- W_i at the end of the previous round (empty before round one)

-- sanity: NOT is real at two vertices (no edge: yes; one edge: no)
-- sanity: the grammar

end PEqualNP.UniformTemplate

end

-- ===== PEqualNP.Outside.L_lib_25639 =====
section

namespace PEqualNP.Outside.L_lib_25639

namespace Micro

noncomputable abbrev Instr := (ℕ × List ℕ × ℕ) ⊕ (ℕ × List ℕ × ℕ × ℕ) ⊕ (ℕ × List ℕ × ℕ × ℕ) ⊕ (List ℕ × ℕ) ⊕ (List ℕ × ℕ × ℕ) ⊕ (List ℕ) ⊕ Unit

noncomputable abbrev Instr.push (k : ℕ) (tbl : List ℕ) (next : ℕ) : Instr := (Sum.inl ⟨k, tbl, next⟩)
noncomputable abbrev Instr.pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ) : Instr := (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩))
noncomputable abbrev Instr.peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩)))
noncomputable abbrev Instr.load (tbl : List ℕ) (next : ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next⟩))))
noncomputable abbrev Instr.branch (tbl : List ℕ) (n : ℕ) (m : ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, n, m⟩)))))
noncomputable abbrev Instr.goto (tbl : List ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl))))))
noncomputable abbrev Instr.halt  : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))

noncomputable abbrev Cfg := Option ℕ × ℕ × List (List ℕ)
noncomputable abbrev Cfg.pc (x : Cfg) : Option ℕ := x.1
noncomputable abbrev Cfg.state (x : Cfg) : ℕ := x.2.1
noncomputable abbrev Cfg.stk (x : Cfg) : List (List ℕ) := x.2.2

@[simp] theorem Cfg.pc_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.pc (p,v,s) = p := rfl

@[simp] theorem Cfg.state_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.state (p,v,s) = v := rfl

@[simp] theorem Cfg.stk_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.stk (p,v,s) = s := rfl

noncomputable abbrev Code := List Instr × ℕ × ℕ × ℕ × ℕ × ℕ
noncomputable abbrev Code.prog (x : Code) : List Instr := x.1
noncomputable abbrev Code.nstk (x : Code) : ℕ := x.2.1
noncomputable abbrev Code.pc₀ (x : Code) : ℕ := x.2.2.1
noncomputable abbrev Code.state₀ (x : Code) : ℕ := x.2.2.2.1
noncomputable abbrev Code.kin (x : Code) : ℕ := x.2.2.2.2.1
noncomputable abbrev Code.kout (x : Code) : ℕ := x.2.2.2.2.2

end Micro
namespace Micro

open Turing

section Flatten

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

noncomputable def subs : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: subs q
  | .peek k f q => .peek k f q :: subs q
  | .pop k f q => .pop k f q :: subs q
  | .load a q => .load a q :: subs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (subs q₁ ++ subs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

noncomputable def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∃ A B, L = A ++ subs q ++ B ∧ A.length = p

end Flatten

noncomputable def Env (K : Type) [DecidableEq K] (Γ : K → Type) (Λ σ : Type) :=
  (Σ' (M : Λ → TM2.Stmt Γ Λ σ), (Σ' (nσ : ℕ), (PProd (0 < nσ) ((Σ' (num : σ → ℕ), (Σ' (σof : ℕ → σ), (PProd (∀ v, σof (num v) = v) ((PProd (∀ v, num v < nσ) ((Σ' (nK : ℕ), (Σ' (numK : K → ℕ), (PProd (∀ k, numK k < nK) ((PProd (Function.Injective numK) ((Σ' (L : List (TM2.Stmt Γ Λ σ)), (Σ' (start : Λ → ℕ), (PProd (∀ l, Placed L (start l) (M l)) ((Σ' (k₀ : K), (PProd (ℕ → Γ k₀) ((Σ' (k₁ : K), Γ k₁ → ℕ))))))))))))))))))))))))

noncomputable abbrev Env.M {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Λ → TM2.Stmt Γ Λ σ := E.1
noncomputable abbrev Env.nσ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ := E.2.1
noncomputable abbrev Env.nσ_pos {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : 0 < E.nσ := E.2.2.1
noncomputable abbrev Env.num {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : σ → ℕ := E.2.2.2.1
noncomputable abbrev Env.σof {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ → σ := E.2.2.2.2.1
noncomputable abbrev Env.σof_num {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ v, E.σof (E.num v) = v := E.2.2.2.2.2.1
noncomputable abbrev Env.num_lt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ v, E.num v < E.nσ := E.2.2.2.2.2.2.1
noncomputable abbrev Env.nK {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ := E.2.2.2.2.2.2.2.1
noncomputable abbrev Env.numK {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : K → ℕ := E.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.numK_lt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ k, E.numK k < E.nK := E.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.numK_inj {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Function.Injective E.numK := E.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.L {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : List (TM2.Stmt Γ Λ σ) := E.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.start {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Λ → ℕ := E.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.placed_start {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ l, Placed E.L (E.start l) (E.M l) := E.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.k₀ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : K := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.inSym {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ → Γ E.k₀ := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.k₁ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : K := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.outBit {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Γ E.k₁ → ℕ := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

namespace Env

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ)

variable {E}

variable (E)

end Env

section Compile

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

end Compile

end Micro
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

noncomputable def uvar : List ℕ → ℕ
  | [] => 0
  | a :: r => 2 ^ a * (2 * uvar r + 1)

noncomputable def vP (t q : ℕ) : ℕ := uvar [0, q, t]

noncomputable def vQ (t v : ℕ) : ℕ := uvar [1, v, t]

noncomputable def vC (t k j x : ℕ) : ℕ := uvar [2, k, x, j, t]

noncomputable def pcCode : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

noncomputable abbrev Op := Unit ⊕ (List ℕ) ⊕ Unit

noncomputable abbrev Op.keep  : Op := (Sum.inl ())
noncomputable abbrev Op.push (tbl : List ℕ) : Op := (Sum.inr (Sum.inl tbl))
noncomputable abbrev Op.pop  : Op := (Sum.inr (Sum.inr ()))

@[simp] theorem Op.keep_push (l : List ℕ) : Op.keep ≠ Op.push l := by simp [Op.keep,Op.push]

@[simp] theorem Op.keep_pop : Op.keep ≠ Op.pop := by simp [Op.keep,Op.pop]

@[simp] theorem Op.push_keep (l : List ℕ) : Op.push l ≠ Op.keep := by simp [Op.push,Op.keep]

@[simp] theorem Op.push_pop (l : List ℕ) : Op.push l ≠ Op.pop := by simp [Op.push,Op.pop]

@[simp] theorem Op.pop_keep : Op.pop ≠ Op.keep := by simp [Op.pop,Op.keep]

@[simp] theorem Op.pop_push (l : List ℕ) : Op.pop ≠ Op.push l := by simp [Op.pop,Op.push]

end Cook
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

namespace Snd

noncomputable def cellVal (st : List ℕ) (j : ℕ) : ℕ :=
  match st[j]? with
  | none => 0
  | some s => s + 1

noncomputable def Inv (σ : Assignment) (K H B h t : ℕ) (cfg : Cfg) : Prop :=
  (σ (vP t (pcCode cfg.pc)) = true) ∧
  (σ (vQ t cfg.state) = true) ∧
  (∀ k < K, ∀ j < H, σ (vC t k j (cellVal (cfg.stk.getD k []) j)) = true) ∧
  (cfg.stk.length = K) ∧
  (pcCode cfg.pc ≤ B) ∧
  (cfg.state < B) ∧
  (∀ k < K, ∀ s ∈ cfg.stk.getD k [], s < B) ∧
  (∀ k < K, (cfg.stk.getD k []).length ≤ h)
noncomputable abbrev Inv.pc {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : σ (vP t (pcCode cfg.pc)) = true := a.1
noncomputable abbrev Inv.st {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : σ (vQ t cfg.state) = true := a.2.1
noncomputable abbrev Inv.cell {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : ∀ k < K, ∀ j < H, σ (vC t k j (cellVal (cfg.stk.getD k []) j)) = true := a.2.2.1
noncomputable abbrev Inv.pcB {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : pcCode cfg.pc ≤ B := a.2.2.2.2.1
noncomputable abbrev Inv.symB {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : ∀ k < K, ∀ s ∈ cfg.stk.getD k [], s < B := a.2.2.2.2.2.2.1
noncomputable abbrev Inv.ht {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : ∀ k < K, (cfg.stk.getD k []).length ≤ h := a.2.2.2.2.2.2.2

end Snd

end Cook
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

namespace Cpl

end Cpl

end Cook

namespace Cook

open Micro Search Library

end Cook

namespace ClauseGrid

open PEqualNP.Search
open PEqualNP.UniformTemplate

noncomputable abbrev nae (a b c : Bool) : Prop := a ≠ b ∨ b ≠ c

noncomputable abbrev flags (t : ℕ) (w n e s : Bool) : Prop :=
  match t with
  | 0 => True
  | 1 => w = e
  | 2 => n = s
  | 3 => w = n
  | 4 => w = s
  | 5 => e = n
  | 6 => e = s
  | 7 => w = !n
  | 8 => w = e ∧ w = s
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_2
  | 9 => w = e ∧ w = n
  | 10 => True
  | 11 => w = e ∧ n = s
  | _ => w = e ∧ nae w (!n) s

private theorem wm__gh_jkivilin_2cb50f54_2 : True := trivial

noncomputable abbrev Cell (p : ℕ) (a b c d : Fin 3) : Prop :=
  a ≠ b ∧ a ≠ c ∧ c ≠ d ∧ b ≠ d ∧ (p = 1 → a ≠ d) ∧ (p = 2 → b ≠ c)

private abbrev Form := List ((ℕ × ℕ) × ℤ)

private abbrev RowKey := ℕ × ℕ × ℕ × ℤ

private noncomputable def step (a b : Fin 3) : ℤ :=
  if (b.val + 3 - a.val) % 3 = 1 then 1 else -1

namespace Split

open PEqualNP.Search

noncomputable def X (i : ℕ) : ℕ := 2 * i + 1

noncomputable def Y (m : ℕ) : ℕ := 2 ^ (m + 1)

end Split

end ClauseGrid

namespace Machines

open Library

section
open Turing

theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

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

noncomputable def pushes : TM2.Stmt Γ Λ σ → ℕ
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
end

section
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

noncomputable abbrev CK : Type := Option (M1.K ⊕ M2.K)

noncomputable abbrev CΓ : CK M1 M2 → Type
  | none => M2.Γ M2.k₀
  | some (Sum.inl k) => M1.Γ k
  | some (Sum.inr k) => M2.Γ k

noncomputable abbrev CΛ : Type := M1.Λ ⊕ M2.Λ ⊕ Bool

noncomputable abbrev Cσ : Type := M1.σ × M2.σ × Option (M2.Γ M2.k₀)

variable {M1 M2}

noncomputable def tr1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

noncomputable def tr2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

variable (M1 M2)

noncomputable def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o => (s.1, s.2.1, o.map φ))
      (.branch (fun s => s.2.2.isSome)
        (.push none (fun s => s.2.2.getD d) (.goto fun _ => Sum.inr (Sum.inr false)))
        (.goto fun _ => Sum.inr (Sum.inr true)))

noncomputable def tB : Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isSome)
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_3
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))

private theorem wm__gh_jkivilin_2cb50f54_3 : True := trivial

noncomputable def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l => tr1 (M1.m l)
  | Sum.inr (Sum.inl l) => tr2 (M2.m l)
  | Sum.inr (Sum.inr false) => tA M1 M2 φ d
  | Sum.inr (Sum.inr true) => tB M1 M2 d

noncomputable def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) : FinTM2 :=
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

noncomputable def embStk1 (S : ∀ k, List (M1.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []

noncomputable def embStk2 (S : ∀ k, List (M2.Γ k)) : ∀ k, List (CΓ M1 M2 k)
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

noncomputable def emb1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, w), embStk1 c.stk⟩

noncomputable def emb2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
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

noncomputable def st (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) : ∀ k, List (CΓ M1 M2 k) :=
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
end

section
open Turing

variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)

noncomputable abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_4
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]

private theorem wm__gh_jkivilin_2cb50f54_4 : True := trivial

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
end

noncomputable def bit : Option (Bool ⊕ Bool) → Bool
  | none => false
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b

noncomputable def isFst : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false
theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]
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

end Machines

namespace Machines.Iter
open PEqualNP.Library

open Turing

noncomputable abbrev IX := Bool × Bool
noncomputable abbrev IL := Bool × Ordering

variable (M : FinTM2)

noncomputable abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr (false,false) => Bool ⊕ Bool
  | Sum.inr (false,true) => Bool
  | Sum.inr (true,false) => Bool
  | Sum.inr (true,true) => Bool

noncomputable abbrev ItΛ : Type := M.Λ ⊕ IL

noncomputable abbrev Itσ : Type := M.σ × Option (Bool ⊕ Bool)

variable {M}

-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_5
private theorem wm__gh_jkivilin_2cb50f54_5 : True := trivial

noncomputable def trI : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (true,Ordering.lt))

variable (M)

noncomputable def iterProg (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l => trI (M.m l)
  | Sum.inr (false,Ordering.lt) =>
    .pop (Sum.inr (false,false)) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (false,Ordering.lt)))
          (.push (Sum.inr (false,true)) (fun s => bit s.2) (.goto fun _ => Sum.inr (false,Ordering.lt))))
        (.goto fun _ => Sum.inr (false,Ordering.eq)))
  | Sum.inr (false,Ordering.eq) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr (false,Ordering.eq)))
        (.goto fun _ => Sum.inr (false,Ordering.gt)))
  | Sum.inr (false,Ordering.gt) =>
    .pop (Sum.inr (false,true)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.goto fun _ => Sum.inl M.main)
        (.goto fun _ => Sum.inr (true,Ordering.eq)))
  | Sum.inr (true,Ordering.lt) =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (true,Ordering.lt)))
        (.goto fun _ => Sum.inr (false,Ordering.eq)))
  | Sum.inr (true,Ordering.eq) =>
    .pop (Sum.inl M.k₀) (fun s o => (s.1, o.map fun y => Sum.inl (d₀ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (true,Ordering.eq)))
        (.goto fun _ => Sum.inr (true,Ordering.gt)))
  | Sum.inr (true,Ordering.gt) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,true)) (fun s => bit s.2) (.goto fun _ => Sum.inr (true,Ordering.gt)))
        .halt)

noncomputable def iterM (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ IX
    k₀ := Sum.inr (false,false)
    k₁ := Sum.inr (true,true)
    Γ := ItΓ M
    Λ := ItΛ M
    main := Sum.inr (false,Ordering.lt)
    σ := Itσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := iterProg M e₀ d₀ e₁ }

variable {M}

noncomputable def istk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    ∀ k, List (ItΓ M k)
  | Sum.inl k => S k
  | Sum.inr (false,false) => i
  | Sum.inr (false,true) => cn
  | Sum.inr (true,false) => t
  | Sum.inr (true,true) => o

section istk

variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)

@[simp] theorem istk_M (k : M.K) : istk S i cn t o (Sum.inl k) = S k := rfl
@[simp] theorem istk_I : istk S i cn t o (Sum.inr (false,false)) = i := rfl
@[simp] theorem istk_C : istk S i cn t o (Sum.inr (false,true)) = cn := rfl
@[simp] theorem istk_T : istk S i cn t o (Sum.inr (true,false)) = t := rfl
@[simp] theorem istk_O : istk S i cn t o (Sum.inr (true,true)) = o := rfl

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
  · rw [Function.update_of_ne (by simp)]; rcases j with ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem istk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr (false,false)) i' = istk S i' cn t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_C (cn' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr (false,true)) cn' = istk S i cn' t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_T (t' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr (true,false)) t' = istk S i cn t' o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_O (o' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr (true,true)) o' = istk S i cn t o' := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end istk

noncomputable abbrev ICfg (M : FinTM2) : Type := TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)

noncomputable def embI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) : ICfg M :=
  ⟨some (c.l.elim (Sum.inr (true,Ordering.lt)) Sum.inl), (c.var, b), istk c.stk i cn t o⟩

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
      (⟨some (Sum.inr (true,Ordering.lt)), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₁ m) i cn t o⟩ : ICfg M) := by
  rw [haltList_eq]; rfl

theorem istk_nil : (istk (fun _ => []) [] [] [] [] : ∀ k, List (ItΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem istk_nil_I (i : List (Bool ⊕ Bool)) :
    (istk (fun _ => []) i [] [] [] : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr (false,false)) i :=
  (istk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [istk_nil])

theorem istk_nil_O (o : List Bool) :
    (istk (fun _ => []) [] [] [] o : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr (true,true)) o :=
  (istk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [istk_nil])

end Machines.Iter
namespace Machines.Iter
open PEqualNP.Library

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)

variable (v : M.σ) (S : ∀ k, List (M.Γ k))

theorem i1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_T, isFst, bit]

theorem i1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_C, isFst, bit]

theorem i1_nil (b : Option (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S [] cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none), istk S [] cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I]

theorem iloop1 (o : List Bool) :
    ∀ (i : List (Bool ⊕ Bool)) (cn t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[i.length + 1]
        (some (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none),
        istk S [] ((i.filterMap Sum.getRight?).reverse ++ cn)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro cn t b; exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_6
    | inl a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]

private theorem wm__gh_jkivilin_2cb50f54_6 : True := trivial

theorem i2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i2_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.gt)), (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]

theorem iloop2 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr (false,Ordering.gt)), (v, none),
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
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (false,Ordering.eq)), (v, some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      i2_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp

theorem i3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.gt)), (v, b), istk S i (a :: cn) t o⟩ : ICfg M) =
      some ⟨some (Sum.inl M.main), (v, some (Sum.inl a)), istk S i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]

theorem i3_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.gt)), (v, b), istk S i [] t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.eq)), (v, none), istk S i [] t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]

theorem i4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.lt)), (v, b), istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.lt)), (v, some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i4_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.lt)), (v, b), istk (Function.update S M.k₁ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none), istk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]

theorem iloop4 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr (true,Ordering.lt)), (v, b), istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (true,Ordering.lt)), (v, b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.lt)), (v, some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      i4_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp

theorem i5_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₀) (m : List (M.Γ M.k₀))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.eq)), (v, b), istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.eq)), (v, some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i5_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.eq)), (v, b), istk (Function.update S M.k₀ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.gt)), (v, none), istk (Function.update S M.k₀ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]

theorem iloop5 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₀)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr (true,Ordering.eq)), (v, b), istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr (true,Ordering.gt)), (v, none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (true,Ordering.eq)), (v, b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.eq)), (v, some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      i5_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp

theorem i6_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.gt)), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_O, bit]

theorem i6_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨none, (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]

theorem iloop6 (i : List (Bool ⊕ Bool)) (cn : List Bool) :
    ∀ (t o : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨none, (v, none), istk S i cn [] (t.reverse ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.gt)), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ :=
      i6_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp

theorem update_nil_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] :=
  Function.update_eq_self k (fun _ => [] : ∀ k, List (M.Γ k))

theorem main_loop_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length, (g^[j] z).length ≤ L) →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, b),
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
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.eq)), (M.initialState, none),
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
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, b),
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

theorem iter_run_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : ∀ j ≤ u.length, (g^[j] y).length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr (false,Ordering.eq)), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_7
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop_bdd e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega

private theorem wm__gh_jkivilin_2cb50f54_7 : True := trivial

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

theorem iter_polyTime (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (k : ℕ) (hk : ∀ y : List Bool, (g y).length ≤ y.length + k) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1)) :=
  iter_polyTime_measure g c (fun _ => k) k (fun _ => le_rfl) hk
    (fun _ => Nat.le_add_left ..)

end Machines.Iter
namespace Machines

open Turing PEqualNP.Library

noncomputable def fstRun {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l

noncomputable def fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.1.toList ++ (δ q a).2.2.toList ++ fstRun2 δ fin (δ q a).1 l

theorem fstRun_eq_fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁)
    (q : Q) (l : List Γ₀) :
    fstRun δ fin q l = fstRun2 (fun q a => ((δ q a).1, (δ q a).2, none)) fin q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [fstRun, fstRun2, ih]

noncomputable abbrev TrK := Ordering

variable {Γ₀ Γ₁ Q : Type}

noncomputable abbrev TrΓ (Γ₀ Γ₁ Q : Type) : TrK → Type
  | Ordering.lt => Γ₀
  | Ordering.eq => Q × Option Γ₀
  | Ordering.gt => Γ₁

noncomputable abbrev TrS (Γ₀ Q : Type) : Type := Q × Option Γ₀ × Bool

noncomputable def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q

noncomputable def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
  | (_, none) => none

noncomputable def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁)
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList

noncomputable def trTrace (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q → List Γ₀ → List (Q × Option Γ₀)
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

noncomputable def trWrite (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s => (o s).isSome)
    (match d with
      | some dd => .push Ordering.gt (fun s => (o s).getD dd) next
      | none => next)
    next

noncomputable def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
    (d : Option Γ₁) : Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop Ordering.lt (fun s o => (s.1, o, o.isSome))
      (.branch (fun s => s.2.2)
        (.push Ordering.eq (fun s => (s.1, s.2.1))
          (.load (fun s => (match s.2.1 with
              | some a => (δ s.1 a).1
              | none => s.1, none, false))
            (.goto fun _ => false)))
        (.push Ordering.eq (fun s => (s.1, none))
          (.load (fun _ => (q₀, none, false)) (.goto fun _ => true))))
  | true =>
    .pop Ordering.eq (fun _ o => match o with
        | some e => (e.1, e.2, true)
        | none => (q₀, none, false))
      (.branch (fun s => s.2.2)
        (trWrite (fun s => trO2 δ (s.1, s.2.1)) d
          (trWrite (fun s => trO1 δ fin (s.1, s.2.1)) d (.goto fun _ => true)))
        .halt)

noncomputable def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin : Q → Option Γ₁) (q₀ : Q) (d : Option Γ₁) : FinTM2 where
  K := TrK
  k₀ := Ordering.lt
  k₁ := Ordering.gt
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main := false
  σ := TrS Γ₀ Q
  initialState := (q₀, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := trProg δ fin q₀ d

noncomputable def trSt (l : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)
  | Ordering.lt => l
  | Ordering.eq => t
  | Ordering.gt => u

theorem trSt_set_inp (l l' : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) Ordering.lt l' = trSt l' t u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_tmp (l : List Γ₀) (t t' : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) Ordering.eq t' = trSt l t' u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_out (l : List Γ₀) (t : List (Q × Option Γ₀)) (u u' : List Γ₁) :
    Function.update (trSt l t u) Ordering.gt u' = trSt l t u' := by
  funext k; cases k <;> simp [trSt]

theorem trSt_start (l : List Γ₀) :
    (trSt l [] [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.lt l := by
  funext k; cases k <;> simp [trSt]

theorem trSt_end (u : List Γ₁) :
    (trSt [] [] u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_8
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.gt u := by
  funext k; cases k <;> simp [trSt]

private theorem wm__gh_jkivilin_2cb50f54_8 : True := trivial

noncomputable abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)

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
  have e1 : (trSt [] (e :: t) u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.eq = e :: t := rfl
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
    (some (⟨some false, (q₀, none, false), Function.update (fun _ => []) Ordering.lt l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none, (q₀, none, false), Function.update (fun _ => []) Ordering.gt (fstRun2 δ fin q₀ l)⟩ :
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

theorem fst_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin : Q → Option βΓ) (q₀ : Q)
    (h : ∀ a, eb (f a) = fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a => ((δ q a).1, (δ q a).2, none)) fin q₀
    (fun a => (h a).trans (fstRun_eq_fstRun2 δ fin q₀ (ea a)))

end Machines
namespace Table

open PEqualNP.UniformTemplate

noncomputable def pairBits (a b : List Bool) := List.replicate a.length true ++ false :: (a ++ b)

noncomputable def unpair (s : List Bool) : List Bool × List Bool :=
  let n := (s.takeWhile id).length
  let rest := (s.dropWhile id).tail
  (rest.take n, rest.drop n)

end Table

namespace Machines
open PEqualNP.Library

open Turing

noncomputable abbrev FX := Bool × Bool
noncomputable abbrev FL := Option (Bool × Bool)

variable (M : FinTM2)

noncomputable abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr (false,false) => Bool ⊕ Bool
  | Sum.inr (false,true) => Bool
  | Sum.inr (true,false) => Bool
  | Sum.inr (true,true) => Bool ⊕ Bool

noncomputable abbrev FstΛ : Type := M.Λ ⊕ FL

noncomputable abbrev Fstσ : Type := M.σ × Option (Bool ⊕ Bool)

variable {M}

noncomputable def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (some (false,true)))

variable (M)

noncomputable def firstProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l => trF (M.m l)
  | Sum.inr none =>
    .pop (Sum.inr (false,false)) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr none))
          (.push (Sum.inr (false,true)) (fun s => bit s.2) (.goto fun _ => Sum.inr none)))
        (.goto fun _ => Sum.inr (some (false,false))))
  | Sum.inr (some (false,false)) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr (some (false,false))))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr (some (false,true)) =>
    .pop (Sum.inr (false,true)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,true)) (fun s => Sum.inr (bit s.2)) (.goto fun _ => Sum.inr (some (false,true))))
        (.goto fun _ => Sum.inr (some (true,false))))
  | Sum.inr (some (true,false)) =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (some (true,false))))
        (.goto fun _ => Sum.inr (some (true,true))))
  | Sum.inr (some (true,true)) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,true)) (fun s => Sum.inl (bit s.2)) (.goto fun _ => Sum.inr (some (true,true))))
        .halt)

noncomputable def firstM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr (false,false)
    k₁ := Sum.inr (true,true)
    Γ := FstΓ M
    Λ := FstΛ M
    main := Sum.inr none
    σ := Fstσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := firstProg M e₀ e₁ }

variable {M}

noncomputable def fstk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) : ∀ k, List (FstΓ M k)
  | Sum.inl k => S k
  | Sum.inr (false,false) => i
  | Sum.inr (false,true) => w
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_9
  | Sum.inr (true,false) => t
  | Sum.inr (true,true) => o

section fstk

variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))

private theorem wm__gh_jkivilin_2cb50f54_9 : True := trivial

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
  · rw [Function.update_of_ne (by simp)]; rcases j with ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem fstk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr (false,false)) i' = fstk S i' w t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_W (w' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr (false,true)) w' = fstk S i w' t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_T (t' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr (true,false)) t' = fstk S i w t' o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_O (o' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr (true,true)) o' = fstk S i w t o' := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end fstk

noncomputable abbrev FCfg1 (M : FinTM2) : Type := TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)

noncomputable def embF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr (some (false,true))) Sum.inl), (c.var, b), fstk c.stk i w t o⟩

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

end Machines

namespace Machines
open PEqualNP.Library

open Turing

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k : M.K) : fstk S i w t o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w t o (Sum.inr (false,false)) = i := rfl
@[simp] theorem fstk_W : fstk S i w t o (Sum.inr (false,true)) = w := rfl
@[simp] theorem fstk_T : fstk S i w t o (Sum.inr (true,false)) = t := rfl
@[simp] theorem fstk_O : fstk S i w t o (Sum.inr (true,true)) = o := rfl
end fstk

variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List Bool) (o : List (Bool ⊕ Bool))

theorem f1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr none), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr none), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_T, isFst, bit]

theorem f1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr none), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr none), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]

theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr none), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (false,false))), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]

theorem loop1 : ∀ (i : List (Bool ⊕ Bool)) (w t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr none), (v, b), fstk S i w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr (some (false,false))), (v, none),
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
          (some (⟨some (Sum.inr none), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr none), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr none), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr none), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]

theorem f2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (false,false))), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f2_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop2 : ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w t o⟩ : FCfg1 M)) =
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
        (some (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr (some (false,false))), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := f2_cons e₀ e₁ v S w o b a t
    rw [e, ih]; simp

theorem f3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (w : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (false,true))), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, bit]

theorem f3_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (true,false))), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]

theorem loop3 : ∀ (w : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] w [] o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr (some (true,false))), (v, none), fstk S [] [] [] (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr (some (false,true))), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w
    rw [e, ih]; simp

theorem f4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr (some (true,false))), (v, some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f4_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (true,true))), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]

theorem loop4 : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_10
      some ⟨some (Sum.inr (some (true,true))), (v, none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr (some (true,false))), (v, some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := f4_cons e₀ e₁ v S o b y m t
    rw [e, ih]; simp

private theorem wm__gh_jkivilin_2cb50f54_10 : True := trivial

theorem f5_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (true,true))), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_O, bit]

theorem f5_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨none, (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop5 : ∀ (t : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] t o⟩ : FCfg1 M)) =
      some ⟨none, (v, none), fstk S [] [] [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr (some (true,true))), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a t
    rw [e, ih]; simp

end Machines

namespace Machines
open PEqualNP.Library

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

theorem fstk_nil : (fstk (fun _ => []) [] [] [] [] : ∀ k, List (FstΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem fstk_nil_I (i : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) i [] [] [] : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr (false,false)) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [fstk_nil])

theorem fstk_nil_O (o : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) [] [] [] o : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr (true,true)) o :=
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
      (⟨some (Sum.inr (some (false,true))), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w t o⟩ : FCfg1 M) := by
  rw [haltList_eq]; rfl

theorem first_run (x w0 : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(encodePair (x, w0)).length + 1]
      (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
      some (⟨some (Sum.inr (some (false,false))), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] (encodePair (x, w0)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M e₀ e₁)))^[
      (encodePair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M e₀ e₁) (encodePair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr (some (false,false))), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr (some (false,true))), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] []⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr (some (true,false))), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr (some (true,false))), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr (some (true,true))), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr (some (true,true))), (M.initialState, none),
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

end Machines

namespace Machines
open PEqualNP.Library

open Turing

variable {Γ₀ Γ₁ : Type}

theorem filterMap_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  apply fst_polyTime ea eb f (fun (_ : Unit) x => ((),φ x)) (fun _ => none) ()
  intro a; rw [h]
  induction ea a with
  | nil => rfl
  | cons b l ih => cases he : φ b <;> simp [fstRun,he,ih]

end Machines

namespace Machines
open PEqualNP.Library

open Turing

noncomputable abbrev TPK := Option (Bool × Bool)
noncomputable abbrev TPL := Bool × Bool

variable {Γ₀ Γ₁ : Type}

noncomputable abbrev TPΓ (Γ₀ Γ₁ : Type) : TPK → Type
  | none => Γ₀
  | (some (false,false)) => Option Γ₀
  | (some (false,true)) => Option Γ₀
  | (some (true,false)) => Option Γ₀
  | (some (true,true)) => Γ₁

noncomputable def tpWrite (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) (lbl : TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s => (s.bind φ).isSome)
    (match d with
      | some dd => .push (some (true,true)) (fun s => (s.bind φ).getD dd) (.goto fun _ => lbl)
      | none => .goto fun _ => lbl)
    (.goto fun _ => lbl)

noncomputable def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | (false,false) =>
    .pop none (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push (some (false,false)) (fun s => s) (.goto fun _ => (false,false)))
        (.goto fun _ => (false,true)))
  | (false,true) =>
    .pop (some (false,false)) (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push (some (false,true)) (fun s => s) (tpWrite φ₂ d (false,true)))
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_11
        (.goto fun _ => (true,false)))
  | (true,false) =>
    .pop (some (false,true)) (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push (some (true,false)) (fun s => s) (.goto fun _ => (true,false)))
        (.goto fun _ => (true,true)))
  | (true,true) =>
    .pop (some (true,false)) (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (tpWrite φ₁ d (true,true))
        .halt)

private theorem wm__gh_jkivilin_2cb50f54_11 : True := trivial

noncomputable def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := TPK
  k₀ := none
  k₁ := (some (true,true))
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := (false,false)
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := tpProg φ₁ φ₂ d

noncomputable def st5 (l : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (TPΓ Γ₀ Γ₁ k)
  | none => l
  | (some (false,false)) => a
  | (some (false,true)) => b
  | (some (true,false)) => c
  | (some (true,true)) => u

theorem st5_set_inp (l l' : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) none l' = st5 l' a b c u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_t1 (l : List Γ₀) (a a' b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) (some (false,false)) a' = st5 l a' b c u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_t2 (l : List Γ₀) (a b b' c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) (some (false,true)) b' = st5 l a b' c u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_t3 (l : List Γ₀) (a b c c' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) (some (true,false)) c' = st5 l a b c' u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_out (l : List Γ₀) (a b c : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (st5 l a b c u) (some (true,true)) u' = st5 l a b c u' := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_start (l : List Γ₀) :
    (st5 l [] [] [] [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) none l := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_end (u : List Γ₁) :
    (st5 [] [] [] [] u : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) (some (true,true)) u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

noncomputable abbrev TPCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)

variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁)

theorem tpA_cons (s : Option Γ₀) (x : Γ₀) (l : List Γ₀) (a b c : List (Option Γ₀))
    (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,false), s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (false,false), some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]

theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,false), s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (false,true), none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]

theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,true), s, st5 [] (some x :: a) b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (false,true), some x, st5 [] a (some x :: b) c ((φ₂ x).toList ++ u)⟩ := by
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
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,true), s, st5 [] [] b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,false), none, st5 [] [] b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t1]

theorem tpC_cons (s : Option Γ₀) (x : Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,false), s, st5 [] [] (some x :: b) c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,false), some x, st5 [] [] b (some x :: c) u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2, st5_set_t3]

theorem tpC_nil (s : Option Γ₀) (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,false), s, st5 [] [] [] c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,true), none, st5 [] [] [] c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2]

theorem tpE_cons (hd : d = none → ∀ x, φ₁ x = none) (s : Option Γ₀) (x : Γ₀)
    (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,true), s, st5 [] [] [] (some x :: c) u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,true), some x, st5 [] [] [] c ((φ₁ x).toList ++ u)⟩ := by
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
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,true), s, st5 [] [] [] [] u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨none, none, st5 [] [] [] [] u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t3]

theorem tpLoopA (b c : List (Option Γ₀)) (u : List Γ₁) :
    ∀ (l : List Γ₀) (a : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
          (some (⟨some (false,false), s, st5 l a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (false,true), none, st5 [] (l.reverse.map some ++ a) b c u⟩ := by
  intro l
  induction l with
  | nil => intro a s; exact tpA_nil φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (false,false), s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (false,false), some x, st5 l (some x :: a) b c u⟩ := tpA_cons φ₁ φ₂ d s x l a b c u
    rw [e, ih]
    simp

theorem tpLoopB (hd : d = none → ∀ x, φ₂ x = none) (c : List (Option Γ₀)) :
    ∀ (t : List Γ₀) (b : List (Option Γ₀)) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some (false,true), s, st5 [] (t.map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,false), none,
          st5 [] [] (t.reverse.map some ++ b) c ((t.filterMap φ₂).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro b u s; exact tpB_nil φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (false,true), s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (false,true), some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]

theorem tpLoopC (u : List Γ₁) :
    ∀ (t : List Γ₀) (c : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some (true,false), s, st5 [] [] (t.map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,true), none, st5 [] [] [] (t.reverse.map some ++ c) u⟩ := by
  intro t
  induction t with
  | nil => intro c s; exact tpC_nil φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (true,false), s, st5 [] [] ((x :: t).map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,false), some x, st5 [] [] (t.map some) (some x :: c) u⟩ :=
      tpC_cons φ₁ φ₂ d s x (t.map some) c u
    rw [e, ih]
    simp

theorem tpLoopE (hd : d = none → ∀ x, φ₁ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some (true,true), s, st5 [] [] [] (t.map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨none, none, st5 [] [] [] [] ((t.filterMap φ₁).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact tpE_nil φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (true,true), s, st5 [] [] [] ((x :: t).map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,true), some x, st5 [] [] [] (t.map some) ((φ₁ x).toList ++ u)⟩ :=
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
    (some (⟨some (false,false), none, Function.update (fun _ => []) none l⟩ : TPCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) (some (true,true))
      (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)
  have hA : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (false,false), none, st5 l [] [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some (false,true), none, st5 [] (l.reverse.map some) [] [] []⟩ := by
    simpa using tpLoopA φ₁ φ₂ d [] [] [] l [] none
  have hB : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (false,true), none, st5 [] (l.reverse.map some) [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some (true,false), none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ := by
    have := tpLoopB φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (true,false), none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some (true,true), none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ := by
    simpa using tpLoopC φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (true,true), none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none, none, st5 [] [] [] [] (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ := by
    have := tpLoopE φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    ← st5_start, hA, hB, hC, hE, st5_end]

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_12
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

end Machines

namespace Machines
open PEqualNP.Library

open PEqualNP.Library

private theorem wm__gh_jkivilin_2cb50f54_12 : True := trivial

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

theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := hf
  obtain ⟨c2⟩ := hg
  exact comp_polyTime ea eb ec f g c1 c2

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

theorem cpt_first {f : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (f p.1, p.2)) := by
  obtain ⟨c⟩ := hf
  exact first_polyTime f c

theorem cpt_second {g : List Bool → List Bool}
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.1, g p.2)) :=
  cpt_comp (cpt_comp cpt_swap (cpt_first hg)) cpt_swap

theorem cpt_pair {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (f x, g x)) :=
  cpt_comp (cpt_comp cpt_dup (cpt_second hg)) (cpt_first hf)

theorem cpt_id :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => x) := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => some b) ?_
  intro x
  have h := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some b) (fun b => b)
    (fun _ => rfl) x
  simp only [List.map_id'] at h
  exact h.symm

end Machines

namespace Machines
open PEqualNP.Library

open Turing

theorem constList_polyTime (l : List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun _ : List Bool => l)) := by
  have hc (v : Option Bool) : ComputableInPolyTime id id (fun _ : List Bool => v.toList) := by
    apply fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((),none)) (fun _ => v) ()
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => exact ih
  induction l with
  | nil => exact hc none
  | cons b l ih =>
    have h := cpt_comp (cpt_pair (hc (some b)) ih) cpt_append
    exact h

end Machines
namespace Table

open Machines Library UniformTemplate

noncomputable abbrev WordTime (f : List Bool → List Bool) := ComputableInPolyTime id id f

private theorem appTime {a b : List Bool → List Bool} (ha : WordTime a) (hb : WordTime b) :
    WordTime (fun g => a g ++ b g) := cpt_comp (cpt_pair ha hb) cpt_append

theorem replicaTime (b : Bool) : WordTime (fun g => List.replicate g.length b) := by
  apply filterMap_polyTime _ _ _ (fun _ : Bool => some b)
  intro l
  change List.replicate l.length b = l.filterMap _
  induction l with
  | nil => rfl
  | cons x l ih => simpa only [List.length_cons,List.replicate_succ,List.filterMap_cons,
      List.cons.injEq,true_and] using ih

end Table

namespace Machines.Rev

open Turing

noncomputable def prog : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | () =>
    .pop false (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push true (fun s => s.getD false) (.load (fun _ => none) (.goto fun _ => ())))
        .halt)

noncomputable def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := prog

noncomputable abbrev RCfg : Type := TM2.Cfg (fun _ : Bool => Bool) Unit (Option Bool)

noncomputable def st (l u : List Bool) : Bool → List Bool := fun k => cond k u l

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_13
        exact (congrArg (fun l => (flip bind (TM2.step prog))^[a.length + 1]
          (some (initList tm l))) (hm a)).trans
          ((run a).trans (congrArg (fun l => some (haltList tm l)) (hm a.reverse).symm))
      steps_le_m := by simp }

end Machines.Rev

namespace Machines
open Turing PEqualNP.Library

private theorem wm__gh_jkivilin_2cb50f54_13 : True := trivial

theorem output_length_poly (f : List Bool → List Bool)
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  obtain ⟨c⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (maxPush c.tm) * c.time, fun x => ?_⟩
  obtain ⟨⟨steps, hev⟩, hle⟩ := c.outputsFun x
  have hev' : (flip bind (TM2.step c.tm.m))^[steps]
      (some (⟨some c.tm.main, c.tm.initialState, Function.update (fun _ => []) c.tm.k₀
        (List.map c.inputAlphabet.invFun x)⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)) =
      some (⟨none, c.tm.initialState, Function.update (fun _ => []) c.tm.k₁
        (List.map c.outputAlphabet.invFun (f x))⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ) := by
    rw [← initList_eq, ← haltList_eq]; exact hev
  have key := run_length c.tm c.tm.k₁ steps _ _ hev'
  simp only [Function.update_self, List.length_map] at key
  have hin : ((Function.update (fun _ => ([] : List _)) c.tm.k₀
      (List.map c.inputAlphabet.invFun x) : ∀ k, List (c.tm.Γ k)) c.tm.k₁).length ≤ x.length := by
    by_cases hk : c.tm.k₁ = c.tm.k₀
    · rw [hk]; simp
    · rw [Function.update_of_ne hk]; simp
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  calc (f x).length ≤ x.length + maxPush c.tm * steps := key.trans (by omega)
    _ ≤ x.length + maxPush c.tm * c.time.eval x.length :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _

end Machines

namespace Words
open Machines Table Library

noncomputable abbrev Word := List Bool
noncomputable abbrev un (n : ℕ) := List.replicate n true
noncomputable abbrev pairB := pairBits
noncomputable abbrev unpairB := unpair
noncomputable def hd (s : Word) := s.takeWhile id
noncomputable def dropN (s : Word) := (s.dropWhile id).tail
noncomputable def sel (f a b : Word) := if f = [] then a else b
noncomputable def mulU (a b : Word) := un (a.length * b.length)

theorem cptE {f g : Word → Word} (h : WordTime f) (e : ∀ s, f s = g s) : WordTime g :=
  funext e ▸ h

theorem unpairB_pairB (a b : Word) : unpairB (pairB a b) = (a,b) := by simp [unpair,pairBits]

theorem pairB_length (a b : Word) : (pairB a b).length = 2*a.length + b.length + 1 := by
  simp [pairBits]; omega

theorem unpairB_length (s : Word) :
    2*(unpairB s).1.length + (unpairB s).2.length ≤ s.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := s))
  simp only [List.length_append] at h
  simp only [unpairB,unpair,List.length_take,List.length_drop,List.length_tail]
  omega

theorem un_succ (n : ℕ) : un (n+1) = true :: un n := rfl
@[simp] theorem un_length (n : ℕ) : (un n).length = n := List.length_replicate
@[simp] theorem un_zero : un 0 = [] := rfl
noncomputable abbrev cpt_const := constList_polyTime
private noncomputable def hdD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)

private theorem hdD_run (l : List Bool) :
    fstRun hdD (fun _ => none) false l = [] ∧
      fstRun hdD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, hdD, ih.1, ih.2]

theorem cpt_hd :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) hd :=
  fst_polyTime _ _ _ hdD (fun _ => none) true (fun s => (hdD_run s).2.symm)

private noncomputable def dnD : Bool → Bool → Bool × Option Bool
  | false, true => (false, none)
  | false, false => (true, none)
  | true, b => (true, some b)

private theorem dnD_true (l : List Bool) : fstRun dnD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, dnD, ih]

private theorem dnD_false (l : List Bool) :
    fstRun dnD (fun _ => none) false l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, dnD, ih, dnD_true]

theorem cpt_dropN :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropN :=
  fst_polyTime _ _ _ dnD (fun _ => none) false (fun s => (dnD_false s).symm)

private noncomputable def tlD : Bool → Bool → Bool × Option Bool
  | false, _ => (true, none)
  | true, b => (true, some b)

private theorem tlD_true (l : List Bool) : fstRun tlD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, tlD, ih]

private theorem tlD_false (l : List Bool) : fstRun tlD (fun _ => none) false l = l.tail := by
  cases l with
  | nil => rfl
  | cons b l => simp [fstRun, tlD, tlD_true]

theorem cpt_tail :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.tail) :=
  fst_polyTime _ _ _ tlD (fun _ => none) false (fun s => (tlD_false s).symm)

theorem changeFn {α β Γ Δ : Type} {a : α → List Γ} {b : β → List Δ} {f g : α → β}
    (h : ComputableInPolyTime a b f) (he : ∀ x, f x = g x) : ComputableInPolyTime a b g :=
  funext he ▸ h

theorem cpt_ifEmpty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then p.2 else []) := by
  obtain ⟨c⟩ := constList_polyTime []
  have hI := Iter.iter_polyTime (fun _ : List Bool => ([] : List Bool)) c 0 (by simp)
  refine changeFn (cpt_comp cpt_swap hI) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp [Function.iterate_succ_apply']

theorem cpt_ifNonempty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then [] else p.2) := by
  have hneg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => if x = [] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (constList_polyTime [true])) cpt_ifEmpty
  refine changeFn (cpt_comp (cpt_first hneg) cpt_ifEmpty) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp

theorem cpt_app2 {u v : Word → Word} (hu : WordTime u) (hv : WordTime v) :
    WordTime (fun s => u s ++ v s) := cpt_comp (cpt_pair hu hv) cpt_append
theorem cpt_cons1 (b : Bool) {u : Word → Word} (h : WordTime u) :
    WordTime (fun s => b :: u s) := cpt_app2 (cpt_const [b]) h
theorem cpt_unary {u : Word → Word} (h : WordTime u) :
    WordTime (fun s => un (u s).length) := by
  have h' := cpt_comp h (Table.replicaTime true)
  exact h'
theorem cpt_pairB2 {u v : Word → Word} (hu : WordTime u) (hv : WordTime v) :
    WordTime (fun s => pairB (u s) (v s)) :=
  cpt_app2 (cpt_unary hu) (cpt_cons1 false (cpt_app2 hu hv))
theorem cpt_iter {g cnt arg : Word → Word} (hg : WordTime g) (k : ℕ)
    (hgl : ∀ y, (g y).length ≤ y.length+k) (hc : WordTime cnt) (ha : WordTime arg) :
    WordTime (fun s => g^[(cnt s).length] (arg s)) :=
  cpt_comp (cpt_pair ha hc) (Iter.iter_polyTime g hg.some k hgl)

theorem cpt_drop {n w : Word → Word} (hn : WordTime n) (hw : WordTime w) :
    WordTime (fun s => (w s).drop (n s).length) := by
  have he (k : ℕ) (l : Word) : List.tail^[k] l = l.drop k := by
    induction k generalizing l with
    | zero => simp
    | succ k ih => cases l <;> simp [Function.iterate_succ_apply,ih]
  exact cptE (cpt_iter cpt_tail 0 (by simp) hn hw) (fun _ => he _ _)

theorem cpt_rev {w : Word → Word} (h : WordTime w) : WordTime (fun s => (w s).reverse) :=
  cpt_comp h ⟨Rev.reverseComputable⟩

theorem cpt_take {n w : Word → Word} (hn : WordTime n) (hw : WordTime w) :
    WordTime (fun s => (w s).take (n s).length) := by
  apply cptE (cpt_rev (cpt_drop (cpt_drop hn hw) (cpt_rev hw)))
  intro s
  simp [List.drop_reverse]; omega

theorem cpt_unpairB1_1 {f : Word → Word} (hf : WordTime f) :
    WordTime (fun s => (unpairB (f s)).1) :=
  cpt_take (n := fun s => hd (f s)) (w := fun s => dropN (f s)) (cpt_comp hf cpt_hd) (cpt_comp hf cpt_dropN)
theorem cpt_unpairB2_1 {f : Word → Word} (hf : WordTime f) :
    WordTime (fun s => (unpairB (f s)).2) :=
  cpt_drop (n := fun s => hd (f s)) (w := fun s => dropN (f s)) (cpt_comp hf cpt_hd) (cpt_comp hf cpt_dropN)
noncomputable abbrev cpt_unpairB1 := cpt_unpairB1_1 cpt_id
noncomputable abbrev cpt_unpairB2 := cpt_unpairB2_1 cpt_id
theorem cpt_tail1 {f : Word → Word} (hf : WordTime f) : WordTime (fun s => (f s).tail) :=
  cpt_comp hf cpt_tail
theorem cpt_sel {f a b : List Bool → List Bool}
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (ha : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) a)
    (hb : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) b) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => sel (f s) (a s) (b s)) := by
  have h1 := cpt_comp (cpt_pair hf ha) cpt_ifEmpty
  have h2 := cpt_comp (cpt_pair hf hb) cpt_ifNonempty
  refine cptE (cpt_app2 h1 h2) ?_
  intro s
  by_cases h : f s = [] <;> simp [sel, h]

theorem cpt_iterMeasure {g cnt arg : List Bool → List Bool} (hg : WordTime g)
    (m : List Bool → ℕ) (a : ℕ) (hm : ∀ y, m (g y) ≤ m y)
    (hgl : ∀ y, (g y).length ≤ y.length + m y) (ha : ∀ y, m y ≤ a * y.length + a)
    (hcnt : WordTime cnt) (harg : WordTime arg) :
    WordTime (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  exact cptE (cpt_comp (cpt_pair harg hcnt) (Iter.iter_polyTime_measure g c m a hm hgl ha))
    (fun _ => rfl)

theorem cpt_mulU2 {u v : Word → Word} (hu : WordTime u) (hv : WordTime v) :
    WordTime (fun s => mulU (u s) (v s)) := by
  let g (y : Word) := pairB (unpairB y).1 ((unpairB y).1 ++ (unpairB y).2)
  have hg : WordTime g := cpt_pairB2 cpt_unpairB1 (cpt_app2 cpt_unpairB1 cpt_unpairB2)
  let m (y : Word) := (unpairB y).1.length + 1
  have hi := cpt_iterMeasure hg m 2
    (fun y => by simp only [m,g,unpairB_pairB,le_refl])
    (fun y => by
      have h := unpairB_length y
      simp only [g,pairB_length,List.length_append,m]; omega)
    (fun y => by have h := unpairB_length y; dsimp [m]; omega)
    hv (cpt_pairB2 (cpt_unary hu) (cpt_const []))
  apply cptE (cpt_unpairB2_1 hi)
  intro s
  have h (n : ℕ) : g^[n] (pairB (un (u s).length) []) =
      pairB (un (u s).length) (un ((u s).length*n)) := by
    induction n with
    | zero => simp [un]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [g,unpairB_pairB,Nat.mul_succ,Nat.add_comm ((u s).length*n),un,List.replicate_add]
  simp only [h,unpairB_pairB,mulU]

end Words

namespace Table
open Machines Library UniformTemplate
private theorem productTime {a b : List Bool → ℕ}
    (ha : WordTime (fun x => List.replicate (a x) true))
    (hb : WordTime (fun x => List.replicate (b x) true)) :
    WordTime (fun x => List.replicate (a x*b x) true) := by
  simpa only [Words.mulU,List.length_replicate] using Words.cpt_mulU2 ha hb

private theorem exponentTime {n : List Bool → ℕ}
    (hn : WordTime (fun g => List.replicate (n g) true)) (r : ℕ) :
    WordTime (fun g => List.replicate (n g ^ r) true) := by
  induction r with
  | zero =>
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_14
    simp only [pow_zero]
    exact constList_polyTime [true]
  | succ r ih => simpa only [pow_succ] using productTime ih hn

private theorem wm__gh_jkivilin_2cb50f54_14 : True := trivial

theorem polynomialTime (p : Polynomial ℕ) :
    WordTime (fun g => List.replicate (p.eval g.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,List.replicate_add]
    exact appTime hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact productTime (a := fun _ => a) (constList_polyTime _)
      (exponentTime (n := List.length) (replicaTime true) n)

end Table

namespace Inclusion
open Library
end Inclusion

namespace Cook

open Micro ClauseGrid UniformTemplate Search Library

end Cook

namespace Cook

open Micro ClauseGrid UniformTemplate Library

end Cook

namespace Cook

open Micro UniformTemplate Library

end Cook

namespace Words
open Machines Table Library

noncomputable def tk (p w : List Bool) : List Bool := (unpairB (mulU p [true] ++ false :: w)).1

theorem tk_eq (p w : List Bool) : tk p w = w.take p.length := by
  have h1 : (mulU p [true] ++ false :: w).takeWhile id = un p.length := by
    simp [mulU, un]
  have h2 : (mulU p [true] ++ false :: w).dropWhile id = false :: w := by
    simp [mulU, un]
  simp [tk, unpairB, unpair, h1, h2, un]

theorem tk_length (p w : List Bool) : (tk p w).length ≤ p.length := by
  rw [tk_eq, List.length_take]
  exact Nat.min_le_left _ _

theorem cpt_tk {p w : List Bool → List Bool} (hp : WordTime p) (hw : WordTime w) :
    WordTime (fun s => tk (p s) (w s)) :=
  cpt_unpairB1_1 (cpt_app2 (cpt_mulU2 hp (cpt_const [true])) (cpt_cons1 false hw))

noncomputable def lstep (f : List Bool → List Bool) (y : List Bool) : List Bool :=
  pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1.tail
    (pairB (unpairB (unpairB (unpairB y).2).2).1
      (tk (unpairB y).1 (f (pairB (unpairB (unpairB y).2).1.tail
        (unpairB (unpairB (unpairB y).2).2).1)) ++ (unpairB (unpairB (unpairB y).2).2).2)))

theorem cpt_lstep {f : List Bool → List Bool} (hf : WordTime f) : WordTime (lstep f) := by
  have h1 : WordTime (fun y => (unpairB y).1) := cpt_unpairB1
  have h2 : WordTime (fun y => (unpairB y).2) := cpt_unpairB2
  have hr := cpt_tail1 (cpt_unpairB1_1 h2)
  have h3 := cpt_unpairB2_1 h2
  have harg := cpt_unpairB1_1 h3
  have hacc := cpt_unpairB2_1 h3
  exact cpt_pairB2 h1 (cpt_pairB2 hr (cpt_pairB2 harg
    (cpt_app2 (cpt_tk h1 (cpt_comp (cpt_pairB2 hr harg) hf)) hacc)))

theorem lstep_pairB (f : List Bool → List Bool) (pad r arg acc : List Bool) :
    lstep f (pairB pad (pairB r (pairB arg acc))) =
      pairB pad (pairB r.tail (pairB arg (tk pad (f (pairB r.tail arg)) ++ acc))) := by
  simp only [lstep, unpairB_pairB]

theorem lstep_measure (f : List Bool → List Bool) (y : List Bool) :
    (unpairB (lstep f y)).1.length + 3 ≤ (unpairB y).1.length + 3 := by
  simp only [lstep, unpairB_pairB]
  exact le_rfl

theorem lstep_length (f : List Bool → List Bool) (y : List Bool) :
    (lstep f y).length ≤ y.length + ((unpairB y).1.length + 3) := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpairB y).2
  have h3 := unpairB_length (unpairB (unpairB y).2).2
  have h4 := tk_length (unpairB y).1 (f (pairB (unpairB (unpairB y).2).1.tail
        (unpairB (unpairB (unpairB y).2).2).1))
  have h5 : (unpairB (unpairB y).2).1.tail.length ≤ (unpairB (unpairB y).2).1.length := by
    simp
  simp only [lstep, pairB_length, List.length_append]
  omega

theorem lstep_iter (f : List Bool → List Bool) (pad arg : List Bool) (n : ℕ)
    (hpad : ∀ i < n, (f (pairB (un i) arg)).length ≤ pad.length) (acc : List Bool) :
    (lstep f)^[n] (pairB pad (pairB (un n) (pairB arg acc))) =
      pairB pad (pairB [] (pairB arg
        ((List.range n).flatMap (fun i => f (pairB (un i) arg)) ++ acc))) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, lstep_pairB, un_succ, List.tail_cons, tk_eq,
      List.take_of_length_le (hpad n (by omega)), ih (fun i hi => hpad i (by omega)),
      List.range_succ, List.flatMap_append]
    simp

theorem cpt_flatMapRange {f cnt arg : List Bool → List Bool} (hf : WordTime f) (hcnt : WordTime cnt)
    (harg : WordTime arg) :
    WordTime (fun s => (List.range (cnt s).length).flatMap fun i => f (pairB (un i) (arg s))) := by
  obtain ⟨P, hP⟩ := output_length_poly f hf
  have hpad : WordTime (fun s => List.replicate (P.eval (pairB (cnt s) (arg s)).length) true) :=
    cpt_comp (cpt_pairB2 hcnt harg) (Table.polynomialTime P)
  have hun : WordTime (fun s => mulU (cnt s) [true]) := cpt_mulU2 hcnt (cpt_const [true])
  have hinit := cpt_pairB2 hpad (cpt_pairB2 hun (cpt_pairB2 harg (cpt_const [])))
  have hit := cpt_iterMeasure (cpt_lstep hf) (fun y => (unpairB y).1.length + 3) 3
    (lstep_measure f) (lstep_length f)
    (fun y => by have := unpairB_length y; omega) hcnt hinit
  have hout := cpt_unpairB2_1 (cpt_unpairB2_1 (cpt_unpairB2_1 hit))
  refine cptE hout (fun s => ?_)
  have e : mulU (cnt s) [true] = un (cnt s).length := by simp [mulU]
  have hb : ∀ i < (cnt s).length, (f (pairB (un i) (arg s))).length ≤
      (List.replicate (P.eval (pairB (cnt s) (arg s)).length) true).length := by
    intro i hi
    rw [List.length_replicate]
    refine (hP _).trans (eval_mono P ?_)
    rw [pairB_length, pairB_length, un_length]
    omega
  show (unpairB (unpairB (unpairB ((lstep f)^[(cnt s).length]
    (pairB _ (pairB (mulU (cnt s) [true]) (pairB (arg s) []))))).2).2).2 = _
  rw [e, lstep_iter f _ (arg s) (cnt s).length hb, unpairB_pairB, unpairB_pairB, unpairB_pairB]
  simp

end Words

namespace Words

open Machines Table Library

noncomputable def W {α : Type} (e : α → Word) (f : α → Word) : Prop :=
  ∃ g, WordTime g ∧ ∀ x, g (e x) = f x
noncomputable abbrev N {α : Type} (e : α → Word) (f : α → ℕ) := W e (fun x => un (f x))
noncomputable abbrev B {α : Type} (e : α → Word) (f : α → Bool) := W e (fun x => [f x])
noncomputable abbrev Test {α : Type} (e : α → Word) (p : α → Prop) [DecidablePred p] :=
  B e (fun x => decide (p x))

variable {α β : Type} {e : α → Word} {d : β → Word}

theorem wId : W e e := ⟨id,cpt_id,fun _ => rfl⟩
theorem wK (v : Word) : W e (fun _ => v) := ⟨_,cpt_const v,fun _ => rfl⟩
theorem nK (v : ℕ) : N e (fun _ => v) := wK _
theorem bK (v : Bool) : B e (fun _ => v) := wK _
theorem wEq {f g : α → Word} (h : W e f) (he : ∀ x, f x = g x) : W e g :=
  funext he ▸ h
theorem wSub {f : α → Word} (h : W e f) {a : β → α} (ha : W d (fun x => e (a x))) :
    W d (fun x => f (a x)) := by
  obtain ⟨g,hg,eg⟩ := h
  obtain ⟨k,hk,ek⟩ := ha
  exact ⟨_,cpt_comp hk hg,fun x => by dsimp; rw [ek,eg]⟩
theorem wOne {f : α → Word} {g : Word → Word} (h : W e f) (hg : WordTime g) :
    W e (fun x => g (f x)) := wSub (e := id) ⟨g,hg,fun _ => rfl⟩ h
theorem wTwo {f g : α → Word} (hf : W e f) (hg : W e g) (op : Word → Word → Word)
    (hop : ∀ {u v : Word → Word}, WordTime u → WordTime v → WordTime (fun x => op (u x) (v x))) :
    W e (fun x => op (f x) (g x)) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,hop hu hv,fun x => by dsimp; rw [eu,ev]⟩
theorem wApp {f g : α → Word} (hf : W e f) (hg : W e g) : W e (fun x => f x ++ g x) :=
  wTwo hf hg (· ++ ·) (fun hu hv => cpt_app2 hu hv)
theorem wPair {f g : α → Word} (hf : W e f) (hg : W e g) :
    W e (fun x => pairB (f x) (g x)) := wTwo hf hg pairB (fun hu hv => cpt_pairB2 hu hv)
theorem wFst {f : α → Word} (hf : W e f) : W e (fun x => (unpair (f x)).1) :=
  wOne hf cpt_unpairB1
theorem wSnd {f : α → Word} (hf : W e f) : W e (fun x => (unpair (f x)).2) :=
  wOne hf cpt_unpairB2
theorem wLen {f : α → Word} (hf : W e f) : N e (fun x => (f x).length) :=
  wOne hf (cpt_unary cpt_id)
theorem nAdd {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x + g x) :=
  wEq (wApp hf hg) (fun _ => (List.replicate_add ..).symm)
theorem nMul {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x * g x) := by
  apply wEq (wTwo hf hg mulU (fun u v => cpt_mulU2 u v))
  simp [mulU]
theorem wDrop {n : α → ℕ} {f : α → Word} (hn : N e n) (hf : W e f) :
    W e (fun x => (f x).drop (n x)) := by
  apply wEq (wTwo hn hf (fun a b => b.drop a.length) (fun u v => cpt_drop u v))
  simp
theorem wTake {n : α → ℕ} {f : α → Word} (hn : N e n) (hf : W e f) :
    W e (fun x => (f x).take (n x)) := by
  apply wEq (wTwo hn hf (fun a b => b.take a.length) (fun u v => cpt_take u v))
  simp
theorem nSub {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x - g x) :=
  wEq (wDrop hg hf) (fun _ => List.drop_replicate ..)
theorem wSel {f g h : α → Word} (hf : W e f) (hg : W e g) (hh : W e h) :
    W e (fun x => if f x = [] then g x else h x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  obtain ⟨z,hz,ez⟩ := hh
  exact ⟨_,cpt_sel hu hv hz,fun x => by simp only [sel,eu,ev,ez]⟩
theorem wIf {f : α → Bool} {g h : α → Word} (hf : B e f) (hg : W e g) (hh : W e h) :
    W e (fun x => if f x then g x else h x) := by
  apply wEq (wSel (wOne hf cpt_hd) hh hg)
  intro x; cases f x <;> rfl
theorem bNot {p : α → Bool} (hp : B e p) : B e (fun x => !p x) := by
  apply wEq (wIf hp (wK [false]) (wK [true]))
  intro x; dsimp only; cases p x <;> rfl
theorem bAnd {p q : α → Bool} (hp : B e p) (hq : B e q) : B e (fun x => p x && q x) := by
  apply wEq (wIf hp hq (wK [false]))
  intro x; dsimp only; cases p x <;> rfl
theorem bOr {p q : α → Bool} (hp : B e p) (hq : B e q) : B e (fun x => p x || q x) := by
  apply wEq (wIf hp (wK [true]) hq)
  intro x; dsimp only; cases p x <;> rfl
theorem nLt {f g : α → ℕ} (hf : N e f) (hg : N e g) : Test e (fun x => f x < g x) := by
  apply wEq (wSel (nSub hg hf) (wK [false]) (wK [true]))
  intro x; by_cases h : f x < g x <;> simp [h,un,Nat.sub_eq_zero_iff_le,show g x ≤ f x ↔ ¬ f x < g x by omega]
theorem nLe {f g : α → ℕ} (hf : N e f) (hg : N e g) : Test e (fun x => f x ≤ g x) := by
  apply wEq (bNot (nLt hg hf))
  intro x; dsimp only; by_cases h : f x ≤ g x <;> simp [h,show g x < f x ↔ ¬ f x ≤ g x by omega]
theorem nEq {f g : α → ℕ} (hf : N e f) (hg : N e g) : Test e (fun x => f x = g x) := by
  apply wEq (bAnd (nLe hf hg) (nLe hg hf))
  intro x; dsimp only; by_cases h : f x ≤ g x <;> by_cases k : g x ≤ f x <;> simp_all <;> omega
theorem bGet {f : α → Word} {i : α → ℕ} (hf : W e f) (hi : N e i) :
    B e (fun x => (f x).getD (i x) false) := by
  apply wEq (wTake (nK 1) (wApp (wDrop hi hf) (wK [false])))
  intro x
  dsimp only
  have h : ((f x).drop (i x))[0]? = (f x)[i x]? := by simp
  rw [List.getD_eq_getElem?_getD,←h]
  cases (f x).drop (i x) <;> rfl

noncomputable def extended (e : α → Word) (y : ℕ × α) := pairB (un y.1) (e y.2)
theorem wIndex : N (extended e) Prod.fst :=
  ⟨_,cpt_unpairB1,fun x => congrArg Prod.fst (unpairB_pairB (un x.1) (e x.2))⟩
theorem wLift {f : α → Word} (hf : W e f) : W (extended e) (fun y => f y.2) :=
  wSub hf (a := Prod.snd) ⟨_,cpt_unpairB2,fun x => congrArg Prod.snd (unpairB_pairB (un x.1) (e x.2))⟩
theorem wRange {n : α → ℕ} (hn : N e n) {f : ℕ → α → Word}
    (hf : W (extended e) (fun y => f y.1 y.2)) :
    W e (fun x => (List.range (n x)).flatMap (fun i => f i x)) := by
  obtain ⟨c,hc,ec⟩ := hn
  obtain ⟨g,hg,eg⟩ := hf
  refine ⟨_,cpt_flatMapRange hg hc cpt_id,fun x => ?_⟩
  simp only [ec,un_length]
  exact List.flatMap_congr (fun i _ => eg (i,x))
theorem bMap {n : α → ℕ} (hn : N e n) {f : ℕ → α → Bool}
    (hf : B (extended e) (fun y => f y.1 y.2)) :
    W e (fun x => (List.range (n x)).map (fun i => f i x)) := by
  apply wEq (wRange (f := fun i x => [f i x]) hn hf)
  intro x; induction List.range (n x) with
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_15
  | nil => rfl
  | cons a l ih => simp [ih]
theorem bAny {f : α → Word} (hf : W e f) : B e (fun x => (f x).any id) := by
  have ht : WordTime (fun l => l.filter id) := by
    apply filterMap_polyTime _ _ _ (fun b : Bool => if b then some b else none)
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all
  apply wEq (wSel (wOne hf ht) (wK [false]) (wK [true]))
  intro x
  by_cases h : true ∈ f x <;> simp [List.any_eq_true,List.filter_eq_nil_iff,h] at *
theorem bAll {f : α → Word} (hf : W e f) : B e (fun x => (f x).all id) := by
  have ht : WordTime (fun l => l.filter (!·)) := by
    apply filterMap_polyTime _ _ _ (fun b : Bool => if b then none else some b)
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all
  apply wEq (wSel (wOne hf ht) (wK [true]) (wK [false]))
  intro x
  by_cases h : false ∈ f x <;> simp [List.all_eq_true,List.filter_eq_nil_iff,h] at *

end Words

namespace Words

open Table Machines Library

variable {α β γ : Type} {e : α → Word}

private theorem wm__gh_jkivilin_2cb50f54_15 : True := trivial

theorem nIf {p : α → Prop} [DecidablePred p] {a b : α → ℕ}
    (hp : Test e p) (ha : N e a) (hb : N e b) : N e (fun x => if p x then a x else b x) := by
  apply wEq (wIf hp ha hb)
  intro x; by_cases h : p x <;> simp [h]
theorem propIf {p : α → Prop} [DecidablePred p] {a b : α → Word}
    (hp : Test e p) (ha : W e a) (hb : W e b) : W e (fun x => if p x then a x else b x) := by
  apply wEq (wIf hp ha hb)
  intro x; by_cases h : p x <;> simp [h]
theorem bTrue {p : α → Bool} (hp : B e p) : Test e (fun x => p x = true) := by
  apply wEq hp; intro x; simp
theorem wRepeat {k : α → ℕ} (hk : N e k) (b : Bool) : W e (fun x => List.replicate (k x) b) := by
  have h : WordTime (fun s => List.replicate s.length b) := by
    apply filterMap_polyTime _ _ _ (fun _ : Bool => some b)
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => simp_all [List.replicate_succ]
  exact wEq (wOne hk h) (by simp)

theorem rangeCut (n k : ℕ) : (List.range n).flatMap (fun i => if i < k then [true] else []) =
    un (min n k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    by_cases h : n < k
    · simp [h,Nat.min_eq_left h.le,List.replicate_add]
    · simp [h,Nat.min_eq_right (Nat.le_of_not_gt h),Nat.min_eq_right (show k ≤ n+1 by omega)]

theorem nDiv {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => a x / b x) := by
  have htest := nLe (nMul (nAdd (wIndex (e := e)) (nK 1)) (wLift hb)) (wLift ha)
  have h := wRange (f := fun i x => if (i+1)*b x ≤ a x then [true] else []) ha
    (propIf htest (wK [true]) (wK []))
  apply wEq (propIf (nEq hb (nK 0)) (wK []) h)
  intro x; dsimp only
  by_cases hb' : b x = 0
  · simp [hb']
  · simp only [hb',↓reduceIte]
    have eqn (i : ℕ) : (i+1)*b x ≤ a x ↔ i < a x / b x := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb')).symm
    simp only [eqn,rangeCut,Nat.min_eq_right (Nat.div_le_self ..)]
theorem nMod {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => a x % b x) :=
  wEq (nSub ha (nMul hb (nDiv ha hb))) (fun x => by dsimp only; rw [Nat.mod_eq_sub_mul_div])
theorem nMin {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => min (a x) (b x)) := by
  simpa only [min_def] using nIf (nLe ha hb) ha hb

noncomputable def encList {δ : Type} (v : δ → Word) (l : List δ) := l.flatMap (fun a => pairB (v a) [])
noncomputable abbrev L {δ : Type} (e : α → Word) (v : δ → Word) (l : α → List δ) :=
  W e (fun x => encList v (l x))
theorem encCons {v : β → Word} (a : β) (l : List β) :
    encList v (a::l) = pairB (v a) (encList v l) := by simp [encList,pairBits]
theorem encApp {v : β → Word} (l m : List β) :
    encList v (l++m) = encList v l ++ encList v m := List.flatMap_append
theorem encDrop (v : β → Word) (k : ℕ) (l : List β) :
    (fun s => (unpairB s).2)^[k] (encList v l) = encList v (l.drop k) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil =>
      rw [show (unpairB (encList v [])).2 = encList v [] by rfl,List.drop_nil]
      simpa only [List.drop_nil] using ih []
    | cons a l => simp only [encCons,unpairB_pairB,List.drop_succ_cons]; exact ih l

theorem rangeGet (l : List β) (df : β) : (List.range l.length).map (fun i => l.getD i df) = l := by
  apply List.ext_getElem <;> simp_all

end Words

namespace Words

open Table UniformTemplate Machines

variable {α : Type} {e : α → Word}
theorem wForall {n : α → ℕ} {f : ℕ → α → Bool} (hn : N e n)
    (hf : B (extended e) (fun y => f y.1 y.2)) :
    B e (fun x => (List.range (n x)).all (fun i => f i x)) := by
  apply wEq (bAll (bMap hn hf))
  simp [List.all_map]

theorem realize {f : Word → Word} (h : W id f) : WordTime f := by
  obtain ⟨g,hg,he⟩ := h
  exact cptE hg he

end Words

namespace Words

open Table Cook Micro Search

variable {α β : Type} {e : α → Word}
noncomputable def litBits (l : Literal) := pairB l.1.bits [l.2]
noncomputable abbrev V (e : α → Word) (f : α → ℕ) := W e (fun x => (f x).bits)
noncomputable abbrev Cl (e : α → Word) := L e litBits
noncomputable abbrev Cnf (e : α → Word) := L e (encList litBits)

end Words

namespace Words

open Table Cook Micro Search

variable {α : Type} {e : α → Word}

end Words

namespace Words

open Table Cook Micro Search ClauseGrid

variable {α β : Type} {e : α → Word}

end Words

namespace Words

open Table Cook Micro Search ClauseGrid

variable {α : Type} {e : α → Word}

theorem bSame {a b : α → Bool} (ha : B e a) (hb : B e b) : Test e (fun x => a x = b x) := by
  apply wEq (wIf ha hb (bNot hb))
  intro x; dsimp only; by_cases h : a x = true <;> by_cases k : b x = true <;> simp_all
theorem wSame {a b : α → Word} (ha : W e a) (hb : W e b) : Test e (fun x => a x = b x) := by
  have he := wForall (n := fun x => (a x).length)
    (f := fun i x => decide ((a x).getD i false = (b x).getD i false)) (wLen ha)
    (bSame (bGet (f := fun y => a y.2) (wLift ha) wIndex)
      (bGet (f := fun y => b y.2) (wLift hb) wIndex))
  apply wEq (bAnd (nEq (wLen ha) (wLen hb)) he)
  intro x; dsimp only; congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,hh⟩
    apply List.ext_getElem h
    intro i hi hj
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using hh i hi
  · intro h; simp [h]

noncomputable def posBits (a : ℕ × Bool) := pairB (un a.1) [a.2]
noncomputable abbrev Pos (e : α → Word) (f : α → ℕ × Bool) := W e (fun x => posBits (f x))

end Words

namespace Words

open Table Cook Micro Search ClauseGrid UniformTemplate

variable {α : Type} {e : α → Word}

end Words

end PEqualNP.Outside.L_lib_25639

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpEncode =====
section

/-!
# Sanity lemmas for the encoding of last-gate instances

About `PEqualNP.Defs.MetaComplexityLgp`: the encoding `encodeLgp` is injective and at least as
long as the number of inputs plus the number of gates; the two sides of the promise are
disjoint and both inhabited; a test as in `LgpInP` decides minimality on near-minimal circuits.
-/

namespace PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

namespace LgpEncode

theorem foldr_bits (n : ℕ) : (Nat.bits n).foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

theorem encodeList_length_ge {α : Type} (e : α → List Bool) (l : List α) :
    l.length ≤ (encodeList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encodeList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- (b) The code of `(n, C)` has length at least `n` plus the number of gates of `C`. -/
theorem encodeLgp_length_ge (n : ℕ) (C : Circuit) : n + C.size ≤ (encodeLgp (n, C)).length := by
  have := encodeList_length_ge encodeGate C.gates
  simp only [encodeLgp, Circuit.size, List.length_append, List.length_replicate,
    List.length_cons] at this ⊢
  omega

end LgpEncode

end PEqualNP.MetaComplexity

end

-- ===== PEqualNP.MetaComplexity.Helpers.Shannon =====
section

/-!
# Shannon expansion as a straight-line program

Helper for `L-meta-001`. The construction is made at an arbitrary wire offset: the function
reads the first `k` wires of a wire list of length `m`, and the new gates are appended after
wire `m - 1`. So two subcircuits are put one after the other without renumbering any gate.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

/-- Run gates on a wire list: the fold inside `Circuit.wires`. -/
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

end PEqualNP.MetaComplexity.Helpers
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_16

end

-- ===== PEqualNP.MetaComplexity.Helpers.Support =====
section

/-!
# Supports of wires

Helper for `L-meta-011`. Every wire gets a support: the set of inputs it can depend on, read
off the gates. Two facts: the value of a wire depends only on the inputs in its support, and
any set `W` of wires has a joint support of size at most (number of gates) + `|W|`, because a
gate of fan-in two replaces itself by at most two earlier wires.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

end PEqualNP.MetaComplexity.Helpers

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpB.OrChain =====
section

/-!
# The OR of `n` inputs

Helper for `L-meta-012`: a chain of `n - 1` OR gates, built at an arbitrary wire offset, and
the matching lower bound from `dep_lower`.
-/

namespace PEqualNP.MetaComplexity.LgpB
open PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

end PEqualNP.MetaComplexity.LgpB

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpB.Columns =====
section

/-!
# Evaluating a circuit on all inputs at once

Helper for "MCSP is in NP". A circuit on `n` inputs is evaluated on all `2 ^ n` inputs
together: every wire carries its whole column of values, one entry per input, the entry of
the input `x` at position `tableIndex x`. One gate adds one column, computed pointwise from
the columns it reads. The column of the output wire is then the truth table of the circuit.

Contents:

* `tableIndex` is a bijection onto the numbers below `2 ^ n`, with inverse `bitsOf`;
* `inputColumn`, `gateColumn`, `columns` and their correctness against `Circuit.wires`;
* `outputColumn`, the truth table of a circuit, and what it means for it to agree with a
  total or a partial table.
-/

namespace PEqualNP.MetaComplexity.LgpB
open PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! ## Table positions -/

/-! ## Lists read with a default -/

/-! ## Columns -/

/-! ## The output column -/

/-! ## Bounded wire indices

A wire index at least `m` reads `false` as long as fewer than `m` wires exist, so every index
can be cut down to `m`. This bounds the length of a circuit written with unary indices. -/

/-! ## Evaluation by delivering one wire at a time

A second way to evaluate, on one input, in which every step is a single left to right pass.
A row is the list of the gates not yet evaluated, each operand being either a value already
delivered or a reference counting how many more wires must be delivered first, together with
one more operand for the output wire. A step removes the first gate, which has all the values
it will ever get, and delivers its value to the references that have counted down to zero.
A reference that never receives a value reads `false`. -/

/-- An operand: a reference to the wire `d` places ahead of the next one to be delivered, or a
value already delivered. -/
inductive Arg where
  /-- A wire not delivered yet: `d` more wires come before it. -/
  | ref (d : ℕ)
  /-- A delivered value. -/
  | val (b : Bool)

/-- A gate with partly delivered operands. -/
structure Cell where
  /-- The operation. -/
  op : GateOp
  /-- The operands. -/
  args : List Arg

end PEqualNP.MetaComplexity.LgpB

end

-- ===== PEqualNP.Library.Universal.IM =====
section

/-!
# A numbered micro-instruction machine

Helper module (proofs only, no statement may use it). The intermediate model between the pinned
library's stack machines and a universal machine: everything is a natural number, so a program
is plain data.

* A configuration is a program counter (`none` once halted), a state number and a list of
  stacks of symbol numbers.
* A program is a list of instructions. Each instruction is one step and does one thing: push,
  pop, peek, load, branch, goto or halt. What a stack machine computes with a function on its
  finite state is here a lookup in a table, a list of numbers read with default `0`.
* `pop` and `peek` read the table at `state * w + c`, where `c` is `0` on an empty stack and
  `s + 1` when the top symbol is `s`, and `w` is the row width.
-/

namespace PEqualNP.Library.Universal

/-- One instruction. `next` fields are program counters. -/
inductive Instr
  | push (k : ℕ) (tbl : List ℕ) (next : ℕ)
  | pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | load (tbl : List ℕ) (next : ℕ)
  | branch (tbl : List ℕ) (next₁ next₂ : ℕ)
  | goto (tbl : List ℕ)
  | halt
  deriving DecidableEq, Repr

/-- A configuration: program counter (`none` once halted), state, stacks. -/
structure Cfg where
  pc : Option ℕ
  state : ℕ
  stk : List (List ℕ)
  deriving DecidableEq, Repr

/-- The index read by `pop` and `peek`: `0` on an empty stack, `s + 1` on top symbol `s`. -/
def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1

/-- Run one instruction. -/
def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | .push k tbl next => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | .pop k tbl w next =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | .peek k tbl w next => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | .load tbl next => ⟨some next, tbl.getD v 0, S⟩
  | .branch tbl next₁ next₂ => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | .goto tbl => ⟨some (tbl.getD v 0), v, S⟩
  | .halt => ⟨none, v, S⟩

/-- One step: a halted configuration stays; a program counter outside the program halts. -/
def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk

/-- A program with its entry point and its stacks: `nstk` stacks, input on stack `kin`, output
on stack `kout`. -/
structure Code where
  prog : List Instr
  nstk : ℕ
  pc₀ : ℕ
  state₀ : ℕ
  kin : ℕ
  kout : ℕ
  deriving DecidableEq, Repr

/-- The initial configuration on an input, a list of symbol numbers. -/
def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩

/-- The configuration after `t` steps. -/
def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)

/-- The code halts within `t` steps with exactly `out` on its output stack. -/
def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Universal.Pair =====
section

/-!
# Unary strings and a self-delimiting pair of bit strings

Helper module (proofs only, no statement may use it).
-/

namespace PEqualNP.Library.Universal

/-- Unary. -/
def un (n : ℕ) : List Bool := List.replicate n true

/-- Self-delimiting pair of bit strings: length of the first in unary, a `false`, then both. -/
def pairB (a b : List Bool) : List Bool := un a.length ++ false :: (a ++ b)

/-- Total inverse of `pairB`. -/
def unpairB (s : List Bool) : List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)

private theorem wm__gh_jkivilin_2cb50f54_16 : True := trivial

theorem unpairB_pairB (a b : List Bool) : unpairB (pairB a b) = (a, b) := by
  have h1 : (pairB a b).takeWhile id = un a.length := by
    simp [pairB, un]
  have h2 : (pairB a b).dropWhile id = false :: (a ++ b) := by
    simp [pairB, un]
  simp [unpairB, h1, h2, un]

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Universal.Strings =====
section

/-!
# Bit-string encodings of programs and configurations, and string primitives

Helper module (proofs only, no statement may use it). Pure mathematics on bit strings.

Encodings. A number `n` in a list is `un (n + 1) ++ [false]`; a list of numbers is the
concatenation; a list of lists adds a `false` after each inner list. An instruction is the list
of numbers `[opcode, k, w, next₁, next₂] ++ table`; a program is the list of its instructions.

Primitives. Each is a small total function on bit strings; `SStep.lean` lists the toolbox item
that computes each of them.
-/
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_17

namespace PEqualNP.Library.Universal

/-! ## Unary -/

theorem un_succ (n : ℕ) : un (n + 1) = true :: un n := rfl

@[simp] theorem un_zero : un 0 = [] := rfl

@[simp] theorem un_length (n : ℕ) : (un n).length = n := by simp [un]

/-! ## Encodings -/

/-- A number inside a list. -/
def encN (n : ℕ) : List Bool := un (n + 1) ++ [false]

/-- A list of numbers, without terminator. -/
def encNs (l : List ℕ) : List Bool := l.flatMap encN

/-- A list of numbers with its terminator. -/
def encL (l : List ℕ) : List Bool := encNs l ++ [false]

/-- A list of lists of numbers. -/
def encLL (S : List (List ℕ)) : List Bool := S.flatMap encL

@[simp] theorem encNs_nil : encNs [] = [] := rfl

theorem encNs_cons (a : ℕ) (l : List ℕ) : encNs (a :: l) = encN a ++ encNs l := rfl

@[simp] theorem encLL_nil : encLL [] = [] := rfl

/-! ## Primitives -/

/-- The leading run of `true`: the first number of a list, as `un (n + 1)`, or empty. -/
def hd (s : List Bool) : List Bool := s.takeWhile id

/-- Drop through the first `false`: drop the first number of a list. -/
def dropN (s : List Bool) : List Bool := (s.dropWhile id).tail

/-- Select: the second argument if the flag is empty, else the third. -/
def sel (f a b : List Bool) : List Bool := if f = [] then a else b

/-- The first inner list of a list of lists, without its terminator. The flag says that the
reader is inside a number. -/
def takeLA : Bool → List Bool → List Bool
  | _, [] => []
  | _, true :: r => true :: takeLA true r
  | true, false :: r => false :: takeLA false r
  | false, false :: _ => []

/-- Drop the first inner list of a list of lists, with its terminator. -/
def dropLA : Bool → List Bool → List Bool
  | _, [] => []
  | _, true :: r => dropLA true r
  | true, false :: r => dropLA false r
  | false, false :: r => r

/-- The first inner list of a list of lists, with its terminator. -/
def headLA : Bool → List Bool → List Bool
  | _, [] => []
  | _, true :: r => true :: headLA true r
  | true, false :: r => false :: headLA false r
  | false, false :: _ => [false]

/-- The first inner list, without its terminator. -/
def takeL (s : List Bool) : List Bool := takeLA false s

/-- Drop the first inner list. -/
def dropL (s : List Bool) : List Bool := dropLA false s

/-- The first inner list, with its terminator. -/
def headL (s : List Bool) : List Bool := headLA false s

/-! ## Specifications on encodings -/

@[simp] theorem sel_nil (a b : List Bool) : sel [] a b = a := rfl

@[simp] theorem sel_cons (x : Bool) (f a b : List Bool) : sel (x :: f) a b = b := by
  simp [sel]

@[simp] theorem hd_nil : hd [] = [] := rfl

@[simp] theorem dropN_nil : dropN [] = [] := rfl

theorem hd_un (n : ℕ) (r : List Bool) : hd (un n ++ false :: r) = un n := by
  induction n with
  | zero => simp [hd]
  | succ n ih => simpa [hd, un_succ] using ih

private theorem wm__gh_jkivilin_2cb50f54_17 : True := trivial

theorem dropN_un (n : ℕ) (r : List Bool) : dropN (un n ++ false :: r) = r := by
  induction n with
  | zero => simp [dropN]
  | succ n ih => simpa [dropN, un_succ] using ih

@[simp] theorem hd_encNs_cons (a : ℕ) (l : List ℕ) : hd (encNs (a :: l)) = un (a + 1) := by
  rw [encNs_cons, encN, List.append_assoc]; exact hd_un _ _

@[simp] theorem dropN_encNs_cons (a : ℕ) (l : List ℕ) : dropN (encNs (a :: l)) = encNs l := by
  rw [encNs_cons, encN, List.append_assoc]; exact dropN_un _ _

@[simp] theorem takeL_nil : takeL [] = [] := rfl

@[simp] theorem dropL_nil : dropL [] = [] := rfl

@[simp] theorem headL_nil : headL [] = [] := rfl

/-! ## Input symbols -/

/-! ## Lengths, on all strings -/

theorem pairB_length (a b : List Bool) : (pairB a b).length = 2 * a.length + b.length + 1 := by
  simp [pairB]; omega

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Machines.Run =====
section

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_18
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega

private theorem wm__gh_jkivilin_2cb50f54_18 : True := trivial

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

end

-- ===== PEqualNP.Library.Machines.Compose =====
section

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_19
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private theorem wm__gh_jkivilin_2cb50f54_19 : True := trivial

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

end

-- ===== PEqualNP.Library.Machines.ComposeRun =====
section

/-!
# The composite machine computes the composition in polynomial time

Helper module (proofs only, no statement may use it). The run of `comp M1 M2 φ d` is the run of
`M1`, then the two transfer loops, then the run of `M2`. The output of `M1` is no longer than the
input plus `maxPush M1` per step, which keeps the whole run polynomial.
-/

namespace PEqualNP.Library.Machines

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_20
      (⟨some (Sum.inr (Sum.inl M2.main)), (u, M2.initialState, none),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2) := by
  rw [initList_eq]
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

private theorem wm__gh_jkivilin_2cb50f54_20 : True := trivial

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

end

-- ===== PEqualNP.Library.Machines.FilterMap =====
section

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_21
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some, Bool.cond_true, TM2.stepAux,
        Option.toList_some, List.singleton_append]
      rw [fst3_thd, fst3_set_thd]
      simp [hφ]

private theorem wm__gh_jkivilin_2cb50f54_21 : True := trivial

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

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.TwoPass =====
section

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_22
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]

private theorem wm__gh_jkivilin_2cb50f54_22 : True := trivial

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

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.First =====
section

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

namespace PEqualNP.Library.Machines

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

-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_23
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

private theorem wm__gh_jkivilin_2cb50f54_23 : True := trivial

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

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.FirstRun =====
section

/-!
# The run of the first-component machine

Helper module (proofs only, no statement may use it). Five loops and the run of `M` in between,
then the time bound: the output of `M` is at most the input plus `maxPush M` per step.
-/

namespace PEqualNP.Library.Machines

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_24
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]

private theorem wm__gh_jkivilin_2cb50f54_24 : True := trivial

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

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.FirstPoly =====
section

/-!
# Running a polynomial-time function on the first component of a pair is polynomial time

Helper module (proofs only, no statement may use it).
-/

namespace PEqualNP.Library.Machines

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_25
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

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.Pairing =====
section

/-!
# Pairing combinators for polynomial-time computable functions

Helper module (proofs only, no statement may use it).

Small closure properties of `PEqualNP.Library.ComputableInPolyTime` on binary strings and on
pairs of binary strings written with `PEqualNP.Library.encodePair`: composition, swapping,
duplication, the two projections, concatenation, acting on one component, and pairing two
functions. They are all obtained from the machines built in the neighbouring modules.
-/

namespace PEqualNP.Library.Machines

open PEqualNP.Library

private theorem wm__gh_jkivilin_2cb50f54_25 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_26
  exact h.symm

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.Transducer =====
section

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

private theorem wm__gh_jkivilin_2cb50f54_26 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_27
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

private theorem wm__gh_jkivilin_2cb50f54_27 : True := trivial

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

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.ConstList =====
section

/-!
# A machine that erases its input and writes a fixed string

Helper module (proofs only, no statement may use it). One stack of bits, used for both input and
output. The single labelled statement pops one symbol; if there was one it loops, otherwise it
pushes the whole fixed string (last symbol first) and halts. On an input of length `n` it halts
after `n + 1` steps.
-/

namespace PEqualNP.Library.Machines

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

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.Iter =====
section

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

namespace PEqualNP.Library.Machines.Iter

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_28

private theorem wm__gh_jkivilin_2cb50f54_28 : True := trivial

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

end PEqualNP.Library.Machines.Iter

end

-- ===== PEqualNP.Library.Machines.IterRun =====
section

/-!
# Bounded iteration of a polynomial-time function is polynomial time

Helper module (proofs only, no statement may use it). The loops of the iteration machine, the
main loop by induction on the counter, and the time bound: each round costs one run of the
iterated machine on a string of bounded length plus two linear transfers.
-/

namespace PEqualNP.Library.Machines.Iter
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_29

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

private theorem wm__gh_jkivilin_2cb50f54_29 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_30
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

end PEqualNP.Library.Machines.Iter

end

-- ===== PEqualNP.Library.Machines.IterMeasure =====
section

/-!
# Bounded iteration with a growth measure

Helper module (proofs only, no statement may use it). A variant of the bounded iteration
theorem in which the growth of the iterated function at each application is bounded by a
measure that the function does not increase and that is at most linear in the length. The main
loop and the run are proved again under the hypothesis that all the iterates have bounded
length.
-/

namespace PEqualNP.Library.Machines.Iter

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)

local notation "stp" => flip bind (TM2.step (iterProg M e₀ d₀ e₁))

end PEqualNP.Library.Machines.Iter

end

-- ===== PEqualNP.Library.Machines.FirstG =====
section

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

namespace PEqualNP.Library.Machines.Gen

open Turing PEqualNP.Library.Machines

/-- The five extra stacks. -/
inductive FX
  | I | W | TA | TB | O
  deriving DecidableEq

private theorem wm__gh_jkivilin_2cb50f54_30 : True := trivial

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

variable {M}
variable (A B C)

variable (M) {A B}
variable [Inhabited A] [Inhabited B] [Inhabited C]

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
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_31

section fstk

variable (S : ∀ k, List (M.Γ k)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
  (o : List (B ⊕ C))

@[simp] theorem fstk_M (k : M.K) : fstk S i w ta tb o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w ta tb o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w ta tb o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_TA : fstk S i w ta tb o (Sum.inr FX.TA) = ta := rfl
@[simp] theorem fstk_TB : fstk S i w ta tb o (Sum.inr FX.TB) = tb := rfl
@[simp] theorem fstk_O : fstk S i w ta tb o (Sum.inr FX.O) = o := rfl

end fstk

variable (M A B C) in
/-- Configurations of the composite. -/
abbrev FCfg : Type := TM2.Cfg (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)

end PEqualNP.Library.Machines.Gen

end

-- ===== PEqualNP.Library.Machines.FirstGRun =====
section

/-!
# The run of the first-component machine over any alphabets

Helper module (proofs only, no statement may use it). Five loops and the run of `M` in between,
then the time bound: the output of `M` is at most the input plus `maxPush M` per step. The
result is that running a polynomial-time function on the first component of a pair is
polynomial time, for any encodings of the first component.
-/

namespace PEqualNP.Library.Machines.Gen

open Turing PEqualNP.Library.Machines

variable {M : FinTM2} {A B C : Type} [Inhabited A] [Inhabited B] [Inhabited C]
  (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B)

variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List C) (o : List (B ⊕ C))

/-! ### `l1`: split the input -/

/-! ### `l2`: load the input stack of `M` -/

/-! ### `l3`: the second component goes to the output -/

/-! ### `l4`: the output of `M` goes to the temporary stack -/

/-! ### `l5`: the first component goes to the output -/

/-! ### The whole run -/

end PEqualNP.Library.Machines.Gen

end

-- ===== PEqualNP.Library.Universal.Prims =====
section

/-!
# Primitive polynomial-time operations on bit strings

Helper module (proofs only, no statement may use it).

Closure properties of `PEqualNP.Library.ComputableInPolyTime` used to program polynomial-time
functions by combinators: joining a pair into a self-delimiting string and splitting it again,
conditionals on emptiness, turning a decision bit into a flag string, bounded iteration with the
count and the argument packed in one string, and pairing on any source type.
-/

namespace PEqualNP.Library.Universal

open PEqualNP.Library PEqualNP.Library.Machines

/-! ### Small tools -/

private theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

private theorem wm__gh_jkivilin_2cb50f54_31 : True := trivial

private theorem fm_elim {A B C : Type} (φl : A → Option C) (φr : B → Option C) (x : List A)
    (w : List B) :
    (x.map Sum.inl ++ w.map Sum.inr).filterMap (Sum.elim φl φr) =
      x.filterMap φl ++ w.filterMap φr := by
  have h1 : ∀ x : List A, (x.map Sum.inl).filterMap (Sum.elim φl φr) = x.filterMap φl := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  have h2 : ∀ w : List B, (w.map Sum.inr).filterMap (Sum.elim φl φr) = w.filterMap φr := by
    intro w; induction w with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  rw [List.filterMap_append, h1, h2]

private theorem fm_some {A C : Type} (g : A → C) (l : List A) :
    l.filterMap (fun a => some (g a)) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem fm_none {A C : Type} (l : List A) :
    l.filterMap (fun _ : A => (none : Option C)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

/-! ### P1: joining a pair -/

/-- Joining a pair into a self-delimiting string. -/
theorem cpt_pairB :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pairB p.1 p.2) := by
  have hA : ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.1, p.1 ++ p.2)) := by
    refine twoPass_polyTime _ _ _
      (Sum.elim (fun b : Bool => some (Sum.inl b)) (fun _ : Bool => none))
      (Sum.elim (fun b : Bool => some (Sum.inr b)) (fun b : Bool => some (Sum.inr b))) ?_
    rintro ⟨x, w⟩
    simp only [encodePair]
    rw [fm_elim, fm_elim, fm_some, fm_some, fm_some, fm_none]
    simp
  have hU : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun a : List Bool => a.map (fun _ => true) ++ [false]) := by
    refine fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some true))
      (fun _ => some false) () ?_
    intro a
    induction a with
    | nil => rfl
    | cons b l ih =>
      simp only [fstRun, List.map_cons, List.cons_append, Option.toList_some] at ih ⊢
      rw [← ih]; rfl
  refine cpt_congr (cpt_comp (cpt_comp hA (cpt_first hU)) cpt_append) ?_
  rintro ⟨x, w⟩
  simp [pairB, un]

/-! ### P3: conditionals on emptiness -/

/-- Conditional on emptiness of the first component. -/
theorem cpt_ifEmpty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then p.2 else []) := by
  obtain ⟨c⟩ := constList_polyTime []
  have hI := Iter.iter_polyTime (fun _ : List Bool => ([] : List Bool)) c 0 (by simp)
  refine cpt_congr (cpt_comp cpt_swap hI) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp [Function.iterate_succ_apply']

/-- Conditional on non-emptiness of the first component. -/
theorem cpt_ifNonempty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then [] else p.2) := by
  have hneg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => if x = [] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (constList_polyTime [true])) cpt_ifEmpty
  refine cpt_congr (cpt_comp (cpt_first hneg) cpt_ifEmpty) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp

/-! ### P4: a decision bit as a flag string -/

/-- A decision bit as a flag string: `[true]` for yes, the empty string for no. -/
theorem cpt_bitFlag {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun x : List Bool => x) (fun a => if f a then [true] else []) := by
  have h : ComputableInPolyTime Computability.encodeBool (fun x : List Bool => x)
      (fun b : Bool => if b then [true] else []) := by
    refine filterMap_polyTime _ _ _ (fun b : Bool => if b then some true else none) ?_
    intro b
    cases b <;> simp [Computability.encodeBool]
  exact cpt_comp hf h

/-! ### P6: pairing on any source type -/

/-! ### P2: splitting a self-delimiting string

The string after the first `false` is rewritten with two bits per symbol, a mark and the symbol.
One step of a length-preserving transducer marks the first unmarked symbol; it is iterated once
per leading `true`. A last transducer turns marked symbols into the first component and
unmarked ones into the second. -/

/-- Marked symbols, two bits each. -/
private def encT (u : List Bool) : List Bool := u.flatMap (fun b => [true, b])

/-- Unmarked symbols, two bits each. -/
private def encF (v : List Bool) : List Bool := v.flatMap (fun b => [false, b])

/-- Transducer for the leading `true`s. -/
private def twD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)

private theorem twD_run (l : List Bool) :
    fstRun twD (fun _ => none) false l = [] ∧
      fstRun twD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, twD, ih.1, ih.2]

/-- Transducer for the part after the first `false`, written unmarked. -/
private def e0D : Bool → Bool → Bool × Option Bool × Option Bool
  | false, true => (false, none, none)
  | false, false => (true, none, none)
  | true, b => (true, some false, some b)

private theorem e0D_run_true (l : List Bool) :
    fstRun2 e0D (fun _ => none) true l = encF l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun2, e0D, encF, ih]

private theorem e0D_run_false (l : List Bool) :
    fstRun2 e0D (fun _ => none) false l = encF (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, e0D, ih, e0D_run_true]

/-- Transducer marking the first unmarked symbol. State: (done, reading the symbol). -/
private def mkD : Bool × Bool → Bool → (Bool × Bool) × Option Bool
  | (d, false), t => ((d || !t, true), some (t || !d))
  | (d, true), b => ((d, false), some b)

/-- One marking step. -/
private def mk (l : List Bool) : List Bool := fstRun mkD (fun _ => none) (false, false) l

private theorem mkD_length (q : Bool × Bool) (l : List Bool) :
    (fstRun mkD (fun _ => none) q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => obtain ⟨d, ph⟩ := q; cases ph <;> simp [fstRun, mkD, ih]

private theorem mkD_done (v : List Bool) :
    fstRun mkD (fun _ => none) (true, false) (encF v) = encF v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, mkD, encF] at ih ⊢; exact ih

private theorem mkD_marked (u r : List Bool) :
    fstRun mkD (fun _ => none) (false, false) (encT u ++ r) =
      encT u ++ fstRun mkD (fun _ => none) (false, false) r := by
  induction u with
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_32
  | nil => rfl
  | cons b u ih => simp [fstRun, mkD, encT] at ih ⊢; exact ih

private theorem wm__gh_jkivilin_2cb50f54_32 : True := trivial

private theorem mk_nil (u : List Bool) : mk (encT u ++ encF []) = encT u ++ encF [] := by
  unfold mk; rw [mkD_marked]; rfl

private theorem mk_cons (u : List Bool) (b : Bool) (v : List Bool) :
    mk (encT u ++ encF (b :: v)) = encT (u ++ [b]) ++ encF v := by
  unfold mk
  rw [mkD_marked]
  have h : fstRun mkD (fun _ => none) (false, false) (encF (b :: v)) =
      true :: b :: encF v := by
    have h' := mkD_done v
    simp [fstRun, mkD, encF] at h' ⊢
    exact h'
  rw [h]
  simp [encT]

private theorem mk_iter (k : ℕ) : ∀ u t : List Bool,
    mk^[k] (encT u ++ encF t) = encT (u ++ t.take k) ++ encF (t.drop k) := by
  induction k with
  | zero => intro u t; simp
  | succ k ih =>
    intro u t
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => rw [mk_nil, ih]; simp
    | cons b t => rw [mk_cons, ih]; simp

/-- Transducer reading marks: marked symbols are tagged left, unmarked ones right. -/
private def dcD : Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none, t => (some t, none)
  | some t, b => (none, some (if t then Sum.inl b else Sum.inr b))

private theorem dcD_F (v : List Bool) :
    fstRun dcD (fun _ => none) none (encF v) = v.map Sum.inr := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, dcD, encF] at ih ⊢; exact ih

private theorem dcD_T (u r : List Bool) :
    fstRun dcD (fun _ => none) none (encT u ++ r) =
      u.map Sum.inl ++ fstRun dcD (fun _ => none) none r := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun, dcD, encT] at ih ⊢; exact ih

/-- Reading a raw tagged list as a pair. -/
private def rawDec (l : List (Bool ⊕ Bool)) : List Bool × List Bool :=
  (l.filterMap Sum.getLeft?, l.filterMap Sum.getRight?)

private theorem rawDec_tagged (u v : List Bool) :
    rawDec (u.map Sum.inl ++ v.map Sum.inr) = (u, v) := by
  have h1 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  have h2 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h3 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h4 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  simp only [rawDec, List.filterMap_append, h1, h2, h3, h4, List.append_nil, List.nil_append]

/-- Splitting a self-delimiting string (total on all strings). -/
theorem cpt_unpairB :
    ComputableInPolyTime (fun x : List Bool => x) encodePair unpairB := by
  have hTw : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.takeWhile id) :=
    fst_polyTime _ _ _ twD (fun _ => none) true (fun s => (twD_run s).2.symm)
  have hE0 : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => encF (s.dropWhile id).tail) :=
    fst2_polyTime _ _ _ e0D (fun _ => none) false (fun s => (e0D_run_false s).symm)
  have hMk : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) mk :=
    fst_polyTime _ _ _ mkD (fun _ => none) (false, false) (fun _ => rfl)
  obtain ⟨cMk⟩ := hMk
  have hIt := Iter.iter_polyTime mk cMk 0 (fun y => by simp [mk, mkD_length])
  have hDc : ComputableInPolyTime (fun x : List Bool => x) (fun l : List (Bool ⊕ Bool) => l)
      (fun l : List Bool => fstRun dcD (fun _ => none) none l) :=
    fst_polyTime _ _ _ dcD (fun _ => none) none (fun _ => rfl)
  have hRaw : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) encodePair rawDec := by
    refine twoPass_polyTime _ _ _
      (fun s : Bool ⊕ Bool => (Sum.getLeft? s).map Sum.inl)
      (fun s : Bool ⊕ Bool => (Sum.getRight? s).map Sum.inr) ?_
    intro l
    simp only [rawDec, encodePair, List.map_filterMap]
  refine cpt_congr (cpt_comp (cpt_comp (cpt_comp (cpt_pair hE0 hTw) hIt) hDc) hRaw) ?_
  intro s
  have h := mk_iter (s.takeWhile id).length [] (s.dropWhile id).tail
  have e : encT [] ++ encF (s.dropWhile id).tail = encF (s.dropWhile id).tail := rfl
  rw [e] at h
  simp only [h, List.nil_append]
  rw [dcD_T, dcD_F, rawDec_tagged]
  rfl

/-! ### P5: bounded iteration on a packed string -/

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Machines.Mul =====
section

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

namespace PEqualNP.Library.Machines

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

/-- Configurations of the machine. -/
abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)

/-- One step of the machine on an optional configuration. -/
abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)

/-! ### Single steps -/

/-! ### Loops -/

/-- A stack of `n` copies of `true`. -/
abbrev rep (n : ℕ) : List Bool := List.replicate n true

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Universal.PrimsCPT =====
section

/-!
# The string primitives are polynomial-time computable

Helper module (proofs only, no statement may use it).

Each primitive of `Strings.lean` is shown to be `ComputableInPolyTime` on plain bit strings,
either as a finite-state transducer or by combinators from the toolbox of `Prims.lean` and
`Machines/Pairing.lean`.
-/
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_33

namespace PEqualNP.Library.Universal

open PEqualNP.Library PEqualNP.Library.Machines

private theorem wm__gh_jkivilin_2cb50f54_33 : True := trivial

private theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

/-! ### Transducers with one output per step -/

private def dnD : Bool → Bool → Bool × Option Bool
  | false, true => (false, none)
  | false, false => (true, none)
  | true, b => (true, some b)

private theorem dnD_true (l : List Bool) : fstRun dnD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, dnD, ih]

private theorem dnD_false (l : List Bool) :
    fstRun dnD (fun _ => none) false l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, dnD, ih, dnD_true]

/-- Dropping through the first `false`. -/
theorem cpt_dropN :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropN :=
  fst_polyTime _ _ _ dnD (fun _ => none) false (fun s => (dnD_false s).symm)

/-! ### Transducers with two outputs per step -/

/-! ### Combinators -/

/-- A constant string. -/
theorem cpt_const (l : List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun _ : List Bool => l) :=
  constList_polyTime l

/-- The first component of a self-delimiting pair. -/
theorem cpt_unpairB1 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).1) :=
  cptc (cpt_comp cpt_unpairB cpt_fst) (fun _ => rfl)

/-- The second component of a self-delimiting pair. -/
theorem cpt_unpairB2 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).2) :=
  cptc (cpt_comp cpt_unpairB cpt_snd) (fun _ => rfl)

/-- Concatenation of two functions of a common argument. -/
theorem cpt_app2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => u s ++ v s) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_append) (fun _ => rfl)

/-- Self-delimiting pair of two functions of a common argument. -/
theorem cpt_pairB2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_pairB) (fun _ => rfl)

/-- Select, with the flag and the two branches computed from a common argument. -/
theorem cpt_sel {f a b : List Bool → List Bool}
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (ha : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) a)
    (hb : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) b) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => sel (f s) (a s) (b s)) := by
  have h1 := cpt_comp (cpt_pair hf ha) cpt_ifEmpty
  have h2 := cpt_comp (cpt_pair hf hb) cpt_ifNonempty
  refine cptc (cpt_app2 h1 h2) ?_
  intro s
  by_cases h : f s = [] <;> simp [sel, h]

/-- Iterating a length-non-increasing function a number of times given by a second function. -/
theorem cpt_iterLen {g cnt arg : List Bool → List Bool}
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (hgl : ∀ s, (g s).length ≤ s.length)
    (hcnt : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) cnt)
    (harg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) arg) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c 0 (fun y => by simpa using hgl y)
  exact cptc (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.L007 =====
section

end

-- ===== PEqualNP.Library.L008 =====
section

end

-- ===== PEqualNP.Library.Machines.LenLE =====
section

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

namespace PEqualNP.Library.Machines.LenCmp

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

/-- Configurations of the machine. -/
abbrev LCfg : Type := TM2.Cfg LΓ LL (Bool × Bool)

/-- The step function on optional configurations. -/
abbrev lenStep : Option LCfg → Option LCfg := flip bind (TM2.step lenProg)

end PEqualNP.Library.Machines.LenCmp

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpB.RowCode =====
section

/-!
# Rows as strings, and one evaluation step as a finite-state transducer

Helper for "MCSP is in NP". A row (`List Cell × Arg`, see `Columns`) together with a table entry
is written as a string over the alphabet `Sym`; a state is the concatenation of its rows.

* `encArg`, `encCell`, `encRow`, `encState`: the encoders.
* `δstep`, `finStep`, `StepQ.start`: a transducer whose run on an encoded state is the encoded
  state after one `rowStep` on every row (`step_encState`, `step_iterate_encState`), and which
  never lengthens any string (`step_length_le`).
* `δout`, `finOut`, `OutQ.init`: a transducer that writes one flag per row: whether the row has
  no cell left and its entry is absent or equal to what the output operand reads
  (`out_encState_gen`, `out_encState`).
* `out_step_initRow`: the two together on the rows of a circuit.
-/

namespace PEqualNP.MetaComplexity.LgpB
open PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.Library.Machines

/-! ## The alphabet and the encoders -/

/-- The symbols. `A`, `O`, `N` start a cell (AND, OR, NOT), its operands follow. `R` starts a
reference operand, followed by its countdown in ticks `t`. `V0`, `V1` are delivered operands.
`Z` starts the output operand of the row. `E0`, `E1`, `En` hold the table entry of the row
(`false`, `true`, absent) and end the row. -/
inductive Sym where
  | A | O | N | R | t | V0 | V1 | Z | E0 | E1 | En
  deriving DecidableEq

instance : Fintype Sym :=
  Fintype.ofList [Sym.A, Sym.O, Sym.N, Sym.R, Sym.t, Sym.V0, Sym.V1, Sym.Z, Sym.E0, Sym.E1,
    Sym.En] (fun x => by cases x <;> simp)

/-- A row with its table entry. -/
abbrev Row : Type := (List Cell × Arg) × Option Bool

/-! ## The step transducer -/

/-- How the value of the cell being removed is accumulated. -/
inductive Mode where
  | and | or | fresh | done
  deriving DecidableEq

instance : Fintype Mode :=
  Fintype.ofList [Mode.and, Mode.or, Mode.fresh, Mode.done] (fun x => by cases x <;> simp)

/-- The states of the step transducer: at the start of a row; copying a row that has no cell;
removing the first cell; copying the rest of the row while delivering the value `v`, with
`pend` set when a reference symbol has been read and not yet written. -/
inductive StepQ where
  | start
  | pass
  | eat (p : Mode × Bool)
  | copy (v : Bool) (pend : Bool)
  deriving DecidableEq, Fintype

/-! ### Removing the first cell -/
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_34

/-! ### Copying the rest of the row -/

/-! ### A row with no cell -/

/-! ### A whole row, and a list of rows -/

/-! ### A step never lengthens a string -/

/-! ## The output transducer -/

/-- The states of the output transducer: at the start of a row; after `Z`; after the output
operand, holding what it reads; in a row that is not of the form `Z`, operand, entry. -/
inductive OutQ where
  | init
  | z
  | got (b : Bool)
  | bad
  deriving DecidableEq, Fintype

/-! ## Both together on the rows of a circuit -/

end PEqualNP.MetaComplexity.LgpB

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpB.Codec =====
section

/-!
# Helper module (proofs only): symbol strings written in bits

Helper for "MCSP is in NP". A string over the alphabet `Sym` is written in bits, four bits per
symbol (`enc4`), and read back by a finite-state transducer (`dec4`). Both directions are
polynomial-time computable, so a finite-state transducer on symbol strings lifts to a
polynomial-time function on bit strings, and so does its bounded iteration.

* `symBits`, `enc4`, `dec4`, `dec4_enc4`, `length_enc4`, `length_dec4_le`, `enc4_injective`.
* `cpt_dec4`, `cpt_enc4`: the two polynomial-time lemmas.
* `cpt_fstRun2`, `cpt_fstRun`, `cpt_fstRun2_comp`, `cpt_fstRun_comp`: a transducer run is
  polynomial-time computable, for any alphabets.
* `lift_sym_sym`, `lift_sym_bool`, `lift_bool_bool`, `lift_bool_sym`: transducers on bit codes.
* `dec4_iterate`, `iter_sym`: bounded iteration of a symbol transducer that never lengthens.
-/

namespace PEqualNP.MetaComplexity.LgpB.Machines
open PEqualNP.MetaComplexity.Helpers

open PEqualNP.Library PEqualNP.Library.Machines

/-! ## The codec -/

/-- The state of the decoder: the bits of the current group read so far (none, one, two or
three of them). -/
abbrev Pend : Type := Option (Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool))

/-! ## Transducer runs are polynomial-time computable -/

/-- A two-output transducer run, for strings encoded as themselves. -/
theorem cpt_fstRun2 {A B Q : Type} [Fintype A] [Fintype Q]
    (δ : Q → A → Q × Option B × Option B) (fin : Q → Option B) (q₀ : Q) :
    ComputableInPolyTime (fun l : List A => l) (fun l : List B => l) (fstRun2 δ fin q₀) :=
  fst2_polyTime _ _ _ δ fin q₀ (fun _ => rfl)

/-- A one-output transducer run, for strings encoded as themselves. -/
theorem cpt_fstRun {A B Q : Type} [Fintype A] [Fintype Q]
    (δ : Q → A → Q × Option B) (fin : Q → Option B) (q₀ : Q) :
    ComputableInPolyTime (fun l : List A => l) (fun l : List B => l) (fstRun δ fin q₀) :=
  fst_polyTime _ _ _ δ fin q₀ (fun _ => rfl)

/-- A one-output transducer applied to a polynomial-time computable string. -/
theorem cpt_fstRun_comp {α αΓ A B Q : Type} [Fintype A] [Fintype Q] {ea : α → List αΓ}
    {f : α → List A} (hf : ComputableInPolyTime ea (fun l : List A => l) f)
    (δ : Q → A → Q × Option B) (fin : Q → Option B) (q₀ : Q) :
    ComputableInPolyTime ea (fun l : List B => l) (fun a => fstRun δ fin q₀ (f a)) :=
  cpt_comp hf (cpt_fstRun δ fin q₀)

/-! ## The codec is polynomial-time computable -/

/-! ## Transducers on bit codes -/

/-! ## Bounded iteration -/

end PEqualNP.MetaComplexity.LgpB.Machines

end

-- ===== PEqualNP.MetaComplexity.Helpers.Machines.StrEq =====
section

/-!
# A machine that decides whether the two strings of a pair are equal

Helper module (proofs only, no statement may use it). The alphabet `A` is any finite type with
decidable equality; the input is the generic pair over `A ⊕ A`. Four stacks: the input, one
store for each component and the output (one bit). The first loop moves the input onto the two
stores, by tag; this reverses both components, which does not change whether they are equal.
The second loop pops one symbol from each store, and keeps a flag that stays true as long as the
two popped symbols agree (a symbol against an empty store disagrees). When both stores are empty
the flag is written to the output. On an input of length `n` the machine halts after at most
`2 * n + 2` steps.

The stores hold optional symbols, so that a push never needs a default symbol of `A`.
-/

namespace PEqualNP.MetaComplexity.Helpers.Machines

open Turing PEqualNP.Library.Machines

namespace StrEq

/-- Stack alphabets: input, first store, second store, output. -/
@[reducible] def SΓ (A : Type) : Bool × Bool → Type
  | (false, false) => A ⊕ A
  | (false, true) => Option A
  | (true, false) => Option A
  | (true, true) => Bool

/-- Labels: split the input, compare the stores. -/
inductive SL : Type
  | split
  | cmp
  deriving DecidableEq

private theorem wm__gh_jkivilin_2cb50f54_34 : True := trivial

instance : Fintype SL :=
  Fintype.ofList [SL.split, SL.cmp] (fun x => by cases x <;> simp)

/-- Internal state: two symbols in transit and the flag. -/
abbrev Sσ (A : Type) : Type := Option A × Option A × Bool

variable {A : Type}

/-- The program. -/
def eqProg [DecidableEq A] : SL → TM2.Stmt (SΓ A) SL (Sσ A)
  | .split =>
    .pop (false, false)
      (fun _ (o : Option (A ⊕ A)) => (o.bind Sum.getLeft?, o.bind Sum.getRight?, true))
      (.branch (fun s => s.1.isSome)
        (.push (false, true) (fun s => s.1) (.goto fun _ => .split))
        (.branch (fun s => s.2.1.isSome)
          (.push (true, false) (fun s => s.2.1) (.goto fun _ => .split))
          (.goto fun _ => .cmp)))
  | .cmp =>
    .pop (false, true) (fun s (o : Option (Option A)) => (o.join, s.2.1, s.2.2))
      (.pop (true, false) (fun s (o : Option (Option A)) => (s.1, o.join, s.2.2))
        (.branch (fun s => s.1.isSome || s.2.1.isSome)
          (.load (fun s => (none, none, s.2.2 && decide (s.1 = s.2.1))) (.goto fun _ => .cmp))
          (.push (true, true) (fun s => s.2.2) (.load (fun _ => (none, none, false)) .halt))))

/-- Configurations of the machine. -/
abbrev SCfg (A : Type) : Type := TM2.Cfg (SΓ A) SL (Sσ A)

variable [DecidableEq A]

/-- The step function on optional configurations. -/
abbrev eqStep : Option (SCfg A) → Option (SCfg A) := flip bind (TM2.step eqProg)

end StrEq

end PEqualNP.MetaComplexity.Helpers.Machines

end

-- ===== PEqualNP.Library.Machines.AllTrue =====
section

/-!
# A machine that decides whether every bit of a pair of strings is true

Helper module (proofs only, no statement may use it). Two stacks: the input (tagged bits) and the
output (one bit). The single labelled statement pops one input symbol and ANDs its bit into the
internal state; when the input is empty it pushes the accumulated bit onto the output, resets the
internal state and halts. On an input of length `n` it halts after `n + 1` steps.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- Stack alphabets: input (`false`), output (`true`). -/
@[reducible] def AΓ : Bool → Type
  | false => Bool ⊕ Bool
  | true => Bool

/-- Configurations of the machine. -/
abbrev ACfg : Type := TM2.Cfg AΓ Unit (Bool × Bool)

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Machines.Clock =====
section

/-!
# A polynomial clock

Helper module (proofs only, no statement may use it).

For every polynomial `p` with natural coefficients, the function sending a string `x` to
`p (|x|)` copies of `true` is computable in polynomial time, provided every constant function
on strings is. The proof builds powers by repeated multiplication of lengths, monomials by one
more multiplication with a constant string, and sums by concatenation.
-/

namespace PEqualNP.Library.Machines

open PEqualNP.Library

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.L055 =====
section

end

-- ===== PEqualNP.Library.Machines.NormalForm =====
section

/-!
# Helper module (proofs only): the witness length bound inside the verifier

This is a helper module: it holds proofs only, no new notions. Given a polynomial-time decider
`fR` for a set of pairs and a polynomial `p`, the function
`q ↦ decide (q.2.length ≤ p.eval q.1.length) && fR q` is polynomial-time computable.

A machine is only specified on well-formed inputs, so the construction works on raw lists over
`Bool ⊕ Bool`: decode the raw list into a pair, compute each of the two bits from a copy of the
raw list, and answer whether both bits are true. Restricting to well-formed inputs at the end
costs nothing.
-/

namespace PEqualNP.Library.Machines

open PEqualNP.Library

/-- Decoding a raw list over `Bool ⊕ Bool` into a pair of strings. -/
def nfDec (l : List (Bool ⊕ Bool)) : List Bool × List Bool :=
  (l.filterMap Sum.getLeft?, l.filterMap Sum.getRight?)

theorem nfDec_encodePair (q : List Bool × List Bool) : nfDec (encodePair q) = q := by
  obtain ⟨x, w⟩ := q
  have h1 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  have h2 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = [] := by
    intro x; induction x with
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_35
    | nil => rfl
    | cons a l ih => exact ih
  have h3 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h4 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  simp only [nfDec, encodePair, List.filterMap_append, h1, h2, h3, h4, List.append_nil,
    List.nil_append]

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpB.Glue =====
section

/-!
# Helper module (proofs only): decisions on a pair, assembled from string functions

Helper for "MCSP is in NP". Functions of a pair `(x, w)` of bit strings whose value is a bit
string, a symbol string or a bit are combined here: pairing, equality, length comparison,
"all bits true", concatenation, conjunction, transducers, bounded iteration. The last two
lemmas turn a polynomial-time verifier into membership in NP.

The pairing of two functions of the pair goes through a bit string: `packRaw` writes a raw
list over `Bool ⊕ Bool` with two bits per symbol, `unpack` reads the two strings back, so a
function of the pair becomes a function of one bit string, where `cpt_pair` applies.

* `pair_prod`, `pair_eq`, `pair_lenLE`, `pair_allTrue`, `pair_append`, `pair_and`,
  `pair_comp`, `pair_const`: bit-string valued functions of the pair.
* `sym_enc`, `sym_dec`, `sym_dec4_fst`, `sym_dec4_snd`, `sym_eq`, `sym_lenLE`, `sym_append`,
  `sym_iter`, `sym_eq_append_run`: symbol-string valued functions of the pair.
* `np_of_verifier`, `np_of_sym_verifier`: the packaging.
-/

namespace PEqualNP.MetaComplexity.LgpB.Machines
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Machines

open PEqualNP.Library PEqualNP.Library.Machines

/-! ## General helpers -/

/-- A function equal everywhere to a polynomial-time computable one is polynomial-time
computable. -/
theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (hf : ComputableInPolyTime ea eb f) (e : ∀ a, f a = g a) :
    ComputableInPolyTime ea eb g := by
  have h : f = g := funext e
  rw [← h]; exact hf

/-- A one-bit string, seen as a decision. -/
theorem cpt_dec_of_bit {α αΓ : Type} {ea : α → List αΓ} {a : α → Bool}
    (h : ComputableInPolyTime ea (fun x : List Bool => x) (fun p => [a p])) :
    ComputableInPolyTime ea Computability.encodeBool a := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, fun q => c.outputsFun q⟩⟩

/-! ## A raw list over `Bool ⊕ Bool` as a bit string -/

/-- Two bits per symbol: the side, then the bit. -/
def packRaw (l : List (Bool ⊕ Bool)) : List Bool :=
  fstRun2
    (fun (_ : Unit) (s : Bool ⊕ Bool) => ((), some (Sum.isRight s), some (Sum.elim id id s)))
    (fun _ => none) () l

/-- The reader of one side `t`: remember the side bit, then keep the next bit when the side is
`t`. -/
def δun (t : Bool) : Option Bool → Bool → Option Bool × Option Bool
  | none, a => (some a, none)
  | some a, b => (none, if a = t then some b else none)

/-- The two strings of a packed raw list. -/
def unpack (l : List Bool) : List Bool × List Bool :=
  (fstRun (δun false) (fun _ => none) none l, fstRun (δun true) (fun _ => none) none l)

private theorem wm__gh_jkivilin_2cb50f54_35 : True := trivial

theorem unpack_packRaw (l : List (Bool ⊕ Bool)) : unpack (packRaw l) = nfDec l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | inl b =>
      have h1 : unpack (packRaw (Sum.inl b :: l)) =
          (b :: (unpack (packRaw l)).1, (unpack (packRaw l)).2) := rfl
      have h2 : nfDec (Sum.inl b :: l) = (b :: (nfDec l).1, (nfDec l).2) := rfl
      rw [h1, h2, ih]
    | inr b =>
      have h1 : unpack (packRaw (Sum.inr b :: l)) =
          ((unpack (packRaw l)).1, b :: (unpack (packRaw l)).2) := rfl
      have h2 : nfDec (Sum.inr b :: l) = ((nfDec l).1, b :: (nfDec l).2) := rfl
      rw [h1, h2, ih]

theorem unpack_pack (p : List Bool × List Bool) : unpack (packRaw (encodePair p)) = p := by
  rw [unpack_packRaw, nfDec_encodePair]

theorem cpt_pack :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => packRaw (encodePair p)) :=
  fst2_polyTime _ _ _
    (fun (_ : Unit) (s : Bool ⊕ Bool) => ((), some (Sum.isRight s), some (Sum.elim id id s)))
    (fun _ => none) () (fun _ => rfl)

theorem cpt_unpack :
    ComputableInPolyTime (fun x : List Bool => x) encodePair unpack :=
  cpt_pair (cpt_fstRun (δun false) (fun _ => none) none)
    (cpt_fstRun (δun true) (fun _ => none) none)

/-! ## Bit-string valued functions of the pair -/

/-- Pairing two functions of the pair. -/
theorem pair_prod {f g : List Bool × List Bool → List Bool}
    (hf : ComputableInPolyTime encodePair (fun x : List Bool => x) f)
    (hg : ComputableInPolyTime encodePair (fun x : List Bool => x) g) :
    ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (f p, g p)) :=
  cpt_congr
    (cpt_comp cpt_pack (cpt_pair (cpt_comp cpt_unpack hf) (cpt_comp cpt_unpack hg)))
    (fun p => by simp only [unpack_pack])

/-! ## Symbol-string valued functions of the pair -/

/-! ## Packaging -/

end PEqualNP.MetaComplexity.LgpB.Machines

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpB.Lookup =====
section

/-!
# Helper module (proofs only): reading the bit of a string at a binary index

The index is written in binary, least significant bit first. Reading position `2 * a + b` of a
string is reading position `a` of the string of its entries at the positions of parity `b`. So
the index bits are consumed from the head, the string is halved each time, and at the end the
head of what is left is read.

The state of the iteration is one bit string: the packed raw list of the pair
(remaining index, current string), index first. One round is a finite-state transducer pass.

* `half`, `getD_half`: the pure fact.
* `stepP`, `stepP_iter`: one round on pairs, and the invariant.
* `δstep`, `stepT`, `stepT_encodePair`: one round as a transducer.
* `unpk`, `unpk_packRaw`: reading a packed raw list back.
* `cpt_lookup`: the lookup is polynomial-time computable.
-/

namespace PEqualNP.MetaComplexity.LgpB.Machines
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Machines

open PEqualNP.Library PEqualNP.Library.Machines

/-! ## The pure fact -/

/-- The value of an index written in binary, least significant bit first. -/
def idxVal (i : List Bool) : ℕ :=
  List.foldr (fun (b : Bool) (a : ℕ) => 2 * a + (if b = true then 1 else 0)) 0 i

/-- The entries of a string at the even positions (`half false`) or at the odd positions
(`half true`). -/
def half : Bool → List Bool → List Bool
  | _, [] => []
  | false, c :: l => c :: half true l
  | true, _ :: l => half false l

/-- Position `2 * a + b` of a string is position `a` of its half of parity `b`. -/
theorem getD_half (l : List Bool) : ∀ (b : Bool) (a : ℕ),
    l.getD (2 * a + (if b = true then 1 else 0)) false = (half b l).getD a false := by
  induction l with
  | nil => intro b a; cases b <;> simp [half]
  | cons c l ih =>
    intro b a
    cases b with
    | true =>
      have e : 2 * a + (if true = true then 1 else 0) = 2 * a + 1 := by simp
      have h : half true (c :: l) = half false l := rfl
      rw [e, h, List.getD_cons_succ]
      simpa using ih false a
    | false =>
      have h : half false (c :: l) = c :: half true l := rfl
      rw [h]
      cases a with
      | zero => rfl
      | succ a =>
        have e : 2 * (a + 1) + (if false = true then 1 else 0) = (2 * a + 1) + 1 := by
          simp; omega
        rw [e, List.getD_cons_succ, List.getD_cons_succ]
        simpa using ih true a

/-- One round on pairs (remaining index, current string). -/
def stepP : List Bool × List Bool → List Bool × List Bool
  | ([], l) => ([], l)
  | (b :: i, l) => (i, half b l)

/-- After as many rounds as there are index bits, no index bit is left and the head of the
string is the bit looked up. -/
theorem stepP_iter (i : List Bool) : ∀ l : List Bool, ∃ l' : List Bool,
    stepP^[i.length] (i, l) = ([], l') ∧ l'.getD 0 false = l.getD (idxVal i) false := by
  induction i with
  | nil => intro l; exact ⟨l, rfl, rfl⟩
  | cons b i ih =>
    intro l
    obtain ⟨l', h1, h2⟩ := ih (half b l)
    refine ⟨l', ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply]; exact h1
    · rw [h2]; exact (getD_half l b (idxVal i)).symm

/-! ## One round as a transducer -/

/-- The round: the state is `none` before anything is decided, and `some k` once the first
index bit is read, where `k` tells whether the next string symbol is skipped. -/
def δstep : Option Bool → Bool ⊕ Bool → Option Bool × Option (Bool ⊕ Bool)
  | none, Sum.inl b => (some b, none)
  | none, Sum.inr c => (none, some (Sum.inr c))
  | some k, Sum.inl c => (some k, some (Sum.inl c))
  | some k, Sum.inr c => (some (!k), if k = true then none else some (Sum.inr c))

/-- One round on raw lists. -/
def stepT (y : List (Bool ⊕ Bool)) : List (Bool ⊕ Bool) := fstRun δstep (fun _ => none) none y

theorem stepRun_none_str (l : List Bool) :
    fstRun δstep (fun _ => none) none (l.map Sum.inr) = l.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [fstRun, δstep, ih]

theorem stepRun_some_str (l : List Bool) : ∀ k : Bool,
    fstRun δstep (fun _ => none) (some k) (l.map Sum.inr) = (half k l).map Sum.inr := by
  induction l with
  | nil => intro k; cases k <;> rfl
  | cons c l ih => intro k; cases k <;> simp [fstRun, δstep, half, ih]

theorem stepRun_some_idx (k : Bool) (i l : List Bool) :
    fstRun δstep (fun _ => none) (some k) (i.map Sum.inl ++ l.map Sum.inr) =
      i.map Sum.inl ++ (half k l).map Sum.inr := by
  induction i with
  | nil => simpa using stepRun_some_str l k
  | cons b i ih => simp [fstRun, δstep, ih]

theorem stepT_encodePair (p : List Bool × List Bool) :
    stepT (encodePair p) = encodePair (stepP p) := by
  obtain ⟨i, l⟩ := p
  cases i with
  | nil => exact stepRun_none_str l
  | cons b i => exact stepRun_some_idx b i l

-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_36
private theorem wm__gh_jkivilin_2cb50f54_36 : True := trivial

theorem length_fstRun_le {A B Q : Type} (δ : Q → A → Q × Option B) (q : Q) (l : List A) :
    (fstRun δ (fun _ => none) q l).length ≤ l.length := by
  induction l generalizing q with
  | nil => simp [fstRun]
  | cons a l ih =>
    have h := ih (δ q a).1
    simp only [fstRun, List.length_append, List.length_cons]
    cases (δ q a).2 <;> simp <;> omega

/-! ## Packed raw lists read back -/

/-- The reader: remember the side bit, then write the symbol. -/
def δunpk : Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none, a => (some a, none)
  | some a, b => (none, some (if a = true then Sum.inr b else Sum.inl b))

/-- A bit string read as a raw list, two bits per symbol. -/
def unpk (w : List Bool) : List (Bool ⊕ Bool) := fstRun δunpk (fun _ => none) none w

theorem unpk_packRaw (l : List (Bool ⊕ Bool)) : unpk (packRaw l) = l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h : unpk (packRaw (s :: l)) = s :: unpk (packRaw l) := by cases s <;> rfl
    rw [h, ih]

theorem length_packRaw (l : List (Bool ⊕ Bool)) : (packRaw l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h : packRaw (s :: l) = Sum.isRight s :: Sum.elim id id s :: packRaw l := rfl
    rw [h]
    simp only [List.length_cons, ih]
    omega

theorem length_unpkRun_le (q : Option Bool) (w : List Bool) :
    2 * (fstRun δunpk (fun _ => none) q w).length ≤ w.length + (if q.isSome then 1 else 0) := by
  induction w generalizing q with
  | nil => simp [fstRun]
  | cons x w ih =>
    rcases q with _ | a
    · have h := ih (some x)
      simp only [fstRun, δunpk, Option.toList_none, List.nil_append, List.length_cons,
        Option.isSome_some, Option.isSome_none] at h ⊢
      simp at h ⊢
      omega
    · have h := ih none
      simp only [fstRun, δunpk, Option.toList_some, List.singleton_append, List.length_cons,
        Option.isSome_some, Option.isSome_none] at h ⊢
      simp at h ⊢
      omega

theorem length_unpk_le (w : List Bool) : 2 * (unpk w).length ≤ w.length := by
  simpa [unpk] using length_unpkRun_le none w

/-! ## The round on bit strings -/

/-- One round on packed bit strings. -/
def lookStep (w : List Bool) : List Bool := packRaw (stepT (unpk w))

theorem length_lookStep_le (w : List Bool) : (lookStep w).length ≤ w.length := by
  have h1 := length_fstRun_le δstep none (unpk w)
  have h2 := length_unpk_le w
  have h3 : (lookStep w).length = 2 * (stepT (unpk w)).length := length_packRaw _
  have h4 : (stepT (unpk w)).length ≤ (unpk w).length := h1
  omega

theorem cpt_packRaw :
    ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) (fun x : List Bool => x) packRaw :=
  cpt_fstRun2 _ _ _

theorem cpt_unpk :
    ComputableInPolyTime (fun x : List Bool => x) (fun l : List (Bool ⊕ Bool) => l) unpk :=
  cpt_fstRun δunpk (fun _ => none) none

theorem cpt_lookStep :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) lookStep :=
  cpt_congr (cpt_comp (cpt_fstRun_comp cpt_unpk δstep (fun _ => none) none) cpt_packRaw)
    (fun _ => rfl)

theorem lookStep_iter (k : ℕ) : ∀ p : List Bool × List Bool,
    lookStep^[k] (packRaw (encodePair p)) = packRaw (encodePair (stepP^[k] p)) := by
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    simp only [lookStep, unpk_packRaw, stepT_encodePair]

/-! ## The read-out -/

/-- The read-out: write the bit of the first string symbol; the state tells whether it is
written. -/
def δread : Bool → Bool ⊕ Bool → Bool × Option Bool
  | false, Sum.inr c => (true, some c)
  | false, Sum.inl _ => (false, none)
  | true, _ => (true, none)

/-- At the end, write `false` when nothing was written. -/
def finRead : Bool → Option Bool
  | false => some false
  | true => none

theorem readRun_true (y : List (Bool ⊕ Bool)) : fstRun δread finRead true y = [] := by
  induction y with
  | nil => rfl
  | cons s y ih => simp [fstRun, δread, ih]

theorem readRun_str (l : List Bool) :
    fstRun δread finRead false (l.map Sum.inr) = [l.getD 0 false] := by
  cases l with
  | nil => rfl
  | cons c l => simp [fstRun, δread, readRun_true]

/-! ## The lookup -/

/-- The bit of a string at an index written in binary, least significant bit first (false when
out of range), is polynomial-time computable. -/
theorem cpt_lookup :
    ComputableInPolyTime encodePair Computability.encodeBool
      (fun p : List Bool × List Bool => p.1.getD
        (List.foldr (fun (b : Bool) (a : ℕ) => 2 * a + (if b = true then 1 else 0)) 0 p.2)
        false) := by
  obtain ⟨c⟩ := cpt_lookStep
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => lookStep^[p.2.length] p.1) :=
    Iter.iter_polyTime lookStep c 0 (fun y => by simpa using length_lookStep_le y)
  have h0 := pair_prod (cpt_comp cpt_swap cpt_pack) cpt_snd
  have h1 := cpt_comp h0 hI
  have h2 := cpt_fstRun_comp (cpt_comp h1 cpt_unpk) δread finRead false
  refine cpt_dec_of_bit (cpt_congr h2 (fun p => ?_))
  obtain ⟨l, i⟩ := p
  obtain ⟨l', e1, e2⟩ := stepP_iter i l
  show fstRun δread finRead false
    (unpk (lookStep^[i.length] (packRaw (encodePair (i, l))))) = _
  rw [lookStep_iter, e1, unpk_packRaw]
  show fstRun δread finRead false (l'.map Sum.inr) = _
  rw [readRun_str, e2]
  rfl

end PEqualNP.MetaComplexity.LgpB.Machines

end

-- ===== PEqualNP.MetaComplexity.Helpers.LgpB.LgpInP =====
section

/-!
# Helper module (proofs only): if P = NP then the last-gate problem is in P

Inside the promise, `C` on `n` inputs is not minimal exactly when some fan-in-two circuit `D`
with fewer gates computes the same function on `n` inputs. That is a statement with an
existential block (the code of `D`) over a universal block (the inputs of length `n`, and `n`
is written in unary in the instance). Under P = NP both blocks collapse.

* `lgpDec`, `lgpVal`: decoding a string as an instance `(n, C)` and the value of the decoded
  circuit on a string of length `n` (`false` on every other string).
* `EvalPoly`: `lgpVal` is polynomial-time computable on pairs; it follows from `ValidPoly`
  (recognising codes of fan-in-two circuits, one finite automaton, `validPoly`) and
  `EvalValidPoly` (evaluating a valid code: one pass per gate with the binary-index lookup of
  `Machines/Lookup.lean`, iterated, `evalValidPoly`).
* `GcountPoly`: counting the gates of a code in unary, by one finite-state transducer.
* `lgpInP_of`: P = NP, `EvalPoly` and `GcountPoly` give `LgpInP`; `l109` assembles it.
-/

namespace PEqualNP.MetaComplexity.LgpB.LgpInP
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Machines

open PEqualNP.CircuitLowerBounds PEqualNP.Library PEqualNP.Library.Machines
  PEqualNP.Library.Universal PEqualNP.MetaComplexity

local notation "CPT" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

local notation "CPTB" =>
  ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool

theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

/-! ## Decoding and evaluation -/

/-! ## The machine facts -/

/-! ## Boolean combinators -/

theorem ne_true_run (l : List Bool) :
    fstRun (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool))) (fun q => some q) true l =
      [true] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, ih]

/-- From a flag string to a decision bit. -/
theorem cpt_ne : CPTB (fun l : List Bool => !l.isEmpty) :=
  fst_polyTime _ _ _ (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool)))
    (fun q => some q) false (fun l => by
      cases l with
      | nil => rfl
      | cons b l => simp [fstRun, ne_true_run, Computability.encodeBool])

/-- The flag string of a bit. -/
def flag (b : Bool) : List Bool := if b then [true] else []

/-- Any Boolean operation of two polynomial-time bits. -/
theorem cptb_op (op : Bool → Bool → Bool) {f g : List Bool → Bool} (hf : CPTB f) (hg : CPTB g) :
    CPTB (fun s => op (f s) (g s)) := by
  have F := cpt_bitFlag hf
  have G := cpt_bitFlag hg
  have h := cpt_sel F (cpt_sel G (cpt_const (flag (op false false)))
      (cpt_const (flag (op false true))))
    (cpt_sel G (cpt_const (flag (op true false))) (cpt_const (flag (op true true))))
  refine cptc (cpt_comp h cpt_ne) ?_
  intro s
  cases f s <;> cases g s <;> cases op false false <;> cases op false true <;>
    cases op true false <;> cases op true true <;> simp [sel, flag]

/-- If-then-else of polynomial-time bits. -/
theorem cptb_ite {c a b : List Bool → Bool} (hc : CPTB c) (ha : CPTB a) (hb : CPTB b) :
    CPTB (fun s => if c s then a s else b s) := by
  have h := cpt_sel (cpt_bitFlag hc) (cpt_bitFlag hb) (cpt_bitFlag ha)
  refine cptc (cpt_comp h cpt_ne) ?_
  intro s
  cases c s <;> cases a s <;> cases b s <;> simp [sel]

/-- A bit of a pair, computed from the packed pair. -/
theorem cpt_of_packed {f : List Bool × List Bool → Bool}
    (h : CPTB (fun s => f (unpairB s))) :
    ComputableInPolyTime encodePair Computability.encodeBool f :=
  cptc (cpt_comp cpt_pairB h) (fun q => by simp [unpairB_pairB])

/-- A bit of a pair of two polynomial-time strings. -/
theorem cpt_app {f : List Bool × List Bool → Bool}
    (h : ComputableInPolyTime encodePair Computability.encodeBool f)
    {u v : List Bool → List Bool} (hu : CPT u) (hv : CPT v) :
    CPTB (fun s => f (u s, v s)) :=
  cpt_comp (cpt_pair hu hv) h

/-! ## The inner block: disagreement -/

/-! ## The outer block -/

/-! ## Counting gates: one finite-state transducer -/

/-- States of the gate counter: unary prefix, start of a gate entry, the operation bits, the
operand list, inside a number (two states), done. -/
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_37
inductive GS : Type
  | U | G | O0 | O1F | O1T | O2 | IL | NA | NB | D
  deriving DecidableEq

private theorem wm__gh_jkivilin_2cb50f54_37 : True := trivial

instance : Fintype GS :=
  Fintype.ofList [GS.U, GS.G, GS.O0, GS.O1F, GS.O1T, GS.O2, GS.IL, GS.NA, GS.NB, GS.D]
    (fun x => by cases x <;> simp)

/-! ## Evaluation from the two machine facts -/

/-! ## Lengths of codes -/

/-! ## The main argument -/

end PEqualNP.MetaComplexity.LgpB.LgpInP

namespace PEqualNP.MetaComplexity.LgpB.LgpInP
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Machines

open PEqualNP.CircuitLowerBounds PEqualNP.Library PEqualNP.Library.Machines
  PEqualNP.MetaComplexity

/-! ## Recognising codes of fan-in-two circuits: one finite automaton -/

/-- Inside a number: nothing read yet, last bit `true`, last bit `false`. -/
inductive NSt : Type
  | e | t | f
  deriving DecidableEq

instance : Fintype NSt :=
  Fintype.ofList [NSt.e, NSt.t, NSt.f] (fun x => by cases x <;> simp)

/-- Where a number sits: first operand, second operand, output. -/
inductive Ctx : Type
  | i1 | i2 | out
  deriving DecidableEq

instance : Fintype Ctx :=
  Fintype.ofList [Ctx.i1, Ctx.i2, Ctx.out] (fun x => by cases x <;> simp)

/-- States of the recogniser. -/
inductive VS : Type
  | U | G | O0 | O1F | O1T | I0 | I1 | I2 | N (c : Ctx) (st : NSt) | NB (c : Ctx) | Acc | Rej
  deriving DecidableEq

instance : Fintype VS :=
  Fintype.ofList ([VS.U, VS.G, VS.O0, VS.O1F, VS.O1T, VS.I0, VS.I1, VS.I2, VS.Acc, VS.Rej] ++
      ([Ctx.i1, Ctx.i2, Ctx.out].flatMap fun c =>
        [VS.NB c, VS.N c NSt.e, VS.N c NSt.t, VS.N c NSt.f]))
    (fun x => by
      cases x with
      | N c st => cases c <;> cases st <;> simp
      | NB c => cases c <;> simp
      | _ => simp)

/-- The state after a number. -/
def retV : Ctx → VS
  | Ctx.i1 => VS.I1
  | Ctx.i2 => VS.I2
  | Ctx.out => VS.Acc

/-- The state after a bit of a number. -/
def bitSt (b : Bool) : NSt := if b then NSt.t else NSt.f

/-- The transition function. -/
def δv : VS → Bool → VS
  | VS.U, true => VS.U
  | VS.U, false => VS.G
  | VS.G, true => VS.O0
  | VS.G, false => VS.N Ctx.out NSt.e
  | VS.O0, false => VS.O1F
  | VS.O0, true => VS.O1T
  | VS.O1F, _ => VS.I0
  | VS.O1T, false => VS.I0
  | VS.O1T, true => VS.Rej
  | VS.I0, true => VS.N Ctx.i1 NSt.e
  | VS.I0, false => VS.G
  | VS.I1, true => VS.N Ctx.i2 NSt.e
  | VS.I1, false => VS.G
  | VS.I2, true => VS.Rej
  | VS.I2, false => VS.G
  | VS.N c _, true => VS.NB c
  | VS.N _ NSt.f, false => VS.Rej
  | VS.N c NSt.e, false => retV c
  | VS.N c NSt.t, false => retV c
  | VS.NB c, b => VS.N c (bitSt b)
  | VS.Acc, _ => VS.Rej
  | VS.Rej, _ => VS.Rej

/-- The state reached. -/
def runV (q : VS) (r : List Bool) : VS := r.foldl δv q

@[simp] theorem runV_nil (q : VS) : runV q [] = q := rfl

@[simp] theorem runV_cons (q : VS) (b : Bool) (r : List Bool) :
    runV q (b :: r) = runV (δv q b) r := rfl

/-! ### The last bit of a number -/

/-! ### Soundness -/

/-- A gate accepted by the recogniser. -/
def GateOK (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

/-! ### Completeness -/

end PEqualNP.MetaComplexity.LgpB.LgpInP

namespace PEqualNP.MetaComplexity.LgpB.LgpInP
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Machines

open PEqualNP.CircuitLowerBounds PEqualNP.Library PEqualNP.Library.Machines
  PEqualNP.Library.Universal PEqualNP.MetaComplexity

local notation "CPT" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

local notation "CPTB" =>
  ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool

/-! ## Evaluating a valid code: one pass per gate, wire lookup at a binary index -/

/-- States of the gate reader: the marker, the two operation bits, the operand list (before,
between and after the operands), inside the first or second operand (two states each), and
the rest of the string. -/
inductive ES : Type
  | S | O0 | O1 | L0 | A1 | B1 | L1 | A2 | B2 | L2 | Cp
  deriving DecidableEq

instance : Fintype ES :=
  Fintype.ofList [ES.S, ES.O0, ES.O1, ES.L0, ES.A1, ES.B1, ES.L1, ES.A2, ES.B2, ES.L2, ES.Cp]
    (fun x => by cases x <;> simp)

/-- What the gate reader writes: the rest of the string after the first gate, the bits of the
first or second operand, or a flag for: first operation bit, second operation bit, at least one
operand, two operands, the string starts with a gate. -/
inductive Mode : Type
  | rest | in1 | in2 | op0 | op1 | c1 | c2 | mk
  deriving DecidableEq

/-- The next state of the gate reader. -/
def nxt : ES → Bool → ES
  | ES.S, _ => ES.O0
  | ES.O0, _ => ES.O1
  | ES.O1, _ => ES.L0
  | ES.L0, true => ES.A1
  | ES.L0, false => ES.Cp
  | ES.A1, true => ES.B1
  | ES.A1, false => ES.L1
  | ES.B1, _ => ES.A1
  | ES.L1, true => ES.A2
  | ES.L1, false => ES.Cp
  | ES.A2, true => ES.B2
  | ES.A2, false => ES.L2
  | ES.B2, _ => ES.A2
  | ES.L2, _ => ES.Cp
  | ES.Cp, _ => ES.Cp

/-- The output of the gate reader in a mode. -/
def outE : Mode → ES → Bool → Option Bool
  | Mode.rest, ES.Cp, b => some b
  | Mode.in1, ES.B1, b => some b
  | Mode.in2, ES.B2, b => some b
  | Mode.op0, ES.O0, true => some true
  | Mode.op1, ES.O1, true => some true
  | Mode.c1, ES.L0, true => some true
  | Mode.c2, ES.L1, true => some true
  | Mode.mk, ES.S, true => some true
  | _, _, _ => none

/-- The transition function of the gate reader. -/
def δe (m : Mode) (q : ES) (b : Bool) : ES × Option Bool := (nxt q b, outE m q b)

/-- The gate reader. -/
def te (m : Mode) (r : List Bool) : List Bool := fstRun (δe m) (fun _ => none) ES.S r

theorem cpt_te (m : Mode) : CPT (te m) :=
  fst_polyTime _ _ _ (δe m) (fun _ => none) ES.S (fun _ => rfl)

theorem te_cp (m : Mode) (r : List Bool) :
    fstRun (δe m) (fun _ => none) ES.Cp r = if m = Mode.rest then r else [] := by
  induction r with
  | nil => cases m <;> rfl
  | cons b r ih => cases m <;> simp_all [fstRun, δe, nxt, outE]

theorem te_A1 (m : Mode) (L : List Bool) (r : List Bool) :
    fstRun (δe m) (fun _ => none) ES.A1 ((L.flatMap fun b => [true, b]) ++ false :: r) =
      (if m = Mode.in1 then L else []) ++ fstRun (δe m) (fun _ => none) ES.L1 r := by
  induction L with
  | nil => cases m <;> simp [fstRun, δe, nxt, outE]
  | cons b L ih => cases m <;> simp_all [fstRun, δe, nxt, outE]

theorem te_A2 (m : Mode) (L : List Bool) (r : List Bool) :
    fstRun (δe m) (fun _ => none) ES.A2 ((L.flatMap fun b => [true, b]) ++ false :: r) =
      (if m = Mode.in2 then L else []) ++ fstRun (δe m) (fun _ => none) ES.L2 r := by
  induction L with
  | nil => cases m <;> simp [fstRun, δe, nxt, outE]
  | cons b L ih => cases m <;> simp_all [fstRun, δe, nxt, outE]

theorem te_nat1 (m : Mode) (a : ℕ) (r : List Bool) :
    fstRun (δe m) (fun _ => none) ES.A1 (encodeNat a ++ r) =
      (if m = Mode.in1 then Nat.bits a else []) ++ fstRun (δe m) (fun _ => none) ES.L1 r := by
  simpa [encodeNat] using te_A1 m (Nat.bits a) r

theorem te_nat2 (m : Mode) (a : ℕ) (r : List Bool) :
    fstRun (δe m) (fun _ => none) ES.A2 (encodeNat a ++ r) =
      (if m = Mode.in2 then Nat.bits a else []) ++ fstRun (δe m) (fun _ => none) ES.L2 r := by
  simpa [encodeNat] using te_A2 m (Nat.bits a) r

/-- The value of an index written in binary, least significant bit first, as `cpt_lookup`
reads it. -/
def lk (W i : List Bool) : Bool :=
  W.getD (List.foldr (fun (b : Bool) (a : ℕ) => 2 * a + (if b = true then 1 else 0)) 0 i) false

theorem lk_bits (W : List Bool) (k : ℕ) : lk W (Nat.bits k) = W.getD k false := by
  have e : (fun (b : Bool) (a : ℕ) => 2 * a + (if b = true then 1 else 0)) = Nat.bit := by
    funext b a
    cases b <;> simp [Nat.bit] <;> omega
  simp only [lk, e, LgpEncode.foldr_bits]

/-- The flag of a mode as a bit. -/
def fl (m : Mode) (r : List Bool) : Bool := !(te m r).isEmpty

/-- The value of a fan-in-two gate from its flags and the values of its operands. -/
def gval (o0 o1 c1 c2 a1 a2 : Bool) : Bool :=
  if o0 then !(c1 && a1) else if o1 then (c1 && a1) || (c2 && a2) else (!c1 || a1) && (!c2 || a2)

/-- The value of the first gate of `r` on the wires `W`. -/
def vOf (r W : List Bool) : Bool :=
  gval (fl Mode.op0 r) (fl Mode.op1 r) (fl Mode.c1 r) (fl Mode.c2 r) (lk W (te Mode.in1 r))
    (lk W (te Mode.in2 r))

/-- One step of the evaluator on the packed pair (rest of the code, wires): if the rest starts
with a gate, drop the gate and add its value as a new wire; otherwise do nothing. -/
def gstep (y : List Bool) : List Bool :=
  sel (te Mode.mk (unpairB y).1) y
    (pairB (te Mode.rest (unpairB y).1) ((unpairB y).2 ++ [vOf (unpairB y).1 (unpairB y).2]))

theorem vOf_gate (op : GateOp) (ins : List ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hins : ins.length ≤ 2)
    (r W : List Bool) :
    vOf (true :: (encodeGate ⟨op, ins⟩ ++ r)) W = op.eval (ins.map fun i => W.getD i false) := by
  match ins, hins with
  | [], _ =>
    rcases hop with rfl | rfl | rfl <;>
      simp [vOf, gval, fl, te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList,
        te_cp, GateOp.eval]
  | [a], _ =>
    rcases hop with rfl | rfl | rfl <;>
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_38
      simp [vOf, gval, fl, te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList,
        te_cp, te_nat1, lk_bits, GateOp.eval]
  | [a, b], _ =>
    rcases hop with rfl | rfl | rfl <;>
      simp [vOf, gval, fl, te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList,
        te_cp, te_nat1, te_nat2, lk_bits, GateOp.eval]

private theorem wm__gh_jkivilin_2cb50f54_38 : True := trivial

theorem te_gate_mk (g : Gate) (r : List Bool) :
    te Mode.mk (true :: (encodeGate g ++ r)) ≠ [] := by
  simp [te, fstRun, δe, outE]

theorem te_gate_rest (op : GateOp) (ins : List ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hins : ins.length ≤ 2)
    (r : List Bool) :
    te Mode.rest (true :: (encodeGate ⟨op, ins⟩ ++ r)) = r := by
  match ins, hins with
  | [], _ =>
    rcases hop with rfl | rfl | rfl <;>
      simp [te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList, te_cp]
  | [a], _ =>
    rcases hop with rfl | rfl | rfl <;>
      simp [te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList, te_cp, te_nat1]
  | [a, b], _ =>
    rcases hop with rfl | rfl | rfl <;>
      simp [te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList, te_cp, te_nat1,
        te_nat2]

theorem gstep_gate (g : Gate) (hg : GateOK g) (r W : List Bool) :
    gstep (pairB (true :: (encodeGate g ++ r)) W) =
      pairB r (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)]) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hins⟩ := hg
  have hop' : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by simpa using hop
  rw [gstep]
  simp only [unpairB_pairB]
  rw [sel, if_neg (te_gate_mk _ _), te_gate_rest op ins hop' hins, vOf_gate op ins hop' hins]

theorem te_mk_other (q : ES) (hq : q ≠ ES.S) (r : List Bool) :
    fstRun (δe Mode.mk) (fun _ => none) q r = [] := by
  induction r generalizing q with
  | nil => rfl
  | cons b r ih =>
    have h1 : outE Mode.mk q b = none := by cases q <;> cases b <;> simp_all [outE]
    have h2 : nxt q b ≠ ES.S := by cases q <;> cases b <;> simp [nxt]
    simp [fstRun, δe, h1, ih _ h2]

theorem gstep_idle (r W : List Bool) : gstep (pairB (false :: r) W) = pairB (false :: r) W := by
  have : te Mode.mk (false :: r) = [] := by
    simp [te, fstRun, δe, outE, te_mk_other _ (show nxt ES.S false ≠ ES.S by simp [nxt])]
  simp [gstep, unpairB_pairB, sel, this]

theorem gstep_iter_idle (k : ℕ) (r W : List Bool) :
    gstep^[k] (pairB (false :: r) W) = pairB (false :: r) W := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, gstep_idle, ih]

theorem gstep_gates (gs : List Gate) (hgs : ∀ g ∈ gs, GateOK g) (r : List Bool) :
    ∀ W : List Bool,
      gstep^[gs.length] (pairB ((gs.flatMap fun g => true :: encodeGate g) ++ r) W) =
        pairB r (wiresFrom gs W) := by
  induction gs with
  | nil => intro W; rfl
  | cons g gs ih =>
    intro W
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    simp only [List.cons_append, List.append_assoc]
    rw [gstep_gate g (hgs g List.mem_cons_self)]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _

theorem unpairB_len (y : List Bool) :
    2 * (unpairB y).1.length + (unpairB y).2.length ≤ y.length := by
  have h1 := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := y))
  rw [List.length_append] at h1
  have h2 : ((y.dropWhile id).tail).length + 1 ≤ (y.dropWhile id).length ∨
      (y.dropWhile id).tail = [] := by
    cases y.dropWhile id with
    | nil => right; rfl
    | cons a l => left; simp
  simp only [unpairB, List.length_take, List.length_drop]
  rcases h2 with h2 | h2
  · omega
  · rw [h2]; simp

theorem gstep_length (y : List Bool) : (gstep y).length ≤ y.length := by
  unfold gstep sel
  split_ifs with h
  · exact le_rfl
  · have hne : (unpairB y).1 ≠ [] := by
      intro h0
      rw [h0] at h
      exact h rfl
    obtain ⟨b, r', hr⟩ := List.exists_cons_of_ne_nil hne
    have hrest : (te Mode.rest (unpairB y).1).length ≤ r'.length := by
      rw [hr]
      exact PEqualNP.MetaComplexity.LgpB.Machines.length_fstRun_le (δe Mode.rest) _ r'
    have hl := unpairB_len y
    have h1 : (unpairB y).1.length = r'.length + 1 := by rw [hr]; rfl
    rw [pairB_length]
    simp only [List.length_append, List.length_singleton]
    omega

/-- States of the output reader: skip one symbol, then read a number. -/
inductive OS : Type
  | X | A | B | D
  deriving DecidableEq

instance : Fintype OS := Fintype.ofList [OS.X, OS.A, OS.B, OS.D] (fun x => by cases x <;> simp)

/-- The output reader: after one symbol, the bits of a number. -/
def δo : OS → Bool → OS × Option Bool
  | OS.X, _ => (OS.A, none)
  | OS.A, true => (OS.B, none)
  | OS.A, false => (OS.D, none)
  | OS.B, b => (OS.A, some b)
  | OS.D, _ => (OS.D, none)

/-- The output reader. -/
def tout (r : List Bool) : List Bool := fstRun δo (fun _ => none) OS.X r

theorem tout_done (r : List Bool) : fstRun δo (fun _ => none) OS.D r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [fstRun, δo] using ih

theorem tout_A (L : List Bool) :
    fstRun δo (fun _ => none) OS.A ((L.flatMap fun b => [true, b]) ++ [false]) = L := by
  induction L with
  | nil => simp [fstRun, δo, tout_done]
  | cons b L ih => simpa [fstRun, δo] using ih

theorem tout_nat (k : ℕ) : tout (false :: encodeNat k) = Nat.bits k := by
  simp only [tout, fstRun, δo, Option.toList_none, List.nil_append, encodeNat]
  exact tout_A (Nat.bits k)

theorem cpt_tout : CPT tout := fst_polyTime _ _ _ δo (fun _ => none) OS.X (fun _ => rfl)

/-- The state of the evaluator after all its steps, on a packed pair (code, input). -/
def stF (y : List Bool) : List Bool :=
  gstep^[(unpairB y).1.length] (pairB (dropN (unpairB y).1) (unpairB y).2)

/-- The evaluator on a pair (code, input). -/
def evq (q : List Bool × List Bool) : Bool :=
  lk (unpairB (gstep^[q.1.length] (pairB (dropN q.1) q.2))).2
    (tout (unpairB (gstep^[q.1.length] (pairB (dropN q.1) q.2))).1)

theorem evq_encode (n : ℕ) (C : Circuit) (hC : FanInTwo C) (x : List Bool) :
    evq (encodeLgp (n, C), x) = C.eval x := by
  have hd : dropN (encodeLgp (n, C)) =
      (C.gates.flatMap fun g => true :: encodeGate g) ++ false :: encodeNat C.output := by
    have := dropN_un n (encodeList encodeGate C.gates ++ encodeNat C.output)
    simpa [un, encodeLgp, encodeList] using this
  have hlen : C.gates.length ≤ (encodeLgp (n, C)).length := by
    have := LgpEncode.encodeLgp_length_ge n C
    simp only [Circuit.size] at this
    omega
  obtain ⟨d, hdl⟩ := Nat.exists_eq_add_of_le hlen
  have hst : gstep^[(encodeLgp (n, C)).length] (pairB (dropN (encodeLgp (n, C))) x) =
      pairB (false :: encodeNat C.output) (wiresFrom C.gates x) := by
    rw [hdl, add_comm, Function.iterate_add_apply, hd, gstep_gates C.gates hC, gstep_iter_idle]
  simp only [evq, hst, unpairB_pairB, tout_nat, lk_bits]
  rfl

theorem cpt_evq : ComputableInPolyTime encodePair Computability.encodeBool evq := by
  apply cpt_of_packed
  have hstep : CPT gstep := by
    have hvb : CPTB (fun y => vOf (unpairB y).1 (unpairB y).2) := by
      have hf : ∀ m : Mode, CPTB (fun y => fl m (unpairB y).1) := fun m =>
        cptc (cpt_comp (cpt_comp cpt_unpairB1 (cpt_te m)) cpt_ne) (fun _ => rfl)
      have ha1 : CPTB (fun y => lk (unpairB y).2 (te Mode.in1 (unpairB y).1)) :=
        cpt_app (u := fun y => (unpairB y).2) (v := fun y => te Mode.in1 (unpairB y).1)
          (cptc PEqualNP.MetaComplexity.LgpB.Machines.cpt_lookup (fun _ => rfl))
          cpt_unpairB2 (cpt_comp cpt_unpairB1 (cpt_te Mode.in1))
      have ha2 : CPTB (fun y => lk (unpairB y).2 (te Mode.in2 (unpairB y).1)) :=
        cpt_app (u := fun y => (unpairB y).2) (v := fun y => te Mode.in2 (unpairB y).1)
          (cptc PEqualNP.MetaComplexity.LgpB.Machines.cpt_lookup (fun _ => rfl))
          cpt_unpairB2 (cpt_comp cpt_unpairB1 (cpt_te Mode.in2))
      have p1 := cptb_op (fun a b => a && b) (hf Mode.c1) ha1
      have p2 := cptb_op (fun a b => a && b) (hf Mode.c2) ha2
      have hX := cptb_op (fun a _ => !a) p1 p1
      have hY := cptb_op (fun a b => a || b) p1 p2
      have q1 := cptb_op (fun c a => !c || a) (hf Mode.c1) ha1
      have q2 := cptb_op (fun c a => !c || a) (hf Mode.c2) ha2
      have hZ := cptb_op (fun a b => a && b) q1 q2
      have hYZ := cptb_ite (hf Mode.op1) hY hZ
      exact cptc (cptb_ite (hf Mode.op0) hX hYZ) (fun y => by simp [vOf, gval])
    have hv : CPT (fun y => [vOf (unpairB y).1 (unpairB y).2]) := by
      have hb : ComputableInPolyTime Computability.encodeBool (fun x : List Bool => x)
          (fun b : Bool => [b]) :=
        filterMap_polyTime _ _ _ (fun b : Bool => some b) (fun b => by
          cases b <;> rfl)
      exact cpt_comp hvb hb
    exact cpt_sel (cpt_comp cpt_unpairB1 (cpt_te Mode.mk)) cpt_id
      (cpt_pairB2 (cpt_comp cpt_unpairB1 (cpt_te Mode.rest)) (cpt_app2 cpt_unpairB2 hv))
  have harg : CPT (fun y => pairB (dropN (unpairB y).1) (unpairB y).2) :=
    cpt_pairB2 (cptc (cpt_comp cpt_unpairB1 cpt_dropN) (fun _ => rfl)) cpt_unpairB2
  have hst : CPT stF :=
    cptc (cpt_iterLen hstep gstep_length cpt_unpairB1 harg) (fun _ => rfl)
  have hW : CPT (fun y => (unpairB (stF y)).2) :=
    cptc (cpt_comp hst cpt_unpairB2) (fun _ => rfl)
  have hI : CPT (fun y => tout (unpairB (stF y)).1) :=
    cptc (cpt_comp (cpt_comp hst cpt_unpairB1) cpt_tout) (fun _ => rfl)
  have hL : ComputableInPolyTime encodePair Computability.encodeBool
      (fun p : List Bool × List Bool => lk p.1 p.2) :=
    cptc PEqualNP.MetaComplexity.LgpB.Machines.cpt_lookup (fun _ => rfl)
  exact cptc (cpt_app hL hW hI) (fun _ => rfl)

end PEqualNP.MetaComplexity.LgpB.LgpInP

namespace PEqualNP.MetaComplexity.LgpB.LgpInP
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Machines

open PEqualNP.Library

end PEqualNP.MetaComplexity.LgpB.LgpInP

end

-- ===== PEqualNP.Library.Universal.Compile =====
section

/-!
# Compiling a stack machine to the numbered micro-instruction machine

Helper module (proofs only, no statement may use it). Every finite multi-stack machine with
input alphabet `Bool ⊕ Bool` and output alphabet `Bool` has a micro-instruction code that, on
the numbered input, halts with the numbered answer bit on its output stack within a constant
factor of the running time of the machine (`compile`).

How the code is built.

* Flattening. `subs q` lists the statement `q` and all its sub-statements in preorder; the
  blocks `subs (m l)` of all labels are concatenated into one list `L`. Program position `p`
  holds the single instruction for the head constructor of `L[p]`. `Placed L p q` says that the
  block of `q` sits in `L` from position `p`.
* States and stacks are numbered through the finiteness of their types.
* Symbols are NOT numbered (only the input alphabet is finite). Instead numbers are decoded:
  on the input stack the numbers below `4` decode to input symbols, and the number
  `4 + (a + nσ * p)` decodes to the symbol pushed by the push statement at position `p` from
  the state numbered `a`. A stack of numbers represents a stack of symbols when it decodes
  elementwise.
* A `halt` statement becomes a jump to a final block of three instructions placed after `L`:
  pop the output symbol and put its bit number in the state, push that number, halt. This makes
  the output stack exactly `[bitCode b]`, also when the input and output stacks coincide.
-/

namespace PEqualNP.Library.Universal

open Turing

-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_39
/-- The number of an output bit. -/
def bitCode (b : Bool) : ℕ := if b then 1 else 0

private theorem wm__gh_jkivilin_2cb50f54_39 : True := trivial

theorem bitCode_le (b : Bool) : bitCode b ≤ 1 := by
  cases b <;> simp [bitCode]

/-! ### Halted configurations stay halted -/

theorem step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) : step P c = c := by
  unfold step; rw [h]

theorem iterate_step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) (t : ℕ) :
    (step P)^[t] c = c :=
  Function.iterate_fixed (step_of_pc_none P c h) t

theorem Code.outputsWithin_mono (c : Code) (input : List ℕ) {t t' : ℕ} (h : t ≤ t')
    (out : List ℕ) : c.outputsWithin input t out → c.outputsWithin input t' out := by
  intro ho
  have hrun : c.run input t' = c.run input t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ ho.1 s
  unfold Code.outputsWithin
  rw [hrun]
  exact ho

/-! ### Flattening statements -/

section Flatten

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- A statement and all its sub-statements, in preorder. -/
def subs : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: subs q
  | .peek k f q => .peek k f q :: subs q
  | .pop k f q => .pop k f q :: subs q
  | .load a q => .load a q :: subs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (subs q₁ ++ subs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

theorem subs_head (q : TM2.Stmt Γ Λ σ) : ∃ t, subs q = q :: t := by
  cases q <;> (rw [subs]; exact ⟨_, rfl⟩)

/-- The block of `q` sits in `L` from position `p`. -/
def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∃ A B, L = A ++ subs q ++ B ∧ A.length = p

theorem Placed.get {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : L[p]? = some q := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  obtain ⟨t, ht⟩ := subs_head q
  rw [ht]
  simp

theorem Placed.le {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : p + (subs q).length ≤ L.length := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega

theorem Placed.sub {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q r : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) (X Y : List (TM2.Stmt Γ Λ σ)) (hq : subs q = q :: (X ++ subs r ++ Y)) :
    Placed L (p + 1 + X.length) r := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  refine ⟨A ++ q :: X, Y ++ B, ?_, ?_⟩
  · rw [hq]; simp
  · simp; omega

theorem forall₂_tail {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.tail l₂.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2

theorem forall₂_singleton {α β : Type} {R : α → β → Prop} {l₁ : List α} {y : β}
    (h : List.Forall₂ R l₁ [y]) : ∃ s, l₁ = [s] ∧ R s y := by
  cases h with
  | cons h1 h3 => cases h3; exact ⟨_, rfl, h1⟩

theorem exists_placed (M : Λ → TM2.Stmt Γ Λ σ) (ls : List Λ) (l : Λ) (h : l ∈ ls) :
    ∃ p, Placed ((ls.map fun l => subs (M l)).flatten) p (M l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨((s.map fun l => subs (M l)).flatten).length, (s.map fun l => subs (M l)).flatten,
    (t.map fun l => subs (M l)).flatten, by simp, rfl⟩

end Flatten

/-! ### The compilation environment -/

/-- Everything the compilation needs: the machine, numberings of states and stacks, the
flattened statement list with the start position of every label, and the readings of input
numbers and output symbols. -/
structure Env (K : Type) [DecidableEq K] (Γ : K → Type) (Λ σ : Type) where
  M : Λ → TM2.Stmt Γ Λ σ
  nσ : ℕ
  nσ_pos : 0 < nσ
  num : σ → ℕ
  σof : ℕ → σ
  σof_num : ∀ v, σof (num v) = v
  num_lt : ∀ v, num v < nσ
  nK : ℕ
  numK : K → ℕ
  numK_lt : ∀ k, numK k < nK
  numK_inj : Function.Injective numK
  L : List (TM2.Stmt Γ Λ σ)
  start : Λ → ℕ
  placed_start : ∀ l, Placed L (start l) (M l)
  k₀ : K
  inSym : ℕ → Γ k₀
  k₁ : K
  outBit : Γ k₁ → ℕ

namespace Env

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ)

/-- Row width of the two-dimensional tables: one more than the number of symbol numbers,
plus one for the empty stack. -/
def W : ℕ := 4 + E.nσ * E.L.length + 1

theorem W_pos : 0 < E.W := by unfold W; omega

/-- The stack and symbol a number stands for. -/
def decS (s : ℕ) : Option (Σ k, Γ k) :=
  if s < 4 then some ⟨E.k₀, E.inSym s⟩
  else match E.L[(s - 4) / E.nσ]? with
    | some (.push k f _) => some ⟨k, f (E.σof ((s - 4) % E.nσ))⟩
    | _ => none

/-- The symbol of stack `k` a number stands for. -/
def decode (k : K) (s : ℕ) : Option (Γ k) :=
  match E.decS s with
  | some ⟨k', y⟩ => if h : k' = k then some (h ▸ y) else none
  | none => none

theorem decode_of_decS {k : K} {s : ℕ} {y : Γ k} (h : E.decS s = some ⟨k, y⟩) :
    E.decode k s = some y := by
  simp [decode, h]

theorem decode_in {s : ℕ} (h : s < 4) : E.decode E.k₀ s = some (E.inSym s) :=
  E.decode_of_decS (by simp [decS, h])

theorem decode_push {p : ℕ} {k : K} {f : σ → Γ k} {r : TM2.Stmt Γ Λ σ}
    (h : E.L[p]? = some (.push k f r)) {a : ℕ} (ha : a < E.nσ) :
    E.decode k (4 + (a + E.nσ * p)) = some (f (E.σof a)) := by
  apply E.decode_of_decS
  unfold decS
  have e : 4 + (a + E.nσ * p) - 4 = a + E.nσ * p := by omega
  have h4 : ¬ (4 + (a + E.nσ * p) < 4) := by omega
  simp only [h4, ↓reduceIte]
  rw [e, Nat.add_mul_div_left _ _ E.nσ_pos, Nat.div_eq_of_lt ha, zero_add, h,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem decode_lt {k : K} {s : ℕ} {y : Γ k} (h : E.decode k s = some y) : s + 1 < E.W := by
  by_contra hc
  unfold W at hc
  have hd : E.decS s = none := by
    unfold decS
    have h1 : E.L.length ≤ (s - 4) / E.nσ := by
      rw [Nat.le_div_iff_mul_le E.nσ_pos, Nat.mul_comm]
      omega
    have h4 : ¬ (s < 4) := by omega
    simp only [h4, ↓reduceIte]
    rw [List.getElem?_eq_none h1]
  simp [decode, hd] at h

/-- The reading of the index used by `pop` and `peek`. -/
def arg (k : K) : ℕ → Option (Γ k)
  | 0 => none
  | s + 1 => E.decode k s

theorem top_spec {k : K} {ns : List ℕ} {ys : List (Γ k)}
    (h : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    topIndex ns < E.W ∧ E.arg k (topIndex ns) = ys.head? := by
  cases h with
  | nil => exact ⟨E.W_pos, rfl⟩
  | cons h1 _ => exact ⟨E.decode_lt h1, by simpa [topIndex, arg] using h1⟩

/-- A table indexed by the state number. -/
def tbl1 (g : ℕ → ℕ) : List ℕ := (List.range E.nσ).map g

/-- A table indexed by the state number and a stack reading. -/
def tbl2 (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (E.nσ * E.W)).map fun i => g (i / E.W) (i % E.W)

theorem tbl1_get (g : ℕ → ℕ) {a : ℕ} (ha : a < E.nσ) : (E.tbl1 g)[a]?.getD 0 = g a := by
  simp [tbl1, ha]

theorem tbl2_get (g : ℕ → ℕ → ℕ) {a c : ℕ} (ha : a < E.nσ) (hc : c < E.W) :
    (E.tbl2 g)[a * E.W + c]?.getD 0 = g a c := by
  have hlt : a * E.W + c < E.nσ * E.W :=
    calc a * E.W + c < a * E.W + E.W := by omega
      _ = (a + 1) * E.W := by ring
      _ ≤ E.nσ * E.W := Nat.mul_le_mul_right _ ha
  have h1 : (a * E.W + c) / E.W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ E.W_pos, Nat.div_eq_of_lt hc, zero_add]
  have h2 : (a * E.W + c) % E.W = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [tbl2, hlt, h1, h2]

/-- The program counter of a label, or of the final block for the halted label. -/
def pcOf : Option Λ → ℕ
  | some l => E.start l
  | none => E.L.length

/-- The instruction at position `p`, for the statement at that position. -/
def instrOf (p : ℕ) : TM2.Stmt Γ Λ σ → Instr
  | .push k _ _ => .push (E.numK k) (E.tbl1 fun a => 4 + (a + E.nσ * p)) (p + 1)
  | .peek k f _ =>
    .peek (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .pop k f _ =>
    .pop (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .load f _ => .load (E.tbl1 fun a => E.num (f (E.σof a))) (p + 1)
  | .branch f q₁ _ =>
    .branch (E.tbl1 fun a => if f (E.σof a) then 1 else 0) (p + 1) (p + 1 + (subs q₁).length)
  | .goto f => .goto (E.tbl1 fun a => E.start (f (E.σof a)))
  | .halt => .branch [] E.L.length E.L.length

/-- The table of the final pop: the bit number of the decoded output symbol. -/
def finTbl : List ℕ :=
  E.tbl2 fun _ c => match E.arg E.k₁ c with
    | some y => E.outBit y
    | none => 0

/-- The program: one instruction per position of `L`, then the final block. -/
def P : List Instr :=
  E.L.mapIdx E.instrOf ++
    [.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
     .push (E.numK E.k₁) [0, 1] (E.L.length + 2),
     .halt]

theorem step_at {p : ℕ} {q : TM2.Stmt Γ Λ σ} (h : E.L[p]? = some q) (a : ℕ)
    (T : List (List ℕ)) : step E.P ⟨some p, a, T⟩ = exec (E.instrOf p q) a T := by
  have hp : p < E.L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have : E.P[p]? = some (E.instrOf p q) := by
    unfold P
    rw [List.getElem?_append_left (by simpa using hp), List.getElem?_mapIdx, h]
    rfl
  simp [step, this]

theorem step_fin (i : ℕ) (I : Instr)
    (h : [Instr.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
      Instr.push (E.numK E.k₁) [0, 1] (E.L.length + 2), Instr.halt][i]? = some I)
    (a : ℕ) (T : List (List ℕ)) : step E.P ⟨some (E.L.length + i), a, T⟩ = exec I a T := by
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_40
  have : E.P[E.L.length + i]? = some I := by
    unfold P
    rw [List.getElem?_append_right (by simp)]
    simpa using h
  simp [step, this]

/-- A list of number stacks represents a family of symbol stacks. -/
def StkRel (T : List (List ℕ)) (S : ∀ k, List (Γ k)) : Prop :=
  T.length = E.nK ∧
    ∀ k, List.Forall₂ (fun s y => E.decode k s = some y) (T.getD (E.numK k) []) (S k)

variable {E}

private theorem wm__gh_jkivilin_2cb50f54_40 : True := trivial

theorem StkRel.set {T : List (List ℕ)} {S : ∀ k, List (Γ k)} (h : E.StkRel T S) (k : K)
    {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel (T.set (E.numK k) ns) (Function.update S k ys) := by
  refine ⟨by simp [h.1], fun k' => ?_⟩
  by_cases hk : k' = k
  · subst hk
    have hlt : E.numK k' < T.length := by rw [h.1]; exact E.numK_lt k'
    simpa [List.getD_eq_getElem?_getD, hlt] using h2
  · have hne : E.numK k ≠ E.numK k' := fun e => hk (E.numK_inj e).symm
    rw [Function.update_of_ne hk]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne] using h.2 k'

theorem StkRel.init (k : K) {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel ((List.replicate E.nK []).set (E.numK k) ns)
      (Function.update (fun _ => []) k ys) := by
  refine StkRel.set ⟨by simp, fun k' => ?_⟩ k h2
  simp [List.getD_eq_getElem?_getD, E.numK_lt k']

variable (E)

/-! ### Simulation of one statement -/

theorem sim_stmt (q : TM2.Stmt Γ Λ σ) : ∀ (p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (T : List (List ℕ)), Placed E.L p q → E.StkRel T S →
    ∃ t ≤ (subs q).length, ∃ T', (step E.P)^[t] ⟨some p, E.num v, T⟩ =
        ⟨some (E.pcOf (TM2.stepAux q v S).l), E.num (TM2.stepAux q v S).var, T'⟩ ∧
      E.StkRel T' (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    have hd := E.decode_push hp.get (E.num_lt v)
    rw [E.σof_num] at hd
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) v (Function.update S k (f v :: S k)) _
      (hp.sub [] [] (by simp [subs])) (hr.set k (List.Forall₂.cons hd (hr.2 k)))
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v)] using h
  | peek k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) S T
      (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | pop k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    have htail : List.Forall₂ (fun s y => E.decode k s = some y)
        (T.getD (E.numK k) []).tail (S k).tail := by
      exact forall₂_tail (hr.2 k)
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) (Function.update S k (S k).tail) _
      (hp.sub [] [] (by simp [subs])) (hr.set k htail)
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | load a q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (a v) S T (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num] using h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    cases hf : f v
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₂ (p + 1 + (subs q₁).length) v S T
        (hp.sub (subs q₁) [] (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₁ (p + 1) v S T
        (hp.sub [] (subs q₂) (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
  | goto f =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, pcOf]
  | halt =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, pcOf]

/-! ### Simulation of a run -/

/-- A machine configuration is represented by a micro-instruction configuration. -/
def Rel (c : TM2.Cfg Γ Λ σ) (X : Cfg) : Prop :=
  X.pc = some (E.pcOf c.l) ∧ X.state = E.num c.var ∧ E.StkRel X.stk c.stk

theorem iterate_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem sim_run : ∀ (n : ℕ) (c c' : TM2.Cfg Γ Λ σ) (X : Cfg),
    (flip bind (TM2.step E.M))^[n] (some c) = some c' → E.Rel c X →
    ∃ t ≤ E.L.length * n, E.Rel c' ((step E.P)^[t] X) := by
  intro n
  induction n with
  | zero =>
    intro c c' X h hr
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, hr⟩
  | succ n ih =>
    intro c c' X h hr
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    obtain ⟨pc, a, T⟩ := X
    obtain ⟨h1, h2, h3⟩ := hr
    simp only at h1 h2 h3
    subst h1 h2
    cases l with
    | none =>
      have : flip bind (TM2.step E.M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have : flip bind (TM2.step E.M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ)) =
          some (TM2.stepAux (E.M l) v S) := rfl
      rw [this] at h
      obtain ⟨t₁, ht₁, T', hs, hr'⟩ := E.sim_stmt (E.M l) (E.start l) v S T (E.placed_start l) h3
      have hle := (E.placed_start l).le
      obtain ⟨t₂, ht₂, hfin⟩ := ih _ c' ((step E.P)^[t₁] ⟨some (E.start l), E.num v, T⟩) h
        (by rw [hs]; exact ⟨rfl, rfl, hr'⟩)
      refine ⟨t₂ + t₁, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply]; exact hfin

/-- The final block: from its entry, with a single decodable symbol on the output stack, three
steps halt with the bit number of that symbol alone on the output stack. -/
theorem sim_fin (a : ℕ) (ha : a < E.nσ) (T : List (List ℕ)) (hT : T.length = E.nK) (s : ℕ)
    (y : Γ E.k₁) (hs : T.getD (E.numK E.k₁) [] = [s]) (hy : E.decode E.k₁ s = some y)
    (hb : E.outBit y ≤ 1) :
    ∃ T', (step E.P)^[3] ⟨some E.L.length, a, T⟩ = ⟨none, E.outBit y, T'⟩ ∧
      T'.getD (E.numK E.k₁) [] = [E.outBit y] := by
  have hlt : E.numK E.k₁ < T.length := by rw [hT]; exact E.numK_lt _
  have e1 := E.step_fin 0 _ rfl a T
  have e2 := E.step_fin 1 _ rfl
  have e3 := E.step_fin 2 _ rfl
  have hget : E.finTbl.getD (a * E.W + (s + 1)) 0 = E.outBit y := by
    unfold finTbl
    rw [List.getD_eq_getElem?_getD, E.tbl2_get _ ha (E.decode_lt hy)]
    simp [arg, hy]
  have hpush : [0, 1].getD (E.outBit y) 0 = E.outBit y := by
    generalize E.outBit y = c at hb
    interval_cases c <;> rfl
  refine ⟨(T.set (E.numK E.k₁) []).set (E.numK E.k₁) [E.outBit y], ?_, ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero, id, Nat.add_zero] at e1 ⊢
    rw [e1]
    simp only [exec, hs, topIndex, hget, List.tail_cons]
    rw [e2]
    simp only [exec, hpush]
    rw [e3]
    simp [exec, List.getD_eq_getElem?_getD, hlt]
  · simp [List.getD_eq_getElem?_getD, hlt]

end Env

/-! ### The environment of a finite stack machine -/

section Compile

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

/-- The numbering of the states. -/
noncomputable def σEquiv : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin) :=
  @Fintype.equivFin tm.σ tm.σFin

/-- The numbering of the stacks. -/
noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin

/-- The flattened statement list of a machine: the blocks of all labels. -/
noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten

theorem flatList_placed (l : tm.Λ) : ∃ p, Placed (flatList tm) p (tm.m l) :=
  exists_placed tm.m _ l (by simp)

end Compile

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Universal.CompileBool =====
section

/-!
# Compiling a stack machine with input alphabet `Bool`

Helper module (proofs only, no statement may use it). The generic compilation environment of
`Compile` is instantiated a second time, for machines whose input alphabet is `Bool`: the input
number `1` reads as `true` and every other number below `4` reads as `false`. The simulation
lemmas of the generic development are reused unchanged (`compileBool`).
-/

namespace PEqualNP.Library.Universal

open Turing

section CompileBool

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

/-- The compilation environment of a machine with input alphabet `Bool`. -/
noncomputable def envOfBool : Env tm.K tm.Γ tm.Λ tm.σ where
  M := tm.m
  nσ := @Fintype.card tm.σ tm.σFin
  nσ_pos := @Fintype.card_pos tm.σ tm.σFin ⟨tm.initialState⟩
  num v := (σEquiv tm v).val
  σof n := if h : n < @Fintype.card tm.σ tm.σFin then (σEquiv tm).symm ⟨n, h⟩ else tm.initialState
  σof_num v := by simp
  num_lt v := (σEquiv tm v).isLt
  nK := @Fintype.card tm.K tm.kFin
  numK k := (kEquiv tm k).val
  numK_lt k := (kEquiv tm k).isLt
  numK_inj := fun a b h => (kEquiv tm).injective (Fin.ext h)
  L := flatList tm
  start l := Classical.choose (flatList_placed tm l)
  placed_start l := Classical.choose_spec (flatList_placed tm l)
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_41
  k₀ := tm.k₀
  inSym n := eIn.symm (decide (n = 1))
  k₁ := tm.k₁
  outBit y := bitCode (eOut y)

private theorem wm__gh_jkivilin_2cb50f54_41 : True := trivial

theorem compileBool :
    ∃ (c : Code) (d : ℕ), ∀ (l : List Bool) (b : Bool) (n : ℕ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (l.map eIn.invFun))) =
          some (Turing.haltList tm [eOut.invFun b]) →
      c.outputsWithin (l.map (fun b => cond b 1 0)) (d * n + d) [bitCode b] := by
  let E := envOfBool tm eIn eOut
  refine ⟨⟨E.P, E.nK, E.start tm.main, E.num tm.initialState, E.numK tm.k₀, E.numK tm.k₁⟩,
    E.L.length + 3, fun l b n hrun => ?_⟩
  -- the initial configurations are related
  have hin : List.Forall₂ (fun s y => E.decode tm.k₀ s = some y)
      (l.map (fun b => cond b 1 0)) (l.map eIn.invFun) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ => ?_
    have hlt : (cond x 1 0 : ℕ) < 4 := by cases x <;> simp
    have := E.decode_in hlt
    cases x <;> simpa [E, envOfBool] using this
  have hstk : (Turing.initList tm (l.map eIn.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (l.map eIn.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  have hrel : E.Rel (Turing.initList tm (l.map eIn.invFun))
      ⟨some (E.start tm.main), E.num tm.initialState,
        (List.replicate E.nK []).set (E.numK tm.k₀) (l.map (fun b => cond b 1 0))⟩ := by
    refine ⟨rfl, rfl, ?_⟩
    rw [hstk]
    exact Env.StkRel.init tm.k₀ hin
  obtain ⟨t, ht, hpc, hst, hsr⟩ := E.sim_run n _ _ _ hrun hrel
  -- read off the final configuration
  generalize hX : (step E.P)^[t] _ = X at hpc hst hsr
  obtain ⟨pc, a, T⟩ := X
  simp only at hpc hst hsr
  have hout : (Turing.haltList tm [eOut.invFun b]).stk tm.k₁ = [eOut.invFun b] := by
    simp [Turing.haltList]
  have h2 := hsr.2 tm.k₁
  rw [hout] at h2
  obtain ⟨s, hs, hy⟩ : ∃ s, T.getD (E.numK tm.k₁) [] = [s] ∧
      E.decode tm.k₁ s = some (eOut.invFun b) := by
    exact forall₂_singleton (R := fun s y => E.decode tm.k₁ s = some y) h2
  have hbit : E.outBit (eOut.invFun b) = bitCode b := by simp [E, envOfBool]
  obtain ⟨T', hfin, hT'⟩ := E.sim_fin a (by rw [hst]; exact E.num_lt _) T hsr.1 s
    (eOut.invFun b) hs hy (by rw [hbit]; exact bitCode_le b)
  have hpc' : pc = some E.L.length := hpc
  subst hpc'
  rw [← hX, ← Function.iterate_add_apply, hbit] at hfin
  rw [hbit] at hT'
  refine Code.outputsWithin_mono _ _ (t := 3 + t) ?_ _ ?_
  · have : E.L.length * n ≤ (E.L.length + 3) * n := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold Code.outputsWithin Code.run Code.init
    simp only
    rw [hfin]
    exact ⟨rfl, hT'⟩

end CompileBool

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Universal.SStep =====
section

/-!
# The string-level step of the micro-instruction machine

Helper module (proofs only, no statement may use it). `sstep` maps the encoding of a
configuration to the encoding of the next configuration, the program part being carried along
unchanged, and it is total on all bit strings.

## Primitives and the toolbox item that computes each

From `Pair.lean`:
* `pairB a b`: pairing (a transducer `true ↦ true` on a copy of `a` gives `un a.length`, then
  append of the constant `[false]`, `a` and `b`).
* `unpairB`: the two components of a pair.

From `Strings.lean`:
* `hd` (leading run of `true`): transducer, two states (copying, done).
* `dropN` (drop through the first `false`): transducer, two states (dropping, copying).
* `List.tail` (drop the first symbol): transducer, two states.
* `takeL`, `dropL`, `headL` (first inner list without terminator, the rest after it, first inner
  list with terminator): transducers, three states (at the start of a number, inside a number,
  finished).
* `popT` (drop the first number when the string starts with `true`): transducer, three states.
* `sel f a b` (`a` when the flag `f` is empty, else `b`): selection on emptiness of a string;
  for instance bounded iteration of the constant function `fun _ => b` on `(a, hd-like flag)`,
  or length comparison of `f` with the empty constant.
* `mulU u v`: unary multiplication.
* `move`: on a pair `(r, d)`, pairing of `dropL` applied to `r` and of the append of `d` and
  `headL r`. Lengthens by at most one symbol, see `move_length`.
* `spread`, `bump`, `blank`: transducers with one state, writing at most two symbols per symbol.
* `g^[u.length] y` for `g` among `dropL`, `dropN`, `move`: bounded iteration; `dropL` and
  `dropN` do not lengthen (`dropL_length`, `dropN_length`), and `move` lengthens by at most
  one symbol (`move_length`), so the constant measure `1` works.

In this file:
* `fetch ps pc`: `takeL` after the iteration `dropL^[pc.tail.length] ps`.
* `fOp`, `fK`, `fW`, `fN1`, `fN2`, `fTb`: compositions of `hd`, `dropN` and `List.tail`
  (a constant number of them).
* `lookup tb idx`: `List.tail` of `hd` of the iteration `dropN^[idx.length] tb`.
* `splitK kf sk`: the iteration `move^[kf.length]` on the pair `pairB sk []`.
* `pcSel`, `stSel`, `skSel`: nested `sel` on the tails of the opcode string (a constant number),
  with append of constant strings.
* `pcOut`, `stOut`, `skOut`: compositions of the above; the index of `stOut` is the append of
  `mulU st (fW I)` and `hd` of the remaining part of `splitK`.
* `sstep`: three `unpairB`, the three outputs, three `pairB`.
* Measure for the iteration of `sstep`: `smeasure`, with `smeasure_sstep`, `sstep_length`,
  `smeasure_le`.
-/

namespace PEqualNP.Library.Universal

/-! ## Reading an instruction -/

/-! ## The three outputs -/

/-! ## Correctness on encodings -/

section fields

variable (a b c d e : ℕ) (tbl : List ℕ)

end fields

/-! ## The measure, on all strings -/

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Universal.Verify =====
section

/-!
# The verification function on bit strings

Helper module (proofs only, no statement may use it). `V (z, w)` splits `z` into a code string,
an input and a budget, builds the initial configuration string with the symbols of the input
and of the witness `w`, iterates the string-level step budget-many times, and tests that the
result is halted with output stack exactly `[1]`.

## Primitives and the toolbox item that computes each

* `hNst`, `hPc`, `hSt`, `hKin`, `hKout`: compositions of `hd`, `dropN` and `List.tail`.
* `insK kf new sk`: the iteration `splitK` (see `SStep.lean`), two `unpairB` components, append
  and one `sel`.
* `inSyms x w`: append of `bump (spread x)` and `bump (bump (bump (spread w)))`.
* `initS cs x w`: `unpairB`, the header fields, `blank`, `insK`, three `pairB`.
* `haltedS`: emptiness of a component (a transducer writing a flag at the end).
* `stkS`: three `unpairB` components.
* `outOne kout sk`: the iteration `dropL^[kout.length] sk`, then a transducer that compares the
  first four symbols with a constant and writes a flag at the end.
* `V`: length comparison, the iteration `sstep^[budget.length]` with the measure `smeasure`,
  and the two tests.
-/

namespace PEqualNP.Library.Universal

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Universal.VerifyCPT =====
section

/-!
# The verification function is polynomial-time computable

Helper module (proofs only, no statement may use it).

Given that the string-level step `sstep` is polynomial-time computable, the verification
function `V` of `Verify.lean` is polynomial-time computable on the pair encoding. The pair is
first packed into one string, and every subexpression of `V` is then built bottom up as a
polynomial-time function of that string.
-/

namespace PEqualNP.Library.Universal

open PEqualNP.Library PEqualNP.Library.Machines

local notation "CPT" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

/-! ### Header fields -/

/-! ### Iterations -/

/-! ### The initial configuration -/

/-! ### The test on the first four symbols -/

private inductive O4 : Type
  | s0 | s1 | s2 | s3 | ok | bad
  deriving DecidableEq

private instance : Fintype O4 :=
  Fintype.ofList [.s0, .s1, .s2, .s3, .ok, .bad] (fun x => by cases x <;> simp)

/-! ### From a flag string to a decision bit -/

/-! ### The verification function -/

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Universal.SStepCPT =====
section

/-!
# The string-level step is polynomial-time computable

Helper module (proofs only, no statement may use it).

Every subexpression of `sstep y` is shown to be `ComputableInPolyTime` as a function of the
single argument `y`, bottom up, from the primitives of `PrimsCPT.lean`. The main result is
`cpt_sstep`.
-/

namespace PEqualNP.Library.Universal

open PEqualNP.Library PEqualNP.Library.Machines

/-- Polynomial-time computability of a function on plain bit strings. -/
local notation "CPTs" => ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

/-! ### Unary primitives after a function -/

/-! ### Reading an instruction -/

/-! ### The three selections -/

/-! ### The three outputs -/

end PEqualNP.Library.Universal

end

-- ===== PEqualNP.Library.Machines.ExpPad =====
section

/-!
# A machine that pads its input exponentially

Helper module (proofs only, no statement may use it).

Given a string `x` of length `n` on its input stack, the machine writes `2 ^ n` copies of `true`,
then one `false`, then `x` itself on its output stack. It has five stacks: the input `I`, a saved
copy `S` of the input (reversed), two unary counters `A` and `B`, and the output `O`.

* Label `start`: push one mark on `A`.
* Label `outer`: pop one symbol of the input and save it on `S`; when the input is empty go to
  `unsave`.
* Label `dbl`: move `A` to `B`, writing two marks on `B` per mark of `A`.
* Label `back`: move `B` back to `A`, then return to `outer`.
* Label `unsave`: move `S` to the output (this restores the order of `x`), then write `false`.
* Label `fin`: move `A` to the output, then halt.

It takes exactly `4 * 2 ^ n + 4 * n + 1` steps.
-/
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_42

namespace PEqualNP.Library.Machines.ExpPad

open Turing

/-- Exponential padding: `2 ^ length` ones, a separator, then the input itself. -/
def expPad (x : List Bool) : List Bool := List.replicate (2 ^ x.length) true ++ false :: x

/-- The stacks of the padding machine. -/
inductive PadK
  | I | S | A | B | O
  deriving DecidableEq

private theorem wm__gh_jkivilin_2cb50f54_42 : True := trivial

instance : Fintype PadK :=
  Fintype.ofList [.I, .S, .A, .B, .O] (fun x => by cases x <;> simp)

/-- The labels of the padding machine. -/
inductive PadL
  | start | outer | dbl | back | unsave | fin
  deriving DecidableEq

instance : Fintype PadL :=
  Fintype.ofList [.start, .outer, .dbl, .back, .unsave, .fin] (fun x => by cases x <;> simp)

/-- Stack alphabets: every stack holds bits. -/
@[reducible] def PadΓ : PadK → Type
  | .I => Bool
  | .S => Bool
  | .A => Bool
  | .B => Bool
  | .O => Bool

/-- The program. -/
def padProg : PadL → TM2.Stmt PadΓ PadL (Option Bool)
  | .start => .push .A (fun _ => true) (.goto fun _ => .outer)
  | .outer =>
    .pop .I (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .S (fun s => s.getD false) (.goto fun _ => .dbl))
        (.goto fun _ => .unsave))
  | .dbl =>
    .pop .A (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .B (fun _ => true) (.push .B (fun _ => true) (.goto fun _ => .dbl)))
        (.goto fun _ => .back))
  | .back =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .A (fun _ => true) (.goto fun _ => .back))
        (.goto fun _ => .outer))
  | .unsave =>
    .pop .S (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .O (fun s => s.getD false) (.goto fun _ => .unsave))
        (.push .O (fun _ => false) (.goto fun _ => .fin)))
  | .fin =>
    .pop .A (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .O (fun _ => true) (.goto fun _ => .fin))
        .halt)

/-- The machine. -/
def padTM : FinTM2 where
  K := PadK
  k₀ := .I
  k₁ := .O
  Γ := PadΓ
  Λ := PadL
  main := .start
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := padProg

/-- All five stacks. -/
def pstk (i s a b o : List Bool) : ∀ k, List (PadΓ k)
  | .I => i
  | .S => s
  | .A => a
  | .B => b
  | .O => o

@[simp] theorem pstk_I (i s a b o : List Bool) : pstk i s a b o .I = i := rfl
@[simp] theorem pstk_S (i s a b o : List Bool) : pstk i s a b o .S = s := rfl
@[simp] theorem pstk_A (i s a b o : List Bool) : pstk i s a b o .A = a := rfl
@[simp] theorem pstk_B (i s a b o : List Bool) : pstk i s a b o .B = b := rfl
@[simp] theorem pstk_O (i s a b o : List Bool) : pstk i s a b o .O = o := rfl

@[simp] theorem pstk_set_I (i i' s a b o : List Bool) :
    Function.update (pstk i s a b o) .I i' = pstk i' s a b o := by
  funext k; cases k <;> simp [pstk]
@[simp] theorem pstk_set_S (i s s' a b o : List Bool) :
    Function.update (pstk i s a b o) .S s' = pstk i s' a b o := by
  funext k; cases k <;> simp [pstk]
@[simp] theorem pstk_set_A (i s a a' b o : List Bool) :
    Function.update (pstk i s a b o) .A a' = pstk i s a' b o := by
  funext k; cases k <;> simp [pstk]
@[simp] theorem pstk_set_B (i s a b b' o : List Bool) :
    Function.update (pstk i s a b o) .B b' = pstk i s a b' o := by
  funext k; cases k <;> simp [pstk]
@[simp] theorem pstk_set_O (i s a b o o' : List Bool) :
    Function.update (pstk i s a b o) .O o' = pstk i s a b o' := by
  funext k; cases k <;> simp [pstk]

theorem pstk_start (i : List Bool) :
    pstk i [] [] [] [] = Function.update (fun _ => [] : ∀ k, List (PadΓ k)) .I i := by
  funext k; cases k <;> simp [pstk]

theorem pstk_end (o : List Bool) :
    pstk [] [] [] [] o = Function.update (fun _ => [] : ∀ k, List (PadΓ k)) .O o := by
  funext k; cases k <;> simp [pstk]

/-- Configurations of the machine. -/
abbrev PadCfg : Type := TM2.Cfg PadΓ PadL (Option Bool)

/-- One step of the machine on an optional configuration. -/
abbrev padStep : Option PadCfg → Option PadCfg := flip bind (TM2.step padProg)

/-! ### Single steps -/

theorem start_step (st : Option Bool) (i s a b o : List Bool) :
    padStep (some ⟨some .start, st, pstk i s a b o⟩) =
      some ⟨some .outer, st, pstk i s (true :: a) b o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem outer_cons (st : Option Bool) (y : Bool) (i s a b o : List Bool) :
    padStep (some ⟨some .outer, st, pstk (y :: i) s a b o⟩) =
      some ⟨some .dbl, some y, pstk i (y :: s) a b o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem outer_nil (st : Option Bool) (s a b o : List Bool) :
    padStep (some ⟨some .outer, st, pstk [] s a b o⟩) =
      some ⟨some .unsave, none, pstk [] s a b o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem dbl_cons (st : Option Bool) (y : Bool) (i s a b o : List Bool) :
    padStep (some ⟨some .dbl, st, pstk i s (y :: a) b o⟩) =
      some ⟨some .dbl, some y, pstk i s a (true :: true :: b) o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem dbl_nil (st : Option Bool) (i s b o : List Bool) :
    padStep (some ⟨some .dbl, st, pstk i s [] b o⟩) =
      some ⟨some .back, none, pstk i s [] b o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem back_cons (st : Option Bool) (y : Bool) (i s a b o : List Bool) :
    padStep (some ⟨some .back, st, pstk i s a (y :: b) o⟩) =
      some ⟨some .back, some y, pstk i s (true :: a) b o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem back_nil (st : Option Bool) (i s a o : List Bool) :
    padStep (some ⟨some .back, st, pstk i s a [] o⟩) =
      some ⟨some .outer, none, pstk i s a [] o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem unsave_cons (st : Option Bool) (y : Bool) (i s a b o : List Bool) :
    padStep (some ⟨some .unsave, st, pstk i (y :: s) a b o⟩) =
      some ⟨some .unsave, some y, pstk i s a b (y :: o)⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem unsave_nil (st : Option Bool) (i a b o : List Bool) :
    padStep (some ⟨some .unsave, st, pstk i [] a b o⟩) =
      some ⟨some .fin, none, pstk i [] a b (false :: o)⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem fin_cons (st : Option Bool) (y : Bool) (i s a b o : List Bool) :
    padStep (some ⟨some .fin, st, pstk i s (y :: a) b o⟩) =
      some ⟨some .fin, some y, pstk i s a b (true :: o)⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

theorem fin_nil (st : Option Bool) (i s b o : List Bool) :
    padStep (some ⟨some .fin, st, pstk i s [] b o⟩) =
      some ⟨none, none, pstk i s [] b o⟩ := by
  simp [padStep, flip, TM2.step, padProg, TM2.stepAux]

/-! ### Loops -/

/-- A stack of `n` copies of `true`. -/
abbrev rep (n : ℕ) : List Bool := List.replicate n true

theorem rep_succ (n : ℕ) : true :: rep n = rep (n + 1) := rfl

theorem dblLoop (i s o : List Bool) :
    ∀ (a b : ℕ) (st : Option Bool),
      padStep^[a + 1] (some ⟨some .dbl, st, pstk i s (rep a) (rep b) o⟩) =
        some ⟨some .back, none, pstk i s [] (rep (2 * a + b)) o⟩ := by
  intro a
  induction a with
  | zero => intro b st; simpa using dbl_nil st i s (rep b) o
  | succ a ih =>
    intro b st
    rw [Function.iterate_succ_apply, ← rep_succ a, dbl_cons, rep_succ, rep_succ, ih]
    rw [show 2 * a + (b + 1 + 1) = 2 * (a + 1) + b from by omega]

theorem backLoop (i s o : List Bool) :
    ∀ (b a : ℕ) (st : Option Bool),
      padStep^[b + 1] (some ⟨some .back, st, pstk i s (rep a) (rep b) o⟩) =
        some ⟨some .outer, none, pstk i s (rep (b + a)) [] o⟩ := by
  intro b
  induction b with
  | zero => intro a st; simpa using back_nil st i s (rep a) o
  | succ b ih =>
    intro a st
    rw [Function.iterate_succ_apply, ← rep_succ b, back_cons, rep_succ, ih]
    rw [show b + (a + 1) = b + 1 + a from by omega]

/-- The number of steps of the outer loop started with `a` marks and `n` input symbols. -/
def outerSteps : ℕ → ℕ → ℕ
  | _, 0 => 1
  | a, n + 1 => outerSteps (2 * a) n + ((2 * a + 1) + ((a + 1) + 1))

theorem outerSteps_eq : ∀ (n a : ℕ), outerSteps a n + 3 * a = 3 * a * 2 ^ n + 3 * n + 1 := by
  intro n
  induction n with
  | zero => intro a; simp [outerSteps]; omega
  | succ n ih =>
    intro a
    have h := ih (2 * a)
    have e : 3 * a * 2 ^ (n + 1) = 3 * (2 * a) * 2 ^ n := by ring
    rw [outerSteps, e]
    omega

theorem outerLoop :
    ∀ (x s : List Bool) (a : ℕ) (st : Option Bool),
      padStep^[outerSteps a x.length] (some ⟨some .outer, st, pstk x s (rep a) [] []⟩) =
        some ⟨some .unsave, none, pstk [] (x.reverse ++ s) (rep (a * 2 ^ x.length)) [] []⟩ := by
  intro x
  induction x with
  | nil => intro s a st; simpa [outerSteps] using outer_nil st s (rep a) [] []
  | cons y x ih =>
    intro s a st
    rw [List.length_cons, outerSteps,
      Function.iterate_add_apply padStep (outerSteps (2 * a) x.length),
      Function.iterate_add_apply padStep (2 * a + 1) ((a + 1) + 1),
      Function.iterate_succ_apply padStep (a + 1), outer_cons]
    have h1 : padStep^[a + 1]
        (some ⟨some .dbl, some y, pstk x (y :: s) (rep a) [] []⟩) =
        some ⟨some .back, none, pstk x (y :: s) [] (rep (2 * a)) []⟩ :=
      dblLoop x (y :: s) [] a 0 (some y)
    rw [h1]
    have h2 : padStep^[2 * a + 1]
        (some ⟨some .back, none, pstk x (y :: s) [] (rep (2 * a)) []⟩) =
        some ⟨some .outer, none, pstk x (y :: s) (rep (2 * a)) [] []⟩ :=
      backLoop x (y :: s) [] (2 * a) 0 none
    rw [h2, ih]
    rw [show 2 * a * 2 ^ x.length = a * 2 ^ (x.length + 1) from by ring]
    simp

theorem unsaveLoop (a : List Bool) :
    ∀ (s o : List Bool) (st : Option Bool),
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_43
      padStep^[s.length + 1] (some ⟨some .unsave, st, pstk [] s a [] o⟩) =
        some ⟨some .fin, none, pstk [] [] a [] (false :: (s.reverse ++ o))⟩ := by
  intro s
  induction s with
  | nil => intro o st; simpa using unsave_nil st [] a [] o
  | cons y s ih =>
    intro o st
    rw [List.length_cons, Function.iterate_succ_apply, unsave_cons, ih]
    simp

private theorem wm__gh_jkivilin_2cb50f54_43 : True := trivial

theorem finLoop :
    ∀ (a : ℕ) (o : List Bool) (st : Option Bool),
      padStep^[a + 1] (some ⟨some .fin, st, pstk [] [] (rep a) [] o⟩) =
        some ⟨none, none, pstk [] [] [] [] (rep a ++ o)⟩ := by
  intro a
  induction a with
  | zero => intro o st; simpa using fin_nil st [] [] [] o
  | succ a ih =>
    intro o st
    rw [Function.iterate_succ_apply, ← rep_succ a, fin_cons, ih]
    rw [show rep a ++ true :: o = true :: rep a ++ o from by
      simp [rep, ← List.replicate_succ, List.replicate_succ']]

/-- The number of steps of the machine on an input of length `n`. -/
def padSteps (n : ℕ) : ℕ := (2 ^ n + 1) + ((n + 1) + (outerSteps 1 n + 1))

theorem padSteps_eq (n : ℕ) : padSteps n = 4 * 2 ^ n + 4 * n + 1 := by
  have h := outerSteps_eq n 1
  unfold padSteps
  omega

theorem pad_run (x : List Bool) :
    (flip bind (TM2.step padProg))^[padSteps x.length] (some (initList padTM x)) =
      some (haltList padTM (expPad x)) := by
  refine (congrArg (fun c => (flip bind (TM2.step padProg))^[padSteps x.length]
    (some c)) (initList_eq padTM _)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq padTM _)).symm)
  show padStep^[padSteps x.length]
    (some (⟨some .start, none, Function.update (fun _ => []) .I x⟩ : PadCfg)) =
    some (⟨none, none, Function.update (fun _ => []) .O (expPad x)⟩ : PadCfg)
  rw [← pstk_start, ← pstk_end, padSteps, Function.iterate_add_apply padStep (2 ^ x.length + 1),
    Function.iterate_add_apply padStep (x.length + 1),
    Function.iterate_succ_apply padStep (outerSteps 1 x.length), start_step]
  have h1 : padStep^[outerSteps 1 x.length]
      (some ⟨some .outer, none, pstk x [] [true] [] []⟩) =
      some ⟨some .unsave, none, pstk [] x.reverse (rep (2 ^ x.length)) [] []⟩ := by
    simpa using outerLoop x [] 1 none
  have h2 : padStep^[x.length + 1]
      (some ⟨some .unsave, none, pstk [] x.reverse (rep (2 ^ x.length)) [] []⟩) =
      some ⟨some .fin, none, pstk [] [] (rep (2 ^ x.length)) [] (false :: x)⟩ := by
    simpa using unsaveLoop (rep (2 ^ x.length)) x.reverse [] none
  rw [h1, h2, finLoop]
  rfl

/-- Exponential padding is computable within an explicit exponential time bound. -/
theorem expPad_time : PEqualNP.Library.ComputableInTime
    (fun x : List Bool => x) (fun x : List Bool => x) expPad
    (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) := by
  refine ⟨{
    tm := padTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := padSteps
    outputsFun := fun x =>
      { steps := padSteps x.length
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := pad_run x
          exact (congrArg (fun l => (flip bind (TM2.step padProg))^[padSteps x.length]
            (some (initList padTM l))) (hm _ x)).trans
            (this.trans (congrArg (fun l => some (haltList padTM l)) (hm Bool _).symm))
        steps_le_m := le_refl _ } }, fun n => ?_⟩
  show padSteps n ≤ 8 * 2 ^ n + 8 * n + 8
  rw [padSteps_eq]
  omega

end PEqualNP.Library.Machines.ExpPad

end

-- ===== PEqualNP.Library.Machines.ComposeTime =====
section

/-!
# Composition with general time bounds

Helper module (proofs only, no statement may use it). The composite machine `comp M1 M2 φ d`
runs the first machine, moves its output across, then runs the second machine. Here the run
length is packaged with arbitrary time functions instead of polynomials: the first function runs
in time `t₁`, its encoded output has length at most `len n`, and the second runs in a monotone
time `t₂`.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- Composition with general time bounds: the first function runs in time `t₁`, its encoded
output has length at most `len n` on inputs of encoded length `n`, the second runs in a monotone
time `t₂`. -/
theorem comp_time {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (t₁ t₂ len : ℕ → ℕ)
    (h₁ : PEqualNP.Library.ComputableInTime ea eb f t₁)
    (h₂ : PEqualNP.Library.ComputableInTime eb ec g t₂)
    (hmono : Monotone t₂)
    (hlen : ∀ a, (eb (f a)).length ≤ len (ea a).length) :
    PEqualNP.Library.ComputableInTime ea ec (fun a => g (f a))
      (fun n => t₁ n + (2 * len n + 2) + t₂ (len n)) := by
  classical
  obtain ⟨c1, hc1⟩ := h₁
  obtain ⟨c2, hc2⟩ := h₂
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : ℕ → ℕ := fun n => t₁ n + (2 * len n + 2) + t₂ (len n)
  have key : ∀ a, ∃ n, n ≤ T (ea a).length ∧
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
    obtain ⟨n, hn, -, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 : r1.steps ≤ t₁ (ea a).length := r1.steps_le_m.trans (hc1 _)
    have b2 : r2.steps ≤ t₂ (len (ea a).length) :=
      (r2.steps_le_m.trans (hc2 _)).trans (hmono (hlen a))
    have b3 := hlen a
    simp only [T, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }, fun _ => le_rfl⟩

/-- A polynomial-time function is computable within its polynomial, as a time function. -/
theorem time_of_polyTime {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : PEqualNP.Library.ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, PEqualNP.Library.ComputableInTime ea eb f (fun n => p.eval n) := by
  obtain ⟨c⟩ := h
  exact ⟨c.time, ⟨{
    tm := c.tm
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet
    time := fun n => c.time.eval n
    outputsFun := c.outputsFun }, fun _ => le_rfl⟩⟩

/-- The time bound can be weakened. -/
theorem time_mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    {t t' : ℕ → ℕ} (h : PEqualNP.Library.ComputableInTime ea eb f t) (ht : ∀ n, t n ≤ t' n) :
    PEqualNP.Library.ComputableInTime ea eb f t' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n => (hc n).trans (ht n)⟩

end PEqualNP.Library.Machines

end

-- ===== PEqualNP.Library.Helpers.PolyExp =====
section

/-!
# Helper module (proofs only): polynomial bounds below an exponential

This is a helper module: it contains only auxiliary lemmas used in proofs of library lemmas,
and no definitions.

* `polynomial_le_pow_add`: every polynomial with natural coefficients is below `n ^ k + k`
  for some `k`.
* `polynomial_le_two_pow_pow_add`: hence below `2 ^ (n ^ k) + k` for some `k`.
-/

namespace PEqualNP.Library.Helpers

/-- Every polynomial with natural coefficients is below `n ^ k + k` for some `k`. -/
theorem polynomial_le_pow_add (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, Polynomial.eval n p ≤ n ^ k + k := by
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

end PEqualNP.Library.Helpers

end

-- ===== PEqualNP.Library.Helpers.OutputLength =====
section

/-!
# The output of a polynomial-time function is polynomially long

Helper module (proofs only, no statement may use it). A stack grows by a bounded number of
symbols per step, so the output of a polynomial-time function on strings is at most a monomial
in the input length. Applied to the binary encoding of CNF formulas: a formula naming the
variable `2 ^ n` has a short code, so no polynomial-time function can output an assignment as
a list indexed by variable number.
-/

-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_44
namespace PEqualNP.Library.Helpers
open Turing PEqualNP.Library PEqualNP.Library.Machines

end PEqualNP.Library.Helpers

end

-- ===== PEqualNP.Library.Universal.ExpHierarchy =====
section

/-!
# A language decidable in exponential time outside P

Helper module (proofs only, no statement may use it). By diagonalization against the
polynomial-time interpreter `V` of `Verify.lean`: the language of all strings `z` whose leading
code, run on `z` itself with a clock of `2 ^ |z|` steps, does not answer `true`, is decided within
`2 ^ (n ^ k) + k` steps for some `k` (pad the input exponentially, then run a polynomial-time
test on the padded string) but is not in P.
-/

namespace PEqualNP.Library.Universal

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Machines.ExpPad

/-- A function bounded by `2 ^ (c * (n + 1))` is bounded by `2 ^ (n ^ k) + k` for some `k`. -/
theorem exp_linear_le (b : ℕ → ℕ) (c : ℕ) (hb : ∀ n, b n ≤ 2 ^ (c * (n + 1))) :
    ∃ k, ∀ n, b n ≤ 2 ^ (n ^ k) + k := by
  refine ⟨c + 2 + b 0 + b 1, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · exact le_trans (by omega : b 0 ≤ c + 2 + b 0 + b 1) (Nat.le_add_left _ _)
    · exact le_trans (by omega : b 1 ≤ c + 2 + b 0 + b 1) (Nat.le_add_left _ _)
  · have h1 : c ≤ n ^ c := by
      have h2 : c < 2 ^ c := Nat.lt_two_pow_self
      have h3 : 2 ^ c ≤ n ^ c := Nat.pow_le_pow_left h c
      omega
    have h4 : n + 1 ≤ n ^ 2 := by nlinarith
    have h5 : c * (n + 1) ≤ n ^ (c + 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul h1 h4
    have h6 : n ^ (c + 2) ≤ n ^ (c + 2 + b 0 + b 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : (2 : ℕ) ^ (c * (n + 1)) ≤ 2 ^ (n ^ (c + 2 + b 0 + b 1)) :=
      Nat.pow_le_pow_right (by norm_num) (h5.trans h6)
    have := hb n
    omega

/-- The arithmetic bound: the time of padding followed by a polynomial-time test is at most
`2 ^ (n ^ k) + k` for some `k`. -/
theorem expTime_bound (p : Polynomial ℕ) :
    ∃ k, ∀ n : ℕ, 8 * 2 ^ n + 8 * n + 8 + (2 * (2 ^ n + n + 1) + 2) + p.eval (2 ^ n + n + 1) ≤
      2 ^ (n ^ k) + k := by
  obtain ⟨j, hj⟩ := PEqualNP.Library.Helpers.polynomial_le_pow_add p
  refine exp_linear_le _ (j + 6) (fun n => ?_)
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hm : 2 ^ n + n + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
  have h1 : (2 ^ n + n + 1) ^ j ≤ 2 ^ ((n + 1) * j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hm j
  have h2 : j ≤ 2 ^ ((n + 1) * j) := by
    have h3 : j < 2 ^ j := Nat.lt_two_pow_self
    have h4 : (2 : ℕ) ^ j ≤ 2 ^ ((n + 1) * j) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have h5 : (2 : ℕ) ^ ((n + 1) * j) * 2 ≤ 2 ^ ((n + 1) * (j + 5)) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h6 : (2 : ℕ) ^ n * 32 ≤ 2 ^ ((n + 1) * (j + 5)) := by
    have : (2 : ℕ) ^ n * 32 = 2 ^ (n + 5) := by rw [pow_add]; norm_num
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h7 : (2 : ℕ) ^ ((n + 1) * (j + 5)) * 2 ≤ 2 ^ ((j + 6) * (n + 1)) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h8 := hj (2 ^ n + n + 1)
  omega

end PEqualNP.Library.Universal

end

-- ===== the proof (side project 83) =====

/-!
# EXP ⊆ MA when NEXP ⊆ P/poly (hub 19f700f5b349)

One file, complete: `exp_sub_nexp` (cut 1), `meyer` (cut 2: with circuits, EXP is in the
second level), the arithmetization of the machine checks and the sum-check proof system with
an honest prover in EXP (cut 3), the Merlin guess (cut 4), and `target`, the hub's statement,
from the four.
-/

namespace SP83

section cut1

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

private theorem wm__gh_jkivilin_2cb50f54_44 : True := trivial

theorem final_bound (M d : ℕ) : ∃ K, ∀ n, 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (n ^ K) + K := by
  refine ⟨(M + 2 * d) + 2 ^ (M * 2 ^ d), fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : (n + 1) ^ d ≤ 2 ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (M * 2 ^ d) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left M h1)
    exact h2.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have h1 : M ≤ n ^ M :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hn M)
    have h2 : (n + 1) ^ d ≤ n ^ (2 * d) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith) d
    have h3 : M * (n + 1) ^ d ≤ n ^ (M + 2 * d) := by
      rw [pow_add]
      exact Nat.mul_le_mul h1 h2
    have h4 : n ^ (M + 2 * d) ≤ n ^ ((M + 2 * d) + 2 ^ (M * 2 ^ d)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h5 : 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (n ^ ((M + 2 * d) + 2 ^ (M * 2 ^ d))) :=
      Nat.pow_le_pow_right (by norm_num) (h3.trans h4)
    exact h5.trans (Nat.le_add_right _ _)

/-- The clock for a decider with time `2^(n^k) + k` and slowdown `d` is again of that form. -/
theorem clock_bound (d k : ℕ) : ∃ K, ∀ n, d * (2 ^ (n ^ k) + k) + d ≤ 2 ^ (n ^ K) + K := by
  obtain ⟨K, hK⟩ := final_bound (d * k + 2 * d + 1) k
  refine ⟨K, fun n => le_trans ?_ (hK n)⟩
  have h1 : d * k + 2 * d ≤ 2 ^ (d * k + 2 * d) := (Nat.lt_two_pow_self).le
  have h2 : 1 ≤ 2 ^ (n ^ k) := Nat.one_le_two_pow
  have h3 : d * (2 ^ (n ^ k) + k) + d ≤ (d * k + 2 * d) * 2 ^ (n ^ k) := by
    have e1 : d * (2 ^ (n ^ k) + k) + d = d * 2 ^ (n ^ k) + (d * k + d) := by ring
    have e2 : (d * k + 2 * d) * 2 ^ (n ^ k) = d * 2 ^ (n ^ k) + (d * k + d) * 2 ^ (n ^ k) := by ring
    have e3 : d * k + d ≤ (d * k + d) * 2 ^ (n ^ k) := Nat.le_mul_of_pos_right _ h2
    rw [e1, e2]
    omega
  have h4 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h5 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  calc d * (2 ^ (n ^ k) + k) + d ≤ (d * k + 2 * d) * 2 ^ (n ^ k) := h3
    _ ≤ 2 ^ (d * k + 2 * d) * 2 ^ (n ^ k) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (d * k + 2 * d + n ^ k) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((d * k + 2 * d + 1) * (n + 1) ^ k) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have e : (d * k + 2 * d + 1) * (n + 1) ^ k
            = (d * k + 2 * d) * (n + 1) ^ k + (n + 1) ^ k := by ring
        have : d * k + 2 * d ≤ (d * k + 2 * d) * (n + 1) ^ k := Nat.le_mul_of_pos_right _ h5
        rw [e]
        omega

end cut1

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library

private noncomputable def tagD (_ : Unit) (s : Bool ⊕ Bool) : Unit × Option Bool × Option Bool :=
  ((), some s.isLeft, some (Sum.elim id id s))
private noncomputable def tag (l : List (Bool ⊕ Bool)) : Word := l.flatMap fun s => [s.isLeft, Sum.elim id id s]
private theorem tag_run (l : List (Bool ⊕ Bool)) : tag l = fstRun2 tagD (fun _ => none) () l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [tag, fstRun2, tagD] at ih ⊢; exact ih
private theorem tagTime : ComputableInPolyTime encodePair id (fun p => tag (encodePair p)) :=
  fst2_polyTime _ _ _ tagD (fun _ => none) () fun _ => tag_run _

private noncomputable def pickD (k : Bool) (q : Option Bool) (b : Bool) : Option Bool × Option Bool :=
  match q with
  | none => (some b, none)
  | some t => (none, if t = k then some b else none)
private theorem pick_tag (k : Bool) (l : List (Bool ⊕ Bool)) : fstRun (pickD k) (fun _ => none) none (tag l) =
    l.filterMap fun s => if s.isLeft = k then some (Sum.elim id id s) else none := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have : tag (s :: l) = s.isLeft :: Sum.elim id id s :: tag l := rfl
    rw [this, List.filterMap_cons]
    by_cases h : s.isLeft = k <;> simp [fstRun, pickD, h, ih]
private noncomputable def pick (k : Bool) (w : Word) : Word := fstRun (pickD k) (fun _ => none) none w
private theorem pickTime (k : Bool) : WordTime (pick k) := fst_polyTime _ _ _ (pickD k) (fun _ => none) none fun _ => rfl
private theorem pick_pair (p : Word × Word) : pick true (tag (encodePair p)) = p.1 ∧ pick false (tag (encodePair p)) = p.2 := by
  obtain ⟨x, w⟩ := p
  simp only [pick, pick_tag, encodePair, List.filterMap_append, List.filterMap_map]
  constructor <;> simp [Function.comp_def]

/-- The pair encoding of the project's NP, as a word that the calculus reads with `pFst` and `pSnd`. -/
theorem pairTime : ComputableInPolyTime encodePair id (fun p : Word × Word => pairB p.1 p.2) := by
  have h := cpt_comp tagTime (cpt_pairB2 (pickTime true) (pickTime false))
  have e (p : Word × Word) : pairB (pick true (tag (encodePair p))) (pick false (tag (encodePair p))) = pairB p.1 p.2 := by
    rw [(pick_pair p).1, (pick_pair p).2]
  rwa [funext e] at h

/-- How a pair (input, witness) is given to the calculus. -/
noncomputable def ePair (p : Word × Word) : Word := pairB p.1 p.2
theorem pFst : W ePair Prod.fst := ⟨_, cpt_unpairB1, fun p => congrArg Prod.fst (unpairB_pairB p.1 p.2)⟩
theorem pSnd : W ePair Prod.snd := ⟨_, cpt_unpairB2, fun p => congrArg Prod.snd (unpairB_pairB p.1 p.2)⟩

/-! ## Feeding arbitrary machines -/

/-- A machine for a Boolean function, read as a machine for the one-letter word. -/
theorem toWord {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun w : List Bool => w) (fun a => [f a]) := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, fun a => c.outputsFun a⟩⟩

variable {α : Type} {e : α → Word}

/-- A polynomial-time relation on pairs, applied to two computed words. -/
theorem bRel {r : Word × Word → Bool}
    (hR : ComputableInPolyTime encodePair Computability.encodeBool r) {f g : α → Word}
    (hf : W e f) (hg : W e g) : B e (fun x => r (f x, g x)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun s => [r (u s, v s)], cpt_comp (cpt_pair hu hv) (toWord hR),
    fun x => by
      show [r (u (e x), v (e x))] = [r (f x, g x)]
      rw [eu, ev]⟩

/-- A polynomial of the length of a computed word. -/
theorem nPoly (p : Polynomial ℕ) {f : α → Word} (hf : W e f) :
    N e (fun x => p.eval (f x).length) :=
  wOne hf (polynomialTime p)

/-- A Boolean function computed from a pair is a polynomial-time relation. -/
theorem relOfB (S : Set (Word × Word)) (χ : Word × Word → Bool) (hS : ∀ q, q ∈ S ↔ χ q = true)
    (h : B ePair χ) : DecidableInPolyTime encodePair S := by
  obtain ⟨g, hg, hc⟩ := h
  obtain ⟨c⟩ := cpt_comp pairTime hg
  refine ⟨χ, hS, ⟨⟨c.toTM2ComputableAux, c.time, fun y => ?_⟩⟩⟩
  have := c.outputsFun y
  have e : g (pairB y.1 y.2) = [χ y] := hc y
  rw [e] at this
  exact this

/-! ## The hierarchy -/

/-- The `k`-th level, in the house form. -/
def SigmaP (k : ℕ) : Set (Language Bool) :=
  {L | ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ), DecidableInPolyTime encodePair R ∧
    ∀ x : List Bool, x ∈ L ↔ Alt k (p.eval x.length) (fun w => (x, w) ∈ R)}

theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))

/-! ## The general collapse -/

/-! ## Circuits with short codes -/

open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp encodeNat encodeList)
open PEqualNP.MetaComplexity (FanInTwo encodeGate encodeGateOp encodeLgp)
open PEqualNP.MetaComplexity.LgpB.LgpInP (evq evq_encode cpt_evq)

/-- Wire indices cut at `M`. -/
def clampG (M : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (fun i => min i M)⟩
def clampC (M : ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (clampG M), min C.output M⟩
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_45

private theorem wm__gh_jkivilin_2cb50f54_45 : True := trivial

theorem getD_min (w : List Bool) (M i : ℕ) (h : w.length ≤ M) :
    w.getD (min i M) false = w.getD i false := by
  rcases Nat.le_total i M with hi | hi
  · rw [Nat.min_eq_left hi]
  · rw [Nat.min_eq_right hi, List.getD_eq_default _ _ h, List.getD_eq_default _ _ (h.trans hi)]

theorem fold_length (gs : List Gate) : ∀ w : List Bool,
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length
      = w.length + gs.length := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    rw [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_cons,
      List.length_nil]
    omega

theorem fold_clamp (M : ℕ) (gs : List Gate) : ∀ w : List Bool, w.length + gs.length ≤ M →
    (gs.map (clampG M)).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
      = gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hw
    rw [List.length_cons] at hw
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have e : (clampG M g).inputs.map (fun i => w.getD i false)
        = g.inputs.map (fun i => w.getD i false) := by
      show (g.inputs.map (fun i => min i M)).map (fun i => w.getD i false) = _
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => getD_min w M i (by omega))
    rw [e]
    exact ih _ (by rw [List.length_append, List.length_cons, List.length_nil]; omega)

theorem clamp_eval (M : ℕ) (C : Circuit) (x : List Bool) (h : x.length + C.gates.length ≤ M) :
    (clampC M C).eval x = C.eval x := by
  show ((C.gates.map (clampG M)).foldl _ x).getD (min C.output M) false = _
  rw [fold_clamp M C.gates x h]
  exact getD_min _ M C.output (by rw [fold_length]; exact h)

theorem flat_len (l : List Bool) : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    omega

theorem encNat_len (m : ℕ) : (encodeNat m).length ≤ 2 * m + 1 := by
  unfold encodeNat
  rw [List.length_append, flat_len, Nat.size_eq_bits_len, List.length_cons, List.length_nil]
  have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem encList_len {α : Type} (e : α → List Bool) (K : ℕ) (l : List α)
    (h : ∀ a ∈ l, (e a).length ≤ K) : (encodeList e l).length ≤ l.length * (K + 1) + 1 := by
  unfold encodeList
  rw [List.length_append, List.length_cons, List.length_nil]
  have : (l.flatMap fun a => true :: e a).length ≤ l.length * (K + 1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_cons, Nat.add_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      omega
  omega

theorem encGate_len (M : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hi : ∀ i ∈ g.inputs, i ≤ M) :
    (encodeGate g).length ≤ 4 * M + 7 := by
  unfold encodeGate
  rw [List.length_append]
  have h1 : (encodeGateOp g.op).length = 2 := by
    rcases hop with h | h | h <;> rw [h] <;> rfl
  have h2 := encList_len encodeNat (2 * M + 1) g.inputs (fun i hi' => by
    have := encNat_len i
    have := hi i hi'
    omega)
  have h3 : g.inputs.length * (2 * M + 1 + 1) ≤ 2 * (2 * M + 1 + 1) := Nat.mul_le_mul_right _ hl
  omega

/-- The length bound of the code of a circuit with `S` gates on `N` inputs. -/
def cb (N S : ℕ) : ℕ := S * (4 * (N + S) + 8) + 2 * (N + S) + 3

/-- A fan-in-two circuit with at most `S` gates has a code of length at most `cb N S` that the
evaluator runs correctly on inputs of length `N`. -/
theorem code_exists (C : Circuit) (hfan : FanInTwo C) (N S : ℕ) (hS : C.size ≤ S) :
    ∃ c : List Bool, c.length ≤ cb N S ∧ ∀ t : List Bool, t.length = N → evq (c, t) = C.eval t := by
  have hS' : C.gates.length ≤ S := hS
  have hfan' : FanInTwo (clampC (N + S) C) := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    refine ⟨(hfan g0 hg0).1, ?_⟩
    show (g0.inputs.map _).length ≤ 2
    rw [List.length_map]
    exact (hfan g0 hg0).2
  refine ⟨encodeLgp (0, clampC (N + S) C), ?_, fun t ht => ?_⟩
  · have hg : ∀ g ∈ (clampC (N + S) C).gates, (encodeGate g).length ≤ 4 * (N + S) + 7 := by
      intro g hg
      refine encGate_len (N + S) g (hfan' g hg).1 (hfan' g hg).2 ?_
      obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact Nat.min_le_right _ _
    have h1 := encList_len encodeGate (4 * (N + S) + 7) _ hg
    have h2 := encNat_len (clampC (N + S) C).output
    have h3 : (clampC (N + S) C).output ≤ N + S := Nat.min_le_right _ _
    have h4 : (clampC (N + S) C).gates.length = C.gates.length := List.length_map _
    have h5 : C.gates.length * (4 * (N + S) + 7 + 1) ≤ S * (4 * (N + S) + 7 + 1) :=
      Nat.mul_le_mul_right _ hS'
    rw [h4] at h1
    show (List.replicate 0 true ++ false :: (encodeList encodeGate (clampC (N + S) C).gates
      ++ encodeNat (clampC (N + S) C).output)).length ≤ cb N S
    rw [List.length_append, List.length_cons, List.length_append, List.length_replicate]
    unfold cb
    generalize (encodeList encodeGate (clampC (N + S) C).gates).length = A at h1 ⊢
    generalize (encodeNat (clampC (N + S) C).output).length = Bn at h2 ⊢
    generalize C.gates.length * (4 * (N + S) + 7 + 1) = P1 at h1 h5
    have e : S * (4 * (N + S) + 7 + 1) = S * (4 * (N + S) + 8) := rfl
    rw [e] at h5
    generalize S * (4 * (N + S) + 8) = P2 at h5 ⊢
    omega
  · rw [evq_encode 0 _ hfan' t]
    exact clamp_eval (N + S) C t (by omega)

/-! ## The search for a witness, bit by bit -/

/-! ## The search as a polynomial-time function -/

/-- A query padded in front to length `N`. -/
noncomputable def padq (N : ℕ) (w : Word) : Word := un (N - 1 - w.length) ++ false :: w

theorem dropN_padq (N : ℕ) (w : Word) : dropN (padq N w) = w := by
  unfold dropN padq
  induction (N - 1 - w.length) with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

theorem padq_length (N : ℕ) (w : Word) (h : w.length + 1 ≤ N) : (padq N w).length = N := by
  unfold padq
  rw [List.length_append, un_length, List.length_cons]
  omega

/-! ## The two relations -/

theorem alt2 (s : ℕ) (P : List Bool → Prop) :
    Alt 2 s P ↔ ∃ y1 : List Bool, y1.length = s ∧ ∀ y2 : List Bool, y2.length = s → P (y1 ++ y2) := by
  simp only [Alt, List.append_nil, not_not, not_exists, not_and]

/-! ## The theorem -/

/-! # The oracle-level theorem (pass 3) -/

open PEqualNP.Library.Universal (Instr Cfg Code step exec topIndex)

theorem ifp {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- What an instruction does, read from the state and the top indices of the stacks: the next
program counter, the next state, and the stack action (`some (k, some s)`: push `s` on `k`;
`some (k, none)`: pop `k`). -/
def aex : Instr → ℕ → (ℕ → ℕ) → Option ℕ × ℕ × Option (ℕ × Option ℕ)
  | .push k tbl next, v, _ => (some next, v, some (k, some (tbl.getD v 0)))
  | .pop k tbl w next, v, ti => (some next, tbl.getD (v * w + ti k) 0, some (k, none))
  | .peek k tbl w next, v, ti => (some next, tbl.getD (v * w + ti k) 0, none)
  | .load tbl next, v, _ => (some next, tbl.getD v 0, none)
  | .branch tbl n1 n2, v, _ => (some (if tbl.getD v 0 ≠ 0 then n1 else n2), v, none)
  | .goto tbl, v, _ => (some (tbl.getD v 0), v, none)
  | .halt, v, _ => (none, v, none)

def astep (P : List Instr) (pc : Option ℕ) (v : ℕ) (ti : ℕ → ℕ) :
    Option ℕ × ℕ × Option (ℕ × Option ℕ) :=
  match pc with
  | none => (none, v, none)
  | some n =>
    match P[n]? with
    | none => (none, v, none)
    | some i => aex i v ti

def applyAct (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) : List (List ℕ) :=
  match act with
  | none => S
  | some (k, some s) => S.set k (s :: S.getD k [])
  | some (k, none) => S.set k (S.getD k []).tail

theorem exec_eq (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    exec i v S = ⟨(aex i v (fun k => topIndex (S.getD k []))).1,
      (aex i v (fun k => topIndex (S.getD k []))).2.1,
      applyAct (aex i v (fun k => topIndex (S.getD k []))).2.2 S⟩ := by
  cases i <;> rfl

theorem step_eq (P : List Instr) (c : Cfg) :
    step P c = ⟨(astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).1,
      (astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).2.1,
      applyAct (astep P c.pc c.state (fun k => topIndex (c.stk.getD k []))).2.2 c.stk⟩ := by
  obtain ⟨pc, v, S⟩ := c
  cases pc with
  | none => rfl
  | some n =>
    unfold step astep
    dsimp only
    cases P[n]? with
    | none => rfl
    | some i => exact exec_eq i v S

theorem getD_set (l : List (List ℕ)) (a : List ℕ) : ∀ (i j : ℕ),
    (l.set i a).getD j [] = if i = j ∧ i < l.length then a else l.getD j [] := by
  induction l with
  | nil => intro i j; simp
  | cons b l ih =>
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        have := ih i j
        simp only [List.set_cons_succ, List.getD_cons_succ, List.length_cons,
          Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
        exact this

theorem act_len (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) :
    (applyAct act S).length = S.length := by
  unfold applyAct
  split <;> simp

/-- The real run. -/
def R (c : Code) (input : List ℕ) (t : ℕ) : Cfg := c.run input t
def stk (c : Code) (input : List ℕ) (k t : ℕ) : List ℕ := (R c input t).stk.getD k []
def actR (c : Code) (input : List ℕ) (t : ℕ) : Option ℕ × ℕ × Option (ℕ × Option ℕ) :=
  astep c.prog (R c input t).pc (R c input t).state (fun k => topIndex (stk c input k t))

theorem R_succ (c : Code) (input : List ℕ) (t : ℕ) :
    R c input (t + 1) = ⟨(actR c input t).1, (actR c input t).2.1,
      applyAct (actR c input t).2.2 (R c input t).stk⟩ := by
  unfold R Code.run
  rw [Function.iterate_succ_apply']
  exact step_eq _ _

theorem R_len (c : Code) (input : List ℕ) (t : ℕ) : (R c input t).stk.length = c.nstk := by
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_46
  induction t with
  | zero => simp [R, Code.run, Code.init]
  | succ t ih => rw [R_succ]; simp only [act_len]; exact ih

/-- The stack `k` after one step, by the action. -/
theorem stk_succ (c : Code) (input : List ℕ) (k t : ℕ) :
    stk c input k (t + 1) =
      match (actR c input t).2.2 with
      | none => stk c input k t
      | some (k0, some s) => if k0 = k ∧ k0 < c.nstk then s :: stk c input k t else stk c input k t
      | some (k0, none) =>
        if k0 = k ∧ k0 < c.nstk then (stk c input k t).tail else stk c input k t := by
  unfold stk
  rw [R_succ]
  simp only []
  unfold applyAct
  have hl := R_len c input t
  split
  · rfl
  · rename_i k0 s _
    rw [getD_set, hl]
    by_cases h : k0 = k ∧ k0 < c.nstk
    · obtain ⟨rfl, h2⟩ := h
      simp [h2]
    · simp [h]
  · rename_i k0 _
    rw [getD_set, hl]
    by_cases h : k0 = k ∧ k0 < c.nstk
    · obtain ⟨rfl, h2⟩ := h
      simp [h2]
    · simp [h]

private theorem wm__gh_jkivilin_2cb50f54_46 : True := trivial

theorem one_step (c : Code) (input : List ℕ) (k t : ℕ) :
    stk c input k (t + 1) = stk c input k t ∨
      stk c input k (t + 1) = (stk c input k t).tail ∨
      ∃ x, stk c input k (t + 1) = x :: stk c input k t := by
  rw [stk_succ]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

theorem height_succ_le (c : Code) (input : List ℕ) (k t : ℕ) :
    (stk c input k (t + 1)).length ≤ (stk c input k t).length + 1 := by
  rcases one_step c input k t with h | h | ⟨x, h⟩
  · rw [h]; omega
  · rw [h, List.length_tail]; omega
  · rw [h, List.length_cons]

/-! ## Certificates -/

/-- A table over time: program counter, state, stack heights, top indices, and the pointer that
justifies the top after a pop (`none`: the initial contents). -/
structure Cert where
  pcF : ℕ → Option ℕ
  stF : ℕ → ℕ
  hF : ℕ → ℕ → ℕ
  tiF : ℕ → ℕ → ℕ
  qF : ℕ → Option ℕ

/-- The stack `k` of the initial configuration. -/
def stk0 (c : Code) (input : List ℕ) (k : ℕ) : List ℕ := (c.init input).stk.getD k []

theorem stk_zero (c : Code) (input : List ℕ) (k : ℕ) : stk c input k 0 = stk0 c input k := rfl

/-! ## A certificate without pointers: the whole stack contents

The second form gives every entry of every stack at every time. All conditions are then
between times `t` and `t + 1` at one position, under a universal quantifier over the position.
This is the form meant for the second-level verifier: the certificate functions are read
directly off the configuration at time `t`. -/

/-- Entry `j` of a stack, counted from the bottom. -/
def el (S : List ℕ) (j : ℕ) : ℕ := S.reverse.getD j 0

theorem el_cons_lt (x : ℕ) (S : List ℕ) (j : ℕ) (h : j < S.length) : el (x :: S) j = el S j := by
  unfold el
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_reverse]; exact h)]

theorem el_cons_top (x : ℕ) (S : List ℕ) : el (x :: S) S.length = x := by
  unfold el
  rw [List.reverse_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
  rfl

theorem el_tail (S : List ℕ) (j : ℕ) (h : j < S.length - 1) : el S.tail j = el S j := by
  cases S with
  | nil => rfl
  | cons y S =>
    rw [List.tail_cons]
    exact (el_cons_lt y S j (by simpa using h)).symm

theorem topIndex_el (S : List ℕ) :
    topIndex S = if S.length = 0 then 0 else el S (S.length - 1) + 1 := by
  cases S with
  | nil => rfl
  | cons a S =>
    rw [ifn _ _ (by simp)]
    show a + 1 = el (a :: S) (S.length + 1 - 1) + 1
    rw [Nat.add_sub_cancel, el_cons_top]

structure Cert2 where
  pcF : ℕ → Option ℕ
  stF : ℕ → ℕ
  hF : ℕ → ℕ → ℕ
  symF : ℕ → ℕ → ℕ → ℕ

/-- The top index of stack `k` at time `t`, read off the certificate. -/
def tiOf (C : Cert2) (t k : ℕ) : ℕ :=
  if C.hF t k = 0 then 0 else C.symF t k (C.hF t k - 1) + 1

/-- The entries below `m` of stack `k` do not change from `t` to `t + 1`. -/
def Keep (C : Cert2) (t k m : ℕ) : Prop := ∀ j, j < m → C.symF (t + 1) k j = C.symF t k j

def StackOK2 (c : Code) (C : Cert2) (t k : ℕ) (act : Option (ℕ × Option ℕ)) : Prop :=
  match act with
  | none => C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)
  | some (k0, some s) =>
    if k0 = k ∧ k0 < c.nstk then
      C.hF (t + 1) k = C.hF t k + 1 ∧ C.symF (t + 1) k (C.hF t k) = s ∧ Keep C t k (C.hF t k)
    else C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)
  | some (k0, none) =>
    if k0 = k ∧ k0 < c.nstk then C.hF (t + 1) k = C.hF t k - 1 ∧ Keep C t k (C.hF t k - 1)
    else C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k)

def Valid2 (c : Code) (input : List ℕ) (T : ℕ) (C : Cert2) : Prop :=
  C.pcF 0 = some c.pc₀ ∧ C.stF 0 = c.state₀ ∧
  (∀ k, C.hF 0 k = (stk0 c input k).length ∧
    ∀ j, j < (stk0 c input k).length → C.symF 0 k j = el (stk0 c input k) j) ∧
  (∀ t, t < T →
    C.pcF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).1 ∧
    C.stF (t + 1) = (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).2.1 ∧
    ∀ k, StackOK2 c C t k (astep c.prog (C.pcF t) (C.stF t) (tiOf C t)).2.2) ∧
  C.pcF T = none ∧ C.hF T c.kout = 1 ∧ C.symF T c.kout 0 = 1

def Inv2 (c : Code) (input : List ℕ) (C : Cert2) (t : ℕ) : Prop :=
  C.pcF t = (R c input t).pc ∧ C.stF t = (R c input t).state ∧
    ∀ k, C.hF t k = (stk c input k t).length ∧
      ∀ j, j < (stk c input k t).length → C.symF t k j = el (stk c input k t) j

theorem inv2_ti (c : Code) (input : List ℕ) (C : Cert2) (t : ℕ) (h : Inv2 c input C t) :
    tiOf C t = fun k => topIndex (stk c input k t) := by
  funext k
  obtain ⟨_, _, hk⟩ := h
  unfold tiOf
  rw [topIndex_el, (hk k).1]
  by_cases hz : (stk c input k t).length = 0
  · rw [ifp _ _ hz, ifp _ _ hz]
  · rw [ifn _ _ hz, ifn _ _ hz, (hk k).2 _ (by omega)]

theorem valid2_inv (c : Code) (input : List ℕ) (T : ℕ) (C : Cert2) (hV : Valid2 c input T C) :
    ∀ t, t ≤ T → Inv2 c input C t := by
  obtain ⟨h0pc, h0st, h0k, hstep, _⟩ := hV
  intro t
  induction t with
  | zero => intro _; exact ⟨h0pc, h0st, fun k => h0k k⟩
  | succ t ih =>
    intro ht
    have hI := ih (by omega)
    obtain ⟨ipc, ist, ik⟩ := hI
    obtain ⟨s1, s2, s3⟩ := hstep t (by omega)
    have hact : astep c.prog (C.pcF t) (C.stF t) (tiOf C t) = actR c input t := by
      unfold actR
      rw [ipc, ist, inv2_ti c input C t ⟨ipc, ist, ik⟩]
    rw [hact] at s1 s2 s3
    have hR := R_succ c input t
    refine ⟨by rw [s1, hR], by rw [s2, hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    have hk := s3 k
    unfold StackOK2 at hk
    generalize (actR c input t).2.2 = act at hs hk
    have same : stk c input k (t + 1) = stk c input k t →
        C.hF (t + 1) k = C.hF t k ∧ Keep C t k (C.hF t k) →
        C.hF (t + 1) k = (stk c input k (t + 1)).length ∧
          ∀ j, j < (stk c input k (t + 1)).length →
            C.symF (t + 1) k j = el (stk c input k (t + 1)) j := by
      intro hs hk
      rw [hs, hk.1]
      refine ⟨(ik k).1, fun j hj => ?_⟩
      rw [hk.2 j (by rw [(ik k).1]; exact hj)]
      exact (ik k).2 j hj
    match act, hs, hk with
    | none, hs, hk => exact same hs hk
    | some (k0, some s), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        exact same hs hk
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hsym, hkeep⟩ := hk
      rw [hs, hh, (ik k).1]
      refine ⟨rfl, fun j hj => ?_⟩
      rw [List.length_cons] at hj
      rcases Nat.lt_or_ge j (stk c input k t).length with hlt | hge
      · rw [el_cons_lt s _ j hlt, hkeep j (by rw [(ik k).1]; exact hlt)]
        exact (ik k).2 j hlt
      · have : j = (stk c input k t).length := by omega
        rw [this, el_cons_top, ← (ik k).1]
        exact hsym
    | some (k0, none), hs, hk =>
      simp only [] at hs hk
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs hk
        exact same hs hk
      rw [ifp _ _ hc] at hs hk
      obtain ⟨hh, hkeep⟩ := hk
      rw [hs, hh, (ik k).1, List.length_tail]
      refine ⟨rfl, fun j hj => ?_⟩
      rw [el_tail _ j hj, hkeep j (by rw [(ik k).1]; exact hj)]
      exact (ik k).2 j (by omega)

/-- The certificate of the real run. -/
def realC2 (c : Code) (input : List ℕ) : Cert2 where
  pcF t := (R c input t).pc
  stF t := (R c input t).state
  hF t k := (stk c input k t).length
  symF t k j := el (stk c input k t) j

theorem real_inv2 (c : Code) (input : List ℕ) (t : ℕ) : Inv2 c input (realC2 c input) t :=
  ⟨rfl, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

theorem real_valid2 (c : Code) (input : List ℕ) (T : ℕ) (h : c.outputsWithin input T [1]) :
    Valid2 c input T (realC2 c input) := by
  have hout : stk c input c.kout T = [1] := h.2
  refine ⟨rfl, rfl, fun k => ⟨rfl, fun _ _ => rfl⟩, fun t _ => ?_, h.1, ?_, ?_⟩
  · have hact : astep c.prog ((realC2 c input).pcF t) ((realC2 c input).stF t)
        (tiOf (realC2 c input) t) = actR c input t := by
      unfold actR
      rw [inv2_ti c input _ t (real_inv2 c input t)]
      rfl
    rw [hact]
    have hR := R_succ c input t
    refine ⟨by show (R c input (t + 1)).pc = _; rw [hR],
      by show (R c input (t + 1)).state = _; rw [hR], fun k => ?_⟩
    have hs := stk_succ c input k t
    unfold StackOK2
    generalize (actR c input t).2.2 = act at hs
    have same : stk c input k (t + 1) = stk c input k t →
        (realC2 c input).hF (t + 1) k = (realC2 c input).hF t k ∧
          Keep (realC2 c input) t k ((realC2 c input).hF t k) := by
      intro hs
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl, fun j _ => ?_⟩
      show el (stk c input k (t + 1)) j = _
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_47
      rw [hs]; rfl
    match act, hs with
    | none, hs => exact same hs
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact same hs
      rw [ifp _ _ hc] at hs ⊢
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs]; rfl, ?_, fun j hj => ?_⟩
      · show el (stk c input k (t + 1)) (stk c input k t).length = s
        rw [hs, el_cons_top]
      · show el (stk c input k (t + 1)) j = el (stk c input k t) j
        rw [hs, el_cons_lt s _ j hj]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hc : k0 = k ∧ k0 < c.nstk
      swap
      · rw [ifn _ _ hc] at hs ⊢
        exact same hs
      rw [ifp _ _ hc] at hs ⊢
      refine ⟨by show (stk c input k (t + 1)).length = _; rw [hs, List.length_tail]; rfl,
        fun j hj => ?_⟩
      show el (stk c input k (t + 1)) j = el (stk c input k t) j
      rw [hs, el_tail _ j hj]
  · show (stk c input c.kout T).length = 1
    rw [hout]; rfl
  · show el (stk c input c.kout T) 0 = 1
    rw [hout]; rfl

/-- The pointer-free core: an accepting run of `T` steps exists exactly when a valid
certificate of the second form does. -/
theorem meyer_core2 (c : Code) (input : List ℕ) (T : ℕ) :
    (∃ C : Cert2, Valid2 c input T C) ↔ c.outputsWithin input T [1] := by
  constructor
  · rintro ⟨C, hV⟩
    obtain ⟨ipc, _, ik⟩ := valid2_inv c input T C hV T (Nat.le_refl T)
    obtain ⟨_, _, _, _, f1, f2, f3⟩ := hV
    refine ⟨by show (R c input T).pc = none; rw [← ipc]; exact f1, ?_⟩
    show stk c input c.kout T = [1]
    have hl : (stk c input c.kout T).length = 1 := by rw [← (ik c.kout).1]; exact f2
    have he := (ik c.kout).2 0 (by omega)
    rw [f3] at he
    match hS : stk c input c.kout T, hl with
    | [a], _ =>
      rw [hS] at he
      have : a = 1 := he.symm
      rw [this]
  · intro h
    exact ⟨realC2 c input, real_valid2 c input T h⟩

/-! ## Binary words -/

/-- The number of a word, least significant bit first. -/
def num : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * num w

/-- The `W` low bits of a number. -/
def binW : ℕ → ℕ → List Bool
  | 0, _ => []
  | W + 1, n => decide (n % 2 = 1) :: binW W (n / 2)

private theorem wm__gh_jkivilin_2cb50f54_47 : True := trivial

theorem binW_length : ∀ (W n : ℕ), (binW W n).length = W
  | 0, _ => rfl
  | W + 1, n => by rw [binW, List.length_cons, binW_length W]

theorem num_lt : ∀ w : List Bool, num w < 2 ^ w.length
  | [] => by simp [num]
  | b :: w => by
    have := num_lt w
    rw [num, List.length_cons, pow_succ]
    split <;> omega

theorem num_binW : ∀ (W n : ℕ), n < 2 ^ W → num (binW W n) = n
  | 0, n, h => by
    rw [pow_zero] at h
    show 0 = n
    omega
  | W + 1, n, h => by
    rw [pow_succ] at h
    rw [binW, num, num_binW W (n / 2) (by omega)]
    by_cases hp : n % 2 = 1
    · simp only [hp, decide_true, ite_true]; omega
    · simp only [hp, decide_false]; simp; omega

theorem binW_num : ∀ w : List Bool, binW w.length (num w) = w
  | [] => rfl
  | b :: w => by
    rw [List.length_cons, binW, num]
    cases b
    · have h1 : (0 + 2 * num w) % 2 = 0 := by omega
      have h2 : (0 + 2 * num w) / 2 = num w := by omega
      simp only [Bool.false_eq_true, ite_false, h1, h2, binW_num w]
      simp
    · have h1 : (1 + 2 * num w) % 2 = 1 := by omega
      have h2 : (1 + 2 * num w) / 2 = num w := by omega
      simp only [ite_true, h1, h2, binW_num w]
      simp

theorem num_inj (a b : List Bool) (hl : a.length = b.length) (h : num a = num b) : a = b := by
  rw [← binW_num a, ← binW_num b, hl, h]

def succW : List Bool → List Bool
  | [] => []
  | false :: w => true :: w
  | true :: w => false :: succW w

def predW : List Bool → List Bool
  | [] => []
  | true :: w => false :: w
  | false :: w => true :: predW w

theorem succW_length : ∀ w : List Bool, (succW w).length = w.length
  | [] => rfl
  | false :: w => rfl
  | true :: w => by rw [succW, List.length_cons, List.length_cons, succW_length w]

theorem predW_length : ∀ w : List Bool, (predW w).length = w.length
  | [] => rfl
  | true :: w => rfl
  | false :: w => by rw [predW, List.length_cons, List.length_cons, predW_length w]

theorem num_succW : ∀ w : List Bool, num (succW w) ≠ 0 → num (succW w) = num w + 1
  | [], h => absurd rfl h
  | false :: w, _ => by simp [succW, num]; omega
  | true :: w, h => by
    have h' : num (succW w) ≠ 0 := by
      intro h0
      apply h
      simp [succW, num, h0]
    have := num_succW w h'
    simp only [succW, num, Bool.false_eq_true, ite_false, ite_true, this]
    omega

theorem num_predW : ∀ w : List Bool, num w ≠ 0 → num (predW w) + 1 = num w
  | [], h => absurd rfl h
  | true :: w, _ => by simp [predW, num]; omega
  | false :: w, h => by
    have h' : num w ≠ 0 := by
      intro h0
      apply h
      simp [num, h0]
    have := num_predW w h'
    simp only [predW, num, Bool.false_eq_true, ite_false, ite_true]
    omega

/-- The predecessor, zero staying zero. -/
def pred0 (w : List Bool) : List Bool := if num w = 0 then w else predW w

theorem pred0_length (w : List Bool) : (pred0 w).length = w.length := by
  unfold pred0
  split
  · rfl
  · exact predW_length w

theorem num_pred0 (w : List Bool) : num (pred0 w) = num w - 1 := by
  unfold pred0
  split
  · rename_i h; rw [h]
  · rename_i h
    have := num_predW w h
    omega

/-! ## A certificate read off a bit oracle

`β f t k j i` is bit `i` of field `f` at the time word `t`, stack `k`, position word `j`.
Fields: 0 the program counter plus one (0 for halted), 1 the state, 2 the height of the stack
(a word of `W2` bits), 3 the stack entry. Fields 0, 1, 3 are small: their value is the number
of true bits among the first `Bc`. -/

def sv (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc f : ℕ) (t : List Bool) (k : ℕ)
    (j : List Bool) : ℕ :=
  ((List.range Bc).filter (fun i => β f t k j i)).length

def wv (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool) (k : ℕ) :
    List Bool :=
  (List.range W2).map (fun i => β f t k [] i)

def decPc : ℕ → Option ℕ
  | 0 => none
  | m + 1 => some m

def encPc : Option ℕ → ℕ
  | none => 0
  | some m => m + 1

theorem decPc_encPc (p : Option ℕ) : decPc (encPc p) = p := by cases p <;> rfl

/-- The certificate the oracle stands for. -/
def certOf (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc nstk : ℕ) : Cert2 where
  pcF t := decPc (sv β Bc 0 (binW W t) 0 [])
  stF t := sv β Bc 1 (binW W t) 0 []
  hF t k := if k < nstk then num (wv β W2 2 (binW W t) k) else 0
  symF t k j := if k < nstk then sv β Bc 3 (binW W t) k (binW W2 j) else 0

/-- The top index of stack `k` at the time word `t`, read off the oracle. -/
def tiW (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc nstk : ℕ) (t : List Bool)
    (k : ℕ) : ℕ :=
  if k < nstk then
    (if num (wv β W2 2 t k) = 0 then 0 else sv β Bc 3 t k (pred0 (wv β W2 2 t k)) + 1)
  else 0

/-- The check at time zero, with one position `u` of the input stack. -/
def ChkInit (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (W W2 Bc : ℕ) (u : ℕ) : Prop :=
  sv β Bc 0 (binW W 0) 0 [] = c.pc₀ + 1 ∧ sv β Bc 1 (binW W 0) 0 [] = c.state₀ ∧
    ∀ k, k < c.nstk →
      if k = c.kin then wv β W2 2 (binW W 0) k = binW W2 input.length ∧
        (u < input.length → sv β Bc 3 (binW W 0) k (binW W2 u) = el input u)
      else wv β W2 2 (binW W 0) k = binW W2 0

/-- The check of the step from the time word `t`, at one position word `j`. -/
def ChkStep (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : Prop :=
  num (succW t) ≠ 0 →
    sv β Bc 0 (succW t) 0 [] = encPc (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
      (tiW β W2 Bc c.nstk t)).1 ∧
    sv β Bc 1 (succW t) 0 [] = (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
      (tiW β W2 Bc c.nstk t)).2.1 ∧
    ∀ k, k < c.nstk →
      match (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
        (tiW β W2 Bc c.nstk t)).2.2 with
      | none => wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, some s) =>
        if k0 = k then
          wv β W2 2 (succW t) k = succW (wv β W2 2 t k) ∧ num (wv β W2 2 (succW t) k) ≠ 0 ∧
            (j = wv β W2 2 t k → sv β Bc 3 (succW t) k j = s) ∧
            (j ≠ wv β W2 2 t k → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, none) =>
        if k0 = k then
          wv β W2 2 (succW t) k = pred0 (wv β W2 2 t k) ∧
            (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j

/-- The check at the last time. -/
def ChkFinal (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc : ℕ) : Prop :=
  sv β Bc 0 (binW W (2 ^ W - 1)) 0 [] = 0 ∧ c.kout < c.nstk ∧
    wv β W2 2 (binW W (2 ^ W - 1)) c.kout = binW W2 1 ∧
    sv β Bc 3 (binW W (2 ^ W - 1)) c.kout (binW W2 0) = 1

theorem wv_length (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool)
    (k : ℕ) : (wv β W2 f t k).length = W2 := by
  unfold wv; rw [List.length_map, List.length_range]

-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_48
private theorem wm__gh_jkivilin_2cb50f54_48 : True := trivial

theorem stk0_eq (c : Code) (input : List ℕ) (k : ℕ) :
    stk0 c input k = if c.kin = k ∧ c.kin < c.nstk then input else [] := by
  unfold stk0 Code.init
  simp only []
  rw [getD_set, List.length_replicate]
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD]
    by_cases h : k < c.nstk
    · simp [h]
    · simp [h]

/-- Soundness of the check: if all checks pass, the oracle's certificate is valid. -/
theorem chk_sound (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W W2 Bc : ℕ) (hW2 : 1 ≤ W2)
    (hin : input.length < 2 ^ W2)
    (hall : ∀ (t j : List Bool) (u : ℕ), t.length = W → j.length = W2 →
      ChkInit c input β W W2 Bc u ∧ ChkStep c β W2 Bc t j ∧ ChkFinal c β W W2 Bc) :
    Valid2 c input (2 ^ W - 1) (certOf β W W2 Bc c.nstk) := by
  have hI : ∀ u, ChkInit c input β W W2 Bc u := fun u =>
    (hall (binW W 0) (binW W2 0) u (binW_length _ _) (binW_length _ _)).1
  have hF : ChkFinal c β W W2 Bc :=
    (hall (binW W 0) (binW W2 0) 0 (binW_length _ _) (binW_length _ _)).2.2
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have h2pos : 1 < 2 ^ W2 := Nat.one_lt_two_pow (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show decPc (sv β Bc 0 (binW W 0) 0 []) = _
    rw [(hI 0).1]; rfl
  · exact (hI 0).2.1
  · intro k
    rw [stk0_eq]
    show (if k < c.nstk then num (wv β W2 2 (binW W 0) k) else 0) = _ ∧ ∀ j, _ →
      (if k < c.nstk then sv β Bc 3 (binW W 0) k (binW W2 j) else 0) = _
    by_cases hk : k < c.nstk
    · rw [ifp _ _ hk]
      have h3 := (hI 0).2.2 k hk
      by_cases hkin : k = c.kin
      · rw [ifp _ _ hkin] at h3
        rw [ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩), h3.1,
          num_binW _ _ hin]
        refine ⟨rfl, fun j hj => ?_⟩
        rw [ifp _ _ hk]
        have h4 := (hI j).2.2 k hk
        rw [ifp _ _ hkin] at h4
        exact h4.2 hj
      · rw [ifn _ _ hkin] at h3
        rw [ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm), h3,
          num_binW _ _ (by omega)]
        exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [ifn _ _ hk, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hk (h.1 ▸ h.2))]
      exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro t ht
    have hnt : num (binW W t) = t := num_binW W t (by omega)
    have hsn : num (succW (binW W t)) ≠ 0 := by
      intro h0
      have e : succW (binW W t) = binW W 0 :=
        num_inj _ _ (by rw [succW_length, binW_length, binW_length])
          (by rw [h0, num_binW W 0 hpos])
      -- the successor of a word that is not all ones is not zero
      have key : ∀ w : List Bool, num (succW w) = 0 → num w + 1 = 2 ^ w.length := by
        intro w
        induction w with
        | nil => intro _; rfl
        | cons b w ih =>
          cases b
          · intro h; simp [succW, num] at h
          · intro h
            have h' : num (succW w) = 0 := by
              simp only [succW, num, Bool.false_eq_true, ite_false] at h; omega
            have := ih h'
            simp only [num, ite_true, List.length_cons, pow_succ]
            omega
      have := key (binW W t) h0
      rw [hnt, binW_length] at this
      omega
    have hst : succW (binW W t) = binW W (t + 1) := by
      have h1 := num_succW _ hsn
      rw [hnt] at h1
      have h2 := binW_num (succW (binW W t))
      rw [succW_length, binW_length, h1] at h2
      exact h2.symm
    have hti : tiOf (certOf β W W2 Bc c.nstk) t = tiW β W2 Bc c.nstk (binW W t) := by
      funext k
      unfold tiOf tiW
      show (if (if k < c.nstk then num (wv β W2 2 (binW W t) k) else 0) = 0 then 0
        else (if k < c.nstk then sv β Bc 3 (binW W t) k
          (binW W2 ((if k < c.nstk then num (wv β W2 2 (binW W t) k) else 0) - 1)) else 0) + 1) = _
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, ifp _ _ hk, ifp _ _ hk]
        have e : binW W2 (num (wv β W2 2 (binW W t) k) - 1) = pred0 (wv β W2 2 (binW W t) k) := by
          have h2 := binW_num (pred0 (wv β W2 2 (binW W t) k))
          rw [pred0_length, wv_length, num_pred0] at h2
          exact h2
        rw [e]
      · simp [hk]
    have hstep : ∀ j : List Bool, j.length = W2 → ChkStep c β W2 Bc (binW W t) j := fun j hj =>
      (hall (binW W t) j 0 (binW_length _ _) hj).2.1
    have h0 := hstep (binW W2 0) (binW_length _ _) hsn
    rw [hst] at h0
    refine ⟨?_, ?_, fun k => ?_⟩
    · show decPc (sv β Bc 0 (binW W (t + 1)) 0 []) = _
      rw [h0.1, decPc_encPc, hti]
      rfl
    · show sv β Bc 1 (binW W (t + 1)) 0 [] = _
      rw [h0.2.1, hti]
      rfl
    · rw [hti]
      show StackOK2 c (certOf β W W2 Bc c.nstk) t k
        (astep c.prog (decPc (sv β Bc 0 (binW W t) 0 [])) (sv β Bc 1 (binW W t) 0 [])
          (tiW β W2 Bc c.nstk (binW W t))).2.2
      have hk3 : ∀ j : List Bool, j.length = W2 → k < c.nstk → _ := fun j hj hk => by
        have := (hstep j hj hsn).2.2 k hk
        rw [hst] at this
        exact this
      generalize (astep c.prog (decPc (sv β Bc 0 (binW W t) 0 [])) (sv β Bc 1 (binW W t) 0 [])
        (tiW β W2 Bc c.nstk (binW W t))).2.2 = act at hk3
      unfold StackOK2
      by_cases hk : k < c.nstk
      swap
      · have hh : ∀ t', (certOf β W W2 Bc c.nstk).hF t' k = 0 := fun t' => by
          show (if k < c.nstk then _ else 0) = 0
          rw [ifn _ _ hk]
        have hs' : ∀ t' j, (certOf β W W2 Bc c.nstk).symF t' k j = 0 := fun t' j => by
          show (if k < c.nstk then _ else 0) = 0
          rw [ifn _ _ hk]
        have same : (certOf β W W2 Bc c.nstk).hF (t + 1) k = (certOf β W W2 Bc c.nstk).hF t k ∧
            Keep (certOf β W W2 Bc c.nstk) t k ((certOf β W W2 Bc c.nstk).hF t k) :=
          ⟨by rw [hh, hh], fun j _ => by rw [hs', hs']⟩
        match act with
        | none => exact same
        | some (k0, some s) =>
          simp only []
          rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hk (h.1 ▸ h.2))]
          exact same
        | some (k0, none) =>
          simp only []
          rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hk (h.1 ▸ h.2))]
          exact same
      have eh : ∀ t', (certOf β W W2 Bc c.nstk).hF t' k = num (wv β W2 2 (binW W t') k) :=
        fun t' => by
          show (if k < c.nstk then _ else 0) = _
          rw [ifp _ _ hk]
      have es : ∀ t' j, (certOf β W W2 Bc c.nstk).symF t' k j
          = sv β Bc 3 (binW W t') k (binW W2 j) := fun t' j => by
        show (if k < c.nstk then _ else 0) = _
        rw [ifp _ _ hk]
      have hlt : num (wv β W2 2 (binW W t) k) < 2 ^ W2 := by
        have := num_lt (wv β W2 2 (binW W t) k)
        rw [wv_length] at this
        exact this
      have same : (∀ j : List Bool, j.length = W2 →
          wv β W2 2 (binW W (t + 1)) k = wv β W2 2 (binW W t) k ∧
            sv β Bc 3 (binW W (t + 1)) k j = sv β Bc 3 (binW W t) k j) →
          (certOf β W W2 Bc c.nstk).hF (t + 1) k = (certOf β W W2 Bc c.nstk).hF t k ∧
            Keep (certOf β W W2 Bc c.nstk) t k ((certOf β W W2 Bc c.nstk).hF t k) := by
        intro h
        refine ⟨by rw [eh, eh, (h (binW W2 0) (binW_length _ _)).1], fun j _ => ?_⟩
        rw [es, es]
        exact (h _ (binW_length _ _)).2
      match act, hk3 with
      | none, hk3 => exact same (fun j hj => hk3 j hj hk)
      | some (k0, some s), hk3 =>
        simp only [] at hk3 ⊢
        by_cases hkk : k0 = k
        swap
        · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)]
          exact same (fun j hj => by
            have := hk3 j hj hk
            rw [ifn _ _ hkk] at this
            exact this)
        rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)]
        have hc : ∀ j : List Bool, j.length = W2 → _ := fun j hj => by
          have := hk3 j hj hk
          rw [ifp _ _ hkk] at this
          exact this
        have h1 := hc (binW W2 0) (binW_length _ _)
        have hnum : num (wv β W2 2 (binW W (t + 1)) k) = num (wv β W2 2 (binW W t) k) + 1 := by
          have := num_succW (wv β W2 2 (binW W t) k) (by rw [← h1.1]; exact h1.2.1)
          rw [h1.1]
          exact this
        refine ⟨by rw [eh, eh, hnum], ?_, fun j hj => ?_⟩
        · rw [es, eh]
          have hw := binW_num (wv β W2 2 (binW W t) k)
          rw [wv_length] at hw
          rw [hw]
          exact (hc _ (wv_length _ _ _ _ _)).2.2.1 rfl
        · rw [es, es]
          rw [eh] at hj
          refine (hc _ (binW_length _ _)).2.2.2 (fun he => ?_)
          have := congrArg num he
          rw [num_binW _ _ (by omega)] at this
          omega
      | some (k0, none), hk3 =>
        simp only [] at hk3 ⊢
        by_cases hkk : k0 = k
        swap
        · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)]
          exact same (fun j hj => by
            have := hk3 j hj hk
            rw [ifn _ _ hkk] at this
            exact this)
        rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)]
        have hc : ∀ j : List Bool, j.length = W2 → _ := fun j hj => by
          have := hk3 j hj hk
          rw [ifp _ _ hkk] at this
          exact this
        have h1 := hc (binW W2 0) (binW_length _ _)
        refine ⟨by rw [eh, eh, h1.1, num_pred0], fun j hj => ?_⟩
        rw [es, es]
        rw [eh] at hj
        refine (hc _ (binW_length _ _)).2 (fun he => ?_)
        have := congrArg num he
        rw [num_binW _ _ (by omega), num_pred0] at this
        omega
  · show decPc (sv β Bc 0 (binW W (2 ^ W - 1)) 0 []) = none
    rw [hF.1]; rfl
  · show (if c.kout < c.nstk then num (wv β W2 2 (binW W (2 ^ W - 1)) c.kout) else 0) = 1
    rw [ifp _ _ hF.2.1, hF.2.2.1, num_binW _ _ h2pos]
  · show (if c.kout < c.nstk then sv β Bc 3 (binW W (2 ^ W - 1)) c.kout (binW W2 0) else 0) = 1
    rw [ifp _ _ hF.2.1]
    exact hF.2.2.2

/-! ## Completeness of the check: the oracle of the real run -/

/-- The oracle of a certificate. -/
def βof (C : Cert2) (W2 : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool
  | 0, t, _, _, i => decide (i < encPc (C.pcF (num t)))
  | 1, t, _, _, i => decide (i < C.stF (num t))
  | 2, t, k, _, i => (binW W2 (C.hF (num t) k)).getD i false
  | _ + 3, t, k, j, i => decide (i < C.symF (num t) k (num j))

theorem count_lt (v : ℕ) : ∀ B : ℕ,
    ((List.range B).filter (fun i => decide (i < v))).length = min v B := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : B < v
    · simp [h]; omega
    · simp [h]; omega

theorem map_getD_range (w : List Bool) :
    (List.range w.length).map (fun i => w.getD i false) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_49
private theorem wm__gh_jkivilin_2cb50f54_49 : True := trivial

theorem sv_pc (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 0 t k j = min (encPc (C.pcF (num t))) Bc := count_lt _ _
theorem sv_st (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 1 t k j = min (C.stF (num t)) Bc := count_lt _ _
theorem sv_sym (C : Cert2) (W2 Bc : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) :
    sv (βof C W2) Bc 3 t k j = min (C.symF (num t) k (num j)) Bc := count_lt _ _
theorem wv_h (C : Cert2) (W2 : ℕ) (t : List Bool) (k : ℕ) :
    wv (βof C W2) W2 2 t k = binW W2 (C.hF (num t) k) := by
  have := map_getD_range (binW W2 (C.hF (num t) k))
  rw [binW_length] at this
  exact this

theorem num_succW' : ∀ w : List Bool, num w + 1 < 2 ^ w.length → num (succW w) = num w + 1
  | [], h => by simp [num] at h
  | false :: w, _ => by simp [succW, num]; omega
  | true :: w, h => by
    have h' : num w + 1 < 2 ^ w.length := by
      simp only [num, ite_true, List.length_cons, pow_succ] at h
      omega
    have := num_succW' w h'
    simp only [succW, num, Bool.false_eq_true, ite_false, ite_true, this]
    omega

theorem succW_binW (W2 h : ℕ) (hh : h + 1 < 2 ^ W2) : succW (binW W2 h) = binW W2 (h + 1) := by
  apply num_inj
  · rw [succW_length, binW_length, binW_length]
  · have h1 : num (binW W2 h) = h := num_binW _ _ (by omega)
    rw [num_succW' _ (by rw [h1, binW_length]; exact hh), h1, num_binW _ _ hh]

theorem pred0_binW (W2 h : ℕ) (hh : h < 2 ^ W2) : pred0 (binW W2 h) = binW W2 (h - 1) := by
  apply num_inj
  · rw [pred0_length, binW_length, binW_length]
  · rw [num_pred0, num_binW _ _ hh, num_binW _ _ (by omega)]

theorem el_ge (S : List ℕ) (j : ℕ) (h : S.length ≤ j) : el S j = 0 := by
  unfold el
  exact List.getD_eq_default _ _ (by rw [List.length_reverse]; exact h)

theorem stk_out (c : Code) (input : List ℕ) (k t : ℕ) (hk : ¬ k < c.nstk) : stk c input k t = [] := by
  unfold stk
  exact List.getD_eq_default _ _ (by rw [R_len]; omega)

/-- Completeness of the check: the oracle of the real run passes every check, when the small
values are at most `Bc` and the heights fit `W2` bits. -/
theorem chk_complete (c : Code) (input : List ℕ) (W W2 Bc : ℕ)
    (hpc : ∀ t, encPc (R c input t).pc ≤ Bc) (hst : ∀ t, (R c input t).state ≤ Bc)
    (hsy : ∀ t k j, el (stk c input k t) j ≤ Bc)
    (hh : ∀ t k, t < 2 ^ W → (stk c input k t).length + 1 < 2 ^ W2)
    (hout : c.outputsWithin input (2 ^ W - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = W) (hj : j.length = W2) :
    ChkInit c input (βof (realC2 c input) W2) W W2 Bc u ∧
      ChkStep c (βof (realC2 c input) W2) W2 Bc t j ∧
      ChkFinal c (βof (realC2 c input) W2) W W2 Bc := by
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have e0 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 0 t' k' j' = encPc (R c input (num t')).pc := fun t' k' j' => by
    rw [sv_pc]; exact Nat.min_eq_left (hpc _)
  have e1 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 1 t' k' j' = (R c input (num t')).state := fun t' k' j' => by
    rw [sv_st]; exact Nat.min_eq_left (hst _)
  have e3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool),
      sv (βof (realC2 c input) W2) Bc 3 t' k' j' = el (stk c input k' (num t')) (num j') :=
    fun t' k' j' => by
      rw [sv_sym]; exact Nat.min_eq_left (hsy _ _ _)
  have e2 : ∀ (t' : List Bool) (k' : ℕ),
      wv (βof (realC2 c input) W2) W2 2 t' k' = binW W2 (stk c input k' (num t')).length :=
    fun t' k' => wv_h _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- the initial row
    have hz : num (binW W 0) = 0 := num_binW W 0 hpos
    refine ⟨by rw [e0, hz]; rfl, by rw [e1, hz]; rfl, fun k hk => ?_⟩
    have hs0 : stk c input k (num (binW W 0)) = stk0 c input k := by rw [hz]; rfl
    by_cases hkin : k = c.kin
    · rw [ifp _ _ hkin]
      have hst0 : stk0 c input k = input := by
        rw [stk0_eq, ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩)]
      have hinl : input.length + 1 < 2 ^ W2 := by
        have := hh 0 k hpos
        rw [stk_zero, hst0] at this
        exact this
      refine ⟨by rw [e2, hs0, hst0], fun hu => ?_⟩
      rw [e3, hs0, hst0, num_binW _ _ (by omega)]
    · rw [ifn _ _ hkin]
      have hst0 : stk0 c input k = [] := by
        rw [stk0_eq, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm)]
      rw [e2, hs0, hst0]
      rfl
  · -- one step
    intro hsn
    have hτ : num (succW t) = num t + 1 := num_succW t hsn
    have hτlt : num t < 2 ^ W := by have := num_lt t; rw [ht] at this; exact this
    have hti : tiW (βof (realC2 c input) W2) W2 Bc c.nstk t
        = fun k => topIndex (stk c input k (num t)) := by
      funext k
      unfold tiW
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, e2, e3, topIndex_el]
        have hl := hh (num t) k hτlt
        rw [num_binW _ _ (by omega), pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      · rw [ifn _ _ hk, stk_out c input k _ hk]
        rfl
    have hact : astep c.prog (decPc (sv (βof (realC2 c input) W2) Bc 0 t 0 []))
        (sv (βof (realC2 c input) W2) Bc 1 t 0 []) (tiW (βof (realC2 c input) W2) W2 Bc c.nstk t)
        = actR c input (num t) := by
      unfold actR
      rw [e0, e1, decPc_encPc, hti]
    rw [hact]
    have hR := R_succ c input (num t)
    refine ⟨by rw [e0, hτ, hR], by rw [e1, hτ, hR], fun k hk => ?_⟩
    have hs := stk_succ c input k (num t)
    have hl := hh (num t) k hτlt
    have hjl : num j < 2 ^ W2 := by have := num_lt j; rw [hj] at this; exact this
    simp only [e2, e3, hτ]
    generalize (actR c input (num t)).2.2 = act at hs
    match act, hs with
    | none, hs =>
      simp only [] at hs ⊢
      rw [hs]
      exact ⟨rfl, rfl⟩
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_cons]
      refine ⟨(succW_binW _ _ hl).symm, by rw [num_binW _ _ hl]; omega, fun he => ?_, fun hne => ?_⟩
      · have : num j = (stk c input k (num t)).length := by
          rw [he, num_binW _ _ (by omega)]
        rw [this, el_cons_top]
      · have hnj : num j ≠ (stk c input k (num t)).length := by
          intro he
          apply hne
          apply num_inj _ _ (by rw [hj, binW_length])
          rw [he, num_binW _ _ (by omega)]
        rcases Nat.lt_or_ge (num j) (stk c input k (num t)).length with h | h
        · exact el_cons_lt s _ _ h
        · rw [el_ge _ _ (by rw [List.length_cons]; omega), el_ge _ _ h]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_tail]
      refine ⟨(pred0_binW _ _ (by omega)).symm, fun hne => ?_⟩
      have hnj : num j ≠ (stk c input k (num t)).length - 1 := by
        intro he
        apply hne
        apply num_inj _ _ (by rw [hj, pred0_length, binW_length])
        rw [he, pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      rcases Nat.lt_or_ge (num j) ((stk c input k (num t)).length - 1) with h | h
      · exact el_tail _ _ h
      · rw [el_ge _ _ (by rw [List.length_tail]; exact h), el_ge _ _ (by omega)]
  · -- the last row
    have hT : num (binW W (2 ^ W - 1)) = 2 ^ W - 1 := num_binW _ _ (by omega)
    have hpcT : (R c input (2 ^ W - 1)).pc = none := hout.1
    have hstk : stk c input c.kout (2 ^ W - 1) = [1] := hout.2
    have hk : c.kout < c.nstk := by
      by_contra hk
      rw [stk_out c input _ _ hk] at hstk
      exact absurd hstk (by simp)
    refine ⟨by rw [e0, hT, hpcT]; rfl, hk, by rw [e2, hT, hstk]; rfl, ?_⟩
    rw [e3, hT, hstk]
    have h0 : num (binW W2 0) = 0 := num_binW _ _ (Nat.pow_pos (by norm_num))
    rw [h0]
    rfl

/-! ## Bounds on the real run -/

/-- The numbers an instruction can produce. -/
def nums : Instr → List ℕ
  | .push _ tbl next => next :: tbl
  | .pop _ tbl _ next => next :: tbl
  | .peek _ tbl _ next => next :: tbl
  | .load tbl next => next :: tbl
  | .branch tbl n1 n2 => n1 :: n2 :: tbl
  | .goto tbl => tbl
  | .halt => []

/-- A bound on every program counter, state and pushed symbol of a code. -/
def bnd (c : Code) : ℕ := (c.pc₀ :: c.state₀ :: c.prog.flatMap nums).foldr max 1

theorem le_foldr_max (b : ℕ) : ∀ (l : List ℕ), b ≤ l.foldr max b ∧ ∀ a ∈ l, a ≤ l.foldr max b
  | [] => ⟨Nat.le_refl _, fun a ha => absurd ha List.not_mem_nil⟩
  | x :: l => by
    obtain ⟨h1, h2⟩ := le_foldr_max b l
    refine ⟨h1.trans (Nat.le_max_right _ _), fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_max_left _ _
    · exact (h2 a h).trans (Nat.le_max_right _ _)

theorem getD_le (tbl : List ℕ) (B : ℕ) (h : ∀ a ∈ tbl, a ≤ B) (i : ℕ) : tbl.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : tbl[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_getElem? hi)

theorem aex_bound (i : Instr) (B v : ℕ) (ti : ℕ → ℕ) (hN : ∀ a ∈ nums i, a ≤ B) (hv : v ≤ B) :
    (∀ m, (aex i v ti).1 = some m → m ≤ B) ∧ (aex i v ti).2.1 ≤ B ∧
      ∀ k s, (aex i v ti).2.2 = some (k, some s) → s ≤ B := by
  cases i with
  | push k tbl next =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => ?_⟩
    · injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
    · injection hs with hs; injection hs with _ hs; injection hs with hs
      rw [← hs]; exact getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _
  | pop k tbl w next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => ?_⟩
    · injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
    · injection hs with hs; injection hs with _ hs; exact absurd hs (by simp)
  | peek k tbl w next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
  | load tbl next =>
    refine ⟨fun m hm => ?_, getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _,
      fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]; exact hN _ (by simp [nums])
  | branch tbl n1 n2 =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm
    rw [← hm]
    split
    · exact hN _ (by simp [nums])
    · exact hN _ (by simp [nums])
  | goto tbl =>
    refine ⟨fun m hm => ?_, hv, fun k' s hs => absurd hs (by simp [aex])⟩
    injection hm with hm; rw [← hm]
    exact getD_le _ _ (fun a ha => hN a (by simp [nums, ha])) _
  | halt =>
    exact ⟨fun m hm => absurd hm (by simp [aex]), hv, fun k' s hs => absurd hs (by simp [aex])⟩

theorem astep_bound (c : Code) (pc : Option ℕ) (v : ℕ) (ti : ℕ → ℕ) (hv : v ≤ bnd c) :
    (∀ m, (astep c.prog pc v ti).1 = some m → m ≤ bnd c) ∧ (astep c.prog pc v ti).2.1 ≤ bnd c ∧
      ∀ k s, (astep c.prog pc v ti).2.2 = some (k, some s) → s ≤ bnd c := by
  unfold astep
  cases pc with
  | none => exact ⟨fun m hm => absurd hm (by simp), hv, fun k s hs => absurd hs (by simp)⟩
  | some n =>
    dsimp only
    cases hi : c.prog[n]? with
    | none => exact ⟨fun m hm => absurd hm (by simp), hv, fun k s hs => absurd hs (by simp)⟩
    | some i =>
      refine aex_bound i _ v ti (fun a ha => ?_) hv
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_50
      refine (le_foldr_max 1 _).2 a ?_
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨i, List.mem_of_getElem? hi, ha⟩))

private theorem wm__gh_jkivilin_2cb50f54_50 : True := trivial

theorem run_bound (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) : ∀ t,
    (∀ m, (R c input t).pc = some m → m ≤ bnd c) ∧ (R c input t).state ≤ bnd c ∧
      ∀ k, ∀ a ∈ stk c input k t, a ≤ bnd c := by
  have hb := le_foldr_max 1 (c.pc₀ :: c.state₀ :: c.prog.flatMap nums)
  intro t
  induction t with
  | zero =>
    refine ⟨fun m hm => ?_, (by show c.state₀ ≤ _; exact hb.2 _ (by simp)), fun k a ha => ?_⟩
    · have : some c.pc₀ = some m := hm
      injection this with this
      rw [← this]; exact hb.2 _ (by simp)
    · rw [stk_zero, stk0_eq] at ha
      split at ha
      · exact (hin a ha).trans hb.1
      · exact absurd ha List.not_mem_nil
  | succ t ih =>
    obtain ⟨_, i2, i3⟩ := ih
    have hA := astep_bound c (R c input t).pc (R c input t).state
      (fun k => topIndex (stk c input k t)) i2
    have hR := R_succ c input t
    refine ⟨fun m hm => hA.1 m (by rw [hR] at hm; exact hm), by rw [hR]; exact hA.2.1,
      fun k a ha => ?_⟩
    have hs := stk_succ c input k t
    have hA3 := hA.2.2
    change ∀ k s, (actR c input t).2.2 = some (k, some s) → s ≤ bnd c at hA3
    generalize (actR c input t).2.2 = act at hs hA3
    match act, hs, hA3 with
    | none, hs, _ => rw [hs] at ha; exact i3 k a ha
    | some (k0, some s), hs, hA3 =>
      simp only [] at hs
      split at hs
      · rw [hs] at ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact hA3 k0 a rfl
        · exact i3 k a h
      · rw [hs] at ha; exact i3 k a ha
    | some (k0, none), hs, _ =>
      simp only [] at hs
      split at hs
      · rw [hs] at ha; exact i3 k a (List.mem_of_mem_tail ha)
      · rw [hs] at ha; exact i3 k a ha

theorem el_le (S : List ℕ) (B j : ℕ) (h : ∀ a ∈ S, a ≤ B) : el S j ≤ B := by
  unfold el
  exact getD_le _ _ (fun a ha => h a (List.mem_reverse.mp ha)) _

theorem height_bound (c : Code) (input : List ℕ) (k : ℕ) : ∀ t,
    (stk c input k t).length ≤ input.length + t := by
  intro t
  induction t with
  | zero =>
    rw [stk_zero, stk0_eq]
    split <;> simp
  | succ t ih =>
    have := height_succ_le c input k t
    omega

/-- Meyer's collapse at the level of bit oracles: the code accepts within `2^W - 1` steps
exactly when some oracle passes every check. -/
theorem meyer_oracle (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) (W : ℕ) :
    c.outputsWithin input (2 ^ W - 1) [1] ↔
      ∃ β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool, ∀ (t j : List Bool) (u : ℕ),
        t.length = W → j.length = W + input.length + 2 →
          ChkInit c input β W (W + input.length + 2) (bnd c + 1) u ∧
          ChkStep c β (W + input.length + 2) (bnd c + 1) t j ∧
          ChkFinal c β W (W + input.length + 2) (bnd c + 1) := by
  have hbig : ∀ m, m ≤ input.length + 2 ^ W → m + 1 < 2 ^ (W + input.length + 2) := by
    intro m hm
    have h1 : input.length + 1 ≤ 2 ^ input.length := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have e : 2 ^ (W + input.length + 2) = 2 ^ W * 2 ^ input.length * 4 := by
      rw [pow_add, pow_add]; norm_num
    have h3 : 2 ^ input.length ≤ 2 ^ W * 2 ^ input.length := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : 2 ^ W ≤ 2 ^ W * 2 ^ input.length := Nat.le_mul_of_pos_right _ (by omega)
    rw [e]
    omega
  constructor
  · intro hout
    have hrb := run_bound c input hin
    refine ⟨βof (realC2 c input) (W + input.length + 2), fun t j u ht hj =>
      chk_complete c input W _ _ (fun t' => ?_) (fun t' => ((hrb t').2.1).trans (Nat.le_succ _))
        (fun t' k j' => (el_le _ _ _ ((hrb t').2.2 k)).trans (Nat.le_succ _))
        (fun t' k ht' => hbig _ ((height_bound c input k t').trans (Nat.add_le_add_left ht'.le _))) hout t j u ht hj⟩
    cases hp : (R c input t').pc with
    | none => exact Nat.zero_le _
    | some m => exact Nat.succ_le_succ ((hrb t').1 m hp)
  · rintro ⟨β, hall⟩
    have hV := chk_sound c input β W (W + input.length + 2) (bnd c + 1) (by omega)
      (by have := hbig input.length (Nat.le_add_right _ _); omega) hall
    exact (meyer_core2 c input (2 ^ W - 1)).mp ⟨_, hV⟩

/-! # M1: the checks as Boolean functions -/

def actKind : Option (ℕ × Option ℕ) → ℕ
  | none => 0
  | some (_, some _) => 1
  | some (_, none) => 2

def actK : Option (ℕ × Option ℕ) → ℕ
  | none => 0
  | some (k, _) => k

def actS : Option (ℕ × Option ℕ) → ℕ
  | some (_, some s) => s
  | _ => 0

def sameB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool) (k : ℕ)
    (j : List Bool) : Bool :=
  decide (wv β W2 2 t' k = wv β W2 2 t k) && decide (sv β Bc 3 t' k j = sv β Bc 3 t k j)

def pushB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool) (k : ℕ)
    (j : List Bool) (s : ℕ) : Bool :=
  decide (wv β W2 2 t' k = succW (wv β W2 2 t k)) && !decide (num (wv β W2 2 t' k) = 0) &&
    decide (j = wv β W2 2 t k → sv β Bc 3 t' k j = s) &&
    decide (j ≠ wv β W2 2 t k → sv β Bc 3 t' k j = sv β Bc 3 t k j)

def popB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool) (k : ℕ)
    (j : List Bool) : Bool :=
  decide (wv β W2 2 t' k = pred0 (wv β W2 2 t k)) &&
    decide (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 t' k j = sv β Bc 3 t k j)

def stackB (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (j : List Bool) (kind ak as k : ℕ) : Bool :=
  if kind = 0 then sameB β W2 Bc t t' k j
  else if kind = 1 then (if ak = k then pushB β W2 Bc t t' k j as else sameB β W2 Bc t t' k j)
  else (if ak = k then popB β W2 Bc t t' k j else sameB β W2 Bc t t' k j)

def chkStepB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : Bool :=
  decide (num (succW t) = 0) ||
    (decide (sv β Bc 0 (succW t) 0 [] = encPc (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) (tiW β W2 Bc c.nstk t)).1) &&
      decide (sv β Bc 1 (succW t) 0 [] = (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) (tiW β W2 Bc c.nstk t)).2.1) &&
      (List.range c.nstk).all (fun k => stackB β W2 Bc t (succW t) j
        (actKind (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
          (tiW β W2 Bc c.nstk t)).2.2)
        (actK (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
          (tiW β W2 Bc c.nstk t)).2.2)
        (actS (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
          (tiW β W2 Bc c.nstk t)).2.2) k))

theorem sameB_iff (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (k : ℕ) (j : List Bool) : sameB β W2 Bc t t' k j = true ↔
      (wv β W2 2 t' k = wv β W2 2 t k ∧ sv β Bc 3 t' k j = sv β Bc 3 t k j) := by
  unfold sameB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

theorem pushB_iff (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (k : ℕ) (j : List Bool) (s : ℕ) : pushB β W2 Bc t t' k j s = true ↔
      (wv β W2 2 t' k = succW (wv β W2 2 t k) ∧ num (wv β W2 2 t' k) ≠ 0 ∧
        (j = wv β W2 2 t k → sv β Bc 3 t' k j = s) ∧
        (j ≠ wv β W2 2 t k → sv β Bc 3 t' k j = sv β Bc 3 t k j)) := by
  unfold pushB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc, and_assoc]

theorem popB_iff (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ) (t t' : List Bool)
    (k : ℕ) (j : List Bool) : popB β W2 Bc t t' k j = true ↔
      (wv β W2 2 t' k = pred0 (wv β W2 2 t k) ∧
        (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 t' k j = sv β Bc 3 t k j)) := by
  unfold popB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

theorem stackB_none (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (ak as k : ℕ) :
    stackB β W2 Bc t t' j 0 ak as k = sameB β W2 Bc t t' k j := by
  unfold stackB; rw [ifp _ _ rfl]

theorem stackB_push (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (ak as k : ℕ) :
    stackB β W2 Bc t t' j 1 ak as k
      = if ak = k then pushB β W2 Bc t t' k j as else sameB β W2 Bc t t' k j := by
  unfold stackB; rw [ifn _ _ (by decide), ifp _ _ rfl]

theorem stackB_pop (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (ak as k : ℕ) :
    stackB β W2 Bc t t' j 2 ak as k
      = if ak = k then popB β W2 Bc t t' k j else sameB β W2 Bc t t' k j := by
  unfold stackB; rw [ifn _ _ (by decide), ifn _ _ (by decide)]

theorem chkStepB_iff (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : chkStepB c β W2 Bc t j = true ↔ ChkStep c β W2 Bc t j := by
  unfold chkStepB ChkStep
  generalize astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 [])
    (tiW β W2 Bc c.nstk t) = a
  obtain ⟨a1, a2, act⟩ := a
  rw [Bool.or_eq_true, decide_eq_true_eq, or_iff_not_imp_left]
  apply imp_congr_right
  intro _
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, and_assoc,
    List.all_eq_true]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have key : ∀ k, stackB β W2 Bc t (succW t) j (actKind act) (actK act) (actS act) k = true ↔
      (match act with
      | none => wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, some s) =>
        if k0 = k then
          wv β W2 2 (succW t) k = succW (wv β W2 2 t k) ∧ num (wv β W2 2 (succW t) k) ≠ 0 ∧
            (j = wv β W2 2 t k → sv β Bc 3 (succW t) k j = s) ∧
            (j ≠ wv β W2 2 t k → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j
      | some (k0, none) =>
        if k0 = k then
          wv β W2 2 (succW t) k = pred0 (wv β W2 2 t k) ∧
            (j ≠ pred0 (wv β W2 2 t k) → sv β Bc 3 (succW t) k j = sv β Bc 3 t k j)
        else wv β W2 2 (succW t) k = wv β W2 2 t k ∧
          sv β Bc 3 (succW t) k j = sv β Bc 3 t k j) := by
    intro k
    rcases act with _ | ⟨k0, _ | s⟩
    · show stackB β W2 Bc t (succW t) j 0 0 0 k = true ↔ _
      rw [stackB_none, sameB_iff]
    · show stackB β W2 Bc t (succW t) j 2 k0 0 k = true ↔ _
      rw [stackB_pop]
      by_cases hkk : k0 = k
      · simp only []
        rw [ifp _ _ hkk, ifp _ _ hkk, popB_iff]
      · simp only []
        rw [ifn _ _ hkk, ifn _ _ hkk, sameB_iff]
    · show stackB β W2 Bc t (succW t) j 1 k0 s k = true ↔ _
      rw [stackB_push]
      by_cases hkk : k0 = k
      · simp only []
        rw [ifp _ _ hkk, ifp _ _ hkk, pushB_iff]
      · simp only []
        rw [ifn _ _ hkk, ifn _ _ hkk, sameB_iff]
  constructor
  · intro h k hk
    exact (key k).mp (h k (List.mem_range.mpr hk))
  · intro h k hk
    exact (key k).mpr (h k (List.mem_range.mp hk))

def chkInitB (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (u : ℕ) : Bool :=
  decide (sv β Bc 0 (binW Wt 0) 0 [] = c.pc₀ + 1) && decide (sv β Bc 1 (binW Wt 0) 0 [] = c.state₀) &&
    (List.range c.nstk).all (fun k =>
      if k = c.kin then decide (wv β W2 2 (binW Wt 0) k = binW W2 input.length) &&
        decide (u < input.length → sv β Bc 3 (binW Wt 0) k (binW W2 u) = el input u)
      else decide (wv β W2 2 (binW Wt 0) k = binW W2 0))

theorem chkInitB_iff (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) (u : ℕ) :
    chkInitB c input β Wt W2 Bc u = true ↔ ChkInit c input β Wt W2 Bc u := by
  unfold chkInitB ChkInit
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_51
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, and_assoc,
    List.all_eq_true]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have key : ∀ k, (if k = c.kin then decide (wv β W2 2 (binW Wt 0) k = binW W2 input.length) &&
        decide (u < input.length → sv β Bc 3 (binW Wt 0) k (binW W2 u) = el input u)
      else decide (wv β W2 2 (binW Wt 0) k = binW W2 0)) = true ↔
      (if k = c.kin then wv β W2 2 (binW Wt 0) k = binW W2 input.length ∧
        (u < input.length → sv β Bc 3 (binW Wt 0) k (binW W2 u) = el input u)
      else wv β W2 2 (binW Wt 0) k = binW W2 0) := by
    intro k
    by_cases hkk : k = c.kin
    · rw [ifp _ _ hkk, ifp _ _ hkk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    · rw [ifn _ _ hkk, ifn _ _ hkk, decide_eq_true_eq]
  constructor
  · intro h k hk
    exact (key k).mp (h k (List.mem_range.mpr hk))
  · intro h k hk
    exact (key k).mpr (h k (List.mem_range.mp hk))

private theorem wm__gh_jkivilin_2cb50f54_51 : True := trivial

def chkFinalB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) : Bool :=
  decide (sv β Bc 0 (binW Wt (2 ^ Wt - 1)) 0 [] = 0) && decide (c.kout < c.nstk) &&
    decide (wv β W2 2 (binW Wt (2 ^ Wt - 1)) c.kout = binW W2 1) &&
    decide (sv β Bc 3 (binW Wt (2 ^ Wt - 1)) c.kout (binW W2 0) = 1)

theorem chkFinalB_iff (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) :
    chkFinalB c β Wt W2 Bc = true ↔ ChkFinal c β Wt W2 Bc := by
  unfold chkFinalB ChkFinal
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ## Word formulas for the calculus -/

theorem num_zero : ∀ w : List Bool, decide (num w = 0) = !w.any id
  | [] => rfl
  | b :: w => by
    have := num_zero w
    cases b
    · simp only [num, Bool.false_eq_true, ite_false, List.any_cons, id, Bool.false_or]
      rw [← this]
      simp
    · simp [num]

/-- The number of leading ones. -/
def lead (w : List Bool) : ℕ := (w.takeWhile id).length

theorem succW_eq : ∀ w : List Bool, succW w = List.replicate (lead w) false ++
    (if lead w < w.length then true :: w.drop (lead w + 1) else [])
  | [] => rfl
  | false :: w => by simp [succW, lead]
  | true :: w => by
    have ih := succW_eq w
    have hl : lead (true :: w) = lead w + 1 := by simp [lead]
    rw [succW, hl, ih, List.replicate_succ, List.length_cons]
    simp only [List.cons_append, Nat.add_lt_add_iff_right, List.drop_succ_cons]

/-- The word with every bit flipped. -/
def negW (w : List Bool) : List Bool := (List.range w.length).map (fun i => !w.getD i false)

theorem negW_eq (w : List Bool) : negW w = w.map (fun b => !b) := by
  unfold negW
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]

theorem predW_eq : ∀ w : List Bool, predW w = List.replicate (lead (negW w)) true ++
    (if lead (negW w) < w.length then false :: w.drop (lead (negW w) + 1) else [])
  | [] => rfl
  | true :: w => by simp [predW, lead, negW_eq]
  | false :: w => by
    have ih := predW_eq w
    have hl : lead (negW (false :: w)) = lead (negW w) + 1 := by simp [lead, negW_eq]
    rw [predW, hl, ih, List.replicate_succ, List.length_cons]
    simp only [List.cons_append, Nat.add_lt_add_iff_right, List.drop_succ_cons]

theorem binW_map : ∀ (Wt n : ℕ),
    binW Wt n = (List.range Wt).map (fun i => decide (n / 2 ^ i % 2 = 1))
  | 0, _ => rfl
  | Wt + 1, n => by
    rw [binW, binW_map Wt (n / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [pow_zero, Nat.div_one, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, pow_succ]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem el_map (x : List Bool) (u : ℕ) :
    el (x.map (fun b => cond b 1 0)) u
      = if u < x.length then (if x.getD (x.length - 1 - u) false = true then 1 else 0) else 0 := by
  unfold el
  rw [← List.map_reverse, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : u < x.length
  · rw [ifp _ _ h, List.getElem?_reverse (by omega),
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    cases x[x.length - 1 - u] <;> rfl
  · rw [ifn _ _ h, List.getElem?_eq_none (by rw [List.length_reverse]; omega)]
    rfl

/-! # M1: the checks in the Words calculus -/

theorem bIf {p : α → Prop} [DecidablePred p] {a b : α → Bool}
    (hp : Test e p) (ha : B e a) (hb : B e b) : B e (fun x => if p x then a x else b x) := by
  refine wEq (propIf hp ha hb) (fun x => ?_)
  show (if p x then [a x] else [b x]) = [if p x then a x else b x]
  split <;> rfl

/-- One division by the first component. -/
noncomputable def dv (y : Word) : Word :=
  pairB (unpairB y).1 (un ((unpairB y).2.length / (unpairB y).1.length))

theorem dv_time : WordTime dv :=
  realize (wEq (wPair (wFst wId) (nDiv (wLen (wSnd wId)) (wLen (wFst wId)))) (fun _ => rfl))

theorem dv_len (y : Word) : (dv y).length ≤ y.length + 1 := by
  have h := unpairB_length y
  unfold dv
  rw [pairB_length, un_length]
  have := Nat.div_le_self (unpairB y).2.length (unpairB y).1.length
  omega

theorem dv_iter (n t : ℕ) : ∀ k, dv^[k] (pairB (un n) (un t)) = pairB (un n) (un (t / n ^ k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold dv
    rw [unpairB_pairB]
    simp only [un_length]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]

/-- `t / n^k` with all three computed. -/
theorem nDivPow {t n k : α → ℕ} (ht : N e t) (hn : N e n) (hk : N e k) :
    N e (fun x => t x / n x ^ k x) := by
  have hi : WordTime (fun s => dv^[((unpairB s).1).length] ((unpairB s).2)) :=
    cpt_iter dv_time 1 dv_len cpt_unpairB1 cpt_unpairB2
  refine wEq (wSnd (wOne (wPair hk (wPair hn ht)) hi)) (fun x => ?_)
  show (unpairB (dv^[((unpairB (pairB (un (k x)) (pairB (un (n x)) (un (t x))))).1).length]
    ((unpairB (pairB (un (k x)) (pairB (un (n x)) (un (t x))))).2))).2 = _
  rw [unpairB_pairB]
  simp only [un_length]
  rw [dv_iter, unpairB_pairB]

theorem dImp {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hp : Test e p) (hq : Test e q) :
    Test e (fun y => p y → q y) := by
  refine wEq (bOr (bNot hp) hq) (fun y => ?_)
  by_cases h1 : p y <;> by_cases h2 : q y <;> simp [h1, h2]

theorem tNot {p : α → Prop} [DecidablePred p] (hp : Test e p) : Test e (fun y => ¬ p y) := by
  refine wEq (bNot hp) (fun y => ?_)
  by_cases h1 : p y <;> simp [h1]

theorem bAllFin (n : ℕ) {f : ℕ → α → Bool} (h : ∀ k, B e (f k)) :
    B e (fun y => (List.range n).all (fun k => f k y)) := by
  induction n with
  | zero => exact wEq (bK true) (fun _ => rfl)
  | succ n ih =>
    refine wEq (bAnd ih (h n)) (fun y => ?_)
    simp [List.range_succ, List.all_append]

theorem nTbl (tbl : List ℕ) : ∀ {m : α → ℕ}, N e m → N e (fun y => tbl.getD (m y) 0) := by
  induction tbl with
  | nil => intro m _; exact wEq (nK 0) (fun _ => by simp)
  | cons a l ih =>
    intro m hm
    refine wEq (nIf (nEq hm (nK 0)) (nK a) (ih (nSub hm (nK 1)))) (fun y => ?_)
    dsimp only
    cases h : m y with
    | zero => simp
    | succ k => simp

/-- A query word, padded to length `Nq`. -/
noncomputable def Qw (x : Word) (Nq f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) : Word :=
  padq Nq (pairB x (pairB (un f) (pairB t (pairB (un k) (pairB j (un i))))))

/-- The oracle a circuit code stands for. -/
noncomputable def βq (code x : Word) (Nq : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i => evq (code, Qw x Nq f t k j i)

theorem bBeta {cd' xi : α → Word} {nq : α → ℕ} (hcode : W e cd') (hx : W e xi) (hNq : N e nq)
    (f k : ℕ) {t j : α → Word} {i : α → ℕ} (ht : W e t) (hj : W e j) (hi : N e i) :
    B e (fun y => βq (cd' y) (xi y) (nq y) f (t y) k (j y) (i y)) := by
  have hin := wPair hx (wPair (nK (e := e) f) (wPair ht (wPair (nK (e := e) k) (wPair hj hi))))
  have hq : W e (fun y => Qw (xi y) (nq y) f (t y) k (j y) (i y)) :=
    wEq (wApp (nSub (nSub hNq (nK 1)) (wLen hin)) (wApp (wK [false]) hin)) (fun _ => rfl)
  exact bRel cpt_evq hcode hq

theorem filter_len (p : ℕ → Bool) (l : List ℕ) :
    (l.flatMap (fun i => if p i = true then [true] else [])).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    cases p a
    · simp
    · simp; omega

theorem nSv {cd' xi : α → Word} {nq : α → ℕ} (hcode : W e cd') (hx : W e xi) (hNq : N e nq)
    (f k Bc : ℕ) {t j : α → Word} (ht : W e t) (hj : W e j) :
    N e (fun y => sv (βq (cd' y) (xi y) (nq y)) Bc f (t y) k (j y)) := by
  have hb := bBeta (wLift hcode) (wLift hx) (wLift hNq) f k (wLift ht) (wLift hj) (wIndex (e := e))
  have h := wLen (wRange (n := fun _ => Bc)
    (f := fun i y => if βq (cd' y) (xi y) (nq y) f (t y) k (j y) i = true then [true] else [])
    (nK Bc) (propIf (bTrue hb) (wK [true]) (wK [])))
  refine wEq h (fun y => ?_)
  dsimp only
  rw [filter_len]
  rfl

theorem wWv {cd' xi : α → Word} {nq : α → ℕ} (hcode : W e cd') (hx : W e xi) (hNq : N e nq)
    (k : ℕ) {w2 : α → ℕ} {t : α → Word} (hW2 : N e w2) (ht : W e t) :
    W e (fun y => wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (t y) k) :=
  bMap (n := w2) (f := fun i y => βq (cd' y) (xi y) (nq y) 2 (t y) k [] i) hW2
    (bBeta (wLift hcode) (wLift hx) (wLift hNq) 2 k (wLift ht) (wK []) (wIndex (e := e)))

theorem nLead {w : α → Word} (hw : W e w) : N e (fun y => lead (w y)) :=
  wEq (wLen (wOne hw cpt_hd)) (fun _ => rfl)

theorem wSucc {w : α → Word} (hw : W e w) : W e (fun y => succW (w y)) := by
  have hl := nLead hw
  refine wEq (wApp (wRepeat hl false) (propIf (nLt hl (wLen hw))
    (wApp (wK [true]) (wDrop (nAdd hl (nK 1)) hw)) (wK []))) (fun y => ?_)
  rw [succW_eq]
  rfl

theorem wNeg {w : α → Word} (hw : W e w) : W e (fun y => negW (w y)) :=
  bMap (n := fun y => (w y).length) (f := fun i y => !(w y).getD i false) (wLen hw)
    (bNot (bGet (wLift hw) (wIndex (e := e))))

theorem wPredW {w : α → Word} (hw : W e w) : W e (fun y => predW (w y)) := by
  have hl := nLead (wNeg hw)
  refine wEq (wApp (wRepeat hl true) (propIf (nLt hl (wLen hw))
    (wApp (wK [false]) (wDrop (nAdd hl (nK 1)) hw)) (wK []))) (fun y => ?_)
  rw [predW_eq]
  rfl

theorem tZero {w : α → Word} (hw : W e w) : Test e (fun y => num (w y) = 0) :=
  wEq (bNot (bAny hw)) (fun y => by dsimp only; rw [num_zero])

theorem wPred0 {w : α → Word} (hw : W e w) : W e (fun y => pred0 (w y)) :=
  wEq (propIf (tZero hw) hw (wPredW hw)) (fun _ => rfl)

theorem wBin {wt n : α → ℕ} (hWt : N e wt) (hn : N e n) : W e (fun y => binW (wt y) (n y)) := by
  refine wEq (bMap (n := wt) (f := fun i y => decide (n y / 2 ^ i % 2 = 1)) hWt
    (nEq (nMod (nDivPow (wLift hn) (nK 2) (wIndex (e := e))) (nK 2)) (nK 1))) (fun y => ?_)
  rw [binW_map]

/-- The five numbers of a step result as one word. -/
noncomputable def enc5 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) : Word :=
  pairB (un (encPc r.1)) (pairB (un r.2.1) (pairB (un (actKind r.2.2))
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_52
    (pairB (un (actK r.2.2)) (un (actS r.2.2)))))

set_option linter.unusedSimpArgs false in
theorem wAex (i : Instr) {v : α → ℕ} {ti : ℕ → α → ℕ} (hv : N e v) (hti : ∀ k, N e (ti k)) :
    W e (fun y => enc5 (aex i (v y) (fun k => ti k y))) := by
  cases i with
  | push k tbl next =>
    exact wEq (wPair (nK (next + 1)) (wPair hv (wPair (nK 1) (wPair (nK k) (nTbl tbl hv)))))
      (fun _ => rfl)
  | pop k tbl w next =>
    exact wEq (wPair (nK (next + 1)) (wPair (nTbl tbl (nAdd (nMul hv (nK w)) (hti k)))
      (wPair (nK 2) (wPair (nK k) (nK 0))))) (fun _ => rfl)
  | peek k tbl w next =>
    exact wEq (wPair (nK (next + 1)) (wPair (nTbl tbl (nAdd (nMul hv (nK w)) (hti k)))
      (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | load tbl next =>
    exact wEq (wPair (nK (next + 1)) (wPair (nTbl tbl hv)
      (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | branch tbl n1 n2 =>
    refine wEq (wPair (nAdd (nIf (nEq (nTbl tbl hv) (nK 0)) (nK n2) (nK n1)) (nK 1))
      (wPair hv (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun y => ?_)
    show _ = enc5 (some (if tbl.getD (v y) 0 ≠ 0 then n1 else n2), v y, none)
    by_cases h : tbl.getD (v y) 0 = 0 <;> simp [enc5, encPc, actKind, actK, actS, h]
  | goto tbl =>
    exact wEq (wPair (nAdd (nTbl tbl hv) (nK 1)) (wPair hv
      (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | halt =>
    exact wEq (wPair (nK 0) (wPair hv (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)

/-- The step result by a search through the program for the instruction at `p - 1`. -/
def selI : List Instr → ℕ → ℕ → ℕ → (ℕ → ℕ) → Option ℕ × ℕ × Option (ℕ × Option ℕ)
  | [], _, _, v, _ => (none, v, none)
  | i :: l, off, p, v, ti => if p = off + 1 then aex i v ti else selI l (off + 1) p v ti

private theorem wm__gh_jkivilin_2cb50f54_52 : True := trivial

theorem selI_spec (v : ℕ) (ti : ℕ → ℕ) : ∀ (l : List Instr) (off p : ℕ),
    selI l off p v ti = match (if off < p then l[p - off - 1]? else none) with
      | none => (none, v, none)
      | some i => aex i v ti := by
  intro l
  induction l with
  | nil => intro off p; simp [selI]
  | cons i l ih =>
    intro off p
    rw [selI]
    by_cases h : p = off + 1
    · rw [ifp _ _ h, h, ifp _ _ (Nat.lt_succ_self off)]
      simp
    · rw [ifn _ _ h, ih]
      by_cases h2 : off < p
      · have h3 : off + 1 < p := by omega
        have h4 : p - off - 1 = (p - (off + 1) - 1) + 1 := by omega
        rw [ifp _ _ h2, ifp _ _ h3, h4, List.getElem?_cons_succ]
      · have h3 : ¬ off + 1 < p := by omega
        rw [ifn _ _ h2, ifn _ _ h3]

theorem astep_selI (prog : List Instr) (p v : ℕ) (ti : ℕ → ℕ) :
    astep prog (decPc p) v ti = selI prog 0 p v ti := by
  rw [selI_spec]
  cases p with
  | zero => rfl
  | succ n =>
    rw [ifp _ _ (Nat.succ_pos n)]
    show astep prog (some n) v ti = _
    unfold astep
    simp only [Nat.add_sub_cancel, Nat.sub_zero]

theorem wSelI {p v : α → ℕ} {ti : ℕ → α → ℕ} (hp : N e p) (hv : N e v) (hti : ∀ k, N e (ti k)) :
    ∀ (l : List Instr) (off : ℕ),
      W e (fun y => enc5 (selI l off (p y) (v y) (fun k => ti k y))) := by
  intro l
  induction l with
  | nil =>
    intro off
    exact wEq (wPair (nK 0) (wPair hv (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | cons i l ih =>
    intro off
    refine wEq (propIf (nEq hp (nK (off + 1))) (wAex i hv hti) (ih (off + 1))) (fun y => ?_)
    show _ = enc5 (if p y = off + 1 then _ else _)
    split <;> rfl

theorem wAstep (prog : List Instr) {p v : α → ℕ} {ti : ℕ → α → ℕ} (hp : N e p) (hv : N e v)
    (hti : ∀ k, N e (ti k)) :
    W e (fun y => enc5 (astep prog (decPc (p y)) (v y) (fun k => ti k y))) :=
  wEq (wSelI hp hv hti prog 0) (fun y => by rw [astep_selI])

theorem enc5_1 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (enc5 r)).1 = un (encPc r.1) := by
  unfold enc5; rw [unpairB_pairB]
theorem enc5_2 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (enc5 r)).2).1 = un r.2.1 := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB]
theorem enc5_3 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (unpairB (enc5 r)).2).2).1 = un (actKind r.2.2) := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]
theorem enc5_4 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (unpairB (unpairB (enc5 r)).2).2).2).1 = un (actK r.2.2) := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB, unpairB_pairB]
theorem enc5_5 (r : Option ℕ × ℕ × Option (ℕ × Option ℕ)) :
    (unpairB (unpairB (unpairB (unpairB (enc5 r)).2).2).2).2 = un (actS r.2.2) := by
  unfold enc5; rw [unpairB_pairB, unpairB_pairB, unpairB_pairB, unpairB_pairB]

/-- The step check is a polynomial-time Boolean function of its parts. -/
theorem chkStep_B (c : Code) (Bc : ℕ) {cd' xi t j : α → Word} {nq w2 : α → ℕ} (hcode : W e cd')
    (hx : W e xi) (hNq : N e nq) (hW2 : N e w2) (ht : W e t) (hj : W e j) :
    B e (fun y => chkStepB c (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (j y)) := by
  have S : ∀ (f k : ℕ) {tt jj : α → Word}, W e tt → W e jj →
      N e (fun y => sv (βq (cd' y) (xi y) (nq y)) Bc f (tt y) k (jj y)) :=
    fun f k _ _ h1 h2 => nSv hcode hx hNq f k Bc h1 h2
  have Wv : ∀ (k : ℕ) {tt : α → Word}, W e tt →
      W e (fun y => wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (tt y) k) :=
    fun k _ h => wWv hcode hx hNq k hW2 h
  have ht' : W e (fun y => succW (t y)) := wSucc ht
  have hti : ∀ k, N e (fun y => tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y) k) := by
    intro k
    by_cases hk : k < c.nstk
    · refine wEq (nIf (tZero (Wv k ht)) (nK 0)
        (nAdd (S 3 k ht (wPred0 (Wv k ht))) (nK 1))) (fun y => ?_)
      dsimp only
      unfold tiW
      rw [ifp _ _ hk]
    · refine wEq (nK 0) (fun y => ?_)
      dsimp only
      unfold tiW
      rw [ifn _ _ hk]
  have hE := wAstep c.prog (S 0 0 ht (wK [])) (S 1 0 ht (wK [])) hti
  have hA1 : N e (fun y => encPc (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).1) :=
    wEq (wFst hE) (fun y => enc5_1 _)
  have hA2 : N e (fun y => (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.1) :=
    wEq (wFst (wSnd hE)) (fun y => enc5_2 _)
  have hKind : N e (fun y => actKind (astep c.prog
      (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) :=
    wEq (wFst (wSnd (wSnd hE))) (fun y => enc5_3 _)
  have hAk : N e (fun y => actK (astep c.prog
      (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) :=
    wEq (wFst (wSnd (wSnd (wSnd hE)))) (fun y => enc5_4 _)
  have hAs : N e (fun y => actS (astep c.prog
      (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
      (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
      (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) :=
    wEq (wSnd (wSnd (wSnd (wSnd hE)))) (fun y => enc5_5 _)
  have bSame : ∀ k, B e (fun y => sameB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (Wv k ht)) (nEq (S 3 k ht' hj) (S 3 k ht hj))
  have bPush : ∀ k, B e (fun y => pushB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (succW (t y))
      k (j y) (actS (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2)) :=
    fun k => bAnd (bAnd (bAnd (wSame (Wv k ht') (wSucc (Wv k ht))) (bNot (tZero (Wv k ht'))))
      (dImp (wSame hj (Wv k ht)) (nEq (S 3 k ht' hj) hAs)))
      (dImp (tNot (wSame hj (Wv k ht))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bPop : ∀ k, B e (fun y => popB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (wPred0 (Wv k ht)))
      (dImp (tNot (wSame hj (wPred0 (Wv k ht)))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bStack : ∀ k, B e (fun y => stackB (βq (cd' y) (xi y) (nq y)) (w2 y) Bc (t y)
      (succW (t y)) (j y)
      (actKind (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2)
      (actK (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2)
      (actS (astep c.prog (decPc (sv (βq (cd' y) (xi y) (nq y)) Bc 0 (t y) 0 []))
        (sv (βq (cd' y) (xi y) (nq y)) Bc 1 (t y) 0 [])
        (tiW (βq (cd' y) (xi y) (nq y)) (w2 y) Bc c.nstk (t y))).2.2) k) :=
    fun k => bIf (nEq hKind (nK 0)) (bSame k)
      (bIf (nEq hKind (nK 1)) (bIf (nEq hAk (nK k)) (bPush k) (bSame k))
        (bIf (nEq hAk (nK k)) (bPop k) (bSame k)))
  exact bOr (tZero ht')
    (bAnd (bAnd (nEq (S 0 0 ht' (wK [])) hA1) (nEq (S 1 0 ht' (wK [])) hA2))
      (bAllFin c.nstk bStack))

theorem num_ones : ∀ m : ℕ, num (List.replicate m true) = 2 ^ m - 1
  | 0 => rfl
  | m + 1 => by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [List.replicate_succ, num, num_ones m, pow_succ]
    simp only [ite_true]
    omega

theorem binW_ones (m : ℕ) : binW m (2 ^ m - 1) = List.replicate m true := by
  have h := binW_num (List.replicate m true)
  rw [List.length_replicate, num_ones] at h
  exact h

/-- The final check is a polynomial-time Boolean function of its parts. -/
theorem chkFinal_B (c : Code) (Bc : ℕ) {cd' xi : α → Word} {nq wt w2 : α → ℕ} (hcode : W e cd')
    (hx : W e xi) (hNq : N e nq) (hWt : N e wt) (hW2 : N e w2) :
    B e (fun y => chkFinalB c (βq (cd' y) (xi y) (nq y)) (wt y) (w2 y) Bc) := by
  have hT : W e (fun y => binW (wt y) (2 ^ wt y - 1)) :=
    wEq (wRepeat hWt true) (fun y => (binW_ones _).symm)
  exact bAnd (bAnd (bAnd (nEq (nSv hcode hx hNq 0 0 Bc hT (wK [])) (nK 0)) (bK (decide (c.kout < c.nstk))))
    (wSame (wWv hcode hx hNq c.kout hW2 hT) (wBin hW2 (nK 1))))
    (nEq (nSv hcode hx hNq 3 c.kout Bc hT (wBin hW2 (nK 0))) (nK 1))

/-- The initial check, with the input read off the input word. -/
theorem chkInit_B (c : Code) (Bc : ℕ) {cd' xi : α → Word} {nq wt w2 u : α → ℕ} (hcode : W e cd')
    (hx : W e xi) (hNq : N e nq) (hWt : N e wt) (hW2 : N e w2) (hu : N e u) :
    B e (fun y => chkInitB c ((xi y).map (fun b => cond b 1 0)) (βq (cd' y) (xi y) (nq y))
      (wt y) (w2 y) Bc (u y)) := by
  have hz : W e (fun y => binW (wt y) 0) := wBin hWt (nK 0)
  have hn : N e (fun y => (xi y).length) := wLen hx
  have hel : N e (fun y => if u y < (xi y).length then
      (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0) :=
    nIf (nLt hu hn) (nIf (bTrue (bGet hx (nSub (nSub hn (nK 1)) hu))) (nK 1) (nK 0)) (nK 0)
  have hk : ∀ k, B e (fun y =>
      if k = c.kin then decide (wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (binW (wt y) 0) k
          = binW (w2 y) (xi y).length) &&
        decide (u y < (xi y).length → sv (βq (cd' y) (xi y) (nq y)) Bc 3 (binW (wt y) 0) k
          (binW (w2 y) (u y)) = (if u y < (xi y).length then
            (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0))
      else decide (wv (βq (cd' y) (xi y) (nq y)) (w2 y) 2 (binW (wt y) 0) k = binW (w2 y) 0)) := by
    intro k
    by_cases hkk : k = c.kin
    · refine wEq (bAnd (wSame (wWv hcode hx hNq k hW2 hz) (wBin hW2 hn))
        (dImp (nLt hu hn) (nEq (nSv hcode hx hNq 3 k Bc hz (wBin hW2 hu)) hel))) (fun y => ?_)
      dsimp only
      rw [ifp _ _ hkk]
    · refine wEq (wSame (wWv hcode hx hNq k hW2 hz) (wBin hW2 (nK 0))) (fun y => ?_)
      dsimp only
      rw [ifn _ _ hkk]
  refine wEq (bAnd (bAnd (nEq (nSv hcode hx hNq 0 0 Bc hz (wK [])) (nK (c.pc₀ + 1)))
    (nEq (nSv hcode hx hNq 1 0 Bc hz (wK [])) (nK c.state₀))) (bAllFin c.nstk hk)) (fun y => ?_)
  dsimp only
  unfold chkInitB
  simp only [List.length_map, el_map]

/-! # M2: a simulator of the fixed code in the calculus -/

/-- The `i`-th tail of an encoded list. -/
noncomputable def tlI (i : ℕ) (w : Word) : Word := (fun t : Word => (unpairB t).2)^[i] w

/-- The `k`-th entry of an encoded list of words, the empty word beyond its end. -/
noncomputable def itemW (k : ℕ) (lv : Word) : Word := (unpairB (tlI k lv)).1

theorem itemW_enc (l : List Word) (k : ℕ) : itemW k (encList id l) = l.getD k [] := by
  unfold itemW tlI
  rw [encDrop]
  by_cases h : k < l.length
  · rw [List.drop_eq_getElem_cons h, encCons, unpairB_pairB, List.getD_eq_getElem _ _ h]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_53
    rfl

private theorem wm__gh_jkivilin_2cb50f54_53 : True := trivial

theorem wItem {k : α → ℕ} {lv : α → Word} (hk : N e k) (hl : W e lv) :
    W e (fun x => itemW (k x) (lv x)) := by
  have htl : W e (fun x => tlI (k x) (lv x)) := by
    refine wEq (wTwo hk hl (fun n s => (fun t : Word => (unpairB t).2)^[n.length] s)
      (fun hu hv => cpt_iter cpt_unpairB2 0
        (fun y => by have := unpairB_length y; omega) hu hv)) (fun x => ?_)
    simp only [un_length]
    rfl
  exact wFst htl

/-- One multiplication cut at the cap. -/
noncomputable def cpw (y : Word) : Word :=
  pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1
    (un (min ((unpairB (unpairB y).2).2.length * (unpairB (unpairB y).2).1.length)
      (unpairB y).1.length)))

theorem cpw_time : WordTime cpw :=
  realize (wEq (wPair (wFst wId) (wPair (wFst (wSnd wId))
    (nMin (nMul (wLen (wSnd (wSnd wId))) (wLen (wFst (wSnd wId)))) (wLen (wFst wId)))))
    (fun _ => rfl))

theorem cap_arith (n k C : ℕ) : min (min (n ^ k) C * n) C = min (n ^ (k + 1)) C := by
  rw [pow_succ]
  rcases Nat.le_total (n ^ k) C with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h1 : C ≤ C * n := Nat.le_mul_of_pos_right C h0
      have h2 : C * n ≤ n ^ k * n := Nat.mul_le_mul_right n h
      rw [Nat.min_eq_right h1, Nat.min_eq_right (h1.trans h2)]

theorem cpw_iter (c : Word) (n : ℕ) : ∀ k, cpw^[k] (pairB c (pairB (un n) (un (min 1 c.length))))
    = pairB c (pairB (un n) (un (min (n ^ k) c.length))) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold cpw
    rw [unpairB_pairB, unpairB_pairB]
    simp only [un_length]
    rw [cap_arith]

/-- `min (n^k) c` with all three computed. -/
theorem nCapPow {n k c : α → ℕ} (hn : N e n) (hk : N e k) (hc : N e c) :
    N e (fun x => min (n x ^ k x) (c x)) := by
  have hi : WordTime (fun s => cpw^[((unpairB s).1).length] ((unpairB s).2)) := by
    refine cpt_iterMeasure cpw_time (fun y => (unpairB y).1.length + 2) 2 ?_ ?_ ?_
      cpt_unpairB1 cpt_unpairB2
    · intro y
      show (unpairB (cpw y)).1.length + 2 ≤ _
      unfold cpw
      rw [unpairB_pairB]
    · intro y
      have h1 := unpairB_length y
      have h2 := unpairB_length (unpairB y).2
      unfold cpw
      rw [pairB_length, pairB_length, un_length]
      omega
    · intro y
      have h1 := unpairB_length y
      show (unpairB y).1.length + 2 ≤ _
      omega
  refine wEq (wSnd (wSnd (wOne (wPair hk (wPair hc (wPair hn (nMin (nK 1) hc)))) hi)))
    (fun x => ?_)
  show (unpairB (unpairB (cpw^[((unpairB (pairB (un (k x))
      (pairB (un (c x)) (pairB (un (n x)) (un (min 1 (c x))))))).1).length]
    ((unpairB (pairB (un (k x))
      (pairB (un (c x)) (pairB (un (n x)) (un (min 1 (c x))))))).2))).2).2 = _
  rw [unpairB_pairB]
  simp only [un_length]
  have h := cpw_iter (un (c x)) (n x) (k x)
  rw [un_length] at h
  rw [h, unpairB_pairB, unpairB_pairB]

/-- A stack as a word: its height in unary, then its entries. -/
noncomputable def entryOf (st : List ℕ) : Word := pairB (un st.length) (encList un st)

noncomputable def encT (S : List (List ℕ)) : Word := encList id (S.map entryOf)

/-- A configuration as a word. -/
noncomputable def encC (cfg : Cfg) : Word :=
  pairB (un (encPc cfg.pc)) (pairB (un cfg.state) (encT cfg.stk))

noncomputable def setW : ℕ → Word → Word → Word
  | 0, new, tup => pairB new (unpairB tup).2
  | k + 1, new, tup => pairB (unpairB tup).1 (setW k new (unpairB tup).2)

theorem setW_enc : ∀ (k : ℕ) (new : Word) (l : List Word), k < l.length →
    setW k new (encList id l) = encList id (l.set k new) := by
  intro k
  induction k with
  | zero =>
    intro new l hl
    cases l with
    | nil => simp at hl
    | cons a l => rw [encCons, setW, unpairB_pairB, List.set_cons_zero, encCons]; rfl
  | succ k ih =>
    intro new l hl
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [encCons, setW, unpairB_pairB, List.set_cons_succ, encCons,
        ih new l (by simpa using hl)]

noncomputable def newE (kind as : ℕ) (en : Word) : Word :=
  if kind = 1 then pairB (un ((unpairB en).1.length + 1)) (pairB (un as) (unpairB en).2)
  else pairB (un ((unpairB en).1.length - 1)) (unpairB (unpairB en).2).2

theorem newE_push (s : ℕ) (st : List ℕ) : newE 1 s (entryOf st) = entryOf (s :: st) := by
  unfold newE entryOf
  rw [ifp _ _ rfl, unpairB_pairB, un_length, encCons, List.length_cons]

theorem newE_pop (kind as : ℕ) (hk : kind ≠ 1) (st : List ℕ) :
    newE kind as (entryOf st) = entryOf st.tail := by
  unfold newE entryOf
  rw [ifn _ _ hk, unpairB_pairB, un_length]
  cases st with
  | nil => rfl
  | cons a st => rw [encCons, unpairB_pairB]; rfl

noncomputable def updT (kind ak as : ℕ) (tup : Word) : ℕ → Word
  | 0 => tup
  | n + 1 => if ak = n then setW n (newE kind as (itemW n tup)) tup else updT kind ak as tup n

theorem updT_miss (kind ak as : ℕ) (tup : Word) : ∀ n, n ≤ ak → updT kind ak as tup n = tup := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [updT, ifn _ _ (by omega)]; exact ih (by omega)

theorem updT_hit (kind ak as : ℕ) (tup : Word) : ∀ n, ak < n →
    updT kind ak as tup n = setW ak (newE kind as (itemW ak tup)) tup := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [updT]
    by_cases hk : ak = n
    · rw [ifp _ _ hk, hk]
    · rw [ifn _ _ hk]; exact ih (by omega)

/-- The stacks after an action, on words. -/
noncomputable def actT (nstk kind ak as : ℕ) (tup : Word) : Word :=
  if kind = 0 then tup else updT kind ak as tup nstk

theorem map_set' (f : List ℕ → Word) : ∀ (S : List (List ℕ)) (k : ℕ) (a : List ℕ),
    (S.map f).set k (f a) = (S.set k a).map f := by
  intro S
  induction S with
  | nil => intro k a; simp
  | cons b S ih =>
    intro k a
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.map_cons, List.set_cons_succ, List.set_cons_succ, List.map_cons, ih]

theorem item_encT (S : List (List ℕ)) (k : ℕ) (hk : k < S.length) :
    itemW k (encT S) = entryOf (S.getD k []) := by
  unfold encT
  rw [itemW_enc, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
    List.getD_eq_getElem _ _ hk]

theorem actT_enc (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) :
    actT S.length (actKind act) (actK act) (actS act) (encT S) = encT (applyAct act S) := by
  rcases act with _ | ⟨k, _ | s⟩
  · rfl
  · show (if (2 : ℕ) = 0 then _ else updT 2 k 0 (encT S) S.length) = encT (S.set k (S.getD k []).tail)
    rw [ifn _ _ (by decide)]
    by_cases hk : k < S.length
    · rw [updT_hit _ _ _ _ _ hk, item_encT S k hk, newE_pop 2 0 (by decide)]
      unfold encT
      rw [setW_enc _ _ _ (by rw [List.length_map]; exact hk), map_set']
    · rw [updT_miss _ _ _ _ _ (by omega), List.set_eq_of_length_le (by omega)]
  · show (if (1 : ℕ) = 0 then _ else updT 1 k s (encT S) S.length) = encT (S.set k (s :: S.getD k []))
    rw [ifn _ _ (by decide)]
    by_cases hk : k < S.length
    · rw [updT_hit _ _ _ _ _ hk, item_encT S k hk, newE_push]
      unfold encT
      rw [setW_enc _ _ _ (by rw [List.length_map]; exact hk), map_set']
    · rw [updT_miss _ _ _ _ _ (by omega), List.set_eq_of_length_le (by omega)]

/-- The top index of stack `k`, on words. -/
noncomputable def tiT (tup : Word) (k : ℕ) : ℕ :=
  if (unpairB (itemW k tup)).2 = [] then 0
  else (unpairB (unpairB (itemW k tup)).2).1.length + 1

theorem tiT_enc (S : List (List ℕ)) (k : ℕ) : tiT (encT S) k = topIndex (S.getD k []) := by
  unfold tiT
  by_cases hk : k < S.length
  · rw [item_encT S k hk]
    unfold entryOf
    rw [unpairB_pairB]
    cases S.getD k [] with
    | nil => rfl
    | cons a st =>
      rw [encCons, ifn _ _ (by simp [pairBits]), unpairB_pairB, un_length]
      rfl
  · have h1 : itemW k (encT S) = [] := by
      unfold encT
      rw [itemW_enc, List.getD_eq_default _ _ (by rw [List.length_map]; omega)]
    rw [h1, List.getD_eq_default _ _ (by omega)]
    rfl

/-- One step of the code on configuration words. -/
noncomputable def gsim (c : Code) (y : Word) : Word :=
  pairB (un (encPc (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
      (tiT (unpairB (unpairB y).2).2)).1))
    (pairB (un (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
        (tiT (unpairB (unpairB y).2).2)).2.1)
      (actT c.nstk
        (actKind (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
          (tiT (unpairB (unpairB y).2).2)).2.2)
        (actK (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
          (tiT (unpairB (unpairB y).2).2)).2.2)
        (actS (astep c.prog (decPc (unpairB y).1.length) (unpairB (unpairB y).2).1.length
          (tiT (unpairB (unpairB y).2).2)).2.2)
        (unpairB (unpairB y).2).2))

theorem gsim_enc (c : Code) (cfg : Cfg) (h : cfg.stk.length = c.nstk) :
    gsim c (encC cfg) = encC (step c.prog cfg) := by
  have ht : tiT (encT cfg.stk) = fun k => topIndex (cfg.stk.getD k []) := funext (tiT_enc _)
  unfold gsim encC
  rw [unpairB_pairB, unpairB_pairB]
  simp only [un_length]
  rw [decPc_encPc, ht, ← h, actT_enc, step_eq]

theorem wSetW : ∀ (k : ℕ) {new tup : α → Word}, W e new → W e tup →
    W e (fun y => setW k (new y) (tup y)) := by
  intro k
  induction k with
  | zero => intro new tup hn ht; exact wEq (wPair hn (wSnd ht)) (fun _ => rfl)
  | succ k ih => intro new tup hn ht; exact wEq (wPair (wFst ht) (ih hn (wSnd ht))) (fun _ => rfl)

theorem wNewE {kind as : α → ℕ} {en : α → Word} (hk : N e kind) (ha : N e as) (he : W e en) :
    W e (fun y => newE (kind y) (as y) (en y)) :=
  wEq (propIf (nEq hk (nK 1))
    (wPair (nAdd (wLen (wFst he)) (nK 1)) (wPair ha (wSnd he)))
    (wPair (nSub (wLen (wFst he)) (nK 1)) (wSnd (wSnd he)))) (fun _ => rfl)

theorem wUpdT {kind ak as : α → ℕ} {tup : α → Word} (hk : N e kind) (hak : N e ak) (ha : N e as)
    (ht : W e tup) : ∀ n, W e (fun y => updT (kind y) (ak y) (as y) (tup y) n) := by
  intro n
  induction n with
  | zero => exact ht
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_54
  | succ n ih =>
    exact wEq (propIf (nEq hak (nK n)) (wSetW n (wNewE hk ha (wItem (nK n) ht)) ht) ih)
      (fun _ => rfl)

private theorem wm__gh_jkivilin_2cb50f54_54 : True := trivial

theorem nTiT {tup : α → Word} (ht : W e tup) (k : ℕ) : N e (fun y => tiT (tup y) k) := by
  have h := wSnd (wItem (nK (e := e) k) ht)
  exact wEq (nIf (wSame h (wK [])) (nK 0) (nAdd (wLen (wFst h)) (nK 1))) (fun _ => rfl)

theorem gsim_time (c : Code) : WordTime (gsim c) := by
  have hp : N (id : Word → Word) (fun y => (unpairB y).1.length) := wLen (wFst wId)
  have hv : N (id : Word → Word) (fun y => (unpairB (unpairB y).2).1.length) :=
    wLen (wFst (wSnd wId))
  have htup : W (id : Word → Word) (fun y => (unpairB (unpairB y).2).2) := wSnd (wSnd wId)
  have hE := wAstep c.prog hp hv (nTiT htup)
  have hA1 := wEq (wFst hE) (fun y => enc5_1 _)
  have hA2 := wEq (wFst (wSnd hE)) (fun y => enc5_2 _)
  have hKind := wEq (wFst (wSnd (wSnd hE))) (fun y => enc5_3 _)
  have hAk := wEq (wFst (wSnd (wSnd (wSnd hE)))) (fun y => enc5_4 _)
  have hAs := wEq (wSnd (wSnd (wSnd (wSnd hE)))) (fun y => enc5_5 _)
  have hact := propIf (nEq hKind (nK 0)) htup (wUpdT hKind hAk hAs htup c.nstk)
  exact realize (wEq (wPair hA1 (wPair hA2 hact)) (fun _ => rfl))

/-! ## The simulator on the real run -/

theorem set_len : ∀ (l : List Word) (k : ℕ) (a : Word), k < l.length →
    (encList id (l.set k a)).length + 2 * (l.getD k []).length
      = (encList id l).length + 2 * a.length := by
  intro l
  induction l with
  | nil => intro k a h; simp at h
  | cons b l ih =>
    intro k a h
    cases k with
    | zero =>
      rw [List.set_cons_zero, encCons, encCons, pairB_length, pairB_length]
      show 2 * a.length + _ + 1 + 2 * b.length = 2 * b.length + _ + 1 + 2 * a.length
      omega
    | succ k =>
      have := ih k a (by simpa using h)
      rw [List.set_cons_succ, encCons, encCons, pairB_length, pairB_length]
      show _ + 2 * (l.getD k []).length = _
      omega

theorem entry_len (st : List ℕ) :
    (entryOf st).length = 2 * st.length + (encList un st).length + 1 := by
  unfold entryOf; rw [pairB_length, un_length]

theorem entry_push (s : ℕ) (st : List ℕ) :
    (entryOf (s :: st)).length = (entryOf st).length + 2 * s + 3 := by
  rw [entry_len, entry_len, encCons, pairB_length, un_length, List.length_cons]; omega

theorem entry_tail (st : List ℕ) : (entryOf st.tail).length ≤ (entryOf st).length := by
  cases st with
  | nil => exact Nat.le_refl _
  | cons a st => rw [List.tail_cons, entry_push]; omega

theorem encT_act_len (act : Option (ℕ × Option ℕ)) (S : List (List ℕ)) (Bd : ℕ)
    (hs : ∀ k s, act = some (k, some s) → s ≤ Bd) :
    (encT (applyAct act S)).length ≤ (encT S).length + 2 * (2 * Bd + 3) := by
  have key : ∀ (k : ℕ) (st : List ℕ), k < S.length →
      (encT (S.set k st)).length + 2 * (entryOf (S.getD k [])).length
        = (encT S).length + 2 * (entryOf st).length := by
    intro k st hk
    unfold encT
    have := set_len (S.map entryOf) k (entryOf st) (by rw [List.length_map]; exact hk)
    rw [map_set', List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
      List.getElem_map] at this
    rw [List.getD_eq_getElem _ _ hk]
    exact this
  rcases act with _ | ⟨k, _ | s⟩
  · exact Nat.le_add_right _ _
  · show (encT (S.set k (S.getD k []).tail)).length ≤ _
    by_cases hk : k < S.length
    · have h1 := key k (S.getD k []).tail hk
      have h2 := entry_tail (S.getD k [])
      omega
    · rw [List.set_eq_of_length_le (by omega)]; omega
  · show (encT (S.set k (s :: S.getD k []))).length ≤ _
    by_cases hk : k < S.length
    · have h1 := key k (s :: S.getD k []) hk
      have h2 := entry_push s (S.getD k [])
      have h3 := hs k s rfl
      omega
    · rw [List.set_eq_of_length_le (by omega)]; omega

theorem encC_len (cfg : Cfg) :
    (encC cfg).length = 2 * encPc cfg.pc + 2 * cfg.state + (encT cfg.stk).length + 2 := by
  unfold encC; rw [pairB_length, pairB_length, un_length, un_length]; omega

theorem R_step (c : Code) (input : List ℕ) (t : ℕ) :
    R c input (t + 1) = step c.prog (R c input t) := by
  unfold R Code.run
  rw [Function.iterate_succ_apply']

theorem grow (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) (t : ℕ) :
    (encC (R c input (t + 1))).length ≤ (encC (R c input t)).length + (8 * bnd c + 8) := by
  have hrb := run_bound c input hin t
  have hA := astep_bound c (R c input t).pc (R c input t).state
    (fun k => topIndex (stk c input k t)) hrb.2.1
  have hR := R_succ c input t
  have hT := encT_act_len (actR c input t).2.2 (R c input t).stk (bnd c) hA.2.2
  have hpc : encPc (actR c input t).1 ≤ bnd c + 1 := by
    cases hp : (actR c input t).1 with
    | none => exact Nat.zero_le _
    | some m => exact Nat.succ_le_succ (hA.1 m hp)
  have hst : (actR c input t).2.1 ≤ bnd c := hA.2.1
  rw [encC_len, encC_len, hR]
  simp only []
  omega

/-- One step, cut at the growth of the real run. -/
noncomputable def gcut (c : Code) (y : Word) : Word := (gsim c y).take (y.length + (8 * bnd c + 8))

theorem gcut_time (c : Code) : WordTime (gcut c) := by
  obtain ⟨g, hg, hge⟩ : W (id : Word → Word) (gsim c) := ⟨_, gsim_time c, fun _ => rfl⟩
  have h : W (id : Word → Word) (gsim c) := ⟨g, hg, hge⟩
  exact realize (wEq (wTake (nAdd (wLen wId) (nK (8 * bnd c + 8))) h) (fun _ => rfl))

theorem sim_iter (c : Code) (input : List ℕ) (hin : ∀ a ∈ input, a ≤ 1) : ∀ t,
    (gcut c)^[t] (encC (c.init input)) = encC (R c input t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold gcut
    rw [gsim_enc c _ (R_len c input t), ← R_step,
      List.take_of_length_le (grow c input hin t)]

theorem wSim (c : Code) {cnt : α → ℕ} {arg : α → Word} (hc : N e cnt) (ha : W e arg) :
    W e (fun y => (gcut c)^[cnt y] (arg y)) := by
  have hi : WordTime (fun s => (gcut c)^[((unpairB s).1).length] ((unpairB s).2)) :=
    cpt_iter (gcut_time c) (8 * bnd c + 8)
      (fun y => by unfold gcut; rw [List.length_take]; omega) cpt_unpairB1 cpt_unpairB2
  refine wEq (wOne (wPair hc ha) hi) (fun x => ?_)
  show (gcut c)^[((unpairB (pairB (un (cnt x)) (arg x))).1).length]
    ((unpairB (pairB (un (cnt x)) (arg x))).2) = _
  rw [unpairB_pairB]
  simp only [un_length]

/-! ## Binary to unary under a cap -/

/-- The number of a word, each power of two cut at `cap`. -/
noncomputable def numU (cap : ℕ) (w : Word) : ℕ :=
  ((List.range w.length).flatMap
    (fun i => if w.getD i false = true then un (min (2 ^ i) cap) else [])).length

theorem num_snoc : ∀ (l : List Bool) (a : Bool),
    num (l ++ [a]) = num l + (if a then 2 ^ l.length else 0)
  | [], a => by cases a <;> simp [num]
  | b :: l, a => by
    have := num_snoc l a
    rw [List.cons_append, num, num, this, List.length_cons, pow_succ]
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> omega

theorem numU_eq (cap : ℕ) (w : Word) (h : 2 ^ w.length ≤ cap) : numU cap w = num w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append, List.length_cons, List.length_nil] at h
    have hl : 2 ^ l.length ≤ cap :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans h
    unfold numU at ih ⊢
    rw [List.length_append, List.length_cons, List.length_nil, List.range_succ,
      List.flatMap_append, List.length_append, num_snoc]
    have e1 : (List.range l.length).flatMap
        (fun i => if (l ++ [a]).getD i false = true then un (min (2 ^ i) cap) else [])
        = (List.range l.length).flatMap
          (fun i => if l.getD i false = true then un (min (2 ^ i) cap) else []) := by
      apply List.flatMap_congr
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD]
    have e2 : (l ++ [a]).getD l.length false = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    rw [e1, ih hl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2]
    cases a
    · simp
    · simp only [ite_true, un_length]
      rw [Nat.min_eq_left hl]

theorem nNumU {cap : α → ℕ} {w : α → Word} (hc : N e cap) (hw : W e w) :
    N e (fun y => numU (cap y) (w y)) :=
  wLen (wRange (n := fun y => (w y).length)
    (f := fun i y => if (w y).getD i false = true then un (min (2 ^ i) (cap y)) else [])
    (wLen hw)
    (propIf (bTrue (bGet (wLift hw) (wIndex (e := e))))
      (nCapPow (nK 2) (wIndex (e := e)) (wLift hc)) (wK [])))

/-! ## The real oracle as a polynomial-time function of a padded query -/

/-- The input word as the machine's input symbols. -/
def xsOf (x : Word) : List ℕ := x.map (fun b => cond b 1 0)

theorem xsOf_le (x : Word) : ∀ a ∈ xsOf x, a ≤ 1 := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  cases b <;> simp

noncomputable def px (w : Word) : Word := (unpairB w).1
noncomputable def pf (w : Word) : ℕ := (unpairB (unpairB w).2).1.length
noncomputable def pt (w : Word) : Word := (unpairB (unpairB (unpairB w).2).2).1
noncomputable def pkk (w : Word) : ℕ := (unpairB (unpairB (unpairB (unpairB w).2).2).2).1.length
noncomputable def pjj (w : Word) : Word :=
  (unpairB (unpairB (unpairB (unpairB (unpairB w).2).2).2).2).1
noncomputable def pii (w : Word) : ℕ :=
  (unpairB (unpairB (unpairB (unpairB (unpairB w).2).2).2).2).2.length

/-- The inside of a query word. -/
noncomputable def inner (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) : Word :=
  pairB x (pairB (un f) (pairB t (pairB (un k) (pairB j (un i)))))

theorem parse_inner (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) :
    px (inner x f t k j i) = x ∧ pf (inner x f t k j i) = f ∧ pt (inner x f t k j i) = t ∧
      pkk (inner x f t k j i) = k ∧ pjj (inner x f t k j i) = j ∧ pii (inner x f t k j i) = i := by
  unfold px pf pt pkk pjj pii inner
  simp only [unpairB_pairB, un_length, and_self]

/-- The bit of the real certificate asked for by the inside `w` of a query, with powers of two
cut at `cap`. -/
noncomputable def Gin (c : Code) (pW : Polynomial ℕ) (cap : ℕ) (w : Word) : Bool :=
  if pf w = 0 then
    decide (pii w < (unpairB ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).1.length)
  else if pf w = 1 then
    decide (pii w < (unpairB (unpairB
      ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).1.length)
  else if pf w = 2 then
    (binW (pW.eval (px w).length + (px w).length + 2)
      (unpairB (itemW (pkk w) (unpairB (unpairB
        ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).1.length).getD (pii w) false
  else
    decide (pii w < (if numU cap (pjj w) < (unpairB (itemW (pkk w) (unpairB (unpairB
        ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).1.length
      then (itemW ((unpairB (itemW (pkk w) (unpairB (unpairB
          ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).1.length - 1
            - numU cap (pjj w))
        (unpairB (itemW (pkk w) (unpairB (unpairB
          ((gcut c)^[numU cap (pt w)] (encC (c.init (xsOf (px w)))))).2).2)).2).length
      else 0))

theorem enc_un_map (S : List ℕ) : encList un S = encList id (S.map un) := by
  unfold encList
  rw [List.flatMap_map]
  rfl

theorem item_un (S : List ℕ) (m : ℕ) : (itemW m (encList un S)).length = S.getD m 0 := by
  rw [enc_un_map, itemW_enc]
  by_cases h : m < S.length
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_55
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, un_length,
      List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem wm__gh_jkivilin_2cb50f54_55 : True := trivial

theorem el_eq (S : List ℕ) (pos : ℕ) :
    el S pos = if pos < S.length then S.getD (S.length - 1 - pos) 0 else 0 := by
  unfold el
  by_cases h : pos < S.length
  · rw [ifp _ _ h, List.getD_eq_getElem _ _ (by rw [List.length_reverse]; exact h),
      List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  · rw [ifn _ _ h, List.getD_eq_default _ _ (by rw [List.length_reverse]; omega)]

theorem entry_spec (c : Code) (input : List ℕ) (k τ : ℕ) :
    (unpairB (itemW k (encT (R c input τ).stk))).1.length = (stk c input k τ).length ∧
      (unpairB (itemW k (encT (R c input τ).stk))).2 = encList un (stk c input k τ) := by
  by_cases hk : k < c.nstk
  · rw [item_encT _ k (by rw [R_len]; exact hk)]
    unfold entryOf
    rw [unpairB_pairB, un_length]
    exact ⟨rfl, rfl⟩
  · have h1 : itemW k (encT (R c input τ).stk) = [] := by
      unfold encT
      rw [itemW_enc, List.getD_eq_default _ _ (by rw [List.length_map, R_len]; omega)]
    rw [h1, stk_out c input k τ hk]
    exact ⟨rfl, rfl⟩

/-- On the inside of a query, `Gin` is the oracle of the real run. -/
theorem Gin_correct (c : Code) (pW : Polynomial ℕ) (cap : ℕ) (x : Word) (f : ℕ) (t : Word)
    (k : ℕ) (j : Word) (i : ℕ) (ht : 2 ^ t.length ≤ cap) (hj : 2 ^ j.length ≤ cap) :
    Gin c pW cap (inner x f t k j i)
      = βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2) f t k j i := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := parse_inner x f t k j i
  unfold Gin
  rw [e1, e2, e3, e4, e5, e6, numU_eq cap t ht, numU_eq cap j hj,
    sim_iter c (xsOf x) (xsOf_le x) (num t)]
  have hc : encC (R c (xsOf x) (num t)) = pairB (un (encPc (R c (xsOf x) (num t)).pc))
      (pairB (un (R c (xsOf x) (num t)).state) (encT (R c (xsOf x) (num t)).stk)) := rfl
  rw [hc, unpairB_pairB, unpairB_pairB, un_length, un_length,
    (entry_spec c (xsOf x) k (num t)).1, (entry_spec c (xsOf x) k (num t)).2]
  rcases f with _ | _ | _ | f
  · rfl
  · rfl
  · rfl
  · show decide (i < _) = decide (i < el (stk c (xsOf x) k (num t)) (num j))
    rw [el_eq]
    by_cases h : num j < (stk c (xsOf x) k (num t)).length
    · rw [ifp _ _ h, ifp _ _ h, item_un]
    · rw [ifn _ _ h, ifn _ _ h]

/-! ## The oracle function is polynomial-time, and its language is in EXP -/

theorem wEncRange (n : ℕ) {f : ℕ → α → Word} (h : ∀ k, W e (f k)) :
    W e (fun y => encList id ((List.range n).map (fun k => f k y))) := by
  induction n with
  | zero => exact wK []
  | succ n ih =>
    refine wEq (wApp ih (wPair (h n) (wK []))) (fun y => ?_)
    rw [List.range_succ, List.map_append, encApp, List.map_cons, List.map_nil, encCons]
    rfl

theorem init_stk (c : Code) (input : List ℕ) :
    (c.init input).stk = (List.range c.nstk).map (fun k => if k = c.kin then input else []) := by
  unfold Code.init
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set, List.getElem_replicate, List.getElem_map, List.getElem_range]
    by_cases h : c.kin = i
    · simp [h]
    · simp [h, Ne.symm h]

theorem xs_flat (x : Word) : encList un (xsOf x) = (List.range x.length).flatMap
    (fun i => if x.getD i false = true then pairB (un 1) [] else pairB (un 0) []) := by
  have h := rangeGet x false
  have e : x.flatMap (fun b => pairB (un (cond b 1 0)) [])
      = ((List.range x.length).map (fun i => x.getD i false)).flatMap
        (fun b => pairB (un (cond b 1 0)) []) := by rw [h]
  unfold encList xsOf
  rw [List.flatMap_map, e, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  cases x.getD i false <;> rfl

theorem wInit (c : Code) {x : α → Word} (hx : W e x) :
    W e (fun y => encC (c.init (xsOf (x y)))) := by
  have hXs : W e (fun y => encList un (xsOf (x y))) := by
    refine wEq (wRange (n := fun y => (x y).length)
      (f := fun i y => if (x y).getD i false = true then pairB (un 1) [] else pairB (un 0) [])
      (wLen hx) (propIf (bTrue (bGet (wLift hx) (wIndex (e := e))))
        (wK (pairB (un 1) [])) (wK (pairB (un 0) [])))) (fun y => ?_)
    rw [xs_flat]
  have hen : ∀ k, W e (fun y => entryOf (if k = c.kin then xsOf (x y) else [])) := by
    intro k
    by_cases hk : k = c.kin
    · refine wEq (wPair (wLen hx) hXs) (fun y => ?_)
      rw [ifp _ _ hk]
      unfold entryOf xsOf
      rw [List.length_map]
    · refine wEq (wK (entryOf [])) (fun y => ?_)
      rw [ifn _ _ hk]
  refine wEq (wPair (nK (c.pc₀ + 1)) (wPair (nK c.state₀) (wEncRange c.nstk hen))) (fun y => ?_)
  unfold encC encT
  rw [init_stk, List.map_map]
  rfl

theorem bGin (c : Code) (pW : Polynomial ℕ) {cap : α → ℕ} {w : α → Word} (hcap : N e cap)
    (hw : W e w) : B e (fun y => Gin c pW (cap y) (w y)) := by
  have hx : W e (fun y => px (w y)) := wFst hw
  have hf : N e (fun y => pf (w y)) := wLen (wFst (wSnd hw))
  have ht : W e (fun y => pt (w y)) := wFst (wSnd (wSnd hw))
  have hk : N e (fun y => pkk (w y)) := wLen (wFst (wSnd (wSnd (wSnd hw))))
  have hj : W e (fun y => pjj (w y)) := wFst (wSnd (wSnd (wSnd (wSnd hw))))
  have hi : N e (fun y => pii (w y)) := wLen (wSnd (wSnd (wSnd (wSnd (wSnd hw)))))
  have hcfg := wSim c (nNumU hcap ht) (wInit c hx)
  have hP := wLen (wFst hcfg)
  have hV := wLen (wFst (wSnd hcfg))
  have hen := wItem hk (wSnd (wSnd hcfg))
  have hh := wLen (wFst hen)
  have hW2 := nAdd (nAdd (nPoly pW hx) (wLen hx)) (nK 2)
  have hpos := nNumU hcap hj
  exact bIf (nEq hf (nK 0)) (nLt hi hP)
    (bIf (nEq hf (nK 1)) (nLt hi hV)
    (bIf (nEq hf (nK 2)) (bGet (wBin hW2 hh) hi)
      (nLt hi (nIf (nLt hpos hh)
        (wLen (wItem (nSub (nSub hh (nK 1)) hpos) (wSnd hen))) (nK 0)))))

open PEqualNP.Library.Machines.ExpPad in
theorem hd_expPad' (q : Word) : hd (expPad q) = un (2 ^ q.length) := by
  unfold hd expPad
  induction (2 ^ q.length) with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

open PEqualNP.Library.Machines.ExpPad in
theorem dropN_expPad' (q : Word) : dropN (expPad q) = q := by
  unfold dropN expPad
  induction (2 ^ q.length) with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

/-- The language of the queries whose bit in the real certificate is true is in EXP. -/
theorem oracle_exp (c : Code) (pW : Polynomial ℕ) :
    ({q | Gin c pW (2 ^ q.length) (dropN q) = true} : Language Bool) ∈ EXP := by
  have hB : B (id : Word → Word) (fun z => Gin c pW (hd z).length (dropN (dropN z))) :=
    bGin c pW (wLen (wOne wId cpt_hd)) (wOne (wOne wId cpt_dropN) cpt_dropN)
  have hpoly : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun z : Word => Gin c pW (hd z).length (dropN (dropN z))) := by
    obtain ⟨g, ⟨m⟩, hm⟩ := hB
    have e (x : Word) : g x = [Gin c pW (hd x).length (dropN (dropN x))] := hm x
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have := m.outputsFun x
    rw [e x] at this
    exact this
  obtain ⟨p, hp⟩ := PEqualNP.Library.Machines.time_of_polyTime hpoly
  obtain ⟨k, hk⟩ := PEqualNP.Library.Universal.expTime_bound p
  have h := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    Computability.encodeBool PEqualNP.Library.Machines.ExpPad.expPad
    (fun z : Word => Gin c pW (hd z).length (dropN (dropN z)))
    (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) (fun n => p.eval n) (fun n => 2 ^ n + n + 1)
    PEqualNP.Library.Machines.ExpPad.expPad_time hp (fun _ _ hxy => eval_mono p hxy)
    (fun a => by
      show (PEqualNP.Library.Machines.ExpPad.expPad a).length ≤ _
      unfold PEqualNP.Library.Machines.ExpPad.expPad
      simp
      omega)
  refine ⟨k, fun q => Gin c pW (hd (PEqualNP.Library.Machines.ExpPad.expPad q)).length
    (dropN (dropN (PEqualNP.Library.Machines.ExpPad.expPad q))), fun q => ?_,
    PEqualNP.Library.Machines.time_mono h hk⟩
  dsimp only
  rw [hd_expPad', dropN_expPad', un_length]
  exact Iff.rfl

theorem inner_len (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ) :
    (inner x f t k j i).length
      = 2 * x.length + 2 * f + 2 * t.length + 2 * k + 2 * j.length + i + 5 := by
  unfold inner
  simp only [pairB_length, un_length]
  omega

/-- With circuits for EXP: for every query length a circuit code on which the evaluator gives
the bits of the real certificate, on all queries that fit the length. -/
theorem code_for (hE : EXP ⊆ PEqualNP.CircuitLowerBounds.PPoly) (c : Code) (pW : Polynomial ℕ) :
    ∃ sp : Polynomial ℕ, ∀ Nq : ℕ, ∃ code : Word, code.length ≤ cb Nq (sp.eval Nq) ∧
      ∀ (x : Word) (f : ℕ) (t : Word) (k : ℕ) (j : Word) (i : ℕ),
        (inner x f t k j i).length + 1 ≤ Nq →
        βq code x Nq f t k j i
          = βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2) f t k j i := by
  obtain ⟨sp, hsp⟩ := hE (oracle_exp c pW)
  refine ⟨sp, fun Nq => ?_⟩
  obtain ⟨C, hfan, hsize, hdec⟩ := hsp Nq
  obtain ⟨c0, hc0, hev⟩ := code_exists C hfan Nq (sp.eval Nq) hsize
  refine ⟨c0, hc0, fun x f t k j i hlen => ?_⟩
  have hq : (padq Nq (inner x f t k j i)).length = Nq := padq_length _ _ hlen
  have hil := inner_len x f t k j i
  show evq (c0, padq Nq (inner x f t k j i)) = _
  rw [hev _ hq]
  have h1 := hdec _ hq
  have h2 : (padq Nq (inner x f t k j i)) ∈
      ({q | Gin c pW (2 ^ q.length) (dropN q) = true} : Language Bool) ↔
      Gin c pW (2 ^ Nq) (inner x f t k j i) = true := by
    show Gin c pW (2 ^ (padq Nq (inner x f t k j i)).length)
      (dropN (padq Nq (inner x f t k j i))) = true ↔ _
    rw [hq, dropN_padq]
  rw [← Gin_correct c pW (2 ^ Nq) x f t k j i
    (Nat.pow_le_pow_right (by norm_num) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by omega))]
  exact Bool.eq_iff_iff.mpr (h1.trans h2)

/-! # M3: assembly -/

theorem chk_complete' (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (W W2 Bc : ℕ)
    (he0 : ∀ t' : List Bool, t'.length = W →
      sv β Bc 0 t' 0 [] = encPc (R c input (num t')).pc)
    (he1 : ∀ t' : List Bool, t'.length = W → sv β Bc 1 t' 0 [] = (R c input (num t')).state)
    (he2 : ∀ (t' : List Bool) (k' : ℕ), t'.length = W → k' < c.nstk →
      wv β W2 2 t' k' = binW W2 (stk c input k' (num t')).length)
    (he3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = W → k' < c.nstk →
      j'.length = W2 → sv β Bc 3 t' k' j' = el (stk c input k' (num t')) (num j'))
    (hh : ∀ t k, t < 2 ^ W → (stk c input k t).length + 1 < 2 ^ W2)
    (hout : c.outputsWithin input (2 ^ W - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = W) (hj : j.length = W2) :
    ChkInit c input β W W2 Bc u ∧ ChkStep c β W2 Bc t j ∧ ChkFinal c β W W2 Bc := by
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  have hst' : (succW t).length = W := by rw [succW_length]; exact ht
  refine ⟨?_, ?_, ?_⟩
  · -- the initial row
    have hz : num (binW W 0) = 0 := num_binW W 0 hpos
    refine ⟨by rw [he0 _ (binW_length _ _), hz]; rfl, by rw [he1 _ (binW_length _ _), hz]; rfl,
      fun k hk => ?_⟩
    have hs0 : stk c input k (num (binW W 0)) = stk0 c input k := by rw [hz]; rfl
    by_cases hkin : k = c.kin
    · rw [ifp _ _ hkin]
      have hst0 : stk0 c input k = input := by
        rw [stk0_eq, ifp _ _ (show c.kin = k ∧ c.kin < c.nstk from ⟨hkin.symm, hkin ▸ hk⟩)]
      have hinl : input.length + 1 < 2 ^ W2 := by
        have := hh 0 k hpos
        rw [stk_zero, hst0] at this
        exact this
      refine ⟨by rw [he2 _ _ (binW_length _ _) hk, hs0, hst0], fun hu => ?_⟩
      rw [he3 _ _ _ (binW_length _ _) hk (binW_length _ _), hs0, hst0, num_binW _ _ (by omega)]
    · rw [ifn _ _ hkin]
      have hst0 : stk0 c input k = [] := by
        rw [stk0_eq, ifn _ _ (show ¬ (c.kin = k ∧ c.kin < c.nstk) from fun h => hkin h.1.symm)]
      rw [he2 _ _ (binW_length _ _) hk, hs0, hst0]
      rfl
  · -- one step
    intro hsn
    have hτ : num (succW t) = num t + 1 := num_succW t hsn
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_56
    have hτlt : num t < 2 ^ W := by have := num_lt t; rw [ht] at this; exact this
    have hti : tiW β W2 Bc c.nstk t
        = fun k => topIndex (stk c input k (num t)) := by
      funext k
      unfold tiW
      by_cases hk : k < c.nstk
      · rw [ifp _ _ hk, he2 _ _ ht hk, he3 _ _ _ ht hk (by rw [pred0_length, binW_length]),
          topIndex_el]
        have hl := hh (num t) k hτlt
        rw [num_binW _ _ (by omega), pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      · rw [ifn _ _ hk, stk_out c input k _ hk]
        rfl
    have hact : astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) (tiW β W2 Bc c.nstk t)
        = actR c input (num t) := by
      unfold actR
      rw [he0 _ ht, he1 _ ht, decPc_encPc, hti]
    rw [hact]
    have hR := R_succ c input (num t)
    refine ⟨by rw [he0 _ hst', hτ, hR], by rw [he1 _ hst', hτ, hR], fun k hk => ?_⟩
    have hs := stk_succ c input k (num t)
    have hl := hh (num t) k hτlt
    have hjl : num j < 2 ^ W2 := by have := num_lt j; rw [hj] at this; exact this
    rw [he2 _ _ hst' hk, he2 _ _ ht hk, he3 _ _ _ hst' hk hj, he3 _ _ _ ht hk hj, hτ]
    generalize (actR c input (num t)).2.2 = act at hs
    match act, hs with
    | none, hs =>
      simp only [] at hs ⊢
      rw [hs]
      exact ⟨rfl, rfl⟩
    | some (k0, some s), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_cons]
      refine ⟨(succW_binW _ _ hl).symm, by rw [num_binW _ _ hl]; omega, fun he => ?_, fun hne => ?_⟩
      · have : num j = (stk c input k (num t)).length := by
          rw [he, num_binW _ _ (by omega)]
        rw [this, el_cons_top]
      · have hnj : num j ≠ (stk c input k (num t)).length := by
          intro he
          apply hne
          apply num_inj _ _ (by rw [hj, binW_length])
          rw [he, num_binW _ _ (by omega)]
        rcases Nat.lt_or_ge (num j) (stk c input k (num t)).length with h | h
        · exact el_cons_lt s _ _ h
        · rw [el_ge _ _ (by rw [List.length_cons]; omega), el_ge _ _ h]
    | some (k0, none), hs =>
      simp only [] at hs ⊢
      by_cases hkk : k0 = k
      swap
      · rw [ifn _ _ (show ¬ (k0 = k ∧ k0 < c.nstk) from fun h => hkk h.1)] at hs
        rw [ifn _ _ hkk, hs]
        exact ⟨rfl, rfl⟩
      rw [ifp _ _ (show k0 = k ∧ k0 < c.nstk from ⟨hkk, hkk ▸ hk⟩)] at hs
      rw [ifp _ _ hkk, hs, List.length_tail]
      refine ⟨(pred0_binW _ _ (by omega)).symm, fun hne => ?_⟩
      have hnj : num j ≠ (stk c input k (num t)).length - 1 := by
        intro he
        apply hne
        apply num_inj _ _ (by rw [hj, pred0_length, binW_length])
        rw [he, pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
      rcases Nat.lt_or_ge (num j) ((stk c input k (num t)).length - 1) with h | h
      · exact el_tail _ _ h
      · rw [el_ge _ _ (by rw [List.length_tail]; exact h), el_ge _ _ (by omega)]
  · -- the last row
    have hT : num (binW W (2 ^ W - 1)) = 2 ^ W - 1 := num_binW _ _ (by omega)
    have hpcT : (R c input (2 ^ W - 1)).pc = none := hout.1
    have hstk : stk c input c.kout (2 ^ W - 1) = [1] := hout.2
    have hk : c.kout < c.nstk := by
      by_contra hk
      rw [stk_out c input _ _ hk] at hstk
      exact absurd hstk (by simp)
    refine ⟨by rw [he0 _ (binW_length _ _), hT, hpcT]; rfl, hk,
      by rw [he2 _ _ (binW_length _ _) hk, hT, hstk]; rfl, ?_⟩
    rw [he3 _ _ _ (binW_length _ _) hk (binW_length _ _), hT, hstk]
    have h0 : num (binW W2 0) = 0 := num_binW _ _ (Nat.pow_pos (by norm_num))
    rw [h0]
    rfl

private theorem wm__gh_jkivilin_2cb50f54_56 : True := trivial

theorem sv_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc f : ℕ) (t : List Bool)
    (k : ℕ) (j : List Bool) (h : ∀ i, i < Bc → β f t k j i = β' f t k j i) :
    sv β Bc f t k j = sv β' Bc f t k j := by
  unfold sv
  congr 1
  exact List.filter_congr (fun i hi => h i (List.mem_range.mp hi))

theorem wv_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 f : ℕ) (t : List Bool)
    (k : ℕ) (h : ∀ i, i < W2 → β f t k [] i = β' f t k [] i) :
    wv β W2 f t k = wv β' W2 f t k := by
  unfold wv
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

theorem chkInit_mono (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc u0 u : ℕ)
    (h : ChkInit c input β Wt W2 Bc u0) (hu : input.length ≤ u) : ChkInit c input β Wt W2 Bc u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun k hk => ?_⟩
  have := h3 k hk
  by_cases hkk : k = c.kin
  · rw [ifp _ _ hkk] at this ⊢
    exact ⟨this.1, fun hlt => absurd hlt (by omega)⟩
  · rw [ifn _ _ hkk] at this ⊢
    exact this

theorem big_height (n Wt m : ℕ) (hm : m ≤ n + 2 ^ Wt) : m + 1 < 2 ^ (Wt + n + 2) := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ Wt := Nat.one_le_two_pow
  have e : 2 ^ (Wt + n + 2) = 2 ^ Wt * 2 ^ n * 4 := by
    rw [pow_add, pow_add]; norm_num
  have h3 : 2 ^ n ≤ 2 ^ Wt * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : 2 ^ Wt ≤ 2 ^ Wt * 2 ^ n := Nat.le_mul_of_pos_right _ (by omega)
  rw [e]
  omega

theorem hd_un_false (a m : ℕ) : hd (un a ++ List.replicate m false) = un a := by
  unfold hd
  induction a with
  | zero => cases m <;> simp [List.replicate_succ]
  | succ a ih =>
    show List.takeWhile id (List.replicate (a + 1) true ++ List.replicate m false) = _
    rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
    simp only [id, ite_true]
    rw [ih]
    rfl

/-- The second-level verifier: the first block holds a circuit code, the second a time word,
a position word and an input position. -/
noncomputable def chiM (c : Code) (pW pN pS : Polynomial ℕ) (q : Word × Word) : Bool :=
  chkInitB c (xsOf q.1)
      (βq (unpairB (q.2.take (pS.eval q.1.length))).1 q.1 (pN.eval q.1.length))
      (pW.eval q.1.length) (pW.eval q.1.length + q.1.length + 2) (bnd c + 1)
      (hd (List.take q.1.length ((((q.2.drop (pS.eval q.1.length)).take (pS.eval q.1.length)).drop
        (pW.eval q.1.length)).drop (pW.eval q.1.length + q.1.length + 2)))).length &&
    chkStepB c (βq (unpairB (q.2.take (pS.eval q.1.length))).1 q.1 (pN.eval q.1.length))
      (pW.eval q.1.length + q.1.length + 2) (bnd c + 1)
      (((q.2.drop (pS.eval q.1.length)).take (pS.eval q.1.length)).take (pW.eval q.1.length))
      ((((q.2.drop (pS.eval q.1.length)).take (pS.eval q.1.length)).drop
        (pW.eval q.1.length)).take (pW.eval q.1.length + q.1.length + 2)) &&
    chkFinalB c (βq (unpairB (q.2.take (pS.eval q.1.length))).1 q.1 (pN.eval q.1.length))
      (pW.eval q.1.length) (pW.eval q.1.length + q.1.length + 2) (bnd c + 1)

theorem chiM_B (c : Code) (pW pN pS : Polynomial ℕ) : B ePair (chiM c pW pN pS) := by
  have hx : W ePair (fun q : Word × Word => q.1) := pFst
  have hn : N ePair (fun q : Word × Word => q.1.length) := wLen hx
  have hs := nPoly pS hx
  have hWt := nPoly pW hx
  have hNq := nPoly pN hx
  have hW2 := nAdd (nAdd hWt hn) (nK 2)
  have hcode := wFst (wTake hs pSnd)
  have y2 := wTake hs (wDrop hs pSnd)
  have ht := wTake hWt y2
  have hj := wTake hW2 (wDrop hWt y2)
  have hu := wLen (wOne (wTake hn (wDrop hW2 (wDrop hWt y2))) cpt_hd)
  exact bAnd (bAnd (chkInit_B c (bnd c + 1) hcode hx hNq hWt hW2 hu)
    (chkStep_B c (bnd c + 1) hcode hx hNq hW2 ht hj))
    (chkFinal_B c (bnd c + 1) hcode hx hNq hWt hW2)

theorem chiM_blocks (c : Code) (pW pN pS : Polynomial ℕ) (x y1 y2 : Word)
    (h1 : y1.length = pS.eval x.length) (h2 : y2.length = pS.eval x.length) :
    chiM c pW pN pS (x, y1 ++ y2) =
      (chkInitB c (xsOf x) (βq (unpairB y1).1 x (pN.eval x.length))
        (pW.eval x.length) (pW.eval x.length + x.length + 2) (bnd c + 1)
        (hd (List.take x.length
          ((y2.drop (pW.eval x.length)).drop (pW.eval x.length + x.length + 2)))).length &&
      chkStepB c (βq (unpairB y1).1 x (pN.eval x.length))
        (pW.eval x.length + x.length + 2) (bnd c + 1) (y2.take (pW.eval x.length))
        ((y2.drop (pW.eval x.length)).take (pW.eval x.length + x.length + 2)) &&
      chkFinalB c (βq (unpairB y1).1 x (pN.eval x.length))
        (pW.eval x.length) (pW.eval x.length + x.length + 2) (bnd c + 1)) := by
  unfold chiM
  simp only []
  rw [List.take_left' h1, List.drop_left' h1, List.take_of_length_le h2.le]

theorem pow_room (a K : ℕ) : 2 ^ a + K + 1 ≤ 2 ^ (a + K + 1) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
  have e : 2 ^ (a + K + 1) = 2 ^ a * 2 ^ K * 2 := by rw [pow_succ, pow_add]
  have h3 : 2 ^ a ≤ 2 ^ a * 2 ^ K := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 2 ^ K ≤ 2 ^ a * 2 ^ K := Nat.le_mul_of_pos_left _ (by omega)
  rw [e]
  omega

/-- Meyer's collapse (cut 2): with polynomial-size circuits for EXP, every language of EXP is
in the second level. -/
theorem meyer (hE : EXP ⊆ PEqualNP.CircuitLowerBounds.PPoly) :
    ∀ L : Language Bool, L ∈ EXP → L ∈ SigmaP 2 := by
  rintro L ⟨k, f, hf, cM, htime⟩
  obtain ⟨c, d, hc⟩ :=
    PEqualNP.Library.Universal.compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time z.length ∧
      c.outputsWithin (xsOf z) (d * n + d) [PEqualNP.Library.Universal.bitCode (f z)] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z (f z) n hev⟩
  obtain ⟨K, hK⟩ := clock_bound d k
  obtain ⟨sp, hsp⟩ := code_for hE c (Polynomial.X ^ K + Polynomial.C (K + 1))
  let pW : Polynomial ℕ := Polynomial.X ^ K + Polynomial.C (K + 1)
  let pN : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * pW
    + Polynomial.C 3 * (pW + Polynomial.X + Polynomial.C 2)
    + Polynomial.C (2 * c.nstk + (bnd c + 1) + 12)
  let sp1 : Polynomial ℕ := sp.comp pN
  let cp : Polynomial ℕ := sp1 * (Polynomial.C 4 * (pN + sp1) + Polynomial.C 8)
    + Polynomial.C 2 * (pN + sp1) + Polynomial.C 3
  let pS : Polynomial ℕ := Polynomial.C 2 * cp + Polynomial.C 1 + pW
    + (pW + Polynomial.X + Polynomial.C 2) + Polynomial.X
  have hpW (n : ℕ) : pW.eval n = n ^ K + (K + 1) := by
    simp only [pW, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hpN (n : ℕ) : pN.eval n = 2 * n + 2 * pW.eval n + 3 * (pW.eval n + n + 2)
      + (2 * c.nstk + (bnd c + 1) + 12) := by
    simp only [pN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hcp (n : ℕ) : cp.eval n = cb (pN.eval n) (sp.eval (pN.eval n)) := by
    simp only [cp, sp1, cb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp]
  have hpS (n : ℕ) : pS.eval n = 2 * cp.eval n + 1 + pW.eval n + (pW.eval n + n + 2) + n := by
    simp only [pS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  refine ⟨{q | chiM c pW pN pS q = true}, pS,
    relOfB _ (chiM c pW pN pS) (fun _ => Iff.rfl) (chiM_B c pW pN pS), fun x => ?_⟩
  rw [alt2]
  have hA : x ∈ L ↔ c.outputsWithin (xsOf x) (2 ^ pW.eval x.length - 1) [1] := by
    obtain ⟨n0, hn0, ho⟩ := hrun x
    have hle : d * n0 + d ≤ 2 ^ pW.eval x.length - 1 := by
      have h1 : n0 ≤ 2 ^ (x.length ^ k) + k := hn0.trans (htime x.length)
      have h2 : d * n0 ≤ d * (2 ^ (x.length ^ k) + k) := Nat.mul_le_mul_left d h1
      have h3 := hK x.length
      have h4 := pow_room (x.length ^ K) K
      rw [hpW, ← Nat.add_assoc]
      omega
    constructor
    · intro hx
      have hfx := (hf x).mp hx
      rw [hfx] at ho
      have := PEqualNP.Library.Universal.Code.outputsWithin_mono c _ hle _ ho
      simpa [PEqualNP.Library.Universal.bitCode] using this
    · intro hw
      have h1 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_left (2 ^ pW.eval x.length - 1) (d * n0 + d)) _ hw
      have h2 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_right (2 ^ pW.eval x.length - 1) (d * n0 + d)) _ ho
      have heq : [1] = [PEqualNP.Library.Universal.bitCode (f x)] := h1.2.symm.trans h2.2
      apply (hf x).mpr
      cases hb : f x with
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_57
      | true => rfl
      | false => rw [hb] at heq; simp [PEqualNP.Library.Universal.bitCode] at heq
  have hxl : (xsOf x).length = x.length := List.length_map _
  have hM := meyer_oracle c (xsOf x) (xsOf_le x) (pW.eval x.length)
  rw [hxl] at hM
  have hfit : pW.eval x.length + (pW.eval x.length + x.length + 2) + x.length
      ≤ pS.eval x.length := by rw [hpS]; omega
  constructor
  · -- completeness: the code of a circuit for the real oracle passes
    intro hx
    have hout := hA.mp hx
    obtain ⟨code, hcl, hag⟩ := hsp (pN.eval x.length)
    have hc2 : 2 * code.length + 1 ≤ pS.eval x.length := by rw [hpS, hcp]; omega
    have hy1 : (pairB code (List.replicate (pS.eval x.length - (2 * code.length + 1)) false)).length
        = pS.eval x.length := by
      rw [pairB_length, List.length_replicate]; omega
    refine ⟨_, hy1, fun y2 h2 => ?_⟩
    show chiM c pW pN pS (x, _ ++ y2) = true
    rw [chiM_blocks c pW pN pS x _ y2 hy1 h2, unpairB_pairB]
    have hrb := run_bound c (xsOf x) (xsOf_le x)
    have hdom : ∀ (f' : ℕ) (t' : Word) (k' : ℕ) (j' : Word) (i : ℕ), f' ≤ 3 →
        t'.length = pW.eval x.length → k' ≤ c.nstk →
        j'.length ≤ pW.eval x.length + x.length + 2 →
        i ≤ (bnd c + 1) + (pW.eval x.length + x.length + 2) →
        βq code x (pN.eval x.length) f' t' k' j' i
          = βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2) f' t' k' j' i := by
      intro f' t' k' j' i h1 h2' h3 h4 h5
      apply hag
      rw [inner_len, hpN, h2']
      omega
    have checks := chk_complete' c (xsOf x) (βq code x (pN.eval x.length)) (pW.eval x.length)
      (pW.eval x.length + x.length + 2) (bnd c + 1)
      (fun t' ht' => by
        rw [sv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 0 t' 0 []
          (fun i hi => hdom 0 t' 0 [] i (by omega) ht' (Nat.zero_le _) (Nat.zero_le _) (by omega)),
          sv_pc]
        refine Nat.min_eq_left ?_
        show encPc (R c (xsOf x) (num t')).pc ≤ bnd c + 1
        cases hp : (R c (xsOf x) (num t')).pc with
        | none => exact Nat.zero_le _
        | some m => exact Nat.succ_le_succ ((hrb (num t')).1 m hp))
      (fun t' ht' => by
        rw [sv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 1 t' 0 []
          (fun i hi => hdom 1 t' 0 [] i (by omega) ht' (Nat.zero_le _) (Nat.zero_le _) (by omega)),
          sv_st]
        exact Nat.min_eq_left (((hrb (num t')).2.1).trans (Nat.le_succ _)))
      (fun t' k' ht' hk' => by
        rw [wv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 2 t' k'
          (fun i hi => hdom 2 t' k' [] i (by omega) ht' hk'.le (Nat.zero_le _) (by omega)), wv_h]
        rfl)
      (fun t' k' j' ht' hk' hj' => by
        rw [sv_congr _ (βof (realC2 c (xsOf x)) (pW.eval x.length + x.length + 2)) _ 3 t' k' j'
          (fun i hi => hdom 3 t' k' j' i (by omega) ht' hk'.le hj'.le (by omega)), sv_sym]
        exact Nat.min_eq_left ((el_le _ _ _ ((hrb (num t')).2.2 k')).trans (Nat.le_succ _)))
      (fun t' k' ht' => big_height x.length (pW.eval x.length) _
        ((height_bound c (xsOf x) k' t').trans (by rw [hxl]; exact Nat.add_le_add_left ht'.le _)))
      hout (y2.take (pW.eval x.length))
      ((y2.drop (pW.eval x.length)).take (pW.eval x.length + x.length + 2))
      (hd (List.take x.length
        ((y2.drop (pW.eval x.length)).drop (pW.eval x.length + x.length + 2)))).length
      (by rw [List.length_take, h2]; omega)
      (by rw [List.length_take, List.length_drop, h2]; omega)
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨(chkInitB_iff _ _ _ _ _ _ _).mpr checks.1, (chkStepB_iff _ _ _ _ _ _).mpr checks.2.1⟩,
      (chkFinalB_iff _ _ _ _ _).mpr checks.2.2⟩
  · -- soundness: whatever the first block is, a passed check gives an accepting run
    rintro ⟨y1, h1, hall⟩
    apply hA.mpr
    apply hM.mpr
    refine ⟨βq (unpairB y1).1 x (pN.eval x.length), fun t j u ht hj => ?_⟩
    have hu0 : (if u < x.length then u else 0) ≤ x.length := by split <;> omega
    generalize hu0d : (if u < x.length then u else 0) = u0 at hu0
    have hub : (un u0 ++ List.replicate (x.length - u0) false).length = x.length := by
      rw [List.length_append, un_length, List.length_replicate]; omega
    have hy2 : (t ++ (j ++ ((un u0 ++ List.replicate (x.length - u0) false) ++
        List.replicate (pS.eval x.length
          - (pW.eval x.length + (pW.eval x.length + x.length + 2) + x.length)) false))).length
        = pS.eval x.length := by
      rw [List.length_append, List.length_append, List.length_append, hub, ht, hj,
        List.length_replicate]
      omega
    have h := hall _ hy2
    have h' : chiM c pW pN pS (x, y1 ++ (t ++ (j ++ ((un u0 ++
        List.replicate (x.length - u0) false) ++ List.replicate (pS.eval x.length
          - (pW.eval x.length + (pW.eval x.length + x.length + 2) + x.length)) false)))) = true := h
    rw [chiM_blocks c pW pN pS x y1 _ h1 hy2, List.take_left' ht, List.drop_left' ht,
      List.take_left' hj, List.drop_left' hj, List.take_left' hub, hd_un_false, un_length,
      Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨hi, hs⟩, hfn⟩ := h'
    have hi' := (chkInitB_iff _ _ _ _ _ _ _).mp hi
    refine ⟨?_, (chkStepB_iff _ _ _ _ _ _).mp hs, (chkFinalB_iff _ _ _ _ _).mp hfn⟩
    by_cases hu : u < x.length
    · rw [ifp _ _ hu] at hu0d
      rw [← hu0d] at hi'
      exact hi'
    · exact chkInit_mono c (xsOf x) _ _ _ _ u0 u hi' (by rw [hxl]; omega)

/-! # P4a: the checks with the top index as a field of its own -/

/-! # P4b: each check depends on a fixed list of oracle bits -/

/-- The parameters of the variable numbering. -/
structure Par where
  s0 : ℕ
  Wt : ℕ
  W2 : ℕ
  nstk : ℕ
  I : ℕ

/-! ## The numbering is one-to-one on the domain -/

/-! ## Assignments that pass all checks, and accepting runs -/

/-! # The algebra for cut 3 (from `PolyCount.lean`) -/

section sumcheck

open Polynomial

variable {F : Type} [Field F]

/-! ## The sum-check for a polynomial of individual degree at most `d` -/

/-- The sum over `k` further Boolean coordinates. -/
def sumB : ℕ → (List F → F) → List F → F
  | 0, f, pre => f pre
  | k + 1, f, pre => sumB k f (pre ++ [0]) + sumB k f (pre ++ [1])

end sumcheck

section arith

open MvPolynomial

variable {F : Type} [Field F]

/-! ## Formulas -/

/-! ## The multilinear extension -/

/-! ## Shamir's operators -/

end arith

/-! # The product of the multilinear extensions of local checks, and its cube sum -/

section product

open MvPolynomial

variable {F : Type} [Field F]

/-- The number whose bits are the values of `σ` on the list `S`. -/
def codeA : List ℕ → (ℕ → Bool) → ℕ
  | [], _ => 0
  | v :: S, σ => (if σ v then 1 else 0) + 2 * codeA S σ

/-- The number of Boolean extensions of `pre` by `k` bits that satisfy `G`. -/
def cnt : ℕ → (List Bool → Bool) → List Bool → ℕ
  | 0, G, pre => if G pre then 1 else 0
  | k + 1, G, pre => cnt k G (pre ++ [false]) + cnt k G (pre ++ [true])

end product

/-! # The count of passing assignments and the universal block -/

section count

end count

/-! # The checks for an arbitrary oracle term -/

/-! # Arithmetic modulo `p` in the calculus: products -/

/-! # The polynomial evaluated in natural numbers modulo `p` -/

section natEval

open MvPolynomial

end natEval

/-! # Numbers of the words the checks use, a capped oracle, and congruence on the domain -/

/-! # The assignment oracle in the calculus -/

/-! # The variable list of a check from numbers -/

/-! # The multilinear extension of one check, modulo `p`, as a number of the calculus -/

/-! # Interpolation modulo `p` in natural numbers -/

section interp

open Polynomial

end interp

/-! # Sums, inverses, interpolation and primality in the calculus -/

/-! # Primes missing a nonzero count; sampling counts -/

/-! ## Enough primes below a polynomial bound -/

/-! # The cuts -/

section cuts

open PEqualNP.CircuitLowerBounds

/-! ## Towards cut 4 -/

end cuts

section proto

open PEqualNP.CircuitLowerBounds

/-! # Pass 9: small tools for the proof system -/

/-- The low bits of a number, lowest first, as numbers. -/
def rbits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, a => a % 2 :: rbits k (a / 2)

private theorem wm__gh_jkivilin_2cb50f54_57 : True := trivial

theorem sum_double {R : Type} [AddCommMonoid R] (G : ℕ → R) : ∀ n : ℕ,
    ∑ a ∈ Finset.range (2 * n), G a = ∑ a ∈ Finset.range n, (G (2 * a) + G (2 * a + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_double G n, Finset.sum_range_succ, add_assoc]

/-! # Random bits to field elements: the count -/

/-! # The parameters of the proof system -/

/-- The data of a second-level language: the length polynomial, a time polynomial, and the
code of a machine for the complement of the relation. -/
structure Sys where
  pR : Polynomial ℕ
  tT : Polynomial ℕ
  c : Code

/-! # The verifier -/

/-! # The queries -/

/-! # The honest prover -/

section honest
-- github.com/jkivilin/pequalnp-related-findings · meyer/HandIn.lean · wm__gh_jkivilin_2cb50f54_58

variable (Y : Sys) {rf : Word × Word → Bool}
  (hR : ComputableInPolyTime encodePair Computability.encodeBool rf)

include hR

end honest

/-! # The polynomial of an input and a first block; the count -/

/-! # Reading the index of a query, and the queries on a random string -/

/-! # Soundness -/

/-! # Completeness -/

/-! # Cut 3 -/

end proto

section cuts4

open PEqualNP.CircuitLowerBounds

end cuts4

end SP83

private theorem wm__gh_jkivilin_2cb50f54_58 : True := trivial

theorem X : PEqualNP.Library.EXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ L : Language Bool, L ∈ PEqualNP.Library.EXP → ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R ∧ ∀ x : List Bool, (x ∈ L ↔ ∃ y : List Bool, y.length = p.eval x.length ∧ ∀ z : List Bool, z.length = p.eval x.length → (x, y ++ z) ∈ R) := by
  intro hE L hL
  obtain ⟨R, p, hR, h⟩ := SP83.meyer hE L hL
  refine ⟨R, p, hR, fun x => ?_⟩
  rw [h x]
  constructor
  · rintro ⟨y, hy, hn⟩
    refine ⟨y, hy, fun z hz => ?_⟩
    by_contra hc
    refine hn ⟨z, hz, fun ha => ha ?_⟩
    rw [List.append_nil]
    exact hc
  · rintro ⟨y, hy, hall⟩
    refine ⟨y, hy, ?_⟩
    rintro ⟨z, hz, hn⟩
    refine hn (fun ha => ha ?_)
    rw [List.append_nil]
    exact hall z hz

-- End of meyer/HandIn.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_2cb50f54
