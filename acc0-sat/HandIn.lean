import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  acc0-sat/HandIn.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_cd1b96a8.
-/

-- ===== PEqualNP.Defs.Base =====
section

/-!
# The definitions this project stands on

The ruling behind this file is `Library/README.md`. In short:

* Machines, their step function, running time and "computes `f` within a time bound" are
  Mathlib's: `Turing.FinTM2` (a multi-stack machine with finitely many stacks, labels and
  internal states), `Turing.TM2OutputsInTime`, `Turing.TM2ComputableInTime` and
  `Turing.TM2ComputableInPolyTime`.
* Mathlib stops there. It has no decision problems, no P, no NP and no reductions, and its
  notions are data (`Type`), not propositions. Everything below is the thin layer of
  propositions on top.

Inputs are binary strings, `List Bool`, encoded as themselves. A language is a
`Language Bool`, which is `Set (List Bool)`.
-/

namespace PEqualNP.Library

/-- `f` is computed by some machine within a polynomial number of steps in the length of the
encoded input. -/
def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

/-- A pair of binary strings, written over the alphabet `Bool ⊕ Bool`: the first string tagged
`Sum.inl`, then the second tagged `Sum.inr`. This is the `encode` of Mathlib's
`Computability.encodingProd` on two copies of `Computability.encodingList Bool`. Its length is
the sum of the two lengths. -/
def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_1

namespace PEqualNP.UniformTemplate

private theorem wm__gh_jkivilin_cd1b96a8_1 : True := trivial

inductive Rule where
  | E (a b : Nat)        -- E(x_a, x_b)
  | eq (a b : Nat)       -- x_a = x_b
  | lt (a b : Nat)       -- x_a < x_b   (ordered templates only)
  | and (i k : Nat)      -- W_i AND W_k  (i, k earlier rules of this round, 1-based)
  | or (i k : Nat)       -- W_i OR W_k
  | ex (a i : Nat)       -- EXISTS x_a W_i
  | not (i : Nat)        -- NOT W_i
  | prev (i : Nat)       -- W_i at the end of the previous round (empty before round one)

/-- digit a (1-based) of tuple t in base n -/
def dig (n t a : Nat) : Nat := (t / n ^ (a - 1)) % n

/-- tuple t with digit a replaced by v -/
def setDig (n t a v : Nat) : Nat := t - dig n t a * n ^ (a - 1) + v * n ^ (a - 1)

def pairIdx (u v : Nat) : Nat :=
  let lo := min u v; let hi := max u v; hi * (hi - 1) / 2 + lo

/-- adjacency of the graph with pair mask m (loopless, symmetric by construction) -/
def adj (m u v : Nat) : Bool := u != v && Nat.testBit m (pairIdx u v)

/-- the bitmask of tuples t < N satisfying p -/
def maskOf (N : Nat) (p : Nat → Bool) : Nat :=
  (List.range N).foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) 0

def getRel (l : List Nat) (i : Nat) : Nat := l.getD (i - 1) 0

/-- one rule, from this round's earlier relations `cur` and the previous round's `prv` -/
def evalRule (n r m : Nat) (prv cur : List Nat) : Rule → Nat
  | .E a b => maskOf (n ^ r) fun t => adj m (dig n t a) (dig n t b)
  | .eq a b => maskOf (n ^ r) fun t => dig n t a == dig n t b
  | .lt a b => maskOf (n ^ r) fun t => decide (dig n t a < dig n t b)
  | .and i k => getRel cur i &&& getRel cur k
  | .or i k => getRel cur i ||| getRel cur k
  | .not i => (2 ^ (n ^ r) - 1) ^^^ getRel cur i
  | .ex a i => let w := getRel cur i
      maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v)
  | .prev i => getRel prv i

/-- one round: the rules in order, each seeing the earlier ones of this round -/
def round (n r m : Nat) (rules : List Rule) (prv : List Nat) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) []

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

theorem pow_odd_inj (a : ℕ) :
    ∀ b u v : ℕ, 2 ^ a * (2 * u + 1) = 2 ^ b * (2 * v + 1) → a = b ∧ u = v := by
  induction a with
  | zero =>
    intro b u v h
    cases b with
    | zero =>
      rw [pow_zero, one_mul, one_mul] at h
      exact ⟨rfl, by omega⟩
    | succ b =>
      exfalso
      have e : 2 ^ (b + 1) * (2 * v + 1) = 2 * (2 ^ b * (2 * v + 1)) := by rw [pow_succ',Nat.mul_assoc]
      rw [e, pow_zero, one_mul] at h
      generalize 2 ^ b * (2 * v + 1) = Y at h
      omega
  | succ a ih =>
    intro b u v h
    cases b with
    | zero =>
      exfalso
      have e : 2 ^ (a + 1) * (2 * u + 1) = 2 * (2 ^ a * (2 * u + 1)) := by rw [pow_succ',Nat.mul_assoc]
      rw [e, pow_zero, one_mul] at h
      generalize 2 ^ a * (2 * u + 1) = Y at h
      omega
    | succ b =>
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_2
      have e1 : 2 ^ (a + 1) * (2 * u + 1) = 2 * (2 ^ a * (2 * u + 1)) := by rw [pow_succ',Nat.mul_assoc]
      have e2 : 2 ^ (b + 1) * (2 * v + 1) = 2 * (2 ^ b * (2 * v + 1)) := by rw [pow_succ',Nat.mul_assoc]
      rw [e1, e2] at h
      have h' := ih b u v (Nat.eq_of_mul_eq_mul_left (by decide) h)
      exact ⟨by rw [h'.1], h'.2⟩

end Cpl

end Cook

namespace Cook

open Micro Search Library

end Cook

namespace ClauseGrid

open PEqualNP.Search
open PEqualNP.UniformTemplate

private theorem wm__gh_jkivilin_cd1b96a8_2 : True := trivial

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
  | 9 => w = e ∧ w = n
  | 10 => True
  | 11 => w = e ∧ n = s
  | _ => w = e ∧ nae w (!n) s

noncomputable abbrev Cell (p : ℕ) (a b c d : Fin 3) : Prop :=
  a ≠ b ∧ a ≠ c ∧ c ≠ d ∧ b ≠ d ∧ (p = 1 → a ≠ d) ∧ (p = 2 → b ≠ c)

private abbrev Form := List ((ℕ × ℕ) × ℤ)

private def bump (x : (ℕ × ℕ) × ℤ) : Form → Form
  | [] => if x.2 = 0 then [] else [x]
  | y::l => if x.1 = y.1 then
      if x.2+y.2 = 0 then l else (y.1,x.2+y.2)::l
    else if 13*x.1.1+x.1.2 < 13*y.1.1+y.1.2 then
      if x.2 = 0 then y::l else x::y::l
    else y::bump x l

private abbrev RowKey := ℕ × ℕ × ℕ × ℤ

private noncomputable def step (a b : Fin 3) : ℤ :=
  if (b.val + 3 - a.val) % 3 = 1 then 1 else -1

private noncomputable def firstCol (f : ℕ → ℕ → Fin 3) : ℕ → ℤ
  | 0 => 4 * (f 0 0).val
  | i + 1 => firstCol f i + step (f i 0) (f (i + 1) 0)

namespace Split

open PEqualNP.Search

noncomputable def X (i : ℕ) : ℕ := 2 * i + 1

noncomputable def Y (m : ℕ) : ℕ := 2 ^ (m + 1)

noncomputable def chain (m : ℕ) : Clause → CNF
  | [] => [[(Y m, false)], [(Y (m + 1), true)]]
  | l :: c => [(Y m, false), (X l.1, l.2), (Y (m + 1), true)] :: chain (m + 1) c

noncomputable def cv (σ : Assignment) : Clause → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | l :: c, j + 1 => !Literal.eval σ l && cv σ c j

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_3
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z := by
  rw [Function.update_comm hbc.symm, Function.update_idem]

end update

variable (M1 M2 : FinTM2)

private theorem wm__gh_jkivilin_cd1b96a8_3 : True := trivial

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
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_4
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]

private theorem wm__gh_jkivilin_cd1b96a8_4 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_5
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

private theorem wm__gh_jkivilin_cd1b96a8_5 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_6

private theorem wm__gh_jkivilin_cd1b96a8_6 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_7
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

private theorem wm__gh_jkivilin_cd1b96a8_7 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_8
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

private theorem wm__gh_jkivilin_cd1b96a8_8 : True := trivial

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
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.gt u := by
  funext k; cases k <;> simp [trSt]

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

private noncomputable def entries (N : ℕ) (p : ℕ → Bool) := (List.range N).map p

private noncomputable def lookup (v : List (List Bool)) (i t : ℕ) := (v.getD (i-1) []).getD t false

noncomputable def tableRule (n r : ℕ) (edge : ℕ → ℕ → Bool) (prv cur : List (List Bool)) (rule : Rule) :=
  entries (n^r) (fun t => match rule with
    | .E a b => edge (dig n t a) (dig n t b)
    | .eq a b => dig n t a == dig n t b
    | .lt a b => decide (dig n t a < dig n t b)
    | .and i j => lookup cur i t && lookup cur j t
    | .or i j => lookup cur i t || lookup cur j t
    | .not i => !lookup cur i t
    | .ex a i => (List.range n).any fun v => lookup cur i (setDig n t a v)
    | .prev i => lookup prv i t)

noncomputable def tableRound (n r : ℕ) (edge : ℕ → ℕ → Bool) (rules : List Rule)
    (prv : List (List Bool)) : List (List Bool) :=
  rules.foldl (fun cur rl => cur ++ [tableRule n r edge prv cur rl]) []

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_9
  | Sum.inr (false,true) => Bool
  | Sum.inr (true,false) => Bool
  | Sum.inr (true,true) => Bool ⊕ Bool

private theorem wm__gh_jkivilin_cd1b96a8_9 : True := trivial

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
  | Sum.inr (true,false) => t
  | Sum.inr (true,true) => o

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_10

private theorem wm__gh_jkivilin_cd1b96a8_10 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_11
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

private theorem wm__gh_jkivilin_cd1b96a8_11 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_12
    rw [e, ih]
    simp

private theorem wm__gh_jkivilin_cd1b96a8_12 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_13
private theorem wm__gh_jkivilin_cd1b96a8_13 : True := trivial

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
        exact (congrArg (fun l => (flip bind (TM2.step prog))^[a.length + 1]
          (some (initList tm l))) (hm a)).trans
          ((run a).trans (congrArg (fun l => some (haltList tm l)) (hm a.reverse).symm))
      steps_le_m := by simp }

end Machines.Rev

namespace Machines
open Turing PEqualNP.Library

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_14
    WordTime (fun s => (w s).take (n s).length) := by
  apply cptE (cpt_rev (cpt_drop (cpt_drop hn hw) (cpt_rev hw)))
  intro s
  simp [List.drop_reverse]; omega

private theorem wm__gh_jkivilin_cd1b96a8_14 : True := trivial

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
    simp only [pow_zero]
    exact constList_polyTime [true]
  | succ r ih => simpa only [pow_succ] using productTime ih hn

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_15
theorem wSnd {f : α → Word} (hf : W e f) : W e (fun x => (unpair (f x)).2) :=
  wOne hf cpt_unpairB2
theorem wTail {f : α → Word} (hf : W e f) : W e (fun x => (f x).tail) := wOne hf cpt_tail
theorem wLen {f : α → Word} (hf : W e f) : N e (fun x => (f x).length) :=
  wOne hf (cpt_unary cpt_id)
theorem nAdd {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x + g x) :=
  wEq (wApp hf hg) (fun _ => (List.replicate_add ..).symm)
theorem nMul {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x * g x) := by
  apply wEq (wTwo hf hg mulU (fun u v => cpt_mulU2 u v))
  simp [mulU]
theorem nPow {f : α → ℕ} (hf : N e f) (k : ℕ) : N e (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (nK (e := e) 1)
  | succ k ih => simpa only [pow_succ] using nMul ih hf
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

private theorem wm__gh_jkivilin_cd1b96a8_15 : True := trivial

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

theorem nIf {p : α → Prop} [DecidablePred p] {a b : α → ℕ}
    (hp : Test e p) (ha : N e a) (hb : N e b) : N e (fun x => if p x then a x else b x) := by
  apply wEq (wIf hp ha hb)
  intro x; by_cases h : p x <;> simp [h]
theorem propIf {p : α → Prop} [DecidablePred p] {a b : α → Word}
    (hp : Test e p) (ha : W e a) (hb : W e b) : W e (fun x => if p x then a x else b x) := by
  apply wEq (wIf hp ha hb)
  intro x; by_cases h : p x <;> simp [h]
theorem tAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Test e p) (hq : Test e q) : Test e (fun x => p x ∧ q x) := by
  apply wEq (bAnd hp hq)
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
theorem nMax {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => max (a x) (b x)) := by
  simpa only [max_def] using nIf (nLe ha hb) hb ha

noncomputable def encList {δ : Type} (v : δ → Word) (l : List δ) := l.flatMap (fun a => pairB (v a) [])
noncomputable abbrev L {δ : Type} (e : α → Word) (v : δ → Word) (l : α → List δ) :=
  W e (fun x => encList v (l x))
theorem encCons {v : β → Word} (a : β) (l : List β) :
    encList v (a::l) = pairB (v a) (encList v l) := by simp [encList,pairBits]
theorem encApp {v : β → Word} (l m : List β) :
    encList v (l++m) = encList v l ++ encList v m := List.flatMap_append
theorem lCons {v : β → Word} {a : α → β} {l : α → List β} (ha : W e (fun x => v (a x)))
    (hl : L e v l) : L e v (fun x => a x :: l x) :=
  wEq (wPair ha hl) (fun _ => (encCons ..).symm)
theorem lApp {v : β → Word} {l m : α → List β} (hl : L e v l) (hm : L e v m) :
    L e v (fun x => l x ++ m x) := wEq (wApp hl hm) (fun _ => (encApp ..).symm)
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
theorem lDrop {v : β → Word} {l : α → List β} {i : α → ℕ} (hl : L e v l) (hi : N e i) :
    L e v (fun x => (l x).drop (i x)) := by
  apply wEq (wTwo hi hl (fun n s => (fun t => (unpairB t).2)^[n.length] s)
    (fun hu hv => cpt_iter cpt_unpairB2 0 (fun y => by have := unpairB_length y; omega) hu hv))
  intro x; simpa only [un_length] using encDrop v (i x) (l x)
theorem encNil (v : β → Word) (l : List β) : encList v l = [] ↔ l = [] := by
  cases l with
  | nil => simp [encList]
  | cons a l => simp [encCons,pairBits]
theorem encLen (v : β → Word) (l : List β) : l.length ≤ (encList v l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [encCons,pairB_length,List.length_cons]; omega
theorem lLen {v : β → Word} {l : α → List β} (hl : L e v l) : N e (fun x => (l x).length) := by
  have h := wRange (f := fun i x => if encList v ((l x).drop i) = [] then [] else [true])
    (wLen hl) (wSel (lDrop (wLift hl) wIndex) (wK []) (wK [true]))
  apply wEq h
  intro x
  simp only [encNil,List.drop_eq_nil_iff]
  have he (i : ℕ) : (if (l x).length ≤ i then [] else [true]) =
      (if i < (l x).length then [true] else []) := by by_cases h : i < (l x).length <;> simp [h,show (l x).length ≤ i ↔ ¬ i < (l x).length by omega]
  simp only [he,rangeCut,Nat.min_eq_right (encLen _ _)]
theorem lGet {v : β → Word} {l : α → List β} {i : α → ℕ} (hl : L e v l) (hi : N e i)
    (df : β) : W e (fun x => v ((l x).getD (i x) df)) := by
  have hd := lDrop hl hi
  apply wEq (wSel hd (wK (v df)) (wFst hd))
  intro x
  dsimp only
  have he : ((l x).drop (i x))[0]? = (l x)[i x]? := by simp
  rw [List.getD_eq_getElem?_getD,←he]
  have h (z : List β) : (if encList v z = [] then v df else (unpair (encList v z)).1) =
      v (z[0]?.getD df) := by
    cases z with
    | nil => rfl
    | cons a l => have he : encList v (a::l) ≠ [] := fun hh => List.cons_ne_nil _ _ ((encNil _ _).mp hh)
                  simp only [he,↓reduceIte]; rw [encCons]; exact congrArg Prod.fst (unpairB_pairB _ _)
  exact h _

theorem lRange {v : β → Word} {n : α → ℕ} {f : ℕ → α → β} (hn : N e n)
    (hf : W (extended e) (fun y => v (f y.1 y.2))) :
    L e v (fun x => (List.range (n x)).map (fun i => f i x)) := by
  apply wEq (wRange (f := fun i x => pairB (v (f i x)) []) hn (wPair hf (wK [])))
  simp [encList,List.flatMap_map]
theorem lJoinRange {v : β → Word} {n : α → ℕ} {f : ℕ → α → List β} (hn : N e n)
    (hf : L (extended e) v (fun y => f y.1 y.2)) :
    L e v (fun x => (List.range (n x)).flatMap (fun i => f i x)) := by
  apply wEq (wRange (f := fun i x => encList v (f i x)) hn hf)
  simp [encList,List.flatMap_assoc]
theorem rangeGet (l : List β) (df : β) : (List.range l.length).map (fun i => l.getD i df) = l := by
  apply List.ext_getElem <;> simp_all
theorem lMap {v : β → Word} {z : γ → Word} {l : α → List β} {f : α → β → γ}
    (hl : L e v l) (df : β)
    (hf : ∀ (i : ℕ × α → β), W (extended e) (fun y => v (i y)) →
      W (extended e) (fun y => z (f y.2 (i y)))) : L e z (fun x => (l x).map (f x)) := by
  apply wEq (lRange (f := fun i x => f x ((l x).getD i df)) (lLen hl)
    (hf _ (lGet (l := fun y : ℕ × α => l y.2) (v := v) (wLift hl) wIndex df)))
  intro x; dsimp only; conv_rhs => rw [←rangeGet (l x) df]
  simp only [List.map_map,Function.comp_def]

end Words

namespace Words

open Table UniformTemplate Machines

variable {α : Type} {e : α → Word}
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_16
theorem wExists {n : α → ℕ} {f : ℕ → α → Bool} (hn : N e n)
    (hf : B (extended e) (fun y => f y.1 y.2)) :
    B e (fun x => (List.range (n x)).any (fun i => f i x)) := by
  apply wEq (bAny (bMap hn hf))
  simp [List.any_map]
theorem wForall {n : α → ℕ} {f : ℕ → α → Bool} (hn : N e n)
    (hf : B (extended e) (fun y => f y.1 y.2)) :
    B e (fun x => (List.range (n x)).all (fun i => f i x)) := by
  apply wEq (bAll (bMap hn hf))
  simp [List.all_map]

private theorem wm__gh_jkivilin_cd1b96a8_16 : True := trivial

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

noncomputable def posBits (a : ℕ × Bool) := pairB (un a.1) [a.2]
noncomputable abbrev Pos (e : α → Word) (f : α → ℕ × Bool) := W e (fun x => posBits (f x))

end Words

namespace Words

open Table Cook Micro Search ClauseGrid UniformTemplate

variable {α : Type} {e : α → Word}

end Words

end PEqualNP.Outside.L_lib_25639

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_17

namespace PEqualNP.Library.Machines

open Turing

section update

variable {ι : Type} [DecidableEq ι] {β : ι → Type}

private theorem wm__gh_jkivilin_cd1b96a8_17 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_18
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) = l := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]

private theorem wm__gh_jkivilin_cd1b96a8_18 : True := trivial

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

end PEqualNP.Library.Machines

end

-- ===== the proof =====

namespace SP84
/-! ## Amplification -/

/-- Toda's polynomial. -/
def Q (x : ℤ) : ℤ := 3 * x ^ 2 - 2 * x ^ 3

theorem Q_zero (m x : ℤ) (h : m ∣ x) : m ^ 2 ∣ Q x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k ^ 2 * (3 - 2 * (m * k)), by unfold Q; ring⟩
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_19

private theorem wm__gh_jkivilin_cd1b96a8_19 : True := trivial

theorem Q_one (m x : ℤ) (h : m ∣ x - 1) : m ^ 2 ∣ Q x - 1 := by
  obtain ⟨k, hk⟩ := h
  have hx : x = m * k + 1 := by linarith
  subst hx
  exact ⟨-(k ^ 2 * (2 * (m * k + 1) + 1)), by unfold Q; ring⟩

/-- `Q` iterated `t` times. -/
def Qt : ℕ → ℤ → ℤ
  | 0, x => x
  | t + 1, x => Q (Qt t x)

/-- Iterated amplification: 0 and 1 modulo `m` become 0 and 1 modulo `m^(2^t)`. -/
theorem amplify (m x : ℤ) : ∀ t : ℕ,
    (m ∣ x → m ^ (2 ^ t) ∣ Qt t x) ∧ (m ∣ x - 1 → m ^ (2 ^ t) ∣ Qt t x - 1) := by
  intro t
  induction t with
  | zero => simp [Qt]
  | succ t ih =>
    have e : m ^ (2 ^ (t + 1)) = (m ^ (2 ^ t)) ^ 2 := by rw [← pow_mul, pow_succ]
    constructor
    · intro h
      rw [e]
      exact Q_zero _ _ (ih.1 h)
    · intro h
      rw [e]
      exact Q_one _ _ (ih.2 h)

/-! ## Divisibility by a prime as a polynomial -/

/-- Fermat: `1 - c^(q-1)` is `1` modulo `q` when `q` divides `c`, and `0` otherwise. -/
theorem fermat_ind (q : ℕ) (hq : q.Prime) (c : ℤ) :
    ((q : ℤ) ∣ c → (q : ℤ) ∣ (1 - c ^ (q - 1)) - 1) ∧
      (¬ (q : ℤ) ∣ c → (q : ℤ) ∣ (1 - c ^ (q - 1))) := by
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · intro h
    have h1 : (q : ℤ) ∣ c ^ (q - 1) :=
      dvd_pow h (Nat.sub_ne_zero_of_lt hq.one_lt)
    have e : (1 - c ^ (q - 1)) - 1 = -(c ^ (q - 1)) := by ring
    rw [e]
    exact (dvd_neg).mpr h1
  · intro h
    have hc : (c : ZMod q) ≠ 0 := by
      intro h0
      exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp h0)
    have h1 : (c : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [h1, sub_self]

/-- The amplified indicator: `Qt t (1 - c^(q-1))` is `1` modulo `q^(2^t)` when `q` divides
`c`, and `0` otherwise. -/
theorem mod_ind (q : ℕ) (hq : q.Prime) (c : ℤ) (t : ℕ) :
    ((q : ℤ) ∣ c → (q : ℤ) ^ (2 ^ t) ∣ Qt t (1 - c ^ (q - 1)) - 1) ∧
      (¬ (q : ℤ) ∣ c → (q : ℤ) ^ (2 ^ t) ∣ Qt t (1 - c ^ (q - 1))) :=
  ⟨fun h => (amplify _ _ t).2 ((fermat_ind q hq c).1 h),
    fun h => (amplify _ _ t).1 ((fermat_ind q hq c).2 h)⟩

/-! ## The hash counts -/

section hash

variable {w : ℕ}

/-- The vectors orthogonal to `t`. -/
def orth (t : Fin w → ZMod 2) : Finset (Fin w → ZMod 2) :=
  Finset.univ.filter (fun a => ∑ i, a i * t i = 0)

/-- A nonzero vector is orthogonal to exactly half of the vectors. -/
theorem orth_card (t : Fin w → ZMod 2) (ht : t ≠ 0) : 2 * (orth t).card = 2 ^ w := by
  obtain ⟨i0, hi0⟩ : ∃ i, t i ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (funext h)
  have ht1 : t i0 = 1 := by
    have : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
    exact this _ hi0
  let φ : (Fin w → ZMod 2) → (Fin w → ZMod 2) := fun a => Function.update a i0 (a i0 + 1)
  have hφ : ∀ a, ∑ i, φ a i * t i = ∑ i, a i * t i + 1 := by
    intro a
    have e : ∀ i, φ a i * t i = a i * t i + (if i = i0 then 1 else 0) := by
      intro i
      by_cases h : i = i0
      · subst h
        simp [φ, ht1]
      · simp [φ, h]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hφφ : ∀ a, φ (φ a) = a := by
    intro a
    funext i
    by_cases h : i = i0
    · subst h
      have : ∀ u : ZMod 2, u + 1 + 1 = u := by decide
      simp [φ, this]
    · simp [φ, Function.update_of_ne h]
  have h1 : (orth t).card ≤ (Finset.univ \ orth t).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      have ha' : ∑ i, a i * t i = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩)
      have := (Finset.mem_filter.mp hm).2
      rw [hφ, ha', zero_add] at this
      exact one_ne_zero this
    · intro a _ b _ h
      have := congrArg φ h
      rwa [hφφ, hφφ] at this
  have h2 : (Finset.univ \ orth t).card ≤ (orth t).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      have ha' : ¬ ∑ i, a i * t i = 0 := fun h0 =>
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hv : ∑ i, a i * t i = 1 := by
        have : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
        exact this _ ha'
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [hφ, hv]
      decide
    · intro a _ b _ h
      have := congrArg φ h
      rwa [hφφ, hφφ] at this
  have htot : (Finset.univ \ orth t).card + (orth t).card = 2 ^ w := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  omega

/-- Two distinct nonzero vectors are both orthogonal to exactly a quarter of the vectors. -/
theorem orth_pair_card (t t' : Fin w → ZMod 2) (ht : t ≠ 0) (ht' : t' ≠ 0) (hne : t ≠ t') :
    4 * (orth t ∩ orth t').card = 2 ^ w := by
  have hs : t + t' ≠ 0 := by
    intro h
    apply hne
    funext i
    have hi := congrFun h i
    have : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
    exact this _ _ hi
  have key : ∀ a : Fin w → ZMod 2,
      (if a ∈ orth t then 1 else 0) + (if a ∈ orth t' then 1 else 0)
        + (if a ∈ orth (t + t') then 1 else 0)
        = 1 + 2 * (if a ∈ orth t ∩ orth t' then 1 else 0) := by
    intro a
    have e3 : ∑ i, a i * (t + t') i = ∑ i, a i * t i + ∑ i, a i * t' i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_add]
    simp only [orth, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, e3]
    generalize ∑ i, a i * t i = u
    generalize ∑ i, a i * t' i = v
    revert u v
    decide
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin w → ZMod 2))) rfl
    (fun a _ => key a)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hsum
  have h1 := orth_card t ht
  have h2 := orth_card t' ht'
  have h3 := orth_card (t + t') hs
  omega

end hash

/-! ## Isolation (Valiant-Vazirani) with a random 0/1 matrix -/

section isolate

variable {w : ℕ}

/-- The matrices with `j` rows all of whose rows are orthogonal to `t`: the vector `t`
survives the hash. -/
def surv (j : ℕ) (t : Fin w → ZMod 2) : Finset (Fin j → Fin w → ZMod 2) :=
  Fintype.piFinset (fun _ : Fin j => orth t)

theorem surv_card (j : ℕ) (t : Fin w → ZMod 2) (ht : t ≠ 0) :
    2 ^ j * (surv j t).card = (2 ^ w) ^ j := by
  unfold surv
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow,
    orth_card t ht]

theorem surv_pair_card (j : ℕ) (t t' : Fin w → ZMod 2) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hne : t ≠ t') : 4 ^ j * (surv j t ∩ surv j t').card = (2 ^ w) ^ j := by
  have e : surv j t ∩ surv j t' = Fintype.piFinset (fun _ : Fin j => orth t ∩ orth t') := by
    ext A
    simp only [surv, Finset.mem_inter, Fintype.mem_piFinset]
    exact ⟨fun h l => ⟨h.1 l, h.2 l⟩, fun h => ⟨fun l => (h l).1, fun l => (h l).2⟩⟩
  rw [e, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow,
    orth_pair_card t t' ht ht' hne]

/-- For a set `T` of nonzero vectors with `2^j / 4 ≤ |T| ≤ 2^j / 2`, at least an eighth of
the matrices with `j` rows leave exactly one survivor in `T`. -/
theorem isolate (T : Finset (Fin w → ZMod 2)) (hT : ∀ t ∈ T, t ≠ 0) (j : ℕ)
    (h1 : 2 ^ j ≤ 4 * T.card) (h2 : 2 * T.card ≤ 2 ^ j) :
    (2 ^ w) ^ j ≤ 8 * (Finset.univ.filter (fun A : Fin j → Fin w → ZMod 2 =>
      (T.filter (fun t => A ∈ surv j t)).card = 1)).card := by
  classical
  set Good := Finset.univ.filter (fun A : Fin j → Fin w → ZMod 2 =>
    (T.filter (fun t => A ∈ surv j t)).card = 1) with hGood
  let E : (Fin w → ZMod 2) → Finset (Fin j → Fin w → ZMod 2) :=
    fun t => surv j t \ (T.erase t).biUnion (fun t' => surv j t ∩ surv j t')
  have hE : ∀ t ∈ T, ∀ A ∈ E t, T.filter (fun t' => A ∈ surv j t') = {t} := by
    intro t ht A hA
    obtain ⟨hA1, hA2⟩ := Finset.mem_sdiff.mp hA
    ext t'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht', hs⟩
      by_contra hne
      exact hA2 (Finset.mem_biUnion.mpr ⟨t', Finset.mem_erase.mpr ⟨hne, ht'⟩,
        Finset.mem_inter.mpr ⟨hA1, hs⟩⟩)
    · rintro rfl
      exact ⟨ht, hA1⟩
  have hsub : T.biUnion E ⊆ Good := by
    intro A hA
    obtain ⟨t, ht, hAt⟩ := Finset.mem_biUnion.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hE t ht A hAt, Finset.card_singleton]
  have hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (E t) (E t') := by
    intro t ht t' ht' hne
    rw [Finset.disjoint_left]
    intro A hA hA'
    have e1 := hE t ht A hA
    have e2 := hE t' ht' A hA'
    rw [e1] at e2
    exact hne (Finset.singleton_injective e2)
  have hcard : ∑ t ∈ T, (E t).card ≤ Good.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  -- the two exact counts
  obtain ⟨zc, hzc⟩ : ∃ zc, ∀ t ∈ T, (surv j t).card = zc ∧ 2 ^ j * zc = (2 ^ w) ^ j := by
    rcases T.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
    · exact ⟨0, fun t ht => by rw [h] at ht; simp at ht⟩
    · refine ⟨(surv j t0).card, fun t ht => ⟨?_, surv_card j t0 (hT t0 ht0)⟩⟩
      have a := surv_card j t (hT t ht)
      have b := surv_card j t0 (hT t0 ht0)
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by norm_num)) (a.trans b.symm)
  have hpos : 0 < 4 ^ j := Nat.pow_pos (by norm_num)
  have hEt : ∀ t ∈ T, 4 ^ j * (surv j t).card
      ≤ 4 ^ j * (E t).card + (T.card - 1) * (2 ^ w) ^ j := by
    intro t ht
    have hle : (surv j t).card ≤ (E t).card
        + ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card := by
      have := Finset.le_card_sdiff ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t'))
        (surv j t)
      show (surv j t).card ≤ (surv j t \ _).card + _
      omega
    have hU : 4 ^ j * ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card
        ≤ (T.card - 1) * (2 ^ w) ^ j := by
      calc 4 ^ j * ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_20
          ≤ 4 ^ j * ∑ t' ∈ T.erase t, (surv j t ∩ surv j t').card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ t' ∈ T.erase t, 4 ^ j * (surv j t ∩ surv j t').card := Finset.mul_sum _ _ _
        _ = ∑ _t' ∈ T.erase t, (2 ^ w) ^ j :=
            Finset.sum_congr rfl (fun t' ht' => surv_pair_card j t t' (hT t ht)
              (hT t' (Finset.mem_of_mem_erase ht')) (Finset.ne_of_mem_erase ht').symm)
        _ = (T.card - 1) * (2 ^ w) ^ j := by
            rw [Finset.sum_const, Finset.card_erase_of_mem ht, smul_eq_mul]
    calc 4 ^ j * (surv j t).card
        ≤ 4 ^ j * ((E t).card + ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card) :=
          Nat.mul_le_mul_left _ hle
      _ = 4 ^ j * (E t).card + 4 ^ j * ((T.erase t).biUnion
            (fun t' => surv j t ∩ surv j t')).card := Nat.mul_add _ _ _
      _ ≤ 4 ^ j * (E t).card + (T.card - 1) * (2 ^ w) ^ j := Nat.add_le_add_left hU _
  -- sum over T
  have hsum : T.card * (2 ^ j * (2 ^ w) ^ j)
      ≤ 4 ^ j * Good.card + T.card * ((T.card - 1) * (2 ^ w) ^ j) := by
    have e4 : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have hs := Finset.sum_le_sum hEt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hr : ∑ t ∈ T, 4 ^ j * (E t).card = 4 ^ j * ∑ t ∈ T, (E t).card :=
      (Finset.mul_sum _ _ _).symm
    have hl : ∑ t ∈ T, 4 ^ j * (surv j t).card = T.card * (2 ^ j * (2 ^ w) ^ j) := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [(hzc t ht).1]), Finset.sum_const, smul_eq_mul]
      rcases T.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
      · rw [h]; simp
      · rw [e4, Nat.mul_assoc, (hzc t0 ht0).2]
    rw [hl, hr] at hs
    exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) _)
  -- arithmetic
  generalize (2 ^ w) ^ j = P at hsum ⊢
  generalize Good.card = G at hsum ⊢
  have e4 : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  rw [e4] at hsum hpos
  generalize 2 ^ j = J at hsum h1 h2 hpos
  generalize T.card = n at hsum h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, J = n + m := ⟨J - n, by omega⟩
  have hnm : n * m * P ≤ (n + m) * (n + m) * G := by
    have h3 : n * ((n - 1) * P) ≤ n * (n * P) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h4 : n * ((n + m) * P) = n * (n * P) + n * m * P := by ring
    omega
  have h5 : (n + m) * (n + m) ≤ 8 * (n * m) := by
    have a : n + m ≤ 4 * n := h1
    have b : n + m ≤ 2 * m := by omega
    calc (n + m) * (n + m) ≤ (4 * n) * (2 * m) := Nat.mul_le_mul a b
      _ = 8 * (n * m) := by ring
  have h6 : (n + m) * (n + m) * P ≤ (n + m) * (n + m) * (8 * G) :=
    calc (n + m) * (n + m) * P ≤ 8 * (n * m) * P := Nat.mul_le_mul_right _ h5
      _ = 8 * (n * m * P) := by ring
      _ ≤ 8 * ((n + m) * (n + m) * G) := Nat.mul_le_mul_left _ hnm
      _ = (n + m) * (n + m) * (8 * G) := by ring
  exact Nat.le_of_mul_le_mul_left h6 hpos

end isolate

/-- A form over the wires `ι`: coefficients and monomials. -/
abbrev Form (ι : Type) := List (ℤ × List ι)

variable {ι κ : Type}

private theorem wm__gh_jkivilin_cd1b96a8_20 : True := trivial

theorem ifp {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- A monomial is true when all its wires are. -/
def monTrue (u : ι → Bool) (l : List ι) : Bool := l.all u

/-- The value of a form at an assignment of the wires. -/
def Form.val (F : Form ι) (u : ι → Bool) : ℤ :=
  (F.map (fun p => if monTrue u p.2 = true then p.1 else 0)).sum

/-- The sum of the absolute values of the coefficients. -/
def Form.norm (F : Form ι) : ℕ := (F.map (fun p => p.1.natAbs)).sum

def Form.smul (c : ℤ) (F : Form ι) : Form ι := F.map (fun p => (c * p.1, p.2))

def Form.mul (F G : Form ι) : Form ι :=
  F.flatMap (fun p => G.map (fun r => (p.1 * r.1, p.2 ++ r.2)))

def Form.one : Form ι := [(1, [])]

def Form.var (i : ι) : Form ι := [(1, [i])]

/-- The product of a list of forms. -/
def prodF : List (Form ι) → Form ι
  | [] => Form.one
  | F :: l => Form.mul F (prodF l)

theorem val_nil (u : ι → Bool) : Form.val ([] : Form ι) u = 0 := rfl

theorem val_cons (p : ℤ × List ι) (F : Form ι) (u : ι → Bool) :
    Form.val (p :: F) u = (if monTrue u p.2 = true then p.1 else 0) + Form.val F u := by
  unfold Form.val
  rw [List.map_cons, List.sum_cons]

theorem val_append (F G : Form ι) (u : ι → Bool) :
    Form.val (F ++ G) u = Form.val F u + Form.val G u := by
  unfold Form.val
  rw [List.map_append, List.sum_append]

theorem val_smul (c : ℤ) (F : Form ι) (u : ι → Bool) :
    Form.val (Form.smul c F) u = c * Form.val F u := by
  induction F with
  | nil => simp [Form.smul, Form.val]
  | cons p F ih =>
    have e : Form.smul c (p :: F) = (c * p.1, p.2) :: Form.smul c F := rfl
    rw [e, val_cons, val_cons, ih, mul_add]
    split <;> simp

theorem val_mapMul (p : ℤ × List ι) (G : Form ι) (u : ι → Bool) :
    Form.val (G.map (fun r => (p.1 * r.1, p.2 ++ r.2))) u
      = (if monTrue u p.2 = true then p.1 else 0) * Form.val G u := by
  induction G with
  | nil => simp [Form.val]
  | cons r G ihG =>
    rw [List.map_cons, val_cons, val_cons, ihG, mul_add]
    congr 1
    unfold monTrue
    rw [List.all_append]
    cases h1 : p.2.all u <;> cases h2 : r.2.all u <;> simp

theorem val_mul (F G : Form ι) (u : ι → Bool) :
    Form.val (Form.mul F G) u = Form.val F u * Form.val G u := by
  induction F with
  | nil => simp [Form.mul, Form.val]
  | cons p F ih =>
    have e : Form.mul (p :: F) G = G.map (fun r => (p.1 * r.1, p.2 ++ r.2)) ++ Form.mul F G := rfl
    rw [e, val_append, ih, val_cons, add_mul, val_mapMul]

theorem val_one (u : ι → Bool) : Form.val (Form.one : Form ι) u = 1 := by
  simp [Form.one, Form.val, monTrue]

theorem val_var (i : ι) (u : ι → Bool) :
    Form.val (Form.var i) u = if u i = true then 1 else 0 := by
  simp [Form.var, Form.val, monTrue]

theorem norm_cons (p : ℤ × List ι) (F : Form ι) :
    Form.norm (p :: F) = p.1.natAbs + Form.norm F := by
  unfold Form.norm
  rw [List.map_cons, List.sum_cons]

theorem norm_append (F G : Form ι) : Form.norm (F ++ G) = Form.norm F + Form.norm G := by
  unfold Form.norm
  rw [List.map_append, List.sum_append]

theorem norm_smul (c : ℤ) (F : Form ι) : Form.norm (Form.smul c F) = c.natAbs * Form.norm F := by
  induction F with
  | nil => simp [Form.smul, Form.norm]
  | cons p F ih =>
    have e : Form.smul c (p :: F) = (c * p.1, p.2) :: Form.smul c F := rfl
    rw [e, norm_cons, norm_cons, ih, Int.natAbs_mul, Nat.mul_add]

theorem norm_mapMul (p : ℤ × List ι) (G : Form ι) :
    Form.norm (G.map (fun r => (p.1 * r.1, p.2 ++ r.2))) = p.1.natAbs * Form.norm G := by
  induction G with
  | nil => simp [Form.norm]
  | cons r G ihG =>
    rw [List.map_cons, norm_cons, norm_cons, ihG, Int.natAbs_mul, Nat.mul_add]

theorem norm_mul (F G : Form ι) : Form.norm (Form.mul F G) = Form.norm F * Form.norm G := by
  induction F with
  | nil => simp [Form.mul, Form.norm]
  | cons p F ih =>
    have e : Form.mul (p :: F) G = G.map (fun r => (p.1 * r.1, p.2 ++ r.2)) ++ Form.mul F G := rfl
    rw [e, norm_append, ih, norm_cons, Nat.add_mul, norm_mapMul]

theorem norm_one : Form.norm (Form.one : Form ι) = 1 := by simp [Form.one, Form.norm]

theorem norm_var (i : ι) : Form.norm (Form.var i) = 1 := by simp [Form.var, Form.norm]

theorem abs_val_le (F : Form ι) (u : ι → Bool) : (Form.val F u).natAbs ≤ Form.norm F := by
  induction F with
  | nil => simp [Form.val, Form.norm]
  | cons p F ih =>
    rw [val_cons, norm_cons]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    split <;> simp

/-- Every monomial has at most `D` wires. -/
def Form.degLe (F : Form ι) (D : ℕ) : Prop := ∀ p ∈ F, p.2.length ≤ D

theorem degLe_mul (F G : Form ι) (D E : ℕ) (hF : F.degLe D) (hG : G.degLe E) :
    (Form.mul F G).degLe (D + E) := by
  intro q hq
  unfold Form.mul at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  rw [List.length_append]
  exact Nat.add_le_add (hF p hp) (hG r hr)

theorem length_mul (F G : Form ι) : (Form.mul F G).length = F.length * G.length := by
  induction F with
  | nil => simp [Form.mul]
  | cons p F ih =>
    have e : Form.mul (p :: F) G = G.map (fun r => (p.1 * r.1, p.2 ++ r.2)) ++ Form.mul F G := rfl
    rw [e, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-! ## Products of lists of forms -/

theorem val_prodF (l : List (Form ι)) (u : ι → Bool) :
    Form.val (prodF l) u = (l.map (fun F => Form.val F u)).prod := by
  induction l with
  | nil => exact val_one u
  | cons F l ih => rw [prodF, val_mul, ih, List.map_cons, List.prod_cons]

theorem norm_prodF (l : List (Form ι)) (B : ℕ) (h : ∀ F ∈ l, Form.norm F ≤ B) :
    Form.norm (prodF l) ≤ B ^ l.length := by
  induction l with
  | nil => rw [prodF, norm_one]; simp
  | cons F l ih =>
    rw [prodF, norm_mul, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h F List.mem_cons_self) (ih (fun G hG => h G (List.mem_cons_of_mem _ hG)))

theorem degLe_prodF (l : List (Form ι)) (E : ℕ) (h : ∀ F ∈ l, F.degLe E) :
    (prodF l).degLe (l.length * E) := by
  induction l with
  | nil =>
    intro p hp
    simp [prodF, Form.one] at hp
    rw [hp]; simp
  | cons F l ih =>
    rw [prodF, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact degLe_mul _ _ _ _ (h F List.mem_cons_self)
      (ih (fun G hG => h G (List.mem_cons_of_mem _ hG)))

theorem length_prodF (l : List (Form ι)) (Lb : ℕ) (h : ∀ F ∈ l, F.length ≤ Lb) :
    (prodF l).length ≤ Lb ^ l.length := by
  induction l with
  | nil => simp [prodF, Form.one]
  | cons F l ih =>
    rw [prodF, length_mul, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h F List.mem_cons_self) (ih (fun G hG => h G (List.mem_cons_of_mem _ hG)))

/-! ## Substitution -/

/-- Replace every wire by a form. -/
def substF (ρ : ι → Form κ) (F : Form ι) : Form κ :=
  F.flatMap (fun p => Form.smul p.1 (prodF (p.2.map ρ)))

theorem substF_cons (ρ : ι → Form κ) (p : ℤ × List ι) (F : Form ι) :
    substF ρ (p :: F) = Form.smul p.1 (prodF (p.2.map ρ)) ++ substF ρ F := rfl

/-- The value of a product of replacing forms, modulo `M`. -/
theorem prod_congr_mod (M : ℤ) (ρ : ι → Form κ) (u : ι → Bool) (v : κ → Bool) (l : List ι)
    (h : ∀ i ∈ l, M ∣ Form.val (ρ i) v - (if u i = true then 1 else 0)) :
    M ∣ Form.val (prodF (l.map ρ)) v - (if monTrue u l = true then 1 else 0) := by
  induction l with
  | nil => simp [prodF, val_one, monTrue]
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_21
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    have h2 := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [List.map_cons, prodF, val_mul]
    have e : (if monTrue u (i :: l) = true then (1 : ℤ) else 0)
        = (if u i = true then 1 else 0) * (if monTrue u l = true then 1 else 0) := by
      unfold monTrue
      rw [List.all_cons]
      cases u i <;> cases l.all u <;> simp
    rw [e]
    have e2 : Form.val (ρ i) v * Form.val (prodF (l.map ρ)) v
        - (if u i = true then 1 else 0) * (if monTrue u l = true then (1 : ℤ) else 0)
        = (Form.val (ρ i) v - (if u i = true then 1 else 0)) * Form.val (prodF (l.map ρ)) v
          + (if u i = true then 1 else 0)
            * (Form.val (prodF (l.map ρ)) v - (if monTrue u l = true then 1 else 0)) := by ring
    rw [e2]
    exact dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_left h2 _)

/-- The substitution step: if every replacing form has the 0/1 value of its wire modulo `M`,
the new form has the value of the old one modulo `M`. -/
theorem val_subst (M : ℤ) (ρ : ι → Form κ) (u : ι → Bool) (v : κ → Bool) (F : Form ι)
    (h : ∀ p ∈ F, ∀ i ∈ p.2, M ∣ Form.val (ρ i) v - (if u i = true then 1 else 0)) :
    M ∣ Form.val (substF ρ F) v - Form.val F u := by
  induction F with
  | nil => simp [substF, Form.val]
  | cons p F ih =>
    rw [substF_cons, val_append, val_smul, val_cons]
    have h1 := prod_congr_mod M ρ u v p.2 (h p List.mem_cons_self)
    have h2 := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have e : p.1 * Form.val (prodF (p.2.map ρ)) v + Form.val (substF ρ F) v
        - ((if monTrue u p.2 = true then p.1 else 0) + Form.val F u)
        = p.1 * (Form.val (prodF (p.2.map ρ)) v - (if monTrue u p.2 = true then 1 else 0))
          + (Form.val (substF ρ F) v - Form.val F u) := by
      split <;> ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h1 _) h2

private theorem wm__gh_jkivilin_cd1b96a8_21 : True := trivial

theorem norm_subst (ρ : ι → Form κ) (F : Form ι) (B D : ℕ) (hB : 1 ≤ B) (hD : F.degLe D)
    (hρ : ∀ p ∈ F, ∀ i ∈ p.2, Form.norm (ρ i) ≤ B) :
    Form.norm (substF ρ F) ≤ Form.norm F * B ^ D := by
  induction F with
  | nil => simp [substF, Form.norm]
  | cons p F ih =>
    rw [substF_cons, norm_append, norm_smul, norm_cons, Nat.add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
      (ih (fun r hr => hD r (List.mem_cons_of_mem _ hr))
        (fun r hr => hρ r (List.mem_cons_of_mem _ hr)))
    have h1 := norm_prodF (p.2.map ρ) B (fun G hG => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
      exact hρ p List.mem_cons_self i hi)
    rw [List.length_map] at h1
    exact h1.trans (Nat.pow_le_pow_right hB (hD p List.mem_cons_self))

theorem degLe_subst (ρ : ι → Form κ) (F : Form ι) (D E : ℕ) (hD : F.degLe D)
    (hρ : ∀ p ∈ F, ∀ i ∈ p.2, (ρ i).degLe E) : (substF ρ F).degLe (D * E) := by
  intro q hq
  unfold substF at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  unfold Form.smul at hq'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  have h1 := degLe_prodF (p.2.map ρ) E (fun G hG => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
    exact hρ p hp i hi) r hr
  rw [List.length_map] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (hD p hp))

theorem length_subst (ρ : ι → Form κ) (F : Form ι) (Lb D : ℕ) (hL : 1 ≤ Lb) (hD : F.degLe D)
    (hρ : ∀ p ∈ F, ∀ i ∈ p.2, (ρ i).length ≤ Lb) :
    (substF ρ F).length ≤ F.length * Lb ^ D := by
  induction F with
  | nil => simp [substF]
  | cons p F ih =>
    have h0 := ih (fun r hr => hD r (List.mem_cons_of_mem _ hr))
      (fun r hr => hρ r (List.mem_cons_of_mem _ hr))
    have h1 := length_prodF (p.2.map ρ) Lb (fun G hG => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
      exact hρ p List.mem_cons_self i hi)
    rw [List.length_map] at h1
    have h2 : (Form.smul p.1 (prodF (p.2.map ρ))).length ≤ Lb ^ D := by
      unfold Form.smul
      rw [List.length_map]
      exact h1.trans (Nat.pow_le_pow_right hL (hD p List.mem_cons_self))
    rw [substF_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add h0 h2)

/-! ## Recovering a small value from its residue -/

/-- The centered residue. -/
def cres (M a : ℤ) : ℤ := if 2 * (a % M) < M then a % M else a % M - M

theorem cres_eq (M a b : ℤ) (hdvd : M ∣ a - b) (hb : 2 * |b| < M) :
    cres M a = b := by
  have hab : a % M = b % M :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  unfold cres
  rw [hab]
  have hb' : |b| < M := by
    have := abs_nonneg b
    omega
  have hb'' := abs_lt.mp hb'
  rcases le_or_gt 0 b with hpos | hneg
  · have e : b % M = b := Int.emod_eq_of_lt hpos hb''.2
    rw [e, ifp _ _ (by rw [abs_of_nonneg hpos] at hb; exact hb)]
  · have e : b % M = b + M := by
      have : (b + M) % M = b + M := Int.emod_eq_of_lt (by omega) (by omega)
      rw [← this, Int.add_emod_right]
    rw [e, ifn _ _ (by rw [abs_of_neg hneg] at hb; omega)]
    ring

/-! ## Arithmetic of forms: sums of wires, powers, `1 - F`, Toda's polynomial -/

section gateforms

variable {ι : Type}

/-- The number of true wires of a list, as a form. -/
def sumVars (I : List ι) : Form ι := I.map (fun i => ((1 : ℤ), [i]))

theorem val_sumVars (I : List ι) (u : ι → Bool) :
    Form.val (sumVars I) u = ((I.filter (fun i => u i)).length : ℤ) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have e : sumVars (i :: I) = (1, [i]) :: sumVars I := rfl
    rw [e, val_cons, ih, List.filter_cons]
    cases h : u i <;> simp [monTrue, h]
    ring

theorem norm_sumVars (I : List ι) : Form.norm (sumVars I) = I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have e : sumVars (i :: I) = (1, [i]) :: sumVars I := rfl
    rw [e, norm_cons, ih, List.length_cons]
    simp
    ring

theorem degLe_sumVars (I : List ι) : (sumVars I).degLe 1 := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  simp

theorem length_sumVars (I : List ι) : (sumVars I).length = I.length := List.length_map _

/-- The power of a form. -/
def Form.pow (F : Form ι) (k : ℕ) : Form ι := prodF (List.replicate k F)

theorem val_pow (F : Form ι) (k : ℕ) (u : ι → Bool) :
    Form.val (Form.pow F k) u = Form.val F u ^ k := by
  unfold Form.pow
  rw [val_prodF, List.map_replicate, List.prod_replicate]

theorem norm_pow (F : Form ι) (k : ℕ) : Form.norm (Form.pow F k) ≤ Form.norm F ^ k := by
  have := norm_prodF (List.replicate k F) (Form.norm F)
    (fun G hG => by rw [List.eq_of_mem_replicate hG])
  rwa [List.length_replicate] at this

theorem degLe_pow (F : Form ι) (k E : ℕ) (h : F.degLe E) : (Form.pow F k).degLe (k * E) := by
  have := degLe_prodF (List.replicate k F) E (fun G hG => by rw [List.eq_of_mem_replicate hG]; exact h)
  rwa [List.length_replicate] at this

theorem length_pow (F : Form ι) (k : ℕ) : (Form.pow F k).length ≤ F.length ^ k := by
  have := length_prodF (List.replicate k F) F.length
    (fun G hG => by rw [List.eq_of_mem_replicate hG])
  rwa [List.length_replicate] at this

/-- `1 - F`. -/
def Form.sub1 (F : Form ι) : Form ι := Form.one ++ Form.smul (-1) F

theorem val_sub1 (F : Form ι) (u : ι → Bool) : Form.val (Form.sub1 F) u = 1 - Form.val F u := by
  unfold Form.sub1
  rw [val_append, val_one, val_smul]
  ring

theorem norm_sub1 (F : Form ι) : Form.norm (Form.sub1 F) = 1 + Form.norm F := by
  unfold Form.sub1
  rw [norm_append, norm_one, norm_smul]
  simp

theorem degLe_smul (c : ℤ) (F : Form ι) (E : ℕ) (h : F.degLe E) : (Form.smul c F).degLe E := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact h r hr

theorem degLe_append (F G : Form ι) (E : ℕ) (hF : F.degLe E) (hG : G.degLe E) :
    (F ++ G).degLe E := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hF p h
  · exact hG p h

theorem degLe_mono (F : Form ι) (D E : ℕ) (h : F.degLe D) (hDE : D ≤ E) : F.degLe E :=
  fun p hp => (h p hp).trans hDE

theorem degLe_sub1 (F : Form ι) (E : ℕ) (h : F.degLe E) : (Form.sub1 F).degLe E := by
  refine degLe_append _ _ _ ?_ (degLe_smul _ _ _ h)
  intro p hp
  simp [Form.one] at hp
  rw [hp]
  exact Nat.zero_le _

theorem length_sub1 (F : Form ι) : (Form.sub1 F).length = 1 + F.length := by
  simp [Form.sub1, Form.one, Form.smul]
  omega

/-- Toda's polynomial on forms: `3 F^2 - 2 F^3`. -/
def QF (F : Form ι) : Form ι :=
  Form.smul 3 (Form.mul F F) ++ Form.smul (-2) (Form.mul F (Form.mul F F))

theorem val_QF (F : Form ι) (u : ι → Bool) : Form.val (QF F) u = Q (Form.val F u) := by
  unfold QF Q
  rw [val_append, val_smul, val_smul, val_mul, val_mul, val_mul]
  ring

theorem norm_QF (F : Form ι) :
    Form.norm (QF F) = 3 * (Form.norm F * Form.norm F)
      + 2 * (Form.norm F * (Form.norm F * Form.norm F)) := by
  unfold QF
  rw [norm_append, norm_smul, norm_smul, norm_mul, norm_mul, norm_mul]
  rfl

theorem degLe_QF (F : Form ι) (E : ℕ) (h : F.degLe E) : (QF F).degLe (3 * E) := by
  unfold QF
  refine degLe_append _ _ _ (degLe_smul _ _ _ (degLe_mono _ (E + E) _ (degLe_mul _ _ _ _ h h)
    (by omega))) (degLe_smul _ _ _ (degLe_mono _ (E + (E + E)) _
      (degLe_mul _ _ _ _ h (degLe_mul _ _ _ _ h h)) (by omega)))

theorem length_QF (F : Form ι) :
    (QF F).length = F.length * F.length + F.length * (F.length * F.length) := by
  simp [QF, Form.smul, length_mul]

/-- Toda's polynomial iterated on forms. -/
def QtF : ℕ → Form ι → Form ι
  | 0, F => F
  | t + 1, F => QF (QtF t F)

theorem val_QtF (t : ℕ) (F : Form ι) (u : ι → Bool) :
    Form.val (QtF t F) u = Qt t (Form.val F u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [QtF, val_QF, ih]; rfl

theorem norm_QtF (t : ℕ) (F : Form ι) :
    5 * Form.norm (QtF t F) ≤ (5 * Form.norm F) ^ 3 ^ t := by
  induction t with
  | zero => simp [QtF]
  | succ t ih =>
    rw [QtF, norm_QF, pow_succ, pow_mul]
    generalize Form.norm (QtF t F) = n at ih ⊢
    generalize (5 * Form.norm F) ^ 3 ^ t = b at ih ⊢
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_22
    have h3 : (5 * n) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left ih 3
    refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have h1 : n * n ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h)
      have e : (5 * n) ^ 3 = 125 * (n * (n * n)) := by ring
      rw [e]
      omega

private theorem wm__gh_jkivilin_cd1b96a8_22 : True := trivial

theorem degLe_QtF (t : ℕ) (F : Form ι) (E : ℕ) (h : F.degLe E) : (QtF t F).degLe (3 ^ t * E) := by
  induction t with
  | zero => simpa [QtF] using h
  | succ t ih =>
    rw [QtF, pow_succ, Nat.mul_comm (3 ^ t) 3, Nat.mul_assoc]
    exact degLe_QF _ _ ih

theorem length_QtF (t : ℕ) (F : Form ι) : 2 * (QtF t F).length ≤ (2 * F.length) ^ 3 ^ t := by
  induction t with
  | zero => simp [QtF]
  | succ t ih =>
    rw [QtF, length_QF, pow_succ, pow_mul]
    generalize (QtF t F).length = n at ih ⊢
    generalize (2 * F.length) ^ 3 ^ t = b at ih ⊢
    have h3 : (2 * n) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left ih 3
    refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have h1 : n * n ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h)
      have e : (2 * n) ^ 3 = 8 * (n * (n * n)) := by ring
      rw [e]
      omega

/-- The form of a gate "the number of true inputs is divisible by the prime `q`", with value
0 or 1 modulo `q^(2^t)`. -/
def modForm (q t : ℕ) (I : List ι) : Form ι :=
  QtF t (Form.sub1 (Form.pow (sumVars I) (q - 1)))

theorem val_modForm (q : ℕ) (hq : q.Prime) (t : ℕ) (I : List ι) (u : ι → Bool) :
    ((q : ℤ) ^ (2 ^ t)) ∣ Form.val (modForm q t I) u
      - (if q ∣ (I.filter (fun i => u i)).length then 1 else 0) := by
  unfold modForm
  rw [val_QtF, val_sub1, val_pow, val_sumVars]
  have h := mod_ind q hq ((I.filter (fun i => u i)).length : ℤ) t
  by_cases hd : q ∣ (I.filter (fun i => u i)).length
  · rw [ifp _ _ hd]
    exact h.1 (Int.natCast_dvd_natCast.mpr hd)
  · rw [ifn _ _ hd, sub_zero]
    exact h.2 (fun hc => hd (Int.natCast_dvd_natCast.mp hc))

theorem norm_modForm (q t : ℕ) (I : List ι) :
    Form.norm (modForm q t I) ≤ (5 * (1 + I.length ^ (q - 1))) ^ 3 ^ t := by
  unfold modForm
  have h1 := norm_QtF t (Form.sub1 (Form.pow (sumVars I) (q - 1)))
  have h2 : Form.norm (Form.sub1 (Form.pow (sumVars I) (q - 1))) ≤ 1 + I.length ^ (q - 1) := by
    rw [norm_sub1]
    have := norm_pow (sumVars I) (q - 1)
    rw [norm_sumVars] at this
    omega
  have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h2) (3 ^ t)
  omega

theorem degLe_modForm (q t : ℕ) (I : List ι) : (modForm q t I).degLe (3 ^ t * (q - 1)) := by
  unfold modForm
  have := degLe_pow (sumVars I) (q - 1) 1 (degLe_sumVars I)
  rw [Nat.mul_one] at this
  exact degLe_QtF t _ _ (degLe_sub1 _ _ this)

theorem length_modForm (q t : ℕ) (I : List ι) :
    (modForm q t I).length ≤ (2 * (1 + I.length ^ (q - 1))) ^ 3 ^ t := by
  unfold modForm
  have h1 := length_QtF t (Form.sub1 (Form.pow (sumVars I) (q - 1)))
  have h2 : (Form.sub1 (Form.pow (sumVars I) (q - 1))).length ≤ 1 + I.length ^ (q - 1) := by
    rw [length_sub1]
    have := length_pow (sumVars I) (q - 1)
    rw [length_sumVars] at this
    omega
  have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h2) (3 ^ t)
  omega

end gateforms

/-! ## Removing the gates rank by rank

Every wire has a rank; inputs have rank 0, and a wire of rank `ρ ≥ 1` has, for every `t`, a
form over wires of smaller rank with its 0/1 value modulo `q_ρ^(2^t)`. Going down from the
top rank, all wires of one rank are replaced at once, with `t` chosen from the norm of the
current form; `elimσ` undoes the residues. The result is a form over the inputs. -/

section elim

variable {ι : Type}

theorem mem_mul_wire (F G : Form ι) (q : ℤ × List ι) (hq : q ∈ Form.mul F G) (k : ι)
    (hk : k ∈ q.2) : (∃ p ∈ F, k ∈ p.2) ∨ (∃ r ∈ G, k ∈ r.2) := by
  unfold Form.mul at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  rcases List.mem_append.mp hk with h | h
  · exact Or.inl ⟨p, hp, h⟩
  · exact Or.inr ⟨r, hr, h⟩

theorem mem_prodF_wire (l : List (Form ι)) (q : ℤ × List ι) (hq : q ∈ prodF l) (k : ι)
    (hk : k ∈ q.2) : ∃ F ∈ l, ∃ p ∈ F, k ∈ p.2 := by
  induction l generalizing q with
  | nil =>
    simp [prodF, Form.one] at hq
    rw [hq] at hk
    simp at hk
  | cons F l ih =>
    rcases mem_mul_wire F (prodF l) q hq k hk with ⟨p, hp, h⟩ | ⟨r, hr, h⟩
    · exact ⟨F, List.mem_cons_self, p, hp, h⟩
    · obtain ⟨G, hG, p, hp, h'⟩ := ih r hr h
      exact ⟨G, List.mem_cons_of_mem _ hG, p, hp, h'⟩

theorem mem_subst_wire {κ : Type} (ρ : ι → Form κ) (F : Form ι) (q : ℤ × List κ)
    (hq : q ∈ substF ρ F) (k : κ) (hk : k ∈ q.2) :
    ∃ p ∈ F, ∃ i ∈ p.2, ∃ r ∈ ρ i, k ∈ r.2 := by
  unfold substF at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  unfold Form.smul at hq'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  obtain ⟨G, hG, r', hr', h⟩ := mem_prodF_wire (p.2.map ρ) r hr k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
  exact ⟨p, hp, i, hi, r', hr', h⟩

/-- The exponent of the amplification for a form of norm `n`: `2^(2^t) > 2 n`. -/
def tOf (n : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 (2 * n + 2))

theorem tOf_spec (n : ℕ) : 2 * n + 2 ≤ 2 ^ 2 ^ tOf n := by
  unfold tOf
  exact (Nat.le_pow_clog (by norm_num) _).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_pow_clog (by norm_num) _))

variable (rk : ι → ℕ) (qf : ℕ → ℕ) (G : ℕ → ℕ → ι → Form ι)

/-- Replace all wires of rank `ρ`. -/
def stepF [DecidableEq ℕ] (ρ : ℕ) (F : Form ι) : Form ι :=
  substF (fun i => if rk i = ρ then G ρ (tOf (Form.norm F)) i else Form.var i) F

/-- Replace the wires of ranks `R, R - 1, …, 1`, in this order. -/
def elimF : ℕ → Form ι → Form ι
  | 0, F => F
  | R + 1, F => elimF R (stepF rk G (R + 1) F)

/-- Undo the residues: from the value of the final form to the value of the first one. -/
def elimσ : ℕ → Form ι → ℤ → ℤ
  | 0, _, z => z
  | R + 1, F, z =>
    cres ((qf (R + 1) : ℤ) ^ 2 ^ tOf (Form.norm F)) (elimσ R (stepF rk G (R + 1) F) z)

/-- All wires of the form have rank at most `R`. -/
def Form.rankLe (F : Form ι) (R : ℕ) : Prop := ∀ p ∈ F, ∀ k ∈ p.2, rk k ≤ R

theorem stepF_rank (R : ℕ) (F : Form ι) (hF : Form.rankLe rk F (R + 1))
    (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ) :
    Form.rankLe rk (stepF rk G (R + 1) F) R := by
  intro q hq k hk
  obtain ⟨p, hp, i, hi, r, hr, hkr⟩ := mem_subst_wire _ F q hq k hk
  by_cases h : rk i = R + 1
  · rw [ifp _ _ h] at hr
    exact Nat.lt_succ_iff.mp (hG (R + 1) _ i h r hr k hkr)
  · rw [ifn _ _ h] at hr
    simp [Form.var] at hr
    rw [hr] at hkr
    have : k = i := by simpa using hkr
    rw [this]
    have := hF p hp i hi
    omega

end elim

/-! ## The measures along the elimination -/

section elimBounds

variable {ι : Type} (rk : ι → ℕ) (G : ℕ → ℕ → ι → Form ι)

theorem tOf_mono {a b : ℕ} (h : a ≤ b) : tOf a ≤ tOf b := by
  unfold tOf
  exact Nat.clog_mono_right _ (Nat.clog_mono_right _ (by omega))

theorem degLe_var (i : ι) : (Form.var i).degLe 1 := by
  intro p hp
  simp [Form.var] at hp
  rw [hp]
  simp

/-- One step, on the triple (norm, monomial size, number of monomials). -/
def bstep (nb db lb : ℕ → ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1 * nb (tOf s.1) ^ s.2.1, s.2.1 * db (tOf s.1), s.2.2 * lb (tOf s.1) ^ s.2.1)

theorem step_bounds (nb db lb : ℕ → ℕ) (hnb : Monotone nb) (hdb : Monotone db)
    (hlb : Monotone lb) (hnb1 : ∀ t, 1 ≤ nb t) (hdb1 : ∀ t, 1 ≤ db t) (hlb1 : ∀ t, 1 ≤ lb t)
    (hG : ∀ ρ t i, Form.norm (G ρ t i) ≤ nb t ∧ (G ρ t i).degLe (db t) ∧ (G ρ t i).length ≤ lb t)
    (ρ : ℕ) (F : Form ι) (s : ℕ × ℕ × ℕ) (h1 : Form.norm F ≤ s.1) (h2 : F.degLe s.2.1)
    (h3 : F.length ≤ s.2.2) :
    Form.norm (stepF rk G ρ F) ≤ (bstep nb db lb s).1 ∧
      (stepF rk G ρ F).degLe (bstep nb db lb s).2.1 ∧
      (stepF rk G ρ F).length ≤ (bstep nb db lb s).2.2 := by
  have ht := tOf_mono h1
  unfold stepF bstep
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_subst _ F (nb (tOf s.1)) s.2.1 (hnb1 _) h2 (fun p _ i _ => ?_)).trans
      (Nat.mul_le_mul_right _ h1)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact (hG ρ _ i).1.trans (hnb ht)
    · rw [ifn _ _ h, norm_var]
      exact hnb1 _
  · refine degLe_subst _ F s.2.1 (db (tOf s.1)) h2 (fun p _ i _ => ?_)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact degLe_mono _ _ _ (hG ρ _ i).2.1 (hdb ht)
    · rw [ifn _ _ h]
      exact degLe_mono _ _ _ (degLe_var i) (hdb1 _)
  · refine (length_subst _ F (lb (tOf s.1)) s.2.1 (hlb1 _) h2 (fun p _ i _ => ?_)).trans
      (Nat.mul_le_mul_right _ h3)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact (hG ρ _ i).2.2.trans (hlb ht)
    · rw [ifn _ _ h]
      exact (by simp [Form.var] : (Form.var i).length ≤ 1).trans (hlb1 _)

end elimBounds

/-! ## Prime powers: binomial forms and Lucas -/

section lucas

variable {ι : Type}

/-- The number of true sublists of length `k`: a binomial coefficient of the number of true
wires. -/
theorem count_sublists (u : ι → Bool) : ∀ (I : List ι) (k : ℕ),
    ((List.sublistsLen k I).filter (fun l => monTrue u l)).length
      = Nat.choose (I.filter (fun i => u i)).length k
  | I, 0 => by
    rw [List.sublistsLen_zero, Nat.choose_zero_right]
    rfl
  | [], k + 1 => by simp
  | a :: I, k + 1 => by
    rw [List.sublistsLen_succ_cons, List.filter_append, List.length_append,
      count_sublists u I (k + 1), List.filter_cons]
    have hm : ((List.map (List.cons a) (List.sublistsLen k I)).filter
        (fun l => monTrue u l)).length
        = if u a = true then ((List.sublistsLen k I).filter (fun l => monTrue u l)).length
          else 0 := by
      rw [List.filter_map, List.length_map]
      cases h : u a
      · simp [monTrue, Function.comp_def, h]
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_23
      · simp [monTrue, Function.comp_def, h]
    rw [hm, count_sublists u I k]
    cases h : u a
    · simp
    · simp [Nat.choose_succ_succ, Nat.add_comm]

/-- The binomial coefficient `C(c, k)` of the number `c` of true wires, as a form. -/
def binomForm (k : ℕ) (I : List ι) : Form ι := (List.sublistsLen k I).map (fun l => ((1 : ℤ), l))

private theorem wm__gh_jkivilin_cd1b96a8_23 : True := trivial

theorem val_ones (L : List (List ι)) (u : ι → Bool) :
    Form.val (L.map (fun l => ((1 : ℤ), l))) u = ((L.filter (fun l => monTrue u l)).length : ℤ) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, val_cons, ih, List.filter_cons]
    cases h : monTrue u l <;> simp
    ring

theorem val_binomForm (k : ℕ) (I : List ι) (u : ι → Bool) :
    Form.val (binomForm k I) u = (Nat.choose (I.filter (fun i => u i)).length k : ℤ) := by
  unfold binomForm
  rw [val_ones, count_sublists]

theorem choose_pow_mod (q : ℕ) [Fact q.Prime] : ∀ (i n : ℕ),
    Nat.choose n (q ^ i) ≡ n / q ^ i [MOD q]
  | 0, n => by simp [Nat.ModEq]
  | i + 1, n => by
    have hq : 0 < q := (Fact.out : q.Prime).pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := q ^ (i + 1)) (p := q)
    have e1 : q ^ (i + 1) % q = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have e2 : q ^ (i + 1) / q = q ^ i := by rw [pow_succ]; exact Nat.mul_div_cancel _ hq
    rw [e1, e2, Nat.choose_zero_right, Nat.one_mul] at h
    have h2 := choose_pow_mod q i (n / q)
    have e3 : n / q / q ^ i = n / q ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e3] at h2
    exact h.trans h2

theorem pow_dvd_iff_digits (q : ℕ) (hq : 0 < q) : ∀ (e n : ℕ),
    q ^ e ∣ n ↔ ∀ i < e, q ∣ n / q ^ i
  | 0, n => by simp
  | e + 1, n => by
    rw [pow_succ]
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (pow_dvd_iff_digits q hq e n).mp (Dvd.dvd.trans (Dvd.intro _ rfl) h) i hlt
      · obtain ⟨m, rfl⟩ := h
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos hq)]
        exact Dvd.intro _ rfl
    · intro h
      have h1 := (pow_dvd_iff_digits q hq e n).mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      obtain ⟨m, rfl⟩ := h1
      have h2 := h e (Nat.lt_succ_self e)
      rw [Nat.mul_div_cancel_left _ (Nat.pow_pos hq)] at h2
      exact Nat.mul_dvd_mul_left _ h2

/-- `q^e` divides `n` exactly when `q` divides the binomials `C(n, q^i)`, `i < e`. -/
theorem pow_dvd_iff_choose (q : ℕ) (hq : q.Prime) (e n : ℕ) :
    q ^ e ∣ n ↔ ∀ i < e, q ∣ Nat.choose n (q ^ i) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [pow_dvd_iff_digits q hq.pos]
  refine forall_congr' (fun i => forall_congr' (fun _ => ?_))
  exact ((choose_pow_mod q i n).dvd_iff (dvd_refl q)).symm

end lucas

/-! ## The form of "a prime power divides the number of true inputs" -/

section ppform

variable {ι : Type}

/-- One factor: `q` divides `C(c, q^i)`, amplified. -/
def ppFactor (q t : ℕ) (I : List ι) (i : ℕ) : Form ι :=
  QtF t (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))

/-- `q^e` divides the number of true wires of `I`: value 0 or 1 modulo `q^(2^t)`. -/
def ppForm (q e t : ℕ) (I : List ι) : Form ι := prodF ((List.range e).map (ppFactor q t I))

theorem val_ppFactor (q : ℕ) (hq : q.Prime) (t : ℕ) (I : List ι) (i : ℕ) (u : ι → Bool) :
    ((q : ℤ) ^ 2 ^ t) ∣ Form.val (ppFactor q t I i) u
      - (if q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i) then 1 else 0) := by
  unfold ppFactor
  rw [val_QtF, val_sub1, val_pow, val_binomForm]
  have h := mod_ind q hq (Nat.choose (I.filter (fun k => u k)).length (q ^ i) : ℤ) t
  by_cases hd : q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i)
  · rw [ifp _ _ hd]
    exact h.1 (Int.natCast_dvd_natCast.mpr hd)
  · rw [ifn _ _ hd, sub_zero]
    exact h.2 (fun hc => hd (Int.natCast_dvd_natCast.mp hc))

theorem val_ppForm (q : ℕ) (hq : q.Prime) (e t : ℕ) (I : List ι) (u : ι → Bool) :
    ((q : ℤ) ^ 2 ^ t) ∣ Form.val (ppForm q e t I) u
      - (if q ^ e ∣ (I.filter (fun k => u k)).length then 1 else 0) := by
  have h := prod_congr_mod ((q : ℤ) ^ 2 ^ t) (ppFactor q t I)
    (fun i => decide (q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i))) u (List.range e)
    (fun i _ => by
      have := val_ppFactor q hq t I i u
      by_cases hd : q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i)
      · rw [ifp _ _ hd] at this
        rw [ifp _ _ (decide_eq_true hd)]
        exact this
      · rw [ifn _ _ hd] at this
        rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
        exact this)
  have e1 : (monTrue (fun i => decide (q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i)))
      (List.range e) = true) ↔ q ^ e ∣ (I.filter (fun k => u k)).length := by
    rw [pow_dvd_iff_choose q hq]
    unfold monTrue
    rw [List.all_eq_true]
    constructor
    · intro h' i hi
      exact of_decide_eq_true (h' i (List.mem_range.mpr hi))
    · intro h' i hi
      exact decide_eq_true (h' i (List.mem_range.mp hi))
  unfold ppForm
  by_cases hd : q ^ e ∣ (I.filter (fun k => u k)).length
  · rw [ifp _ _ hd]
    rw [ifp _ _ (e1.mpr hd)] at h
    exact h
  · rw [ifn _ _ hd]
    rw [ifn _ _ (fun hc => hd (e1.mp hc))] at h
    exact h

theorem norm_ones (L : List (List ι)) : Form.norm (L.map (fun l => ((1 : ℤ), l))) = L.length := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, norm_cons, ih, List.length_cons]
    simp
    ring

theorem choose_le_succ_pow (K k m : ℕ) (hk : k ≤ m) : Nat.choose K k ≤ (K + 1) ^ m :=
  (Nat.choose_le_pow K k).trans ((Nat.pow_le_pow_left (Nat.le_succ K) k).trans
    (Nat.pow_le_pow_right (Nat.succ_pos K) hk))

/-- The measures of one factor, for any `m` with `q^i ≤ m` and `q ≤ m`. -/
theorem ppFactor_bounds (q t : ℕ) (I : List ι) (i m : ℕ) (hqi : q ^ i ≤ m) (hq : q ≤ m) :
    Form.norm (ppFactor q t I i) ≤ (5 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t ∧
      (ppFactor q t I i).degLe (3 ^ t * (m * m)) ∧
      (ppFactor q t I i).length ≤ (2 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t := by
  have hB1 : Form.norm (binomForm (q ^ i) I) ≤ (I.length + 1) ^ m := by
    unfold binomForm
    rw [norm_ones, List.length_sublistsLen]
    exact choose_le_succ_pow _ _ _ hqi
  have hB2 : (binomForm (q ^ i) I).length ≤ (I.length + 1) ^ m := by
    unfold binomForm
    rw [List.length_map, List.length_sublistsLen]
    exact choose_le_succ_pow _ _ _ hqi
  have hB3 : (binomForm (q ^ i) I).degLe m := by
    intro p hp
    unfold binomForm at hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    rw [(List.mem_sublistsLen.mp hl).2]
    exact hqi
  have hpw : ∀ a : ℕ, a ≤ (I.length + 1) ^ m → a ^ (q - 1) ≤ (I.length + 1) ^ (m * m) := by
    intro a ha
    calc a ^ (q - 1) ≤ ((I.length + 1) ^ m) ^ (q - 1) := Nat.pow_le_pow_left ha _
      _ ≤ ((I.length + 1) ^ m) ^ m :=
        Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) (by omega)
      _ = (I.length + 1) ^ (m * m) := by rw [← pow_mul]
  unfold ppFactor
  refine ⟨?_, ?_, ?_⟩
  · have h1 := norm_QtF t (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))
    have h2 : Form.norm (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))
        ≤ 1 + (I.length + 1) ^ (m * m) := by
      rw [norm_sub1]
      exact Nat.add_le_add_left ((norm_pow _ _).trans (hpw _ hB1)) 1
    have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h2) (3 ^ t)
    omega
  · have h1 := degLe_pow (binomForm (q ^ i) I) (q - 1) m hB3
    refine degLe_mono _ _ _ (degLe_QtF t _ _ (degLe_sub1 _ _ h1)) ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · have h1 := length_QtF t (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))
    have h2 : (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1))).length
        ≤ 1 + (I.length + 1) ^ (m * m) := by
      rw [length_sub1]
      exact Nat.add_le_add_left ((length_pow _ _).trans (hpw _ hB2)) 1
    have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h2) (3 ^ t)
    omega

/-- The measures of the prime-power form, for any `m ≥ q^e` (so `q ≤ m` and `e ≤ m`). -/
theorem ppForm_bounds (q e t : ℕ) (I : List ι) (m : ℕ) (hq2 : 2 ≤ q) (hm : q ^ e ≤ m)
    (he : 1 ≤ e) :
    Form.norm (ppForm q e t I) ≤ ((5 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t) ^ m ∧
      (ppForm q e t I).degLe (m * (3 ^ t * (m * m))) ∧
      (ppForm q e t I).length ≤ ((2 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t) ^ m := by
  have hqm : q ≤ m := (Nat.le_self_pow (by omega) q).trans hm
  have hem : e ≤ m := (Nat.lt_pow_self hq2).le.trans hm
  have hfac : ∀ F ∈ (List.range e).map (ppFactor q t I),
      Form.norm F ≤ (5 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t ∧
      F.degLe (3 ^ t * (m * m)) ∧
      F.length ≤ (2 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t := by
    intro F hF
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hF
    have hi' := List.mem_range.mp hi
    exact ppFactor_bounds q t I i m
      ((Nat.pow_le_pow_right (by omega) hi'.le).trans hm) hqm
  have hlen : ((List.range e).map (ppFactor q t I)).length = e := by simp
  unfold ppForm
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_prodF _ _ (fun F hF => (hfac F hF).1)
    rw [hlen] at h
    exact h.trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hem)
  · have h := degLe_prodF _ _ (fun F hF => (hfac F hF).2.1)
    rw [hlen] at h
    exact degLe_mono _ _ _ h (Nat.mul_le_mul_right _ hem)
  · have h := length_prodF _ _ (fun F hF => (hfac F hF).2.2)
    rw [hlen] at h
    exact h.trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hem)

end ppform

/-! ## The forms of the random OR and AND -/

section randforms

variable {ι : Type}

/-- The random OR: some set has an odd number of true wires. -/
def orApprox (u : ι → Bool) (Ss : List (List ι)) : Bool :=
  Ss.any (fun S => decide (¬ 2 ∣ (S.filter (fun i => u i)).length))

/-- The random AND: every set has an even number of false wires. -/
def andApprox (u : ι → Bool) (Ss : List (List ι)) : Bool :=
  Ss.all (fun S => decide (2 ∣ (S.filter (fun i => !u i)).length))

def orForm (t : ℕ) (Ss : List (List ι)) : Form ι := Form.sub1 (prodF (Ss.map (modForm 2 t)))

/-- One factor of the random AND: the number of false wires of `S` is even. -/
def andFactor (t : ℕ) (S : List ι) : Form ι :=
  if S.length % 2 = 0 then modForm 2 t S else Form.sub1 (modForm 2 t S)

def andForm (t : ℕ) (Ss : List (List ι)) : Form ι := prodF (Ss.map (andFactor t))

theorem orApprox_eq (u : ι → Bool) (Ss : List (List ι)) :
    orApprox u Ss = !monTrue (fun S => decide (2 ∣ (S.filter (fun i => u i)).length)) Ss := by
  unfold orApprox monTrue
  induction Ss with
  | nil => rfl
  | cons S Ss ih =>
    rw [List.any_cons, List.all_cons, ih]
    by_cases hd : 2 ∣ (S.filter (fun i => u i)).length <;> simp [hd]

theorem val_orForm (t : ℕ) (Ss : List (List ι)) (u : ι → Bool) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (orForm t Ss) u - (if orApprox u Ss = true then 1 else 0) := by
  have h := prod_congr_mod ((2 : ℤ) ^ 2 ^ t) (modForm 2 t)
    (fun S => decide (2 ∣ (S.filter (fun i => u i)).length)) u Ss
    (fun S _ => by
      have := val_modForm 2 Nat.prime_two t S u
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_24
      by_cases hd : 2 ∣ (S.filter (fun i => u i)).length
      · rw [ifp _ _ hd] at this
        rw [ifp _ _ (decide_eq_true hd)]
        exact_mod_cast this
      · rw [ifn _ _ hd] at this
        rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
        exact_mod_cast this)
  have e := orApprox_eq u Ss
  unfold orForm
  rw [val_sub1, e]
  cases hm : monTrue (fun S => decide (2 ∣ (S.filter (fun i => u i)).length)) Ss
  · rw [hm] at h
    simp only [Bool.false_eq_true, ite_false, sub_zero, Bool.not_false, ite_true] at h ⊢
    have e2 : 1 - Form.val (prodF (Ss.map (modForm 2 t))) u - 1
        = -(Form.val (prodF (Ss.map (modForm 2 t))) u) := by ring
    rw [e2]
    exact (dvd_neg).mpr h
  · rw [hm] at h
    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, sub_zero] at h ⊢
    have e2 : 1 - Form.val (prodF (Ss.map (modForm 2 t))) u
        = -(Form.val (prodF (Ss.map (modForm 2 t))) u - 1) := by ring
    rw [e2]
    exact (dvd_neg).mpr h

private theorem wm__gh_jkivilin_cd1b96a8_24 : True := trivial

theorem filter_not_len (S : List ι) (u : ι → Bool) :
    (S.filter (fun i => !u i)).length + (S.filter (fun i => u i)).length = S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    cases h : u a <;> simp <;> omega

theorem val_andFactor (t : ℕ) (S : List ι) (u : ι → Bool) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (andFactor t S) u
      - (if 2 ∣ (S.filter (fun i => !u i)).length then 1 else 0) := by
  have h := val_modForm 2 Nat.prime_two t S u
  have hl := filter_not_len S u
  unfold andFactor
  by_cases hS : S.length % 2 = 0
  · rw [ifp _ _ hS]
    by_cases hd : 2 ∣ (S.filter (fun i => u i)).length
    · rw [ifp _ _ hd] at h
      rw [ifp _ _ (by omega)]
      exact_mod_cast h
    · rw [ifn _ _ hd] at h
      rw [ifn _ _ (by omega)]
      exact_mod_cast h
  · rw [ifn _ _ hS, val_sub1]
    by_cases hd : 2 ∣ (S.filter (fun i => u i)).length
    · rw [ifp _ _ hd] at h
      rw [ifn _ _ (by omega), sub_zero]
      have e2 : 1 - Form.val (modForm 2 t S) u = -(Form.val (modForm 2 t S) u - 1) := by ring
      rw [e2]
      exact (dvd_neg).mpr (by exact_mod_cast h)
    · rw [ifn _ _ hd, sub_zero] at h
      rw [ifp _ _ (by omega)]
      have e2 : 1 - Form.val (modForm 2 t S) u - 1 = -(Form.val (modForm 2 t S) u) := by ring
      rw [e2]
      exact (dvd_neg).mpr (by exact_mod_cast h)

theorem val_andForm (t : ℕ) (Ss : List (List ι)) (u : ι → Bool) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (andForm t Ss) u - (if andApprox u Ss = true then 1 else 0) := by
  have h := prod_congr_mod ((2 : ℤ) ^ 2 ^ t) (andFactor t)
    (fun S => decide (2 ∣ (S.filter (fun i => !u i)).length)) u Ss
    (fun S _ => by
      have := val_andFactor t S u
      by_cases hd : 2 ∣ (S.filter (fun i => !u i)).length
      · rw [ifp _ _ hd] at this
        rw [ifp _ _ (decide_eq_true hd)]
        exact this
      · rw [ifn _ _ hd] at this
        rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
        exact this)
  exact h

end randforms

/-! ## The measures of the random forms -/

section randbounds

variable {ι : Type}

theorem mod2_bounds (t : ℕ) (S : List ι) (K : ℕ) (hK : S.length ≤ K) :
    Form.norm (modForm 2 t S) ≤ (5 * (1 + K)) ^ 3 ^ t ∧ (modForm 2 t S).degLe (3 ^ t) ∧
      (modForm 2 t S).length ≤ (2 * (1 + K)) ^ 3 ^ t := by
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_modForm 2 t S).trans (Nat.pow_le_pow_left ?_ _)
    simp only [Nat.add_one_sub_one, pow_one]
    omega
  · have := degLe_modForm 2 t S
    simpa using this
  · refine (length_modForm 2 t S).trans (Nat.pow_le_pow_left ?_ _)
    simp only [Nat.add_one_sub_one, pow_one]
    omega

theorem andFactor_bounds (t : ℕ) (S : List ι) (K : ℕ) (hK : S.length ≤ K) :
    Form.norm (andFactor t S) ≤ 1 + (5 * (1 + K)) ^ 3 ^ t ∧ (andFactor t S).degLe (3 ^ t) ∧
      (andFactor t S).length ≤ 1 + (2 * (1 + K)) ^ 3 ^ t := by
  obtain ⟨h1, h2, h3⟩ := mod2_bounds t S K hK
  unfold andFactor
  split
  · exact ⟨h1.trans (Nat.le_add_left _ _), h2, h3.trans (Nat.le_add_left _ _)⟩
  · refine ⟨?_, degLe_sub1 _ _ h2, ?_⟩
    · rw [norm_sub1]; omega
    · rw [length_sub1]; omega

/-- The measures of the random OR and AND over `ρ` sets of at most `K` wires. -/
theorem rand_bounds (t : ℕ) (Ss : List (List ι)) (K ρ : ℕ) (hK : ∀ S ∈ Ss, S.length ≤ K)
    (hρ : Ss.length ≤ ρ) :
    (Form.norm (orForm t Ss) ≤ 1 + (1 + (5 * (1 + K)) ^ 3 ^ t) ^ ρ ∧
      (orForm t Ss).degLe (ρ * 3 ^ t) ∧
      (orForm t Ss).length ≤ 1 + (1 + (2 * (1 + K)) ^ 3 ^ t) ^ ρ) ∧
    (Form.norm (andForm t Ss) ≤ 1 + (1 + (5 * (1 + K)) ^ 3 ^ t) ^ ρ ∧
      (andForm t Ss).degLe (ρ * 3 ^ t) ∧
      (andForm t Ss).length ≤ 1 + (1 + (2 * (1 + K)) ^ 3 ^ t) ^ ρ) := by
  have hpos1 : 0 < 1 + (5 * (1 + K)) ^ 3 ^ t := Nat.add_pos_left Nat.one_pos _
  have hpos2 : 0 < 1 + (2 * (1 + K)) ^ 3 ^ t := Nat.add_pos_left Nat.one_pos _
  constructor
  · have hf : ∀ F ∈ Ss.map (modForm 2 t), Form.norm F ≤ 1 + (5 * (1 + K)) ^ 3 ^ t ∧
        F.degLe (3 ^ t) ∧ F.length ≤ 1 + (2 * (1 + K)) ^ 3 ^ t := by
      intro F hF
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hF
      obtain ⟨h1, h2, h3⟩ := mod2_bounds t S K (hK S hS)
      exact ⟨h1.trans (Nat.le_add_left _ _), h2, h3.trans (Nat.le_add_left _ _)⟩
    have a := norm_prodF _ _ (fun F hF => (hf F hF).1)
    have b := degLe_prodF _ _ (fun F hF => (hf F hF).2.1)
    have c := length_prodF _ _ (fun F hF => (hf F hF).2.2)
    rw [List.length_map] at a b c
    unfold orForm
    refine ⟨?_, degLe_sub1 _ _ (degLe_mono _ _ _ b (Nat.mul_le_mul_right _ hρ)), ?_⟩
    · rw [norm_sub1]
      exact Nat.add_le_add_left (a.trans (Nat.pow_le_pow_right hpos1 hρ)) 1
    · rw [length_sub1]
      exact Nat.add_le_add_left (c.trans (Nat.pow_le_pow_right hpos2 hρ)) 1
  · have hf : ∀ F ∈ Ss.map (andFactor t), Form.norm F ≤ 1 + (5 * (1 + K)) ^ 3 ^ t ∧
        F.degLe (3 ^ t) ∧ F.length ≤ 1 + (2 * (1 + K)) ^ 3 ^ t := by
      intro F hF
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hF
      exact andFactor_bounds t S K (hK S hS)
    have a := norm_prodF _ _ (fun F hF => (hf F hF).1)
    have b := degLe_prodF _ _ (fun F hF => (hf F hF).2.1)
    have c := length_prodF _ _ (fun F hF => (hf F hF).2.2)
    rw [List.length_map] at a b c
    unfold andForm
    exact ⟨(a.trans (Nat.pow_le_pow_right hpos1 hρ)).trans (Nat.le_add_left _ _),
      degLe_mono _ _ _ b (Nat.mul_le_mul_right _ hρ),
      (c.trans (Nat.pow_le_pow_right hpos2 hρ)).trans (Nat.le_add_left _ _)⟩

end randbounds

/-! ## Seeds, hash sets, and the count of bad seeds -/

section seeds

/-- A seed: for every level `j ≤ w + 1` and every trial, a 0/1 matrix with `j` rows. -/
abbrev Seed (w r : ℕ) := (j : Fin (w + 2)) → Fin r → (Fin j.val → Fin w → ZMod 2)

/-- The hash key of wire `i`: the low `w` bits of `i + 1`. -/
def bin (w i : ℕ) : Fin w → ZMod 2 := fun b => if (i + 1).testBit b.val = true then 1 else 0

theorem bin_bits (w i k : ℕ) (hi : i + 1 < 2 ^ w) (hk : k + 1 < 2 ^ w) (h : bin w i = bin w k) :
    i = k := by
  have key : ∀ b, (i + 1).testBit b = (k + 1).testBit b := by
    intro b
    by_cases hb : b < w
    · have := congrFun h ⟨b, hb⟩
      unfold bin at this
      cases h1 : (i + 1).testBit b <;> cases h2 : (k + 1).testBit b <;> simp [h1, h2] at this ⊢
    · have hw : 2 ^ w ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have := Nat.eq_of_testBit_eq key
  omega

theorem bin_ne_zero (w i : ℕ) (hi : i + 1 < 2 ^ w) : bin w i ≠ 0 := by
  intro h
  have key : ∀ b, (i + 1).testBit b = (0 : ℕ).testBit b := by
    intro b
    rw [Nat.zero_testBit]
    by_cases hb : b < w
    · have := congrFun h ⟨b, hb⟩
      unfold bin at this
      cases h1 : (i + 1).testBit b
      · rfl
      · simp [h1] at this
    · have hw : 2 ^ w ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
  have := Nat.eq_of_testBit_eq key
  omega

/-- The wires of `D` that survive the matrix of level `j`, trial `l`. -/
def hashSet {w r : ℕ} (σ : Seed w r) (j : Fin (w + 2)) (l : Fin r) (D : List ℕ) : List ℕ :=
  D.filter (fun i => decide (σ j l ∈ surv j.val (bin w i)))

/-- Among the marked wires of `D` (at least one), all hash sets have an even number: this
happens for at most a `(7/8)^r` share of the seeds. -/
theorem bad_seed_bound (w r : ℕ) (D : List ℕ) (mk : ℕ → Bool) (hD : D.Nodup)
    (hw : ∀ i ∈ D, i + 1 < 2 ^ w) (hT : ∃ i ∈ D, mk i = true) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
      ∀ j l, 2 ∣ ((hashSet σ j l D).filter (fun i => mk i)).length)).card
      ≤ 7 ^ r * Fintype.card (Seed w r) := by
  classical
  -- the marked wires
  obtain ⟨T, hTdef⟩ : ∃ T, T = D.filter (fun i => mk i) := ⟨_, rfl⟩
  have hTnd : T.Nodup := by rw [hTdef]; exact hD.filter _
  have hTw : ∀ i ∈ T, i + 1 < 2 ^ w := by
    intro i hi
    rw [hTdef] at hi
    exact hw i (List.mem_filter.mp hi).1
  have hTpos : 0 < T.length := by
    obtain ⟨i, hi, hm⟩ := hT
    exact List.length_pos_of_mem (hTdef ▸ List.mem_filter.mpr ⟨hi, hm⟩)
  have hTle : T.length < 2 ^ w := by
    have hsub : T.toFinset ⊆ Finset.range (2 ^ w - 1) := by
      intro i hi
      have := hTw i (List.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr (by omega)
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hTnd, Finset.card_range] at this
    have : 0 < 2 ^ w := Nat.pow_pos (by norm_num)
    omega
  -- its keys
  have hinj : ∀ a ∈ T, ∀ b ∈ T, bin w a = bin w b → a = b :=
    fun a ha b hb h => bin_bits w a b (hTw a ha) (hTw b hb) h
  let TF : Finset (Fin w → ZMod 2) := (T.map (bin w)).toFinset
  have hTFnd : (T.map (bin w)).Nodup := List.Nodup.map_on hinj hTnd
  have hTFcard : TF.card = T.length := by
    show (T.map (bin w)).toFinset.card = _
    rw [List.toFinset_card_of_nodup hTFnd, List.length_map]
  have hTF0 : ∀ t ∈ TF, t ≠ 0 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact bin_ne_zero w i (hTw i hi)
  -- the level
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = Nat.clog 2 (2 * T.length) := ⟨_, rfl⟩
  have h2 : 2 * TF.card ≤ 2 ^ j0 := by
    rw [hTFcard, hj0]
    exact Nat.le_pow_clog (by norm_num) _
  have h1 : 2 ^ j0 ≤ 4 * TF.card := by
    rw [hTFcard]
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (x := 2 * T.length) (by omega)
    rw [← hj0] at hlt
    have hj1 : 1 ≤ j0 := by
      rw [hj0]
      exact Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ j0 = 2 * 2 ^ (j0 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [Nat.pred_eq_sub_one] at hlt
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_25
    omega
  have hj0w : j0 < w + 2 := by
    have : j0 ≤ w + 1 := by
      rw [hj0]
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      omega
    omega
  have hiso := isolate TF hTF0 j0 h1 h2
  -- the allowed matrices at each level
  let good : (j : Fin (w + 2)) → (Fin j.val → Fin w → ZMod 2) → Prop :=
    fun j A => (TF.filter (fun t => A ∈ surv j.val t)).card = 1
  let Bj : (j : Fin (w + 2)) → Finset (Fin j.val → Fin w → ZMod 2) :=
    fun j => Finset.univ.filter (fun A => j = ⟨j0, hj0w⟩ → ¬ good j A)
  have hsub : (Finset.univ.filter (fun σ : Seed w r =>
      ∀ j l, 2 ∣ ((hashSet σ j l D).filter (fun i => mk i)).length))
      ⊆ Fintype.piFinset (fun j => Fintype.piFinset (fun _ : Fin r => Bj j)) := by
    intro σ hσ
    have hev := (Finset.mem_filter.mp hσ).2
    rw [Fintype.mem_piFinset]
    intro j
    rw [Fintype.mem_piFinset]
    intro l
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj hg => ?_⟩
    have hlen : ((hashSet σ j l D).filter (fun i => mk i)).length
        = (TF.filter (fun t => σ j l ∈ surv j.val t)).card := by
      have e1 : (hashSet σ j l D).filter (fun i => mk i)
          = T.filter (fun i => decide (σ j l ∈ surv j.val (bin w i))) := by
        unfold hashSet
        rw [hTdef, List.filter_filter, List.filter_filter]
        congr 1
        funext i
        exact Bool.and_comm _ _
      rw [e1]
      have e2 : (T.filter (fun i => decide (σ j l ∈ surv j.val (bin w i)))).length
          = ((T.map (bin w)).filter (fun t => decide (σ j l ∈ surv j.val t))).length := by
        rw [List.filter_map, List.length_map]
        rfl
      rw [e2, ← List.toFinset_card_of_nodup (hTFnd.filter _), List.toFinset_filter]
      congr 1
    have := hev j l
    rw [hlen, hg] at this
    omega
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hcard' : (Finset.univ.filter (fun σ : Seed w r =>
      ∀ j l, 2 ∣ ((hashSet σ j l D).filter (fun i => mk i)).length)).card
      ≤ ∏ j : Fin (w + 2), (Bj j).card ^ r := by
    refine hcard.trans (le_of_eq ?_)
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hseed : Fintype.card (Seed w r)
      = ∏ j : Fin (w + 2), (Fintype.card (Fin j.val → Fin w → ZMod 2)) ^ r := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.card_fun, Fintype.card_fin]
  -- the factors
  have hterm : ∀ j : Fin (w + 2),
      (if j = ⟨j0, hj0w⟩ then 8 else 1) * (Bj j).card
        ≤ (if j = ⟨j0, hj0w⟩ then 7 else 1) * Fintype.card (Fin j.val → Fin w → ZMod 2) := by
    intro j
    by_cases hj : j = ⟨j0, hj0w⟩
    · subst hj
      rw [ifp _ _ rfl, ifp _ _ rfl]
      have hsplit : (Finset.univ.filter (fun A : Fin j0 → Fin w → ZMod 2 =>
          (TF.filter (fun t => A ∈ surv j0 t)).card = 1)).card
          + (Bj ⟨j0, hj0w⟩).card = Fintype.card (Fin j0 → Fin w → ZMod 2) := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin j0 → Fin w → ZMod 2)))
          (fun A => (TF.filter (fun t => A ∈ surv j0 t)).card = 1)
        rw [Finset.card_univ] at this
        rw [← this]
        congr 2
        ext A
        simp [Bj, good]
      have hP : Fintype.card (Fin j0 → Fin w → ZMod 2) = (2 ^ w) ^ j0 := by
        simp [ZMod.card]
      rw [hP] at hsplit ⊢
      omega
    · rw [ifn _ _ hj, ifn _ _ hj, Nat.one_mul, Nat.one_mul]
      exact Finset.card_le_univ _
  have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (w + 2))))
    (fun j _ => Nat.pow_le_pow_left (hterm j) r)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true] at hprod
  rw [hseed]
  simp only [Finset.prod_pow]
  exact (Nat.mul_le_mul_left _ (by simpa only [Finset.prod_pow] using hcard')).trans hprod

end seeds

/-! ## Which wires a form mentions -/

section wiresin

variable {ι : Type}

/-- Every wire of the form satisfies `S`. -/
def Form.wiresIn (F : Form ι) (S : ι → Prop) : Prop := ∀ p ∈ F, ∀ k ∈ p.2, S k

private theorem wm__gh_jkivilin_cd1b96a8_25 : True := trivial

theorem wiresIn_nil (S : ι → Prop) : Form.wiresIn ([] : Form ι) S := by
  intro p hp
  simp at hp

theorem wiresIn_one (S : ι → Prop) : Form.wiresIn (Form.one : Form ι) S := by
  intro p hp k hk
  simp [Form.one] at hp
  rw [hp] at hk
  simp at hk

theorem wiresIn_var (S : ι → Prop) (i : ι) (h : S i) : Form.wiresIn (Form.var i) S := by
  intro p hp k hk
  simp [Form.var] at hp
  rw [hp] at hk
  have : k = i := by simpa using hk
  rw [this]
  exact h

theorem wiresIn_append (S : ι → Prop) (F G : Form ι) (hF : F.wiresIn S) (hG : G.wiresIn S) :
    (F ++ G).wiresIn S := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hF p h
  · exact hG p h

theorem wiresIn_smul (S : ι → Prop) (c : ℤ) (F : Form ι) (hF : F.wiresIn S) :
    (Form.smul c F).wiresIn S := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact hF r hr

theorem wiresIn_mul (S : ι → Prop) (F G : Form ι) (hF : F.wiresIn S) (hG : G.wiresIn S) :
    (Form.mul F G).wiresIn S := by
  intro q hq k hk
  rcases mem_mul_wire F G q hq k hk with ⟨p, hp, h⟩ | ⟨r, hr, h⟩
  · exact hF p hp k h
  · exact hG r hr k h

theorem wiresIn_prodF (S : ι → Prop) (l : List (Form ι)) (h : ∀ F ∈ l, F.wiresIn S) :
    (prodF l).wiresIn S := by
  intro q hq k hk
  obtain ⟨F, hF, p, hp, hkp⟩ := mem_prodF_wire l q hq k hk
  exact h F hF p hp k hkp

theorem wiresIn_pow (S : ι → Prop) (F : Form ι) (n : ℕ) (hF : F.wiresIn S) :
    (Form.pow F n).wiresIn S :=
  wiresIn_prodF S _ (fun G hG => by rw [List.eq_of_mem_replicate hG]; exact hF)

theorem wiresIn_sub1 (S : ι → Prop) (F : Form ι) (hF : F.wiresIn S) : (Form.sub1 F).wiresIn S :=
  wiresIn_append S _ _ (wiresIn_one S) (wiresIn_smul S _ _ hF)

theorem wiresIn_QF (S : ι → Prop) (F : Form ι) (hF : F.wiresIn S) : (QF F).wiresIn S :=
  wiresIn_append S _ _ (wiresIn_smul S _ _ (wiresIn_mul S _ _ hF hF))
    (wiresIn_smul S _ _ (wiresIn_mul S _ _ hF (wiresIn_mul S _ _ hF hF)))

theorem wiresIn_QtF (S : ι → Prop) (t : ℕ) (F : Form ι) (hF : F.wiresIn S) :
    (QtF t F).wiresIn S := by
  induction t with
  | zero => exact hF
  | succ t ih => exact wiresIn_QF S _ ih

theorem wiresIn_sumVars (S : ι → Prop) (I : List ι) (h : ∀ i ∈ I, S i) :
    (sumVars I).wiresIn S := by
  intro p hp k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have : k = i := by simpa using hk
  rw [this]
  exact h i hi

theorem wiresIn_modForm (S : ι → Prop) (q t : ℕ) (I : List ι) (h : ∀ i ∈ I, S i) :
    (modForm q t I).wiresIn S :=
  wiresIn_QtF S t _ (wiresIn_sub1 S _ (wiresIn_pow S _ _ (wiresIn_sumVars S I h)))

theorem wiresIn_binomForm (S : ι → Prop) (k : ℕ) (I : List ι) (h : ∀ i ∈ I, S i) :
    (binomForm k I).wiresIn S := by
  intro p hp j hj
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
  exact h j ((List.mem_sublistsLen.mp hl).1.subset hj)

theorem wiresIn_ppForm (S : ι → Prop) (q e t : ℕ) (I : List ι) (h : ∀ i ∈ I, S i) :
    (ppForm q e t I).wiresIn S :=
  wiresIn_prodF S _ (fun F hF => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
    exact wiresIn_QtF S t _ (wiresIn_sub1 S _ (wiresIn_pow S _ _ (wiresIn_binomForm S _ I h))))

theorem wiresIn_orForm (S : ι → Prop) (t : ℕ) (Ss : List (List ι)) (h : ∀ T ∈ Ss, ∀ i ∈ T, S i) :
    (orForm t Ss).wiresIn S :=
  wiresIn_sub1 S _ (wiresIn_prodF S _ (fun F hF => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hF
    exact wiresIn_modForm S 2 t T (h T hT)))

theorem wiresIn_andForm (S : ι → Prop) (t : ℕ) (Ss : List (List ι))
    (h : ∀ T ∈ Ss, ∀ i ∈ T, S i) : (andForm t Ss).wiresIn S :=
  wiresIn_prodF S _ (fun F hF => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hF
    unfold andFactor
    split
    · exact wiresIn_modForm S 2 t T (h T hT)
    · exact wiresIn_sub1 S _ (wiresIn_modForm S 2 t T (h T hT)))

end wiresin

/-! ## From a signed form to monomials with multiplicity -/

section monomials

variable {ι : Type} {n : ℕ}

theorem monTrue_map (g : ι → Option (Fin n)) (u : ι → Bool) (x : Fin n → Bool) (l : List ι)
    (hg : ∀ k ∈ l, ∃ i, g k = some i ∧ u k = x i) :
    monTrue u l = decide (∀ i ∈ (l.filterMap g).toFinset, x i = true) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold monTrue
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    obtain ⟨k, hk, hki⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hi)
    obtain ⟨i', hi', hu⟩ := hg k hk
    rw [hki] at hi'
    cases hi'
    rw [← hu]
    exact h k hk
  · intro h k hk
    obtain ⟨i, hi, hu⟩ := hg k hk
    rw [hu]
    exact h i (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k, hk, hi⟩))

end monomials

/-! ## Values at integer assignments, and the value of a substituted form -/

section valz

variable {ι κ : Type}

/-- The value of a form at an integer assignment of the wires (a monomial is the product of
its wires, with repetitions). -/
def Form.valZ (F : Form ι) (w : ι → ℤ) : ℤ := (F.map (fun p => p.1 * (p.2.map w).prod)).sum

theorem valZ_cons (p : ℤ × List ι) (F : Form ι) (w : ι → ℤ) :
    Form.valZ (p :: F) w = p.1 * (p.2.map w).prod + Form.valZ F w := by
  unfold Form.valZ
  rw [List.map_cons, List.sum_cons]

theorem valZ_append (F G : Form ι) (w : ι → ℤ) :
    Form.valZ (F ++ G) w = Form.valZ F w + Form.valZ G w := by
  unfold Form.valZ
  rw [List.map_append, List.sum_append]
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_26

private theorem wm__gh_jkivilin_cd1b96a8_26 : True := trivial

theorem valZ_smul (c : ℤ) (F : Form ι) (w : ι → ℤ) :
    Form.valZ (Form.smul c F) w = c * Form.valZ F w := by
  induction F with
  | nil => simp [Form.smul, Form.valZ]
  | cons p F ih =>
    have e : Form.smul c (p :: F) = (c * p.1, p.2) :: Form.smul c F := rfl
    rw [e, valZ_cons, valZ_cons, ih]
    ring

theorem valZ_mapMul (p : ℤ × List ι) (G : Form ι) (w : ι → ℤ) :
    Form.valZ (G.map (fun r => (p.1 * r.1, p.2 ++ r.2))) w
      = p.1 * (p.2.map w).prod * Form.valZ G w := by
  induction G with
  | nil => simp [Form.valZ]
  | cons r G ihG =>
    rw [List.map_cons, valZ_cons, valZ_cons, ihG, List.map_append, List.prod_append]
    ring

theorem valZ_mul (F G : Form ι) (w : ι → ℤ) :
    Form.valZ (Form.mul F G) w = Form.valZ F w * Form.valZ G w := by
  induction F with
  | nil => simp [Form.mul, Form.valZ]
  | cons p F ih =>
    have e : Form.mul (p :: F) G = G.map (fun r => (p.1 * r.1, p.2 ++ r.2)) ++ Form.mul F G := rfl
    rw [e, valZ_append, ih, valZ_cons, valZ_mapMul]
    ring

theorem valZ_one (w : ι → ℤ) : Form.valZ (Form.one : Form ι) w = 1 := by
  simp [Form.one, Form.valZ]

theorem valZ_var (i : ι) (w : ι → ℤ) : Form.valZ (Form.var i) w = w i := by
  simp [Form.var, Form.valZ]

theorem valZ_prodF (l : List (Form ι)) (w : ι → ℤ) :
    Form.valZ (prodF l) w = (l.map (fun F => Form.valZ F w)).prod := by
  induction l with
  | nil => exact valZ_one w
  | cons F l ih => rw [prodF, valZ_mul, ih, List.map_cons, List.prod_cons]

/-- At a 0/1 assignment the two values agree. -/
theorem valZ_bool (F : Form ι) (u : ι → Bool) :
    Form.valZ F (fun i => if u i = true then 1 else 0) = Form.val F u := by
  have hm : ∀ l : List ι, (l.map (fun i => if u i = true then (1 : ℤ) else 0)).prod
      = if monTrue u l = true then 1 else 0 := by
    intro l
    induction l with
    | nil => simp [monTrue]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      unfold monTrue
      rw [List.all_cons]
      cases u i <;> cases l.all u <;> simp
  induction F with
  | nil => rfl
  | cons p F ih =>
    rw [valZ_cons, val_cons, ih, hm]
    split <;> simp

/-- The value of a substituted form is the value of the form at the values of the replacing
forms. -/
theorem valZ_subst (ρ : ι → Form κ) (F : Form ι) (w : κ → ℤ) :
    Form.valZ (substF ρ F) w = Form.valZ F (fun i => Form.valZ (ρ i) w) := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    rw [substF_cons, valZ_append, valZ_smul, valZ_prodF, ih, valZ_cons, List.map_map]
    rfl

end valz

/-! ## The elimination with given exponents -/

section elimT

variable {ι : Type} (rk : ι → ℕ) (qf : ℕ → ℕ) (G : ℕ → ℕ → ι → Form ι)

/-- Replace all wires of rank `ρ`, with the exponent `t`. -/
def stepT [DecidableEq ℕ] (ρ t : ℕ) (F : Form ι) : Form ι :=
  substF (fun i => if rk i = ρ then G ρ t i else Form.var i) F

/-- Replace the wires of ranks `R, …, 1`, with the exponents `τ`. -/
def elimT (τ : ℕ → ℕ) : ℕ → Form ι → Form ι
  | 0, F => F
  | R + 1, F => elimT τ R (stepT rk G (R + 1) (τ (R + 1)) F)

/-- Undo the residues. -/
def decT (τ : ℕ → ℕ) : ℕ → ℤ → ℤ
  | 0, z => z
  | R + 1, z => cres ((qf (R + 1) : ℤ) ^ 2 ^ τ (R + 1)) (decT τ R z)

theorem stepT_rank (R t : ℕ) (F : Form ι) (hF : Form.rankLe rk F (R + 1))
    (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ) :
    Form.rankLe rk (stepT rk G (R + 1) t F) R := by
  intro q hq k hk
  obtain ⟨p, hp, i, hi, r, hr, hkr⟩ := mem_subst_wire _ F q hq k hk
  by_cases h : rk i = R + 1
  · rw [ifp _ _ h] at hr
    exact Nat.lt_succ_iff.mp (hG (R + 1) _ i h r hr k hkr)
  · rw [ifn _ _ h] at hr
    simp [Form.var] at hr
    rw [hr] at hkr
    have : k = i := by simpa using hkr
    rw [this]
    have := hF p hp i hi
    omega

theorem elimT_rank (τ : ℕ → ℕ)
    (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ) :
    ∀ (R : ℕ) (F : Form ι), Form.rankLe rk F R → Form.rankLe rk (elimT rk G τ R F) 0
  | 0, _, hF => hF
  | R + 1, F, hF => elimT_rank τ hG R _ (stepT_rank rk G R _ F hF hG)

/-- The value of the first form is recovered from the value of the last one, when an
invariant of the forms keeps the norm below the modulus at every rank. -/
theorem elimT_val (τ : ℕ → ℕ) (u : ι → Bool) (hq : ∀ ρ, 2 ≤ qf ρ)
    (hGv : ∀ ρ t i, rk i = ρ → 1 ≤ ρ →
      ((qf ρ : ℤ) ^ 2 ^ t) ∣ Form.val (G ρ t i) u - (if u i = true then 1 else 0))
    (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ)
    (Inv : ℕ → Form ι → Prop)
    (hτ : ∀ (ρ : ℕ) (F : Form ι), Inv (ρ + 1) F → 2 * Form.norm F + 2 ≤ 2 ^ 2 ^ τ (ρ + 1))
    (hstep : ∀ (R : ℕ) (F : Form ι), Inv (R + 1) F →
      Inv R (stepT rk G (R + 1) (τ (R + 1)) F)) :
    ∀ (R : ℕ) (F : Form ι), Form.rankLe rk F R → Inv R F →
      Form.val F u = decT qf τ R (Form.val (elimT rk G τ R F) u)
  | 0, F, _, _ => rfl
  | R + 1, F, hF, hn => by
    have ih := elimT_val τ u hq hGv hG Inv hτ hstep R (stepT rk G (R + 1) (τ (R + 1)) F)
      (stepT_rank rk G R _ F hF hG) (hstep R F hn)
    rw [decT, elimT, ← ih]
    symm
    apply cres_eq
    · apply val_subst
      intro p _ i _
      by_cases h : rk i = R + 1
      · rw [ifp _ _ h]
        exact hGv (R + 1) _ i h (Nat.succ_pos R)
      · rw [ifn _ _ h, val_var, sub_self]
        exact dvd_zero _
    · have h1 := abs_val_le F u
      have h2 := hτ R F hn
      have h3 : (2 : ℤ) ^ 2 ^ τ (R + 1) ≤ (qf (R + 1) : ℤ) ^ 2 ^ τ (R + 1) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq (R + 1)) _
      have h4 : ((2 * Form.norm F + 2 : ℕ) : ℤ) ≤ (2 : ℤ) ^ 2 ^ τ (R + 1) := by
        exact_mod_cast h2
      have h5 : |Form.val F u| ≤ (Form.norm F : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1
      push_cast at h4
      linarith

/-- The invariant is kept to the end. -/
theorem elimT_inv (τ : ℕ → ℕ) (Inv : ℕ → Form ι → Prop)
    (hstep : ∀ (R : ℕ) (F : Form ι), Inv (R + 1) F →
      Inv R (stepT rk G (R + 1) (τ (R + 1)) F)) :
    ∀ (R : ℕ) (F : Form ι), Inv R F → Inv 0 (elimT rk G τ R F)
  | 0, _, h => h
  | R + 1, F, h => elimT_inv τ Inv hstep R _ (hstep R F h)

/-- The values of the wires from the bottom: rank by rank, a wire of rank `r` gets the value
of its form at the values below. -/
def Zval (τ : ℕ → ℕ) (w0 : ι → ℤ) : ℕ → ι → ℤ
  | 0, i => w0 i
  | r + 1, i =>
    if rk i = r + 1 then Form.valZ (G (r + 1) (τ (r + 1)) i) (Zval τ w0 r) else Zval τ w0 r i

/-- The value of the eliminated form is the value of the first form at the wire values. -/
theorem elimT_valZ (τ : ℕ → ℕ) (w0 : ι → ℤ) : ∀ (R : ℕ) (F : Form ι),
    Form.valZ (elimT rk G τ R F) w0 = Form.valZ F (Zval rk G τ w0 R)
  | 0, _ => rfl
  | R + 1, F => by
    rw [elimT, elimT_valZ τ w0 R, stepT, valZ_subst]
    congr 1
    funext i
    show _ = if rk i = R + 1 then _ else _
    by_cases h : rk i = R + 1
    · rw [ifp _ _ h, ifp _ _ h]
    · rw [ifn _ _ h, ifn _ _ h, valZ_var]

end elimT

/-! ## The wire values as a fixed point; the values of the gate forms as arithmetic -/

section fixed

variable {ι : Type}

theorem valZ_congr (F : Form ι) (w w' : ι → ℤ) (h : ∀ p ∈ F, ∀ k ∈ p.2, w k = w' k) :
    Form.valZ F w = Form.valZ F w' := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    rw [valZ_cons, valZ_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rw [List.map_congr_left (fun k hk => h p List.mem_cons_self k hk)]

variable (rk : ι → ℕ) (G : ℕ → ℕ → ι → Form ι) (τ : ℕ → ℕ) (w0 : ι → ℤ)

theorem Zval_stable (i : ι) : ∀ (r r' : ℕ), rk i ≤ r → r ≤ r' →
    Zval rk G τ w0 r' i = Zval rk G τ w0 r i := by
  intro r r' hr hrr
  induction r' with
  | zero =>
    have : r = 0 := by omega
    rw [this]
  | succ r' ih =>
    by_cases h : r = r' + 1
    · rw [h]
    · have e : Zval rk G τ w0 (r' + 1) i = Zval rk G τ w0 r' i := by
        show (if rk i = r' + 1 then _ else _) = _
        rw [ifn _ _ (by omega)]
      rw [e]
      exact ih (by omega)

theorem Zval_zero (i : ι) (R : ℕ) (h : rk i = 0) : Zval rk G τ w0 R i = w0 i :=
  Zval_stable rk G τ w0 i 0 R (by omega) (Nat.zero_le R)

/-- A wire of rank at least 1 has the value of its form at the wire values. -/
theorem Zval_eq (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ)
    (i : ι) (R : ℕ) (h1 : 1 ≤ rk i) (hR : rk i ≤ R) :
    Zval rk G τ w0 R i = Form.valZ (G (rk i) (τ (rk i)) i) (Zval rk G τ w0 R) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, rk i = ρ + 1 := ⟨rk i - 1, by omega⟩
  rw [Zval_stable rk G τ w0 i (ρ + 1) R (by omega) (by omega), hρ]
  have e : Zval rk G τ w0 (ρ + 1) i
      = Form.valZ (G (ρ + 1) (τ (ρ + 1)) i) (Zval rk G τ w0 ρ) := by
    show (if rk i = ρ + 1 then _ else _) = _
    rw [ifp _ _ hρ]
  rw [e]
  apply valZ_congr
  intro p hp k hk
  have := hG (ρ + 1) (τ (ρ + 1)) i hρ p hp k hk
  exact (Zval_stable rk G τ w0 k ρ R (by omega) (by omega)).symm

end fixed

section arith

variable {ι : Type}

theorem valZ_pow (F : Form ι) (k : ℕ) (w : ι → ℤ) :
    Form.valZ (Form.pow F k) w = Form.valZ F w ^ k := by
  unfold Form.pow
  rw [valZ_prodF, List.map_replicate, List.prod_replicate]

theorem valZ_sub1 (F : Form ι) (w : ι → ℤ) :
    Form.valZ (Form.sub1 F) w = 1 - Form.valZ F w := by
  unfold Form.sub1
  rw [valZ_append, valZ_one, valZ_smul]
  ring

theorem valZ_QF (F : Form ι) (w : ι → ℤ) : Form.valZ (QF F) w = Q (Form.valZ F w) := by
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_27
  unfold QF Q
  rw [valZ_append, valZ_smul, valZ_smul, valZ_mul, valZ_mul, valZ_mul]
  ring

private theorem wm__gh_jkivilin_cd1b96a8_27 : True := trivial

theorem valZ_QtF (t : ℕ) (F : Form ι) (w : ι → ℤ) :
    Form.valZ (QtF t F) w = Qt t (Form.valZ F w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [QtF, Qt, valZ_QF, ih]

theorem valZ_sumVars (I : List ι) (w : ι → ℤ) :
    Form.valZ (sumVars I) w = (I.map w).sum := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have e : sumVars (i :: I) = (1, [i]) :: sumVars I := rfl
    rw [e, valZ_cons, ih]
    simp

theorem valZ_modForm (q t : ℕ) (I : List ι) (w : ι → ℤ) :
    Form.valZ (modForm q t I) w = Qt t (1 - (I.map w).sum ^ (q - 1)) := by
  unfold modForm
  rw [valZ_QtF, valZ_sub1, valZ_pow, valZ_sumVars]

/-- The elementary symmetric sum of order `k` of a list of integers. -/
def esym : ℕ → List ℤ → ℤ
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, z :: l => z * esym k l + esym (k + 1) l

theorem valZ_binomForm (k : ℕ) (I : List ι) (w : ι → ℤ) :
    Form.valZ (binomForm k I) w = esym k (I.map w) := by
  unfold binomForm
  induction I generalizing k with
  | nil =>
    cases k with
    | zero => simp [Form.valZ, esym]
    | succ k => simp [Form.valZ, esym]
  | cons i I ih =>
    cases k with
    | zero => simp [Form.valZ, esym]
    | succ k =>
      rw [List.sublistsLen_succ_cons, List.map_append, valZ_append, ih (k + 1), List.map_cons,
        esym, add_comm]
      congr 1
      rw [← ih k, List.map_map]
      have : ∀ L : List (List ι),
          Form.valZ (L.map ((fun l => ((1 : ℤ), l)) ∘ List.cons i)) w
            = w i * Form.valZ (L.map (fun l => ((1 : ℤ), l))) w := by
        intro L
        induction L with
        | nil => simp [Form.valZ]
        | cons l L ihL =>
          rw [List.map_cons, List.map_cons, valZ_cons, valZ_cons, ihL]
          simp only [Function.comp, List.map_cons, List.prod_cons]
          ring
      exact this _

theorem valZ_ppFactor (q t : ℕ) (I : List ι) (i : ℕ) (w : ι → ℤ) :
    Form.valZ (ppFactor q t I i) w = Qt t (1 - esym (q ^ i) (I.map w) ^ (q - 1)) := by
  unfold ppFactor
  rw [valZ_QtF, valZ_sub1, valZ_pow, valZ_binomForm]

theorem valZ_ppForm (q e t : ℕ) (I : List ι) (w : ι → ℤ) :
    Form.valZ (ppForm q e t I) w
      = ((List.range e).map (fun i => Qt t (1 - esym (q ^ i) (I.map w) ^ (q - 1)))).prod := by
  unfold ppForm
  rw [valZ_prodF, List.map_map]
  congr 1
  exact List.map_congr_left (fun i _ => valZ_ppFactor q t I i w)

theorem valZ_orForm (t : ℕ) (Ss : List (List ι)) (w : ι → ℤ) :
    Form.valZ (orForm t Ss) w
      = 1 - (Ss.map (fun S => Qt t (1 - (S.map w).sum ^ (2 - 1)))).prod := by
  unfold orForm
  rw [valZ_sub1, valZ_prodF, List.map_map]
  congr 2
  exact List.map_congr_left (fun S _ => valZ_modForm 2 t S w)

theorem valZ_andForm (t : ℕ) (Ss : List (List ι)) (w : ι → ℤ) :
    Form.valZ (andForm t Ss) w
      = (Ss.map (fun S => if S.length % 2 = 0 then Qt t (1 - (S.map w).sum ^ (2 - 1))
          else 1 - Qt t (1 - (S.map w).sum ^ (2 - 1)))).prod := by
  unfold andForm
  rw [valZ_prodF, List.map_map]
  congr 1
  apply List.map_congr_left
  intro S _
  show Form.valZ (andFactor t S) w = _
  unfold andFactor
  by_cases h : S.length % 2 = 0
  · rw [ifp _ _ h, ifp _ _ h, valZ_modForm]
  · rw [ifn _ _ h, ifn _ _ h, valZ_sub1, valZ_modForm]

end arith

/-- One step of the measures with the exponent `t`. -/
def bstepT (nb db lb : ℕ → ℕ) (t : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1 * nb t ^ s.2.1, s.2.1 * db t, s.2.2 * lb t ^ s.2.1)

/-- One step with any exponent: the measures follow `bstepT`. -/
theorem stepT_boundsT {ι : Type} (rk : ι → ℕ) (G : ℕ → ℕ → ι → Form ι)
    (nb db lb : ℕ → ℕ) (hnb1 : ∀ t, 1 ≤ nb t) (hdb1 : ∀ t, 1 ≤ db t)
    (hlb1 : ∀ t, 1 ≤ lb t)
    (hG : ∀ ρ t i, Form.norm (G ρ t i) ≤ nb t ∧ (G ρ t i).degLe (db t) ∧ (G ρ t i).length ≤ lb t)
    (ρ t : ℕ) (F : Form ι) (s : ℕ × ℕ × ℕ) (h1 : Form.norm F ≤ s.1) (h2 : F.degLe s.2.1)
    (h3 : F.length ≤ s.2.2) :
    Form.norm (stepT rk G ρ t F) ≤ (bstepT nb db lb t s).1 ∧
      (stepT rk G ρ t F).degLe (bstepT nb db lb t s).2.1 ∧
      (stepT rk G ρ t F).length ≤ (bstepT nb db lb t s).2.2 := by
  unfold stepT bstepT
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_subst _ F (nb t) s.2.1 (hnb1 _) h2 (fun p _ i _ => ?_)).trans
      (Nat.mul_le_mul_right _ h1)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact (hG ρ _ i).1
    · rw [ifn _ _ h, norm_var]
      exact hnb1 _
  · refine degLe_subst _ F s.2.1 (db t) h2 (fun p _ i _ => ?_)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact (hG ρ _ i).2.1
    · rw [ifn _ _ h]
      exact degLe_mono _ _ _ (degLe_var i) (hdb1 _)
  · refine (length_subst _ F (lb t) s.2.1 (hlb1 _) h2 (fun p _ i _ => ?_)).trans
      (Nat.mul_le_mul_right _ h3)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact (hG ρ _ i).2.2
    · rw [ifn _ _ h]
      exact (by simp [Form.var] : (Form.var i).length ≤ 1).trans (hlb1 _)

/-! ## The predicate on natural numbers: the chain of centered residues with offsets -/

section chain

/-- The chain: a state `(r, s)` stands for the integer `r - s`. -/
def chainN (Ms : ℕ → ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | R + 1, st =>
    (((chainN Ms R st).1 + (Ms (R + 1) - (chainN Ms R st).2 % Ms (R + 1))) % Ms (R + 1),
      if 2 * (((chainN Ms R st).1 + (Ms (R + 1) - (chainN Ms R st).2 % Ms (R + 1))) % Ms (R + 1))
          < Ms (R + 1) then 0 else Ms (R + 1))

theorem chain_step (M : ℕ) (hM : 0 < M) (a b : ℕ) :
    ((((a + (M - b % M)) % M : ℕ) : ℤ)
        - ((if 2 * ((a + (M - b % M)) % M) < M then 0 else M : ℕ) : ℤ))
      = cres (M : ℤ) ((a : ℤ) - (b : ℤ)) := by
  have hb : b % M < M := Nat.mod_lt _ hM
  have hr : ((a : ℤ) - (b : ℤ)) % (M : ℤ) = (((a + (M - b % M)) % M : ℕ) : ℤ) := by
    rw [Int.natCast_mod]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    have hd := Nat.div_add_mod b M
    refine ⟨-((b / M : ℕ) : ℤ) - 1, ?_⟩
    have e1 : ((a + (M - b % M) : ℕ) : ℤ) = (a : ℤ) + ((M : ℤ) - ((b % M : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_sub hb.le]
    have e2 : (b : ℤ) = (M : ℤ) * ((b / M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) := by
      exact_mod_cast hd.symm
    rw [e1]
    linarith
  unfold cres
  rw [hr]
  by_cases h : 2 * ((a + (M - b % M)) % M) < M
  · have h' : 2 * (((a + (M - b % M)) % M : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast h
    rw [ifp _ _ h, ifp _ _ h']
    simp
  · have h' : ¬ 2 * (((a + (M - b % M)) % M : ℕ) : ℤ) < (M : ℤ) := by
      intro hc; exact h (by exact_mod_cast hc)
    rw [ifn _ _ h, ifn _ _ h']

/-- The chain computes the iterated centered residues. -/
theorem chainN_spec (qf τ : ℕ → ℕ) (hq : ∀ ρ, 0 < qf ρ) (v Ω : ℕ) : ∀ R : ℕ,
    (((chainN (fun ρ => qf ρ ^ 2 ^ τ ρ) R (v, Ω)).1 : ℤ)
        - ((chainN (fun ρ => qf ρ ^ 2 ^ τ ρ) R (v, Ω)).2 : ℤ))
      = decT qf τ R ((v : ℤ) - (Ω : ℤ)) := by
  intro R
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [decT, ← ih, ← Nat.cast_pow]
    exact chain_step (qf (R + 1) ^ 2 ^ τ (R + 1)) (Nat.pow_pos (hq _)) _ _

/-- The predicate on natural numbers. -/
def predN (card : ℕ) (Ms : ℕ → ℕ) (R v Ω : ℕ) : Bool :=
  decide (card + 2 * (chainN Ms R (v, Ω)).2 < 2 * (chainN Ms R (v, Ω)).1)

theorem predN_spec (card : ℕ) (qf τ : ℕ → ℕ) (hq : ∀ ρ, 0 < qf ρ) (R v Ω : ℕ) :
    predN card (fun ρ => qf ρ ^ 2 ^ τ ρ) R v Ω
      = decide ((card : ℤ) < 2 * decT qf τ R ((v : ℤ) - (Ω : ℤ))) := by
  unfold predN
  rw [← chainN_spec qf τ hq v Ω R, decide_eq_decide]
  constructor
  · intro h
    have : ((card + 2 * (chainN (fun ρ => qf ρ ^ 2 ^ τ ρ) R (v, Ω)).2 : ℕ) : ℤ)
        < ((2 * (chainN (fun ρ => qf ρ ^ 2 ^ τ ρ) R (v, Ω)).1 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at this
    linarith
  · intro h
    have : ((card + 2 * (chainN (fun ρ => qf ρ ^ 2 ^ τ ρ) R (v, Ω)).2 : ℕ) : ℤ)
        < ((2 * (chainN (fun ρ => qf ρ ^ 2 ^ τ ρ) R (v, Ω)).1 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this

end chain

/-! # Lists built one element at a time (the wires and the depths of a circuit) -/

section snoc

variable {α β : Type}

theorem snoc_length (F : β → List α → α) : ∀ (gs : List β) (W : List α),
    (gs.foldl (fun W g => W ++ [F g W]) W).length = W.length + gs.length
  | [], W => rfl
  | g :: gs, W => by
    rw [List.foldl_cons, snoc_length F gs, List.length_append, List.length_singleton,
      List.length_cons]
    omega

theorem snoc_prefix (F : β → List α → α) (d : α) : ∀ (gs : List β) (W : List α) (i : ℕ),
    i < W.length → (gs.foldl (fun W g => W ++ [F g W]) W).getD i d = W.getD i d
  | [], _, _, _ => rfl
  | g :: gs, W, i, hi => by
    rw [List.foldl_cons, snoc_prefix F d gs _ i (by rw [List.length_append]; omega),
      List.getD_append _ _ _ _ hi]

/-- The lists after the first `k` steps. -/
def snocAt (F : β → List α → α) (gs : List β) (W : List α) (k : ℕ) : List α :=
  (gs.take k).foldl (fun W g => W ++ [F g W]) W

theorem snocAt_length (F : β → List α → α) (gs : List β) (W : List α) (k : ℕ)
    (hk : k ≤ gs.length) : (snocAt F gs W k).length = W.length + k := by
  unfold snocAt
  rw [snoc_length, List.length_take, min_eq_left hk]

theorem snoc_split (F : β → List α → α) (gs : List β) (W : List α) (k : ℕ) :
    gs.foldl (fun W g => W ++ [F g W]) W
      = (gs.drop k).foldl (fun W g => W ++ [F g W]) (snocAt F gs W k) := by
  unfold snocAt
  rw [← List.foldl_append, List.take_append_drop]

/-- Earlier entries of the final list are the entries of the list after `k` steps. -/
theorem snoc_early (F : β → List α → α) (d : α) (gs : List β) (W : List α) (k i : ℕ)
    (hk : k ≤ gs.length) (hi : i < W.length + k) :
    (gs.foldl (fun W g => W ++ [F g W]) W).getD i d = (snocAt F gs W k).getD i d := by
  rw [snoc_split F gs W k]
  exact snoc_prefix F d _ _ i (by rw [snocAt_length F gs W k hk]; exact hi)
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_28

/-- Entry `|W| + k` of the final list is step `k` applied to the list before it. -/
theorem snoc_get (F : β → List α → α) (d : α) : ∀ (gs : List β) (W : List α) (k : ℕ)
    (hk : k < gs.length),
    (gs.foldl (fun W g => W ++ [F g W]) W).getD (W.length + k) d = F gs[k] (snocAt F gs W k)
  | [], _, _, hk => by simp at hk
  | g :: gs, W, 0, _ => by
    rw [List.foldl_cons, snoc_prefix F d gs _ _ (by rw [List.length_append]; simp),
      Nat.add_zero, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    rfl
  | g :: gs, W, k + 1, hk => by
    have hk' : k < gs.length := by simpa using hk
    have h := snoc_get F d gs (W ++ [F g W]) k hk'
    rw [List.length_append, List.length_singleton] at h
    rw [List.foldl_cons, show W.length + (k + 1) = W.length + 1 + k by omega, h]
    rfl

end snoc

/-! # The prime powers of the modulus -/

section primepowers

private theorem wm__gh_jkivilin_cd1b96a8_28 : True := trivial

theorem dvd_iff_pp (m c : ℕ) (hm : m ≠ 0) :
    m ∣ c ↔ ∀ q ∈ m.primeFactors, q ^ m.factorization q ∣ c := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · constructor
    · intro h q _
      exact (Nat.ordProj_dvd m q).trans h
    · intro h
      apply (Nat.factorization_le_iff_dvd hm hc.ne').mp
      intro p
      by_cases hp : p ∈ m.primeFactors
      · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hc.ne').mp (h p hp)
      · have : m.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          rw [Nat.support_factorization]
          exact hp
        rw [this]
        exact Nat.zero_le _

/-- The primes of `m`, as a list. -/
noncomputable def qsL (m : ℕ) : List ℕ := m.primeFactors.toList

/-- Prime number `s` of `m` (2 beyond the list). -/
noncomputable def qAt (m s : ℕ) : ℕ := (qsL m).getD s 2

/-- Its exponent in `m`. -/
noncomputable def eAt (m s : ℕ) : ℕ := m.factorization (qAt m s)

theorem qAt_mem (m s : ℕ) (hs : s < (qsL m).length) : qAt m s ∈ m.primeFactors := by
  unfold qAt
  rw [List.getD_eq_getElem _ _ hs]
  exact Finset.mem_toList.mp (List.getElem_mem hs)

theorem qAt_prime (m s : ℕ) (hs : s < (qsL m).length) : (qAt m s).Prime :=
  Nat.prime_of_mem_primeFactors (qAt_mem m s hs)

theorem qAt_two_le (m s : ℕ) : 2 ≤ qAt m s := by
  by_cases hs : s < (qsL m).length
  · exact (qAt_prime m s hs).two_le
  · unfold qAt
    rw [List.getD_eq_default _ _ (by omega)]

theorem dvd_iff_list (m c : ℕ) (hm : m ≠ 0) :
    m ∣ c ↔ ∀ s < (qsL m).length, qAt m s ^ eAt m s ∣ c := by
  rw [dvd_iff_pp m c hm]
  constructor
  · intro h s hs
    exact h _ (qAt_mem m s hs)
  · intro h q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hq)
    have := h s hs
    unfold eAt qAt qsL at this
    rw [List.getD_eq_getElem _ _ hs] at this
    exact this

end primepowers

/-! # Depths -/

section depths

open PEqualNP.CircuitLowerBounds

/-- The depth of a new gate from the depths so far. -/
def depF (g : Gate) (D : List ℕ) : ℕ := (g.inputs.map fun i => D.getD i 0).foldr max 0 + 1

theorem depths_eq (C : Circuit) (n : ℕ) :
    C.depths n = C.gates.foldl (fun D g => D ++ [depF g D]) (List.replicate n 0) := rfl

/-- The depth of wire `v`. -/
def dep (C : Circuit) (n v : ℕ) : ℕ := (C.depths n).getD v 0

theorem le_foldr_max (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

theorem dep_input (C : Circuit) (n v : ℕ) (hv : v < n) : dep C n v = 0 := by
  unfold dep
  rw [depths_eq, snoc_prefix (fun g D => depF g D) 0 _ _ v (by simpa using hv)]
  simp [hv]

theorem dep_gate_pos (C : Circuit) (n k : ℕ) (hk : k < C.gates.length) : 1 ≤ dep C n (n + k) := by
  unfold dep
  rw [depths_eq]
  have h := snoc_get (fun g D => depF g D) 0 C.gates (List.replicate n 0) k hk
  rw [List.length_replicate] at h
  rw [h]
  unfold depF
  omega

/-- An earlier input of a gate has a smaller depth. -/
theorem dep_lt (C : Circuit) (n k i : ℕ) (hk : k < C.gates.length) (hi : i ∈ C.gates[k].inputs)
    (hlt : i < n + k) : dep C n i < dep C n (n + k) := by
  unfold dep
  rw [depths_eq]
  have h := snoc_get (fun g D => depF g D) 0 C.gates (List.replicate n 0) k hk
  rw [List.length_replicate] at h
  rw [h]
  have h2 := snoc_early (fun g D => depF g D) 0 C.gates (List.replicate n 0) k i hk.le
    (by rw [List.length_replicate]; exact hlt)
  rw [h2]
  unfold depF
  exact Nat.lt_succ_of_le (le_foldr_max _ _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

end depths

/-! # The circuit with random gates -/

section randcircuit

open PEqualNP.CircuitLowerBounds

variable {w r : ℕ}

/-- All hash sets of a seed on a list of wires. -/
def hsets (σ : Seed w r) (D : List ℕ) : List (List ℕ) :=
  (List.finRange (w + 2)).flatMap (fun j => (List.finRange r).map (fun l => hashSet σ j l D))

/-- The inputs a gate at wire `v` really reads (earlier wires), without repetitions. -/
def effIn (ins : List ℕ) (v : ℕ) : List ℕ := (ins.filter (fun i => decide (i < v))).dedup

/-- The value of a gate with the random OR and AND, on the wire values so far. -/
def gateR (σ : Seed w r) (op : GateOp) (ins : List ℕ) (W : List Bool) : Bool :=
  match op with
  | GateOp.or => orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))
  | GateOp.and => decide (∀ i ∈ ins, i < W.length) &&
      andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))
  | op => op.eval (ins.map fun i => W.getD i false)

/-- The house value of a gate on the wire values so far. -/
def gateH (op : GateOp) (ins : List ℕ) (W : List Bool) : Bool :=
  op.eval (ins.map fun i => W.getD i false)

def wiresR (σ : Seed w r) (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun W g => W ++ [gateR σ g.op g.inputs W]) W

def wiresH (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun W g => W ++ [gateH g.op g.inputs W]) W

/-- The seed gives the house value at every gate, along the house evaluation. -/
def agree (σ : Seed w r) : List Gate → List Bool → Prop
  | [], _ => True
  | g :: gs, W => gateR σ g.op g.inputs W = gateH g.op g.inputs W ∧
      agree σ gs (W ++ [gateH g.op g.inputs W])

theorem wiresR_of_agree (σ : Seed w r) : ∀ (gs : List Gate) (W : List Bool), agree σ gs W →
    wiresR σ gs W = wiresH gs W
  | [], _, _ => rfl
  | g :: gs, W, h => by
    show wiresR σ gs (W ++ [gateR σ g.op g.inputs W]) = wiresH gs (W ++ [gateH g.op g.inputs W])
    rw [h.1]
    exact wiresR_of_agree σ gs _ h.2

theorem mem_hsets (σ : Seed w r) (D : List ℕ) (j : Fin (w + 2)) (l : Fin r) :
    hashSet σ j l D ∈ hsets σ D := by
  unfold hsets
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩

theorem mem_effIn (ins : List ℕ) (v i : ℕ) : i ∈ effIn ins v ↔ i ∈ ins ∧ i < v := by
  unfold effIn
  rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff]

theorem effIn_nodup (ins : List ℕ) (v : ℕ) : (effIn ins v).Nodup := List.nodup_dedup _

theorem filter_none_len {α : Type} (l : List α) (p : α → Bool) (h : ∀ a ∈ l, p a = false) :
    (l.filter p).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  rw [h a ha]
  simp

open Classical in
/-- An OR gate: the seeds on which the random gate differs from the house gate. -/
theorem or_bad (ins : List ℕ) (W : List Bool) (hw : ∀ i ∈ ins, i < W.length → i + 1 < 2 ^ w) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
      gateR σ GateOp.or ins W ≠ gateH GateOp.or ins W)).card ≤ 7 ^ r * Fintype.card (Seed w r) := by
  by_cases hex : ∃ i ∈ effIn ins W.length, W.getD i false = true
  · refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      (bad_seed_bound w r (effIn ins W.length) (fun i => W.getD i false) (effIn_nodup _ _)
        (fun i hi => hw i ((mem_effIn _ _ _).mp hi).1 ((mem_effIn _ _ _).mp hi).2) hex)
    intro σ hσ
    have hne := (Finset.mem_filter.mp hσ).2
    have hH : gateH GateOp.or ins W = true := by
      obtain ⟨i, hi, hv⟩ := hex
      show (ins.map fun i => W.getD i false).any id = true
      rw [List.any_eq_true]
      exact ⟨W.getD i false, List.mem_map.mpr ⟨i, ((mem_effIn _ _ _).mp hi).1, rfl⟩, hv⟩
    have hR : orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = false := by
      have h1 : gateR σ GateOp.or ins W ≠ true := by rw [← hH]; exact hne
      exact Bool.eq_false_iff.mpr h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j l => ?_⟩
    unfold orApprox at hR
    rw [List.any_eq_false] at hR
    have h2 := hR _ (mem_hsets σ _ j l)
    by_contra hc
    exact h2 (decide_eq_true hc)
  · have hall : ∀ i ∈ ins, W.getD i false = false := by
      intro i hi
      by_cases hv : i < W.length
      · by_contra hc
        exact hex ⟨i, (mem_effIn _ _ _).mpr ⟨hi, hv⟩, by simpa using hc⟩
      · rw [List.getD_eq_default _ _ (by omega)]
    have hempty : (Finset.univ.filter (fun σ : Seed w r =>
        gateR σ GateOp.or ins W ≠ gateH GateOp.or ins W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hne
      apply hne
      have hH : gateH GateOp.or ins W = false := by
        show (ins.map fun i => W.getD i false).any id = false
        rw [List.any_eq_false]
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        rw [hall i hi]
        simp
      rw [hH]
      show orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = false
      unfold orApprox
      rw [List.any_eq_false]
      intro S hS
      unfold hsets at hS
      obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_29
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
      have h0 := filter_none_len (hashSet σ j l (effIn ins W.length)) (fun i => W.getD i false)
        (fun i hi => by
          unfold hashSet at hi
          exact hall i ((mem_effIn _ _ _).mp (List.mem_filter.mp hi).1).1)
      rw [h0]
      simp
    rw [hempty, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _

open Classical in
/-- An AND gate: the seeds on which the random gate differs from the house gate. -/
theorem and_bad (ins : List ℕ) (W : List Bool) (hw : ∀ i ∈ ins, i < W.length → i + 1 < 2 ^ w) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
      gateR σ GateOp.and ins W ≠ gateH GateOp.and ins W)).card
      ≤ 7 ^ r * Fintype.card (Seed w r) := by
  have hempty_of : (∀ σ : Seed w r, gateR σ GateOp.and ins W = gateH GateOp.and ins W) →
      8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
        gateR σ GateOp.and ins W ≠ gateH GateOp.and ins W)).card
        ≤ 7 ^ r * Fintype.card (Seed w r) := by
    intro h
    have : (Finset.univ.filter (fun σ : Seed w r =>
        gateR σ GateOp.and ins W ≠ gateH GateOp.and ins W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hne
      exact hne (h σ)
    rw [this, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  by_cases hfwd : ∀ i ∈ ins, i < W.length
  · by_cases hex : ∃ i ∈ effIn ins W.length, (!W.getD i false) = true
    · refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
        (bad_seed_bound w r (effIn ins W.length) (fun i => !W.getD i false) (effIn_nodup _ _)
          (fun i hi => hw i ((mem_effIn _ _ _).mp hi).1 ((mem_effIn _ _ _).mp hi).2) hex)
      intro σ hσ
      have hne := (Finset.mem_filter.mp hσ).2
      have hH : gateH GateOp.and ins W = false := by
        obtain ⟨i, hi, hv⟩ := hex
        show (ins.map fun i => W.getD i false).all id = false
        rw [List.all_eq_false]
        refine ⟨W.getD i false, List.mem_map.mpr ⟨i, ((mem_effIn _ _ _).mp hi).1, rfl⟩, ?_⟩
        simpa using hv
      have hR : gateR σ GateOp.and ins W = true := by
        cases hb : gateR σ GateOp.and ins W
        · exact absurd (hb.trans hH.symm) hne
        · rfl
      have hA : andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = true := by
        have : (decide (∀ i ∈ ins, i < W.length) &&
            andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = true := hR
        exact (Bool.and_eq_true _ _ ▸ this).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j l => ?_⟩
      unfold andApprox at hA
      rw [List.all_eq_true] at hA
      exact of_decide_eq_true (hA _ (mem_hsets σ _ j l))
    · apply hempty_of
      intro σ
      have hall : ∀ i ∈ ins, W.getD i false = true := by
        intro i hi
        by_contra hc
        exact hex ⟨i, (mem_effIn _ _ _).mpr ⟨hi, hfwd i hi⟩, by simpa using hc⟩
      have hH : gateH GateOp.and ins W = true := by
        show (ins.map fun i => W.getD i false).all id = true
        rw [List.all_eq_true]
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact hall i hi
      rw [hH]
      show (decide (∀ i ∈ ins, i < W.length) &&
        andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = true
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true hfwd, ?_⟩
      unfold andApprox
      rw [List.all_eq_true]
      intro S hS
      unfold hsets at hS
      obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
      have h0 := filter_none_len (hashSet σ j l (effIn ins W.length))
        (fun i => !W.getD i false)
        (fun i hi => by
          unfold hashSet at hi
          rw [hall i ((mem_effIn _ _ _).mp (List.mem_filter.mp hi).1).1]
          rfl)
      rw [h0]
      simp
  · apply hempty_of
    intro σ
    have hH : gateH GateOp.and ins W = false := by
      rw [not_forall] at hfwd
      obtain ⟨i, hi⟩ := hfwd
      rw [Classical.not_imp] at hi
      show (ins.map fun i => W.getD i false).all id = false
      rw [List.all_eq_false]
      refine ⟨W.getD i false, List.mem_map.mpr ⟨i, hi.1, rfl⟩, ?_⟩
      rw [List.getD_eq_default _ _ (by omega)]
      simp
    rw [hH]
    show (decide (∀ i ∈ ins, i < W.length) &&
      andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = false
    rw [decide_eq_false hfwd]
    rfl

open Classical in
/-- Any gate: the seeds on which the random gate differs from the house gate. -/
theorem gate_bad (op : GateOp) (ins : List ℕ) (W : List Bool)
    (hw : ∀ i ∈ ins, i < W.length → i + 1 < 2 ^ w) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r => gateR σ op ins W ≠ gateH op ins W)).card
      ≤ 7 ^ r * Fintype.card (Seed w r) := by
  have triv : (∀ σ : Seed w r, gateR σ op ins W = gateH op ins W) →
      8 ^ r * (Finset.univ.filter (fun σ : Seed w r => gateR σ op ins W ≠ gateH op ins W)).card
        ≤ 7 ^ r * Fintype.card (Seed w r) := by
    intro h
    have : (Finset.univ.filter (fun σ : Seed w r => gateR σ op ins W ≠ gateH op ins W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hne
      exact hne (h σ)
    rw [this, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  cases op with
  | and => exact and_bad ins W hw
  | or => exact or_bad ins W hw
  | not => exact triv (fun _ => rfl)
  | mod m => exact triv (fun _ => rfl)
  | maj => exact triv (fun _ => rfl)

open Classical in
/-- The union bound: the seeds that disagree with the house evaluation somewhere. -/
theorem agree_bad : ∀ (gs : List Gate) (W : List Bool), W.length + gs.length ≤ 2 ^ w →
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ gs W)).card
      ≤ gs.length * (7 ^ r * Fintype.card (Seed w r))
  | [], W, _ => by
    have : (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ [] W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ h
      exact h trivial
    rw [this]
    simp
  | g :: gs, W, hlen => by
    rw [List.length_cons] at hlen
    have h1 := gate_bad (w := w) (r := r) g.op g.inputs W (fun i _ hi => by omega)
    have h2 := agree_bad gs (W ++ [gateH g.op g.inputs W]) (by
      rw [List.length_append, List.length_singleton]; omega)
    have hsub : (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ (g :: gs) W))
        ⊆ (Finset.univ.filter (fun σ : Seed w r => gateR σ g.op g.inputs W ≠ gateH g.op g.inputs W))
          ∪ (Finset.univ.filter (fun σ : Seed w r =>
            ¬ agree σ gs (W ++ [gateH g.op g.inputs W]))) := by
      intro σ hσ
      have hn := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hg : gateR σ g.op g.inputs W = gateH g.op g.inputs W
      · exact Or.inr ⟨Finset.mem_univ _, fun ha => hn ⟨hg, ha⟩⟩
      · exact Or.inl ⟨Finset.mem_univ _, hg⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [List.length_cons, Nat.succ_mul]
    calc 8 ^ r * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ (g :: gs) W)).card
        ≤ 8 ^ r * ((Finset.univ.filter (fun σ : Seed w r =>
            gateR σ g.op g.inputs W ≠ gateH g.op g.inputs W)).card
          + (Finset.univ.filter (fun σ : Seed w r =>
            ¬ agree σ gs (W ++ [gateH g.op g.inputs W]))).card) := Nat.mul_le_mul_left _ hc
      _ = 8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
            gateR σ g.op g.inputs W ≠ gateH g.op g.inputs W)).card
          + 8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
            ¬ agree σ gs (W ++ [gateH g.op g.inputs W]))).card := Nat.mul_add _ _ _
      _ ≤ 7 ^ r * Fintype.card (Seed w r) + gs.length * (7 ^ r * Fintype.card (Seed w r)) :=
          Nat.add_le_add h1 h2
      _ = gs.length * (7 ^ r * Fintype.card (Seed w r)) + 7 ^ r * Fintype.card (Seed w r) :=
          Nat.add_comm _ _

end randcircuit

/-! # The wires, their truth values and their forms -/

section model

open PEqualNP.CircuitLowerBounds

/-- A wire: a seed, a house wire, and a sub-index (0: the gate's value; `s + 1`: prime power
number `s` of the modulus divides the number of true inputs). -/
abbrev Wr (w r : ℕ) := Seed w r × ℕ × ℕ

variable (m n : ℕ) (C : Circuit) {w r : ℕ}

/-- The gate at a wire. -/
def gAt (v : ℕ) : Gate := C.gates.getD (v - n) ⟨GateOp.maj, []⟩

private theorem wm__gh_jkivilin_cd1b96a8_29 : True := trivial

theorem gAt_eq (k : ℕ) (hk : k < C.gates.length) : gAt n C (n + k) = C.gates[k] := by
  unfold gAt
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk]

/-- The value of a house wire under a seed. -/
def uMain (σ : Seed w r) (x : List Bool) (v : ℕ) : Bool := (wiresR σ C.gates x).getD v false

/-- The earlier inputs of a gate, with repetitions, as wires. -/
def inW (σ : Seed w r) (ins : List ℕ) (v : ℕ) : List (Wr w r) :=
  (ins.filter (fun i => decide (i < v))).map (fun i => (σ, i, 0))

def isMod : GateOp → Bool
  | GateOp.mod _ => true
  | _ => false

/-- The truth value of every wire. -/
noncomputable def uAll (x : List Bool) : Wr w r → Bool
  | (σ, v, 0) => uMain C σ x v
  | (σ, v, s + 1) =>
    decide (n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length) &&
      decide (qAt m s ^ eAt m s ∣
        ((inW σ (gAt n C v).inputs v).filter (fun k => uMain C k.1 x k.2.1)).length)

/-- The hash sets of a gate, as wires. -/
def setsW (σ : Seed w r) (ins : List ℕ) (v : ℕ) : List (List (Wr w r)) :=
  (hsets σ (effIn ins v)).map (fun S => S.map (fun k => ((σ, k, 0) : Wr w r)))

/-- The form of a gate's value. -/
noncomputable def mainForm (t : ℕ) (σ : Seed w r) (v : ℕ) (ins : List ℕ) :
    GateOp → Form (Wr w r)
  | GateOp.mod _ => prodF ((List.range (qsL m).length).map (fun s => Form.var ((σ, v, s + 1) : Wr w r)))
  | GateOp.not =>
    match ins with
    | [] => Form.one
    | i0 :: _ => if i0 < v then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r)) else Form.one
  | GateOp.or => orForm t (setsW σ ins v)
  | GateOp.and => if ∀ k ∈ ins, k < v then andForm t (setsW σ ins v) else []
  | GateOp.maj => []

/-- The form of a wire. -/
noncomputable def gForm (t : ℕ) : Wr w r → Form (Wr w r)
  | (σ, v, 0) =>
    if n ≤ v ∧ v < n + C.gates.length then mainForm m t σ v (gAt n C v).inputs (gAt n C v).op
    else []
  | (σ, v, s + 1) =>
    if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length then
      ppForm (qAt m s) (eAt m s) t (inW σ (gAt n C v).inputs v)
    else []

/-- A gate wire's value is the random gate on the values of the earlier wires. -/
theorem uMain_gate (σ : Seed w r) (x : List Bool) (hx : x.length = n) (k : ℕ)
    (hk : k < C.gates.length) :
    ∃ W : List Bool, W.length = n + k ∧ (∀ j, j < n + k → W.getD j false = uMain C σ x j) ∧
      uMain C σ x (n + k) = gateR σ C.gates[k].op C.gates[k].inputs W := by
  refine ⟨snocAt (fun g W => gateR σ g.op g.inputs W) C.gates x k, ?_, ?_, ?_⟩
  · rw [snocAt_length _ _ _ _ hk.le, hx]
  · intro j hj
    unfold uMain wiresR
    rw [snoc_early (fun g W => gateR σ g.op g.inputs W) false C.gates x k j hk.le
      (by rw [hx]; exact hj)]
  · unfold uMain wiresR
    have := snoc_get (fun g W => gateR σ g.op g.inputs W) false C.gates x k hk
    rw [hx] at this
    exact this

/-- The number of true inputs of a gate, read on the earlier wires. -/
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_30
theorem count_inW (σ : Seed w r) (x : List Bool) (ins : List ℕ) (v : ℕ) (W : List Bool)
    (hW : W.length = v) (hWv : ∀ j, j < v → W.getD j false = uMain C σ x j) :
    (ins.map fun i => W.getD i false).count true
      = ((inW σ ins v).filter (fun k => uMain C k.1 x k.2.1)).length := by
  unfold inW
  rw [List.filter_map, List.length_map, List.filter_filter]
  induction ins with
  | nil => rfl
  | cons i ins ih =>
    rw [List.map_cons, List.count_cons, ih, List.filter_cons]
    by_cases hi : i < v
    · rw [hWv i hi]
      cases h : uMain C σ x i <;> simp [h, hi]
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [hi]

private theorem wm__gh_jkivilin_cd1b96a8_30 : True := trivial

theorem filter_len_map {α β : Type} (f : α → β) (S : List α) (u : β → Bool) (u' : α → Bool)
    (h : ∀ k ∈ S, u (f k) = u' k) : ((S.map f).filter u).length = (S.filter u').length := by
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro k hk
  exact h k hk

theorem approx_transfer {α β : Type} (f : α → β) (Ss : List (List α)) (u : β → Bool)
    (u' : α → Bool) (h : ∀ S ∈ Ss, ∀ k ∈ S, u (f k) = u' k) :
    orApprox u (Ss.map (fun S => S.map f)) = orApprox u' Ss ∧
      andApprox u (Ss.map (fun S => S.map f)) = andApprox u' Ss := by
  induction Ss with
  | nil => exact ⟨rfl, rfl⟩
  | cons S Ss ih =>
    have hS := filter_len_map f S (fun i => u i) (fun i => u' i) (h S List.mem_cons_self)
    have hS' := filter_len_map f S (fun i => !u i) (fun i => !u' i)
      (fun k hk => by rw [h S List.mem_cons_self k hk])
    obtain ⟨i1, i2⟩ := ih (fun T hT => h T (List.mem_cons_of_mem _ hT))
    unfold orApprox at i1 ⊢
    unfold andApprox at i2 ⊢
    rw [List.map_cons, List.any_cons, List.all_cons, List.any_cons, List.all_cons, hS, hS',
      i1, i2]
    exact ⟨rfl, rfl⟩

theorem mem_hsets_sub (σ : Seed w r) (D : List ℕ) (S : List ℕ) (hS : S ∈ hsets σ D) (k : ℕ)
    (hk : k ∈ S) : k ∈ D := by
  unfold hsets at hS
  obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
  unfold hashSet at hk
  exact (List.mem_filter.mp hk).1

variable {m n C}

/-- A sub-wire: its form has its value modulo a power of its prime. -/
theorem gForm_val_sub (x : List Bool) (σ : Seed w r) (v s t : ℕ) :
    ((qAt m s : ℤ) ^ 2 ^ t) ∣ Form.val (gForm m n C t (σ, v, s + 1)) (uAll m n C x)
      - (if uAll m n C x (σ, v, s + 1) = true then 1 else 0) := by
  by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length
  · have e1 : gForm m n C t (σ, v, s + 1)
        = ppForm (qAt m s) (eAt m s) t (inW σ (gAt n C v).inputs v) := by
      show (if _ then _ else _) = _
      rw [ifp _ _ hc]
    have h := val_ppForm (qAt m s) (qAt_prime m s hc.2.2.2) (eAt m s) t
      (inW σ (gAt n C v).inputs v) (uAll m n C x)
    have e2 : (inW σ (gAt n C v).inputs v).filter (fun k => uAll m n C x k)
        = (inW σ (gAt n C v).inputs v).filter (fun k => uMain C k.1 x k.2.1) := by
      apply List.filter_congr
      intro k hk
      unfold inW at hk
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
      rfl
    have e3 : uAll m n C x (σ, v, s + 1) = decide (qAt m s ^ eAt m s ∣
        ((inW σ (gAt n C v).inputs v).filter (fun k => uMain C k.1 x k.2.1)).length) := by
      show (decide _ && decide _) = _
      rw [decide_eq_true hc, Bool.true_and]
    rw [e1, e3, ← e2]
    by_cases hd : qAt m s ^ eAt m s ∣
        ((inW σ (gAt n C v).inputs v).filter (fun k => uAll m n C x k)).length
    · rw [ifp _ _ hd] at h
      rw [ifp _ _ (decide_eq_true hd)]
      exact h
    · rw [ifn _ _ hd] at h
      rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
      exact h
  · have e1 : gForm m n C t (σ, v, s + 1) = [] := by
      show (if _ then _ else _) = _
      rw [ifn _ _ hc]
    have e3 : uAll m n C x (σ, v, s + 1) = false := by
      show (decide _ && decide _) = _
      rw [decide_eq_false hc, Bool.false_and]
    rw [e1, e3, val_nil]
    simp

/-- A gate's value wire: its form has its value modulo a power of two (exactly, for NOT and
for MOD gates). -/
theorem gForm_val_main (hm : m ≠ 0)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp))
    (x : List Bool) (hx : x.length = n) (σ : Seed w r) (v t : ℕ) (hv : n ≤ v) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (gForm m n C t (σ, v, 0)) (uAll m n C x)
      - (if uAll m n C x (σ, v, 0) = true then 1 else 0) := by
  have eU : uAll m n C x (σ, v, 0) = uMain C σ x v := rfl
  rw [eU]
  by_cases hg : v < n + C.gates.length
  · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
    have hk : k < C.gates.length := by omega
    obtain ⟨W, hWl, hWv, hu⟩ := uMain_gate n C σ x hx k hk
    have hop := hops C.gates[k] (List.getElem_mem hk)
    have hgk := gAt_eq n C k hk
    obtain ⟨op, ins, hgdef⟩ : ∃ op ins, C.gates[k] = ⟨op, ins⟩ := ⟨_, _, rfl⟩
    rw [hgdef] at hu hop hgk
    have eF : gForm m n C t (σ, n + k, 0) = mainForm m t σ (n + k) ins op := by
      show (if _ then _ else _) = _
      rw [ifp _ _ ⟨by omega, by omega⟩, hgk]
    rw [eF, hu]
    have htr := approx_transfer (fun k' => ((σ, k', 0) : Wr w r)) (hsets σ (effIn ins (n + k)))
      (uAll m n C x) (fun i => W.getD i false)
      (fun S hS k' hk' => by
        have := (mem_effIn _ _ _).mp (mem_hsets_sub σ _ S hS k' hk')
        show uMain C σ x k' = _
        rw [hWv k' this.2])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · -- AND
      show _ ∣ Form.val (if ∀ k' ∈ ins, k' < n + k then andForm t (setsW σ ins (n + k)) else [])
        (uAll m n C x) - (if (decide (∀ i ∈ ins, i < W.length) &&
          andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = true then 1 else 0)
      rw [hWl]
      by_cases hall : ∀ k' ∈ ins, k' < n + k
      · rw [ifp _ _ hall, decide_eq_true hall, Bool.true_and, ← htr.2]
        exact val_andForm t _ _
      · rw [ifn _ _ hall, decide_eq_false hall, Bool.false_and, val_nil]
        simp
    · -- OR
      show _ ∣ Form.val (orForm t (setsW σ ins (n + k))) (uAll m n C x)
        - (if orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = true then 1 else 0)
      rw [hWl, ← htr.1]
      exact val_orForm t _ _
    · -- NOT
      cases ins with
      | nil =>
        show _ ∣ Form.val (Form.one : Form (Wr w r)) (uAll m n C x) - _
        rw [val_one]
        show _ ∣ (1 : ℤ) - (if (!(([] : List Bool).headD false)) = true then 1 else 0)
        simp
      | cons i0 rest =>
        show _ ∣ Form.val (if i0 < n + k then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r))
          else Form.one) (uAll m n C x) - (if (!(W.getD i0 false)) = true then 1 else 0)
        by_cases hi : i0 < n + k
        · rw [ifp _ _ hi, val_sub1, val_var, hWv i0 hi]
          show _ ∣ (1 : ℤ) - (if uMain C σ x i0 = true then 1 else 0) - _
          cases uMain C σ x i0 <;> simp
        · rw [ifn _ _ hi, val_one, List.getD_eq_default _ _ (by omega)]
          simp
    · -- MOD m
      show _ ∣ Form.val (prodF ((List.range (qsL m).length).map
        (fun s => Form.var ((σ, n + k, s + 1) : Wr w r)))) (uAll m n C x)
        - (if decide ((ins.map fun i => W.getD i false).count true % m = 0) = true then 1 else 0)
      have hprod := prod_congr_mod (0 : ℤ) (fun s => Form.var ((σ, n + k, s + 1) : Wr w r))
        (fun s => uAll m n C x (σ, n + k, s + 1)) (uAll m n C x) (List.range (qsL m).length)
        (fun s _ => by rw [val_var, sub_self])
      have hval := eq_of_sub_eq_zero (zero_dvd_iff.mp hprod)
      rw [hval, count_inW C σ x ins (n + k) W hWl hWv]
      have hsub : ∀ s, s < (qsL m).length → uAll m n C x (σ, n + k, s + 1)
          = decide (qAt m s ^ eAt m s ∣
            ((inW σ ins (n + k)).filter (fun k' => uMain C k'.1 x k'.2.1)).length) := by
        intro s hs
        show (decide _ && decide _) = _
        rw [hgk]
        rw [decide_eq_true (show n ≤ n + k ∧ n + k < n + C.gates.length ∧
          isMod (GateOp.mod m) = true ∧ s < (qsL m).length from ⟨by omega, by omega, rfl, hs⟩),
          Bool.true_and]
      have hiff : (monTrue (fun s => uAll m n C x (σ, n + k, s + 1)) (List.range (qsL m).length)
          = true) ↔ ((inW σ ins (n + k)).filter (fun k' => uMain C k'.1 x k'.2.1)).length % m = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, dvd_iff_list m _ hm]
        unfold monTrue
        rw [List.all_eq_true]
        constructor
        · intro h s hs
          have := h s (List.mem_range.mpr hs)
          rw [hsub s hs] at this
          exact of_decide_eq_true this
        · intro h s hs
          have hs' := List.mem_range.mp hs
          rw [hsub s hs']
          exact decide_eq_true (h s hs')
      by_cases hd : ((inW σ ins (n + k)).filter (fun k' => uMain C k'.1 x k'.2.1)).length % m = 0
      · rw [ifp _ _ (hiff.mpr hd), ifp _ _ (decide_eq_true hd), sub_self]
        exact dvd_zero _
      · rw [ifn _ _ (fun hc => hd (hiff.mp hc)), ifn _ _ (by rw [decide_eq_false hd]; simp),
          sub_self]
        exact dvd_zero _
  · have e1 : gForm m n C t (σ, v, 0) = [] := by
      show (if _ then _ else _) = _
      rw [ifn _ _ (fun hc => hg hc.2)]
    have e2 : uMain C σ x v = false := by
      unfold uMain wiresR
      rw [List.getD_eq_default _ _ (by rw [snoc_length, hx]; omega)]
    rw [e1, e2, val_nil]
    simp

end model

/-! # Ranks -/

section ranks

open PEqualNP.CircuitLowerBounds

variable (m n : ℕ) (C : Circuit) {w r : ℕ}

/-- The offset of a gate's value wire inside its depth: after the prime-power wires. -/
def kOff (P : ℕ) : GateOp → ℕ
  | GateOp.mod _ => P
  | GateOp.and => P + 1
  | GateOp.or => P + 1
  | GateOp.not => P + 2
  | GateOp.maj => P + 2

theorem kOff_bounds (P : ℕ) (op : GateOp) : P ≤ kOff P op ∧ kOff P op ≤ P + 2 := by
  cases op <;> simp [kOff]

/-- The rank of a wire: 0 for the inputs; for a gate, its depth and its kind. -/
noncomputable def rkW : Wr w r → ℕ
  | (_, v, 0) =>
    if v < n then 0
    else if v < n + C.gates.length then
      (dep C n v - 1) * ((qsL m).length + 3) + kOff (qsL m).length (gAt n C v).op + 1
    else (qsL m).length + 1
  | (_, v, s + 1) =>
    if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length then
      (dep C n v - 1) * ((qsL m).length + 3) + s + 1
    else 1

/-- The prime of a rank. -/
noncomputable def qfW (ρ : ℕ) : ℕ :=
  if (ρ - 1) % ((qsL m).length + 3) < (qsL m).length then
    qAt m ((ρ - 1) % ((qsL m).length + 3))
  else 2

theorem qfW_two_le (ρ : ℕ) : 2 ≤ qfW m ρ := by
  unfold qfW
  split
  · exact qAt_two_le m _
  · exact le_refl _

/-- An earlier input of a gate has rank at most the gate's depth floor. -/
theorem rk_input_le (σ : Seed w r) (k i : ℕ) (hk : k < C.gates.length)
    (hi : i ∈ C.gates[k].inputs) (hlt : i < n + k) :
    rkW m n C ((σ, i, 0) : Wr w r) ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) := by
  show (if i < n then 0 else if i < n + C.gates.length then _ else _) ≤ _
  by_cases h1 : i < n
  · rw [ifp _ _ h1]
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_31
    exact Nat.zero_le _
  · rw [ifn _ _ h1, ifp _ _ (by omega)]
    obtain ⟨k', rfl⟩ : ∃ k', i = n + k' := ⟨i - n, by omega⟩
    have hk' : k' < C.gates.length := by omega
    have hd := dep_lt C n k (n + k') hk hi hlt
    have hp := dep_gate_pos C n k' hk'
    have hb := (kOff_bounds (qsL m).length (gAt n C (n + k')).op).2
    have e : (dep C n (n + k') - 1) * ((qsL m).length + 3) + ((qsL m).length + 3)
        = dep C n (n + k') * ((qsL m).length + 3) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have h2 : dep C n (n + k') * ((qsL m).length + 3)
        ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Every wire of a form has a smaller rank than the form's own wire. -/
theorem gForm_rank (t : ℕ) (i : Wr w r) :
    (gForm m n C t i).wiresIn (fun k => rkW m n C k < rkW m n C i) := by
  obtain ⟨σ, v, s⟩ := i
  cases s with
  | zero =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, 0)
          = mainForm m t σ (n + k) (gAt n C (n + k)).inputs (gAt n C (n + k)).op := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      have eR : rkW m n C ((σ, n + k, 0) : Wr w r) = (dep C n (n + k) - 1) * ((qsL m).length + 3)
          + kOff (qsL m).length (gAt n C (n + k)).op + 1 := by
        show (if _ then _ else if _ then _ else _) = _
        rw [ifn _ _ (by omega), ifp _ _ hc.2]
      rw [eF, eR]
      have hin : ∀ i' ∈ (gAt n C (n + k)).inputs, i' < n + k →
          rkW m n C ((σ, i', 0) : Wr w r) ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) :=
        fun i' hi hl => rk_input_le m n C σ k i' hk (hgk ▸ hi) hl
      have hsets : ∀ T ∈ setsW σ (gAt n C (n + k)).inputs (n + k), ∀ j ∈ T,
          rkW m n C j ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) := by
        intro T hT j hj
        unfold setsW at hT
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hj
        have := (mem_effIn _ _ _).mp (mem_hsets_sub σ _ S hS k' hk')
        exact hin k' this.1 this.2
      have hmain : ∀ (op : GateOp) (ins : List ℕ), (gAt n C (n + k)).op = op →
          (gAt n C (n + k)).inputs = ins →
          (mainForm m t σ (n + k) ins op).wiresIn (fun k' => rkW m n C k'
            < (dep C n (n + k) - 1) * ((qsL m).length + 3) + kOff (qsL m).length op + 1) := by
        intro op ins hop hins
        rw [hins] at hin hsets
        have hb := (kOff_bounds (qsL m).length op).1
        cases op with
        | mod m' =>
          refine wiresIn_prodF _ _ (fun F hF => ?_)
          obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hF
          have hs'' := List.mem_range.mp hs'
          refine wiresIn_var _ _ ?_
          show (if _ then _ else _) < _
          rw [ifp _ _ ⟨hc.1, hc.2, by rw [hop]; rfl, hs''⟩]
          show _ < _ + (qsL m).length + 1
          omega
        | not =>
          cases ins with
          | nil => exact wiresIn_one _
          | cons i0 rest =>
            show Form.wiresIn (if i0 < n + k then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r))
              else Form.one) _
            by_cases hi : i0 < n + k
            · rw [ifp _ _ hi]
              refine wiresIn_sub1 _ _ (wiresIn_var _ _ ?_)
              have := hin i0 List.mem_cons_self hi
              omega
            · rw [ifn _ _ hi]
              exact wiresIn_one _
        | or =>
          refine wiresIn_orForm _ t _ (fun T hT j hj => ?_)
          have := hsets T hT j hj
          omega
        | and =>
          show Form.wiresIn (if ∀ k' ∈ ins, k' < n + k then andForm t (setsW σ ins (n + k))
            else []) _
          by_cases hall : ∀ k' ∈ ins, k' < n + k
          · rw [ifp _ _ hall]
            refine wiresIn_andForm _ t _ (fun T hT j hj => ?_)
            have := hsets T hT j hj
            omega
          · rw [ifn _ _ hall]
            exact wiresIn_nil _
        | maj => exact wiresIn_nil _
      exact hmain _ _ rfl rfl
    · have eF : gForm m n C t (σ, v, 0) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact wiresIn_nil _
  | succ s =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧
        s < (qsL m).length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, s + 1)
          = ppForm (qAt m s) (eAt m s) t (inW σ (gAt n C (n + k)).inputs (n + k)) := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      have eR : rkW m n C ((σ, n + k, s + 1) : Wr w r)
          = (dep C n (n + k) - 1) * ((qsL m).length + 3) + s + 1 := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      rw [eF, eR]
      refine wiresIn_ppForm _ _ _ _ _ (fun j hj => ?_)
      unfold inW at hj
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hj
      have hm' := List.mem_filter.mp hi'
      have := rk_input_le m n C σ k i' hk (hgk ▸ hm'.1) (of_decide_eq_true hm'.2)
      omega
    · have eF : gForm m n C t (σ, v, s + 1) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact wiresIn_nil _

/-- The congruence that the elimination asks for, with the prime of the wire's rank. -/
theorem gForm_congr (hm : m ≠ 0)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp))
    (x : List Bool) (hx : x.length = n) (t : ℕ) (i : Wr w r) (h1 : 1 ≤ rkW m n C i) :
    ((qfW m (rkW m n C i) : ℤ) ^ 2 ^ t) ∣ Form.val (gForm m n C t i) (uAll m n C x)
      - (if uAll m n C x i = true then 1 else 0) := by
  obtain ⟨σ, v, s⟩ := i
  cases s with
  | zero =>
    have hv : n ≤ v := by
      by_contra hlt
      have : rkW m n C ((σ, v, 0) : Wr w r) = 0 := by
        show (if _ then _ else _) = _
        rw [ifp _ _ (by omega)]
      omega
    have hq : qfW m (rkW m n C ((σ, v, 0) : Wr w r)) = 2 := by
      have hr : rkW m n C ((σ, v, 0) : Wr w r) = (if v < n + C.gates.length then
          (dep C n v - 1) * ((qsL m).length + 3) + kOff (qsL m).length (gAt n C v).op + 1
          else (qsL m).length + 1) := by
        show (if _ then _ else _) = _
        rw [ifn _ _ (by omega)]
      rw [hr]
      unfold qfW
      by_cases hg : v < n + C.gates.length
      · rw [ifp _ _ hg, Nat.add_sub_cancel, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by have := (kOff_bounds (qsL m).length (gAt n C v).op).2; omega)]
        rw [ifn _ _ (by have := (kOff_bounds (qsL m).length (gAt n C v).op).1; omega)]
      · rw [ifn _ _ hg, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
        rw [ifn _ _ (by omega)]
    rw [hq]
    exact_mod_cast gForm_val_main hm hops x hx σ v t hv
  | succ s =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧
        s < (qsL m).length
    · have hq : qfW m (rkW m n C ((σ, v, s + 1) : Wr w r)) = qAt m s := by
        have hr : rkW m n C ((σ, v, s + 1) : Wr w r)
            = (dep C n v - 1) * ((qsL m).length + 3) + s + 1 := by
          show (if _ then _ else _) = _
          rw [ifp _ _ hc]
        rw [hr]
        unfold qfW
        rw [Nat.add_sub_cancel, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega), ifp _ _ hc.2.2.2]
      rw [hq]
      exact gForm_val_sub x σ v s t
    · have e1 : gForm m n C t (σ, v, s + 1) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      have e3 : uAll m n C x (σ, v, s + 1) = false := by
        show (decide _ && decide _) = _
        rw [decide_eq_false hc, Bool.false_and]
      rw [e1, e3, val_nil]
      simp

end ranks

/-! # The top form over all seeds, and the majority -/

section top

open PEqualNP.CircuitLowerBounds

variable (m n : ℕ) (C : Circuit) (w r : ℕ)

/-- The number of seeds whose random circuit accepts: one monomial per seed. -/
noncomputable def topForm : Form (Wr w r) :=
  (Finset.univ : Finset (Seed w r)).toList.map (fun σ => ((1 : ℤ), [((σ, C.output, 0) : Wr w r)]))

private theorem wm__gh_jkivilin_cd1b96a8_31 : True := trivial

theorem toList_filter_len {α : Type} [DecidableEq α] (s : Finset α) (p : α → Bool) :
    (s.toList.filter p).length = (s.filter (fun a => p a = true)).card := by
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList s).filter _), List.toFinset_filter,
    Finset.toList_toFinset]

open Classical in
theorem val_topForm (x : List Bool) :
    Form.val (topForm C w r) (uAll m n C x)
      = ((Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true)).card : ℤ) := by
  unfold topForm
  have key : ∀ L : List (Seed w r),
      Form.val (L.map (fun σ => ((1 : ℤ), [((σ, C.output, 0) : Wr w r)]))) (uAll m n C x)
        = ((L.filter (fun σ => uMain C σ x C.output)).length : ℤ) := by
    intro L
    induction L with
    | nil => rfl
    | cons σ L ih =>
      rw [List.map_cons, val_cons, ih, List.filter_cons]
      have e : monTrue (uAll m n C x) [((σ, C.output, 0) : Wr w r)] = uMain C σ x C.output := by
        simp [monTrue, uAll]
      rw [e]
      cases uMain C σ x C.output <;> simp
      ring
  rw [key, toList_filter_len]

theorem topForm_norm : Form.norm (topForm C w r) = Fintype.card (Seed w r) := by
  unfold topForm
  have key : ∀ L : List (Seed w r),
      Form.norm (L.map (fun σ => ((1 : ℤ), [((σ, C.output, 0) : Wr w r)]))) = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons σ L ih =>
      rw [List.map_cons, norm_cons, ih, List.length_cons]
      simp
      ring
  rw [key, Finset.length_toList, Finset.card_univ]

theorem topForm_length : (topForm C w r).length = Fintype.card (Seed w r) := by
  unfold topForm
  rw [List.length_map, Finset.length_toList, Finset.card_univ]

theorem topForm_deg : (topForm C w r).degLe 1 := by
  intro p hp
  unfold topForm at hp
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hp
  simp

/-- With `r = 6 k` trials and `4 · size < 2^k`, the bad seeds are under a quarter. -/
theorem seven_eight (k : ℕ) : 2 ^ k * 7 ^ (6 * k) ≤ 8 ^ (6 * k) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) k

open Classical in
/-- The majority over the seeds is the circuit's value. -/
theorem majority (x : List Bool) (hx : x.length = n) (k : ℕ) (hr : r = 6 * k)
    (hk : 4 * C.gates.length < 2 ^ k) (hw : n + C.gates.length ≤ 2 ^ w) :
    C.eval x = decide (Fintype.card (Seed w r)
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_32
      < 2 * (Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true)).card) := by
  have hbad := agree_bad (w := w) (r := r) C.gates x (by rw [hx]; exact hw)
  have h78 := seven_eight k
  rw [← hr] at h78
  have hSpos : 0 < Fintype.card (Seed w r) := Fintype.card_pos
  have h7 : 0 < 7 ^ r := Nat.pow_pos (by norm_num)
  -- four times the bad seeds are fewer than all
  have hquarter : 4 * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card
      < Fintype.card (Seed w r) := by
    have h1 : 8 ^ r * (4 * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card)
        ≤ 4 * C.gates.length * (7 ^ r * Fintype.card (Seed w r)) := by
      calc 8 ^ r * (4 * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card)
          = 4 * (8 ^ r * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card) := by
            ring
        _ ≤ 4 * (C.gates.length * (7 ^ r * Fintype.card (Seed w r))) :=
            Nat.mul_le_mul_left _ hbad
        _ = 4 * C.gates.length * (7 ^ r * Fintype.card (Seed w r)) := by ring
    have h2 : 4 * C.gates.length * (7 ^ r * Fintype.card (Seed w r))
        < 2 ^ k * (7 ^ r * Fintype.card (Seed w r)) :=
      Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos h7 hSpos)
    have h3 : 2 ^ k * (7 ^ r * Fintype.card (Seed w r)) ≤ 8 ^ r * Fintype.card (Seed w r) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ h78
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3))
  -- on agreeing seeds the output is the house value
  have hgood : ∀ σ : Seed w r, agree σ C.gates x → uMain C σ x C.output = C.eval x := by
    intro σ hσ
    unfold uMain
    rw [wiresR_of_agree σ C.gates x hσ]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Seed w r))) (fun σ => agree σ C.gates x)
  rw [Finset.card_univ] at hsplit
  cases hev : C.eval x
  · symm
    apply decide_eq_false
    have hsub : (Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true))
        ⊆ (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)) := by
      intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha => ?_⟩
      have := hgood σ ha
      rw [(Finset.mem_filter.mp hσ).2, hev] at this
      cases this
    have := Finset.card_le_card hsub
    omega
  · symm
    apply decide_eq_true
    have hsub : (Finset.univ.filter (fun σ : Seed w r => agree σ C.gates x))
        ⊆ (Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true)) := by
      intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hgood σ (Finset.mem_filter.mp hσ).2, hev]
    have := Finset.card_le_card hsub
    omega

end top

/-! # One bound for all gate forms -/

section gatebounds

open PEqualNP.CircuitLowerBounds

/-- The base of the bounds. -/
def Bb (m s : ℕ) : ℕ := 5 * (2 + (s + 1) ^ (m * m))

/-- The bound for the norm and for the number of monomials of a gate form. -/
def nbW (m s ρ0 t : ℕ) : ℕ := Bb m s ^ (3 ^ t * (m + ρ0 + 1))

/-- The bound for the monomial size of a gate form. -/
def dbW (m ρ0 P t : ℕ) : ℕ := 3 ^ t * (m * (m * m) + ρ0 + P + 1)

private theorem wm__gh_jkivilin_cd1b96a8_32 : True := trivial

theorem Bb_ge (m s : ℕ) : 10 ≤ Bb m s := by unfold Bb; omega

theorem nbW_ge (m s ρ0 t : ℕ) : 2 ≤ nbW m s ρ0 t := by
  unfold nbW
  have h3 : 1 ≤ 3 ^ t * (m + ρ0 + 1) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
  calc 2 ≤ Bb m s ^ 1 := by rw [pow_one]; have := Bb_ge m s; omega
    _ ≤ Bb m s ^ (3 ^ t * (m + ρ0 + 1)) :=
      Nat.pow_le_pow_right (by have := Bb_ge m s; omega) h3

theorem dbW_ge (m ρ0 P t : ℕ) : 1 ≤ dbW m ρ0 P t := by
  unfold dbW
  exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)

theorem succ_pow_ge (a e : ℕ) (he : 1 ≤ e) : a ^ e + 1 ≤ (a + 1) ^ e :=
  Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by omega)

/-- The numbers of a prime-power form are below the common bound. -/
theorem pp_num (c K s m ρ0 t : ℕ) (hc : c ≤ 5) (hK : K ≤ s) :
    ((c * (1 + (K + 1) ^ (m * m))) ^ 3 ^ t) ^ m ≤ nbW m s ρ0 t := by
  unfold nbW
  rw [← pow_mul]
  have hb : c * (1 + (K + 1) ^ (m * m)) ≤ Bb m s := by
    unfold Bb
    have h1 : (K + 1) ^ (m * m) ≤ (s + 1) ^ (m * m) := Nat.pow_le_pow_left (by omega) _
    calc c * (1 + (K + 1) ^ (m * m)) ≤ 5 * (1 + (K + 1) ^ (m * m)) := Nat.mul_le_mul_right _ hc
      _ ≤ 5 * (2 + (s + 1) ^ (m * m)) := Nat.mul_le_mul_left _ (by omega)
  exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by have := Bb_ge m s; omega)
    (Nat.mul_le_mul_left _ (by omega)))

/-- The numbers of a random form are below the common bound. -/
theorem rand_num (c K s m ρ ρ0 t : ℕ) (hc : c ≤ 5) (hK : K ≤ s) (hm : 1 ≤ m) (hρ : ρ ≤ ρ0) :
    1 + (1 + (c * (1 + K)) ^ 3 ^ t) ^ ρ ≤ nbW m s ρ0 t := by
  unfold nbW
  have h3 : 1 ≤ 3 ^ t := Nat.pow_pos (by norm_num)
  have hs1 : s + 1 ≤ (s + 1) ^ (m * m) := Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) _
  have hb : c * (1 + K) + 1 ≤ Bb m s := by
    unfold Bb
    have : c * (1 + K) ≤ 5 * (s + 1) := Nat.mul_le_mul hc (by omega)
    omega
  have h1 : 1 + (c * (1 + K)) ^ 3 ^ t ≤ Bb m s ^ 3 ^ t := by
    have := succ_pow_ge (c * (1 + K)) (3 ^ t) h3
    exact (by omega : 1 + (c * (1 + K)) ^ 3 ^ t ≤ (c * (1 + K) + 1) ^ 3 ^ t).trans
      (Nat.pow_le_pow_left hb _)
  have hX : 2 ≤ Bb m s ^ 3 ^ t :=
    calc 2 ≤ Bb m s ^ 1 := by rw [pow_one]; have := Bb_ge m s; omega
      _ ≤ Bb m s ^ 3 ^ t := Nat.pow_le_pow_right (by have := Bb_ge m s; omega) h3
  have h2 : (1 + (c * (1 + K)) ^ 3 ^ t) ^ ρ ≤ (Bb m s ^ 3 ^ t) ^ ρ0 :=
    (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) hρ)
  have h4 : 1 + (Bb m s ^ 3 ^ t) ^ ρ0 ≤ (Bb m s ^ 3 ^ t) ^ (ρ0 + 1) := by
    rw [pow_succ]
    have hp : 1 ≤ (Bb m s ^ 3 ^ t) ^ ρ0 := Nat.pow_pos (by omega)
    nlinarith
  calc 1 + (1 + (c * (1 + K)) ^ 3 ^ t) ^ ρ ≤ 1 + (Bb m s ^ 3 ^ t) ^ ρ0 := by omega
    _ ≤ (Bb m s ^ 3 ^ t) ^ (ρ0 + 1) := h4
    _ = Bb m s ^ (3 ^ t * (ρ0 + 1)) := by rw [← pow_mul]
    _ ≤ Bb m s ^ (3 ^ t * (m + ρ0 + 1)) :=
      Nat.pow_le_pow_right (by have := Bb_ge m s; omega) (Nat.mul_le_mul_left _ (by omega))

variable {w r : ℕ}

theorem hsets_length (σ : Seed w r) (D : List ℕ) : (hsets σ D).length = (w + 2) * r := by
  unfold hsets
  rw [List.length_flatMap]
  simp

theorem hsets_len_le (σ : Seed w r) (D : List ℕ) (S : List ℕ) (hS : S ∈ hsets σ D) :
    S.length ≤ D.length := by
  unfold hsets at hS
  obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
  unfold hashSet
  exact List.length_filter_le _ _

theorem effIn_len (ins : List ℕ) (v : ℕ) : (effIn ins v).length ≤ ins.length := by
  unfold effIn
  exact ((List.dedup_sublist _).length_le).trans (List.length_filter_le _ _)

theorem nil_bounds {ι : Type} (a b c : ℕ) :
    Form.norm ([] : Form ι) ≤ a ∧ Form.degLe ([] : Form ι) b ∧ ([] : Form ι).length ≤ c :=
  ⟨Nat.zero_le _, fun p hp => by simp at hp, Nat.zero_le _⟩

theorem degLe_one {ι : Type} (E : ℕ) : (Form.one : Form ι).degLe E := by
  intro p hp
  simp [Form.one] at hp
  rw [hp]
  exact Nat.zero_le _

/-- Every gate form is within the common bound. -/
theorem gForm_bounds (m n : ℕ) (C : Circuit) (hm : m ≠ 0) (s : ℕ)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ s) (t : ℕ) (i : Wr w r) :
    Form.norm (gForm m n C t i) ≤ nbW m s ((w + 2) * r) t ∧
      (gForm m n C t i).degLe (dbW m ((w + 2) * r) (qsL m).length t) ∧
      (gForm m n C t i).length ≤ nbW m s ((w + 2) * r) t := by
  have h3 : 1 ≤ 3 ^ t := Nat.pow_pos (by norm_num)
  have hn2 := nbW_ge m s ((w + 2) * r) t
  have hd1 := dbW_ge m ((w + 2) * r) (qsL m).length t
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  obtain ⟨σ, v, sub⟩ := i
  cases sub with
  | zero =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, 0)
          = mainForm m t σ (n + k) (gAt n C (n + k)).inputs (gAt n C (n + k)).op := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      rw [eF]
      have hins : (gAt n C (n + k)).inputs.length ≤ s := by
        rw [hgk]
        exact hfan _ (List.getElem_mem hk)
      generalize (gAt n C (n + k)).inputs = ins at hins
      have hsetsK : ∀ S ∈ setsW σ ins (n + k), S.length ≤ s := by
        intro S hS
        unfold setsW at hS
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
        rw [List.length_map]
        exact ((hsets_len_le σ _ T hT).trans (effIn_len ins (n + k))).trans hins
      have hsetsL : (setsW σ ins (n + k)).length ≤ (w + 2) * r := by
        unfold setsW
        rw [List.length_map, hsets_length]
      have hrb := rand_bounds t (setsW σ ins (n + k)) s ((w + 2) * r) hsetsK hsetsL
      have hnum5 := rand_num 5 s s m ((w + 2) * r) ((w + 2) * r) t (le_refl _) (le_refl _) hm1
        (le_refl _)
      have hnum2 := rand_num 2 s s m ((w + 2) * r) ((w + 2) * r) t (by norm_num) (le_refl _) hm1
        (le_refl _)
      have hdr : (w + 2) * r * 3 ^ t ≤ dbW m ((w + 2) * r) (qsL m).length t := by
        unfold dbW
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      cases (gAt n C (n + k)).op with
      | mod m' =>
        have eM : mainForm m t σ (n + k) ins (GateOp.mod m') = prodF ((List.range (qsL m).length).map
            (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) := rfl
        rw [eM]
        have a := norm_prodF ((List.range (qsL m).length).map
          (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) 1 (fun F hF => by
            obtain ⟨s', _, rfl⟩ := List.mem_map.mp hF
            rw [norm_var])
        have b := degLe_prodF ((List.range (qsL m).length).map
          (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) 1 (fun F hF => by
            obtain ⟨s', _, rfl⟩ := List.mem_map.mp hF
            exact degLe_var _)
        have c := length_prodF ((List.range (qsL m).length).map
          (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) 1 (fun F hF => by
            obtain ⟨s', _, rfl⟩ := List.mem_map.mp hF
            simp [Form.var])
        rw [one_pow] at a c
        rw [List.length_map, List.length_range, Nat.mul_one] at b
        refine ⟨by omega, degLe_mono _ _ _ b ?_, by omega⟩
        unfold dbW
        exact (by omega : (qsL m).length ≤ m * (m * m) + (w + 2) * r + (qsL m).length + 1).trans
          (Nat.le_mul_of_pos_left _ h3)
      | not =>
        cases ins with
        | nil =>
          have eM : mainForm m t σ (n + k) [] GateOp.not = (Form.one : Form (Wr w r)) := rfl
          rw [eM]
          exact ⟨by rw [norm_one]; omega, degLe_one _, (by show 1 ≤ _; omega)⟩
        | cons i0 rest =>
          have eM : mainForm m t σ (n + k) (i0 :: rest) GateOp.not
              = (if i0 < n + k then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r))
                else Form.one) := rfl
          rw [eM]
          by_cases hi : i0 < n + k
          · rw [ifp _ _ hi]
            refine ⟨by rw [norm_sub1, norm_var]; omega,
              degLe_mono _ _ _ (degLe_sub1 _ _ (degLe_var _)) hd1, ?_⟩
            rw [length_sub1]
            show 1 + 1 ≤ _
            omega
          · rw [ifn _ _ hi]
            exact ⟨by rw [norm_one]; omega, degLe_one _, (by show 1 ≤ _; omega)⟩
      | or =>
        have eM : mainForm m t σ (n + k) ins GateOp.or = orForm t (setsW σ ins (n + k)) := rfl
        rw [eM]
        exact ⟨hrb.1.1.trans hnum5, degLe_mono _ _ _ hrb.1.2.1 hdr, hrb.1.2.2.trans hnum2⟩
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_33
      | and =>
        have eM : mainForm m t σ (n + k) ins GateOp.and
            = (if ∀ k' ∈ ins, k' < n + k then andForm t (setsW σ ins (n + k)) else []) := rfl
        rw [eM]
        by_cases hall : ∀ k' ∈ ins, k' < n + k
        · rw [ifp _ _ hall]
          exact ⟨hrb.2.1.trans hnum5, degLe_mono _ _ _ hrb.2.2.1 hdr, hrb.2.2.2.trans hnum2⟩
        · rw [ifn _ _ hall]
          exact nil_bounds _ _ _
      | maj => exact nil_bounds _ _ _
    · have eF : gForm m n C t (σ, v, 0) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact nil_bounds _ _ _
  | succ sub =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧
        sub < (qsL m).length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, sub + 1)
          = ppForm (qAt m sub) (eAt m sub) t (inW σ (gAt n C (n + k)).inputs (n + k)) := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      rw [eF]
      have hI : (inW σ (gAt n C (n + k)).inputs (n + k)).length ≤ s := by
        unfold inW
        rw [List.length_map, hgk]
        exact (List.length_filter_le _ _).trans (hfan _ (List.getElem_mem hk))
      have hqp := qAt_prime m sub hc.2.2.2
      have hqm := qAt_mem m sub hc.2.2.2
      have hqe : qAt m sub ^ eAt m sub ≤ m :=
        Nat.le_of_dvd hm1 (Nat.ordProj_dvd m (qAt m sub))
      have he : 1 ≤ eAt m sub :=
        hqp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hqm)
      obtain ⟨a, b, c⟩ := ppForm_bounds (qAt m sub) (eAt m sub) t
        (inW σ (gAt n C (n + k)).inputs (n + k)) m hqp.two_le hqe he
      refine ⟨a.trans (pp_num 5 _ s m _ t (le_refl _) hI), degLe_mono _ _ _ b ?_,
        c.trans (pp_num 2 _ s m _ t (by norm_num) hI)⟩
      unfold dbW
      calc m * (3 ^ t * (m * m)) = 3 ^ t * (m * (m * m)) := by ring
        _ ≤ 3 ^ t * (m * (m * m) + (w + 2) * r + (qsL m).length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
    · have eF : gForm m n C t (σ, v, sub + 1) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact nil_bounds _ _ _

end gatebounds

/-! # The conversion, with the measures as an iterated triple -/

section core

open PEqualNP.CircuitLowerBounds

private theorem wm__gh_jkivilin_cd1b96a8_33 : True := trivial

theorem rk_zero (m n : ℕ) (C : Circuit) {w r : ℕ} (k : Wr w r) (h : rkW m n C k = 0) :
    k.2.2 = 0 ∧ k.2.1 < n := by
  obtain ⟨σ, v, s⟩ := k
  cases s with
  | zero =>
    refine ⟨rfl, ?_⟩
    by_contra hv
    have : rkW m n C ((σ, v, 0) : Wr w r)
        = (if v < n + C.gates.length then
            (dep C n v - 1) * ((qsL m).length + 3) + kOff (qsL m).length (gAt n C v).op + 1
          else (qsL m).length + 1) := by
      show (if _ then _ else _) = _
      rw [ifn _ _ hv]
    rw [this] at h
    split at h <;> omega
  | succ s =>
    exfalso
    have : rkW m n C ((σ, v, s + 1) : Wr w r)
        = (if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length
          then (dep C n v - 1) * ((qsL m).length + 3) + s + 1 else 1) := rfl
    rw [this] at h
    split at h <;> omega

/-- The final form of the conversion with any exponents `τ`. -/
noncomputable def finG (m n : ℕ) (C : Circuit) (w r R : ℕ) (τ : ℕ → ℕ) : Form (Wr w r) :=
  elimT (rkW m n C) (fun _ t i => gForm m n C t i) τ R (topForm C w r)

/-- The conversion with any exponents `τ` and any sequence of measures `S` that dominates
the steps and stays below the moduli. -/
theorem bt_gen (m n s : ℕ) (C : Circuit) (hm : 1 ≤ m)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp))
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ s) (hsize : C.gates.length ≤ s)
    (k w r : ℕ) (hr : r = 6 * k) (hk : 4 * s < 2 ^ k) (hw : n + s ≤ 2 ^ w) (R : ℕ)
    (hR : dep C n C.output * ((qsL m).length + 3) + (qsL m).length + 1 ≤ R)
    (τ : ℕ → ℕ) (S : ℕ → ℕ × ℕ × ℕ)
    (hS0 : Fintype.card (Seed w r) ≤ (S 0).1 ∧ 1 ≤ (S 0).2.1 ∧
      Fintype.card (Seed w r) ≤ (S 0).2.2)
    (hSs : ∀ j, j < R →
      (S j).1 * nbW m s ((w + 2) * r) (τ (R - j)) ^ (S j).2.1 ≤ (S (j + 1)).1 ∧
      (S j).2.1 * dbW m ((w + 2) * r) (qsL m).length (τ (R - j)) ≤ (S (j + 1)).2.1 ∧
      (S j).2.2 * nbW m s ((w + 2) * r) (τ (R - j)) ^ (S j).2.1 ≤ (S (j + 1)).2.2)
    (hSτ : ∀ j, j < R → 2 * (S j).1 + 2 ≤ 2 ^ 2 ^ τ (R - j)) :
    Form.norm (finG m n C w r R τ) ≤ (S R).1 ∧
      (finG m n C w r R τ).degLe (S R).2.1 ∧
      (finG m n C w r R τ).length ≤ (S R).2.2 ∧
      Form.rankLe (rkW m n C) (finG m n C w r R τ) 0 ∧
      ∀ x : List Bool, x.length = n →
        C.eval x = decide ((Fintype.card (Seed w r) : ℤ)
          < 2 * decT (qfW m) τ R (Form.val (finG m n C w r R τ) (uAll m n C x))) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → ℕ → Wr w r → Form (Wr w r), G = fun _ t i => gForm m n C t i :=
    ⟨_, rfl⟩
  have hGrank : ∀ ρ t i, rkW m n C i = ρ → ∀ p ∈ G ρ t i, ∀ k' ∈ p.2, rkW m n C k' < ρ := by
    intro ρ t i hρ
    subst hρ
    rw [hGdef]
    exact gForm_rank m n C t i
  have htop : Form.rankLe (rkW m n C) (topForm C w r) R := by
    intro p hp k' hk'
    unfold topForm at hp
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hp
    have : k' = (σ, C.output, 0) := by simpa using hk'
    rw [this]
    show (if C.output < n then 0 else if C.output < n + C.gates.length then _ else _) ≤ R
    split
    · exact Nat.zero_le _
    · split
      · have hb := (kOff_bounds (qsL m).length (gAt n C C.output).op).2
        have h1 : (dep C n C.output - 1) * ((qsL m).length + 3)
            ≤ dep C n C.output * ((qsL m).length + 3) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have h2 : 1 ≤ dep C n C.output := by
          obtain ⟨k', hk'⟩ : ∃ k', C.output = n + k' := ⟨C.output - n, by omega⟩
          rw [hk']
          exact dep_gate_pos C n k' (by omega)
        have h3 : (dep C n C.output - 1) * ((qsL m).length + 3) + ((qsL m).length + 3)
            = dep C n C.output * ((qsL m).length + 3) := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        omega
      · omega
  obtain ⟨Inv, hInv⟩ : ∃ Inv : ℕ → Form (Wr w r) → Prop, Inv = fun ρ F => ρ ≤ R ∧
      Form.norm F ≤ (S (R - ρ)).1 ∧ F.degLe (S (R - ρ)).2.1 ∧
      F.length ≤ (S (R - ρ)).2.2 := ⟨_, rfl⟩
  have hstep : ∀ (ρ : ℕ) (F : Form (Wr w r)), Inv (ρ + 1) F →
      Inv ρ (stepT (rkW m n C) G (ρ + 1) (τ (ρ + 1)) F) := by
    intro ρ F hF
    rw [hInv] at hF ⊢
    obtain ⟨hρ, h1, h2, h3⟩ := hF
    have hb := stepT_boundsT (rkW m n C) G (nbW m s ((w + 2) * r))
      (dbW m ((w + 2) * r) (qsL m).length) (nbW m s ((w + 2) * r))
      (fun t => by have := nbW_ge m s ((w + 2) * r) t; omega) (fun t => dbW_ge _ _ _ t)
      (fun t => by have := nbW_ge m s ((w + 2) * r) t; omega)
      (fun ρ t i => by rw [hGdef]; exact gForm_bounds m n C hm0 s hfan t i)
      (ρ + 1) (τ (ρ + 1)) F (S (R - (ρ + 1))) h1 h2 h3
    have hs := hSs (R - (ρ + 1)) (by omega)
    have e1 : R - (R - (ρ + 1)) = ρ + 1 := by omega
    have e2 : R - (ρ + 1) + 1 = R - ρ := by omega
    rw [e1, e2] at hs
    exact ⟨by omega, hb.1.trans hs.1, degLe_mono _ _ _ hb.2.1 hs.2.1, hb.2.2.trans hs.2.2⟩
  have hτ : ∀ (ρ : ℕ) (F : Form (Wr w r)), Inv (ρ + 1) F →
      2 * Form.norm F + 2 ≤ 2 ^ 2 ^ τ (ρ + 1) := by
    intro ρ F hF
    rw [hInv] at hF
    have h := hSτ (R - (ρ + 1)) (by omega)
    have e1 : R - (R - (ρ + 1)) = ρ + 1 := by omega
    rw [e1] at h
    omega
  have hI0 : Inv R (topForm C w r) := by
    rw [hInv]
    refine ⟨le_refl R, ?_⟩
    rw [Nat.sub_self]
    exact ⟨(le_of_eq (topForm_norm C w r)).trans hS0.1,
      degLe_mono _ _ _ (topForm_deg C w r) hS0.2.1,
      (le_of_eq (topForm_length C w r)).trans hS0.2.2⟩
  have hfin : finG m n C w r R τ = elimT (rkW m n C) G (τ) R (topForm C w r) := by
    rw [hGdef]; rfl
  have hend := elimT_inv (rkW m n C) G (τ) Inv hstep R _ hI0
  rw [← hfin, hInv] at hend
  obtain ⟨_, h1, h2, h3⟩ := hend
  rw [Nat.sub_zero] at h1 h2 h3
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [hfin]
    exact elimT_rank (rkW m n C) G (τ) hGrank R _ htop
  · intro x hxl
    have hval := elimT_val (rkW m n C) (qfW m) G (τ) (uAll m n C x)
      (qfW_two_le m)
      (fun ρ t i hρ h1 => by
        subst hρ
        rw [hGdef]
        exact gForm_congr m n C hm0 hops x hxl t i h1)
      hGrank Inv hτ hstep R (topForm C w r) htop hI0
    rw [← hfin] at hval
    have hmaj := majority n C w r x hxl k hr (by omega) (by omega)
    rw [hmaj]
    show decide _ = decide _
    rw [← hval, val_topForm]
    congr 1
    apply propext
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h

end core

/-! # The numbers: from the iterated triple to `2^(L^e)` -/

section numbers

theorem three_pow_tOf (N a : ℕ) (h : N ≤ 2 ^ a) : 3 ^ tOf N ≤ 4 * (a + 2) ^ 2 := by
  have h1 : tOf N ≤ Nat.clog 2 (a + 2) := by
    unfold tOf
    apply Nat.clog_mono_right
    apply Nat.clog_le_of_le_pow
    have e : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
    have hp : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
    omega
  have hc := Nat.pow_pred_clog_lt_self (b := 2) (x := a + 2) (by omega)
  have hpos : 1 ≤ Nat.clog 2 (a + 2) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (a + 2) = 2 * 2 ^ (Nat.clog 2 (a + 2) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [Nat.pred_eq_sub_one] at hc
  have h2 : 2 ^ Nat.clog 2 (a + 2) ≤ 2 * (a + 2) := by omega
  calc 3 ^ tOf N ≤ 3 ^ Nat.clog 2 (a + 2) := Nat.pow_le_pow_right (by norm_num) h1
    _ ≤ 4 ^ Nat.clog 2 (a + 2) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ Nat.clog 2 (a + 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2 * (a + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 4 * (a + 2) ^ 2 := by ring

/-- One step on the exponent. -/
def gS (Kc X : ℕ) : ℕ := X + X * (4 * (X + 2) ^ 2) * Kc

theorem stepX (m s ρ0 P β X : ℕ) (hB : Bb m s ≤ 2 ^ β) (st : ℕ × ℕ × ℕ)
    (h1 : st.1 ≤ 2 ^ X) (h2 : st.2.1 ≤ X) (h3 : st.2.2 ≤ 2 ^ X) :
    (bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0) st).1
        ≤ 2 ^ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X ∧
      (bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0) st).2.1
        ≤ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X ∧
      (bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0) st).2.2
        ≤ 2 ^ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X := by
  have hT := three_pow_tOf st.1 X h1
  have hnb : nbW m s ρ0 (tOf st.1) ^ st.2.1
      ≤ 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := by
    unfold nbW
    calc (Bb m s ^ (3 ^ tOf st.1 * (m + ρ0 + 1))) ^ st.2.1
        ≤ ((2 ^ β) ^ (3 ^ tOf st.1 * (m + ρ0 + 1))) ^ st.2.1 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hB _) _
      _ = 2 ^ (β * (3 ^ tOf st.1 * (m + ρ0 + 1)) * st.2.1) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_34
      _ ≤ 2 ^ (β * (4 * (X + 2) ^ 2 * (m + ρ0 + 1)) * X) :=
          Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT)) h2)
      _ = 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := by congr 1; ring
  have hsplit : gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X
      = X + X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)
        + X * (4 * (X + 2) ^ 2) * (m * (m * m) + ρ0 + P + 1) := by unfold gS; ring
  have hbig : ∀ a : ℕ, a ≤ 2 ^ X → a * nbW m s ρ0 (tOf st.1) ^ st.2.1
      ≤ 2 ^ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X := by
    intro a ha
    calc a * nbW m s ρ0 (tOf st.1) ^ st.2.1
        ≤ 2 ^ X * 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := Nat.mul_le_mul ha hnb
      _ = 2 ^ (X + X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [hsplit]; exact Nat.le_add_right _ _)
  refine ⟨hbig _ h1, ?_, hbig _ h3⟩
  show st.2.1 * dbW m ρ0 P (tOf st.1) ≤ _
  unfold dbW
  calc st.2.1 * (3 ^ tOf st.1 * (m * (m * m) + ρ0 + P + 1))
      ≤ X * (4 * (X + 2) ^ 2 * (m * (m * m) + ρ0 + P + 1)) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ hT)
    _ = X * (4 * (X + 2) ^ 2) * (m * (m * m) + ρ0 + P + 1) := by ring
    _ ≤ _ := by rw [hsplit]; exact Nat.le_add_left _ _

/-! Bounds by powers of `L ≥ 2`. -/

theorem plC (L c : ℕ) (hL : 2 ≤ L) : c ≤ L ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hL c)

private theorem wm__gh_jkivilin_cd1b96a8_34 : True := trivial

theorem plA (L a b i j : ℕ) (hL : 2 ≤ L) (ha : a ≤ L ^ i) (hb : b ≤ L ^ j) :
    a + b ≤ L ^ (i + j + 1) := by
  have h1 : L ^ i ≤ L ^ (i + j) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : L ^ j ≤ L ^ (i + j) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : L ^ (i + j + 1) = L ^ (i + j) * L := pow_succ _ _
  have h4 : L ^ (i + j) * 2 ≤ L ^ (i + j) * L := Nat.mul_le_mul_left _ hL
  omega

theorem plM (L a b i j : ℕ) (ha : a ≤ L ^ i) (hb : b ≤ L ^ j) : a * b ≤ L ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem plP (L a i k : ℕ) (ha : a ≤ L ^ i) : a ^ k ≤ L ^ (i * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

/-- The exponent after one step. -/
def stepE (c1 j : ℕ) : ℕ := j + (j + (4 + (j + 2 + 1) * 2) + c1) + 1

theorem stepL (L Kc c1 X j : ℕ) (hL : 2 ≤ L) (hK : Kc ≤ L ^ c1) (hX : X ≤ L ^ j) :
    gS Kc X ≤ L ^ stepE c1 j := by
  unfold gS stepE
  exact plA L _ _ _ _ hL hX (plM L _ _ _ _ (plM L _ _ _ _ hX
    (plM L _ _ _ _ (plC L 4 hL) (plP L _ _ 2 (plA L _ _ _ _ hL hX (plC L 2 hL))))) hK)

theorem seed_card_le (w r : ℕ) : Fintype.card (Seed w r) ≤ 2 ^ (w * (w + 1) * r * (w + 2)) := by
  rw [Fintype.card_pi]
  have hj : ∀ j : Fin (w + 2), Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2)
      ≤ 2 ^ (w * (w + 1) * r) := by
    intro j
    have e : Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2) = ((2 ^ w) ^ j.val) ^ r := by
      simp [ZMod.card]
    rw [e]
    calc ((2 ^ w) ^ j.val) ^ r ≤ ((2 ^ w) ^ (w + 1)) ^ r :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.pow_pos (by norm_num))
            (by have := j.2; omega)) _
      _ = 2 ^ (w * (w + 1) * r) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
  calc ∏ j : Fin (w + 2), Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2)
      ≤ ∏ _j : Fin (w + 2), 2 ^ (w * (w + 1) * r) := Finset.prod_le_prod (fun j _ => hj j)
    _ = 2 ^ (w * (w + 1) * r * (w + 2)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem Bb_le (m s L : ℕ) (hs : s + 1 ≤ 2 ^ L) : Bb m s ≤ 2 ^ (L * (m * m) + 5) := by
  unfold Bb
  have h1 : (s + 1) ^ (m * m) ≤ 2 ^ (L * (m * m)) :=
    (Nat.pow_le_pow_left hs (m * m)).trans (le_of_eq (pow_mul 2 L (m * m)).symm)
  have h2 : 1 ≤ (s + 1) ^ (m * m) := Nat.pow_pos (Nat.succ_pos s)
  rw [pow_add]
  norm_num
  omega

end numbers

/-! # The conversion theorem -/

section final

open PEqualNP.CircuitLowerBounds

end final

/-! # The exponent sequence the machine computes -/

section xseq

open PEqualNP.CircuitLowerBounds

/-- The amplification exponent for measures at most `2^X`. -/
def tX (X : ℕ) : ℕ := Nat.clog 2 (X + 2)

theorem tX_spec (X : ℕ) : 2 * 2 ^ X + 2 ≤ 2 ^ 2 ^ tX X := by
  have h1 : X + 2 ≤ 2 ^ tX X := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ (X + 2) ≤ 2 ^ 2 ^ tX X := Nat.pow_le_pow_right (by norm_num) h1
  have e : 2 ^ (X + 2) = 4 * 2 ^ X := by rw [pow_add]; ring
  have hp : 0 < 2 ^ X := Nat.pow_pos (by norm_num)
  omega

theorem three_pow_tX (X : ℕ) : 3 ^ tX X ≤ 4 * (X + 2) ^ 2 := by
  unfold tX
  have hc := Nat.pow_pred_clog_lt_self (b := 2) (x := X + 2) (by omega)
  have hpos : 1 ≤ Nat.clog 2 (X + 2) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (X + 2) = 2 * 2 ^ (Nat.clog 2 (X + 2) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [Nat.pred_eq_sub_one] at hc
  have h2 : 2 ^ Nat.clog 2 (X + 2) ≤ 2 * (X + 2) := by omega
  calc 3 ^ Nat.clog 2 (X + 2) ≤ 4 ^ Nat.clog 2 (X + 2) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ Nat.clog 2 (X + 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2 * (X + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 4 * (X + 2) ^ 2 := by ring

/-- The exponents: `X₀`, then `gS` repeated. -/
def Xs (Kc X0 j : ℕ) : ℕ := (gS Kc)^[j] X0

/-- One step on the exponent, with the exponent `tX X` of the amplification. -/
theorem stepXT (m s ρ0 P β X : ℕ) (hB : Bb m s ≤ 2 ^ β) :
    2 ^ X * nbW m s ρ0 (tX X) ^ X
        ≤ 2 ^ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X ∧
      X * dbW m ρ0 P (tX X) ≤ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X := by
  have hT := three_pow_tX X
  have hnb : nbW m s ρ0 (tX X) ^ X
      ≤ 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := by
    unfold nbW
    calc (Bb m s ^ (3 ^ tX X * (m + ρ0 + 1))) ^ X
        ≤ ((2 ^ β) ^ (3 ^ tX X * (m + ρ0 + 1))) ^ X :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hB _) _
      _ = 2 ^ (β * (3 ^ tX X * (m + ρ0 + 1)) * X) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ 2 ^ (β * (4 * (X + 2) ^ 2 * (m + ρ0 + 1)) * X) :=
          Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT)))
      _ = 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := by congr 1; ring
  have hsplit : gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X
      = X + X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)
        + X * (4 * (X + 2) ^ 2) * (m * (m * m) + ρ0 + P + 1) := by unfold gS; ring
  refine ⟨?_, ?_⟩
  · calc 2 ^ X * nbW m s ρ0 (tX X) ^ X
        ≤ 2 ^ X * 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) :=
          Nat.mul_le_mul_left _ hnb
      _ = 2 ^ (X + X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [hsplit]; exact Nat.le_add_right _ _)
  · unfold dbW
    calc X * (3 ^ tX X * (m * (m * m) + ρ0 + P + 1))
        ≤ X * (4 * (X + 2) ^ 2 * (m * (m * m) + ρ0 + P + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT)
      _ = X * (4 * (X + 2) ^ 2) * (m * (m * m) + ρ0 + P + 1) := by ring
      _ ≤ _ := by rw [hsplit]; exact Nat.le_add_left _ _

/-- The exponents of the machine: rank `ρ` is removed with `tX` of the exponent reached. -/
def tauX (Kc X0 R ρ : ℕ) : ℕ := tX (Xs Kc X0 (R - ρ))

/-- The conversion with the machine's exponents: all measures are at most `2^(Xs R)` and the
degree at most `Xs R`. -/
theorem bt_x (m n s : ℕ) (C : Circuit) (hm : 1 ≤ m)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp))
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ s) (hsize : C.gates.length ≤ s)
    (k w r : ℕ) (hr : r = 6 * k) (hk : 4 * s < 2 ^ k) (hw : n + s ≤ 2 ^ w) (R : ℕ)
    (hR : dep C n C.output * ((qsL m).length + 3) + (qsL m).length + 1 ≤ R)
    (β X0 Kc : ℕ) (hB : Bb m s ≤ 2 ^ β)
    (hKc : Kc = (m + (w + 2) * r + 1) * β + (m * (m * m) + (w + 2) * r + (qsL m).length + 1))
    (hX0 : Fintype.card (Seed w r) ≤ 2 ^ X0) (hX1 : 1 ≤ X0) :
    Form.norm (finG m n C w r R (tauX Kc X0 R)) ≤ 2 ^ Xs Kc X0 R ∧
      (finG m n C w r R (tauX Kc X0 R)).degLe (Xs Kc X0 R) ∧
      (finG m n C w r R (tauX Kc X0 R)).length ≤ 2 ^ Xs Kc X0 R ∧
      Form.rankLe (rkW m n C) (finG m n C w r R (tauX Kc X0 R)) 0 ∧
      ∀ x : List Bool, x.length = n →
        C.eval x = decide ((Fintype.card (Seed w r) : ℤ)
          < 2 * decT (qfW m) (tauX Kc X0 R) R
              (Form.val (finG m n C w r R (tauX Kc X0 R)) (uAll m n C x))) := by
  have hstep : ∀ j, Xs Kc X0 (j + 1) = gS Kc (Xs Kc X0 j) := by
    intro j
    unfold Xs
    rw [Function.iterate_succ_apply']
  have h := bt_gen m n s C hm hops hfan hsize k w r hr hk hw R hR (tauX Kc X0 R)
    (fun j => (2 ^ Xs Kc X0 j, Xs Kc X0 j, 2 ^ Xs Kc X0 j))
    ⟨hX0, hX1, hX0⟩
    (fun j hj => by
      have e : R - (R - j) = j := by omega
      have hs := stepXT m s ((w + 2) * r) (qsL m).length β (Xs Kc X0 j) hB
      rw [← hKc, ← hstep] at hs
      unfold tauX
      rw [e]
      exact ⟨hs.1, hs.2, hs.1⟩)
    (fun j hj => by
      have e : R - (R - j) = j := by omega
      unfold tauX
      rw [e]
      exact tX_spec _)
  exact h

end xseq

section cprime

open PEqualNP.CircuitLowerBounds

/-- The house value of a gate on the wire values so far. -/
def gateV (op : GateOp) (ins : List ℕ) (W : List Bool) : Bool :=
  op.eval (ins.map fun i => W.getD i false)

def wiresV (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun W g => W ++ [gateV g.op g.inputs W]) W

theorem wiresV_eq (C : Circuit) (x : List Bool) : C.wires x = wiresV C.gates x := rfl

theorem wiresV_append (gs hs : List Gate) (W : List Bool) :
    wiresV (gs ++ hs) W = wiresV hs (wiresV gs W) := by
  unfold wiresV
  rw [List.foldl_append]

theorem wiresV_length : ∀ (gs : List Gate) (W : List Bool),
    (wiresV gs W).length = W.length + gs.length
  | [], W => rfl
  | g :: gs, W => by
    show (wiresV gs (W ++ [gateV g.op g.inputs W])).length = _
    rw [wiresV_length gs, List.length_append, List.length_singleton, List.length_cons]
    omega

/-- Where copy `a` finds wire `i` of `C`: a constant for the first `l` inputs, an input of
`C'` for the others, its own gate for a gate. -/
def mpW (N l S a i : ℕ) : ℕ :=
  if i < l then (if a.testBit i = true then N - l else N - l + 1)
  else if i < N then i - l else N - l + 2 + a * S + (i - N)

def bitsOf (l a : ℕ) : List Bool := (List.range l).map (fun i => a.testBit i)

def copyG (N l S a : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (mpW N l S a)⟩

/-- Reading a wire of `C` in copy `a`. -/
theorem read_copy (N l S a : ℕ) (hl : l ≤ N) (y Z WC : List Bool) (hy : y.length = N - l)
    (hZ : Z.length = a * S) (htake : WC.take N = bitsOf l a ++ y) (i : ℕ) :
    (y ++ [true, false] ++ Z ++ WC.drop N).getD (mpW N l S a i) false = WC.getD i false := by
  have hbl : (bitsOf l a).length = l := by simp [bitsOf]
  have hAeq : y ++ [true, false] ++ Z ++ WC.drop N
      = y ++ ([true, false] ++ (Z ++ WC.drop N)) := by simp [List.append_assoc]
  have hA1 : ∀ j, j < y.length →
      (y ++ [true, false] ++ Z ++ WC.drop N).getD j false = y.getD j false := by
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_35
    intro j hj
    rw [hAeq, List.getD_append _ _ _ _ hj]
  have hA2 : (y ++ [true, false] ++ Z ++ WC.drop N).getD y.length false = true := by
    rw [hAeq, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    rfl
  have hA2' : (y ++ [true, false] ++ Z ++ WC.drop N).getD (y.length + 1) false = false := by
    rw [hAeq, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    rfl
  have hA3 : ∀ k, (y ++ [true, false] ++ Z ++ WC.drop N).getD (y.length + 2 + Z.length + k) false
      = WC.getD (N + k) false := by
    intro k
    rw [hAeq, List.getD_append_right _ _ _ _ (by omega),
      show y.length + 2 + Z.length + k - y.length = 2 + Z.length + k by omega,
      List.getD_append_right _ _ _ _ (by simp; omega),
      show 2 + Z.length + k - ([true, false] : List Bool).length = Z.length + k by simp; omega,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hlow : ∀ j, j < N → WC.getD j false = (bitsOf l a ++ y).getD j false := by
    intro j hj
    rw [← htake, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [hj]
  have hR1 : i < l → WC.getD i false = a.testBit i := by
    intro h1
    rw [hlow i (by omega), List.getD_append _ _ _ _ (by rw [hbl]; exact h1)]
    unfold bitsOf
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    simp
  have hR2 : l ≤ i → i < N → WC.getD i false = y.getD (i - l) false := by
    intro h1 h2
    rw [hlow i h2, List.getD_append_right _ _ _ _ (by rw [hbl]; exact h1), hbl]
  unfold mpW
  by_cases h1 : i < l
  · simp only [h1, ↓reduceIte]
    rw [hR1 h1]
    cases hbit : a.testBit i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hy]
      exact hA2'
    · simp only [↓reduceIte]
      rw [← hy]
      exact hA2
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i < N
    · simp only [h2, ↓reduceIte]
      rw [hR2 (by omega) h2]
      exact hA1 _ (by omega)
    · simp only [h2, ↓reduceIte]
      have := hA3 (i - N)
      rw [hy, hZ, show N + (i - N) = i by omega] at this
      exact this

/-- One copy computes the gate values of `C` on the input completed by the bits of `a`. -/
theorem copy_sim (N l S a : ℕ) (hl : l ≤ N) (y Z : List Bool) (hy : y.length = N - l)
    (hZ : Z.length = a * S) : ∀ (gs : List Gate) (WC : List Bool), N ≤ WC.length →
    WC.take N = bitsOf l a ++ y →
    wiresV (gs.map (copyG N l S a)) (y ++ [true, false] ++ Z ++ WC.drop N)
      = y ++ [true, false] ++ Z ++ (wiresV gs WC).drop N
  | [], _, _, _ => rfl
  | g :: gs, WC, hWC, htake => by
    have hv : gateV (copyG N l S a g).op (copyG N l S a g).inputs
        (y ++ [true, false] ++ Z ++ WC.drop N) = gateV g.op g.inputs WC := by
      unfold gateV copyG
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact read_copy N l S a hl y Z WC hy hZ htake i
    show wiresV (gs.map (copyG N l S a)) (y ++ [true, false] ++ Z ++ WC.drop N
      ++ [gateV (copyG N l S a g).op (copyG N l S a g).inputs
        (y ++ [true, false] ++ Z ++ WC.drop N)]) = _
    rw [hv]
    have e : y ++ [true, false] ++ Z ++ WC.drop N ++ [gateV g.op g.inputs WC]
        = y ++ [true, false] ++ Z ++ (WC ++ [gateV g.op g.inputs WC]).drop N := by
      rw [List.drop_append_of_le_length hWC, List.append_assoc]
    rw [e]
    exact copy_sim N l S a hl y Z hy hZ gs (WC ++ [gateV g.op g.inputs WC])
      (by rw [List.length_append]; omega)
      (by rw [List.take_append_of_le_length hWC]; exact htake)

private theorem wm__gh_jkivilin_cd1b96a8_35 : True := trivial

theorem wiresV_take : ∀ (gs : List Gate) (W : List Bool), (wiresV gs W).take W.length = W
  | [], W => by simp [wiresV]
  | g :: gs, W => by
    show (wiresV gs (W ++ [gateV g.op g.inputs W])).take W.length = W
    have h := wiresV_take gs (W ++ [gateV g.op g.inputs W])
    have h2 := congrArg (List.take W.length) h
    rw [List.take_take, List.length_append, Nat.min_eq_left (Nat.le_add_right _ _),
      List.take_left] at h2
    exact h2

/-- The gate values of `C` on the input completed by the bits of `a`. -/
def blockOf (N l : ℕ) (C : Circuit) (y : List Bool) (a : ℕ) : List Bool :=
  (wiresV C.gates (bitsOf l a ++ y)).drop N

theorem bitsOf_length (l a : ℕ) : (bitsOf l a).length = l := by simp [bitsOf]

theorem blockOf_length (N l : ℕ) (C : Circuit) (y : List Bool) (a : ℕ) (hl : l ≤ N)
    (hy : y.length = N - l) : (blockOf N l C y a).length = C.gates.length := by
  unfold blockOf
  rw [List.length_drop, wiresV_length, List.length_append, bitsOf_length, hy]
  omega

/-- The circuit `C'`. -/
def orCopies (N l : ℕ) (C : Circuit) : Circuit :=
  ⟨[⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]
      ++ (List.range (2 ^ l)).flatMap (fun a => C.gates.map (copyG N l C.gates.length a))
      ++ [⟨GateOp.or, (List.range (2 ^ l)).map (fun a => mpW N l C.gates.length a C.output)⟩],
    N - l + 2 + 2 ^ l * C.gates.length⟩

/-- The wires after the constants and the first `A` copies. -/
theorem copies_wires (N l : ℕ) (C : Circuit) (hl : l ≤ N) (y : List Bool)
    (hy : y.length = N - l) : ∀ A : ℕ,
    wiresV ((List.range A).flatMap (fun a => C.gates.map (copyG N l C.gates.length a)))
        (y ++ [true, false])
      = y ++ [true, false] ++ (List.range A).flatMap (blockOf N l C y) ∧
    ((List.range A).flatMap (blockOf N l C y)).length = A * C.gates.length
  | 0 => by simp [wiresV]
  | A + 1 => by
    obtain ⟨ih1, ih2⟩ := copies_wires N l C hl y hy A
    have hlen : (bitsOf l A ++ y).length = N := by
      rw [List.length_append, bitsOf_length, hy]; omega
    have hsim := copy_sim N l C.gates.length A hl y
      ((List.range A).flatMap (blockOf N l C y)) hy ih2 C.gates (bitsOf l A ++ y)
      (by rw [hlen]) (by rw [← hlen, List.take_length])
    rw [← hlen, List.drop_length, List.append_nil, hlen] at hsim
    constructor
    · rw [List.range_succ, List.flatMap_append, wiresV_append, ih1, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hsim, List.append_assoc]
      rfl
    · rw [List.range_succ, List.flatMap_append, List.length_append, ih2]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [blockOf_length N l C y A hl hy, Nat.succ_mul]

theorem flatMap_split {α : Type} (f : ℕ → List α) : ∀ (n a : ℕ), a < n →
    ∃ rest, (List.range n).flatMap f = (List.range a).flatMap f ++ f a ++ rest
  | 0, _, h => by omega
  | n + 1, a, h => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · obtain ⟨rest, hr⟩ := flatMap_split f n a hlt
      exact ⟨rest ++ f n, by rw [hr, List.append_assoc]⟩
    · exact ⟨[], by rw [List.append_nil]⟩

/-- `C'` is true exactly when some restriction of `C` is. -/
theorem orCopies_eval (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hout : C.output < N + C.gates.length) (y : List Bool) (hy : y.length = N - l) :
    (orCopies N l C).eval y = (List.range (2 ^ l)).any (fun a => C.eval (bitsOf l a ++ y)) := by
  obtain ⟨hw, hwl⟩ := copies_wires N l C hl y hy (2 ^ l)
  have hconst : wiresV [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩] y = y ++ [true, false] := by
    simp [wiresV, gateV, GateOp.eval]
  -- reading the output of copy `a` in the full list
  have hread : ∀ a, a < 2 ^ l →
      (y ++ [true, false] ++ (List.range (2 ^ l)).flatMap (blockOf N l C y)).getD
        (mpW N l C.gates.length a C.output) false = C.eval (bitsOf l a ++ y) := by
    intro a ha
    obtain ⟨rest, hr⟩ := flatMap_split (blockOf N l C y) (2 ^ l) a ha
    have hZ := (copies_wires N l C hl y hy a).2
    have hlen : (bitsOf l a ++ y).length = N := by
      rw [List.length_append, bitsOf_length, hy]; omega
    have hb := blockOf_length N l C y a hl hy
    have hrc := read_copy N l C.gates.length a hl y ((List.range a).flatMap (blockOf N l C y))
      (wiresV C.gates (bitsOf l a ++ y)) hy hZ
      (by rw [← hlen]; exact wiresV_take _ _) C.output
    have hidx : mpW N l C.gates.length a C.output
        < (y ++ [true, false] ++ (List.range a).flatMap (blockOf N l C y)
          ++ blockOf N l C y a).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, hy, hZ, hb]
      unfold mpW
      split
      · split <;> omega
      · split <;> omega
    rw [hr, show y ++ [true, false] ++ ((List.range a).flatMap (blockOf N l C y)
        ++ blockOf N l C y a ++ rest)
        = (y ++ [true, false] ++ (List.range a).flatMap (blockOf N l C y)
          ++ blockOf N l C y a) ++ rest by simp [List.append_assoc],
      List.getD_append _ _ _ _ hidx]
    exact hrc
  show ((orCopies N l C).wires y).getD (N - l + 2 + 2 ^ l * C.gates.length) false = _
  rw [wiresV_eq]
  show (wiresV ([⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]
      ++ (List.range (2 ^ l)).flatMap (fun a => C.gates.map (copyG N l C.gates.length a))
      ++ [⟨GateOp.or, (List.range (2 ^ l)).map (fun a => mpW N l C.gates.length a C.output)⟩])
      y).getD _ false = _
  rw [wiresV_append, wiresV_append, hconst, hw]
  show ((y ++ [true, false] ++ (List.range (2 ^ l)).flatMap (blockOf N l C y))
    ++ [gateV GateOp.or ((List.range (2 ^ l)).map (fun a => mpW N l C.gates.length a C.output))
      (y ++ [true, false] ++ (List.range (2 ^ l)).flatMap (blockOf N l C y))]).getD _ false = _
  rw [List.getD_append_right _ _ _ _ (by
    simp only [List.length_append, List.length_cons, List.length_nil, hy, hwl]; omega)]
  have e : N - l + 2 + 2 ^ l * C.gates.length
      - (y ++ [true, false] ++ (List.range (2 ^ l)).flatMap (blockOf N l C y)).length = 0 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hy, hwl]; omega
  rw [e]
  show gateV GateOp.or _ _ = _
  unfold gateV
  show ((List.map _ ((List.range (2 ^ l)).map _))).any id = _
  rw [List.map_map, List.any_map]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    rw [← hread a (List.mem_range.mp ha)]
    exact h
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    show (y ++ [true, false] ++ (List.range (2 ^ l)).flatMap (blockOf N l C y)).getD
      (mpW N l C.gates.length a C.output) false = true
    rw [hread a (List.mem_range.mp ha)]
    exact h

/-! ## Unsatisfiability is preserved -/

/-- A bit list as a number, lowest bit first. -/
def numB : List Bool → ℕ
  | [] => 0
  | b :: t => (if b = true then 1 else 0) + 2 * numB t

theorem numB_lt : ∀ w : List Bool, numB w < 2 ^ w.length
  | [] => by simp [numB]
  | b :: t => by
    have := numB_lt t
    rw [numB, List.length_cons, pow_succ]
    split <;> omega

theorem numB_testBit : ∀ (w : List Bool) (i : ℕ), (numB w).testBit i = w.getD i false
  | [], i => by simp [numB]
  | b :: t, 0 => by
    rw [numB, Nat.testBit_zero]
    cases b <;> simp
  | b :: t, i + 1 => by
    rw [numB, Nat.testBit_succ, List.getD_cons_succ, ← numB_testBit t i]
    congr 1
    cases b <;> simp
    omega

theorem bitsOf_numB (w : List Bool) : bitsOf w.length (numB w) = w := by
  unfold bitsOf
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, numB_testBit, List.getD_eq_getElem _ _ h2]

/-- `C` is unsatisfiable on `N` inputs exactly when `C'` is on `N - l` inputs. -/
theorem orCopies_unsat (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hout : C.output < N + C.gates.length) :
    (∀ z : List Bool, z.length = N → C.eval z = false) ↔
      ∀ y : List Bool, y.length = N - l → (orCopies N l C).eval y = false := by
  constructor
  · intro h y hy
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_36
    rw [orCopies_eval N l C hl hout y hy, List.any_eq_false]
    intro a _
    rw [h _ (by rw [List.length_append, bitsOf_length, hy]; omega)]
    simp
  · intro h z hz
    have hy : (z.drop l).length = N - l := by rw [List.length_drop, hz]
    have h1 := h (z.drop l) hy
    rw [orCopies_eval N l C hl hout _ hy, List.any_eq_false] at h1
    have hlen : (z.take l).length = l := by rw [List.length_take, hz]; omega
    have h2 := h1 (numB (z.take l)) (List.mem_range.mpr (by
      have := numB_lt (z.take l)
      rwa [hlen] at this))
    have e : bitsOf l (numB (z.take l)) = z.take l := by
      have := bitsOf_numB (z.take l)
      rwa [hlen] at this
    rw [e, List.take_append_drop] at h2
    simpa using h2

/-! ## The promise for `C'`: kinds, fan-in, size -/

theorem orCopies_size (N l : ℕ) (C : Circuit) :
    (orCopies N l C).gates.length = 2 ^ l * C.gates.length + 3 := by
  have h : ∀ A : ℕ, ((List.range A).flatMap
      (fun a => C.gates.map (copyG N l C.gates.length a))).length = A * C.gates.length := by
    intro A
    induction A with
    | zero => simp
    | succ A ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [Nat.succ_mul]
  show ([(⟨GateOp.and, []⟩ : Gate), ⟨GateOp.or, []⟩]
      ++ (List.range (2 ^ l)).flatMap (fun a => C.gates.map (copyG N l C.gates.length a))
      ++ [(⟨GateOp.or, (List.range (2 ^ l)).map
        (fun a => mpW N l C.gates.length a C.output)⟩ : Gate)]).length = _
  rw [List.length_append, List.length_append, h]
  simp
  omega

/-- Every gate of `C'` is a constant, a copy of a gate of `C`, or the top OR. -/
theorem orCopies_mem (N l : ℕ) (C : Circuit) (g : Gate) (hg : g ∈ (orCopies N l C).gates) :
    g = ⟨GateOp.and, []⟩ ∨ g = ⟨GateOp.or, []⟩ ∨
      (∃ a, ∃ g0 ∈ C.gates, g = copyG N l C.gates.length a g0) ∨
      g = ⟨GateOp.or, (List.range (2 ^ l)).map (fun a => mpW N l C.gates.length a C.output)⟩ := by
  have hg' : g ∈ [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]
      ++ (List.range (2 ^ l)).flatMap (fun a => C.gates.map (copyG N l C.gates.length a))
      ++ [⟨GateOp.or, (List.range (2 ^ l)).map
        (fun a => mpW N l C.gates.length a C.output)⟩] := hg
  rcases List.mem_append.mp hg' with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp ha
      exact Or.inr (Or.inr (Or.inl ⟨a, g0, hg0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (by simpa using h)))

/-- The gate kinds and the fan-in of `C'`. -/
theorem orCopies_promise (N l m s : ℕ) (C : Circuit)
    (hC : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ s) :
    ∀ g ∈ (orCopies N l C).gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
        g.inputs.length ≤ max s (2 ^ l) := by
  intro g hg
  rcases orCopies_mem N l C g hg with rfl | rfl | ⟨a, g0, hg0, rfl⟩ | rfl
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · refine ⟨(hC g0 hg0).1, ?_⟩
    show (g0.inputs.map _).length ≤ _
    rw [List.length_map]
    exact (hC g0 hg0).2.trans (le_max_left _ _)
  · refine ⟨by simp, ?_⟩
    show ((List.range (2 ^ l)).map _).length ≤ _
    rw [List.length_map, List.length_range]
    exact le_max_right _ _

end cprime

/-! # The depth of `C'` -/

section cpdepth

open PEqualNP.CircuitLowerBounds

private theorem wm__gh_jkivilin_cd1b96a8_36 : True := trivial

theorem foldr_max_le (l : List ℕ) (b : ℕ) (h : ∀ a ∈ l, a ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- A potential that grows along the gates bounds the depths. -/
theorem dep_le (C : Circuit) (n : ℕ) (h : ℕ → ℕ)
    (hh : ∀ k (hk : k < C.gates.length), ∀ i ∈ C.gates[k].inputs, i < n + k →
      h i + 1 ≤ h (n + k))
    (hpos : ∀ k, k < C.gates.length → 1 ≤ h (n + k)) :
    ∀ v, v < n + C.gates.length → dep C n v ≤ h v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hlt : v < n
    · rw [dep_input C n v hlt]
      exact Nat.zero_le _
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hget := snoc_get (fun g D => depF g D) 0 C.gates (List.replicate n 0) k hk
      rw [List.length_replicate] at hget
      have e : dep C n (n + k) = depF C.gates[k]
          (snocAt (fun g D => depF g D) C.gates (List.replicate n 0) k) := hget
      rw [e]
      show (List.map (fun i => (snocAt (fun g D => depF g D) C.gates
        (List.replicate n 0) k).getD i 0) C.gates[k].inputs).foldr max 0 + 1 ≤ h (n + k)
      have hp := hpos k hk
      have hmax : (List.map (fun i => (snocAt (fun g D => depF g D) C.gates
          (List.replicate n 0) k).getD i 0) C.gates[k].inputs).foldr max 0 ≤ h (n + k) - 1 := by
        apply foldr_max_le
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        by_cases hik : i < n + k
        · have h2 := snoc_early (fun g D => depF g D) 0 C.gates (List.replicate n 0) k i hk.le
            (by rw [List.length_replicate]; exact hik)
          have h3 : dep C n i = (snocAt (fun g D => depF g D) C.gates
              (List.replicate n 0) k).getD i 0 := h2
          rw [← h3]
          have h4 := ih i (by omega) (by omega)
          have h5 := hh k hk i hi hik
          omega
        · rw [List.getD_eq_default _ _ (by
            rw [snocAt_length _ _ _ _ hk.le, List.length_replicate]; omega)]
          exact Nat.zero_le _
      omega

theorem flat_len {α : Type} (f : ℕ → List α) (S : ℕ) (hS : ∀ a, (f a).length = S) :
    ∀ A : ℕ, ((List.range A).flatMap f).length = A * S
  | 0 => by simp
  | A + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flat_len f S hS A]
    simp [hS, Nat.succ_mul]

theorem flat_get {α : Type} (f : ℕ → List α) (S : ℕ) (hS : ∀ a, (f a).length = S)
    (A a j : ℕ) (ha : a < A) (hj : j < S) :
    ((List.range A).flatMap f)[a * S + j]? = (f a)[j]? := by
  obtain ⟨rest, hr⟩ := flatMap_split f A a ha
  rw [hr, List.append_assoc, List.getElem?_append_right (by rw [flat_len f S hS a]; omega),
    flat_len f S hS a, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [hS]; exact hj)]

theorem idx_lt (a A j S : ℕ) (ha : a < A) (hj : j < S) : a * S + j < A * S :=
  calc a * S + j < a * S + S := by omega
    _ = (a + 1) * S := by ring
    _ ≤ A * S := Nat.mul_le_mul_right _ ha

theorem mod_idx (a j S : ℕ) (hj : j < S) : (a * S + j) % S = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The potential on the wires of `C'`. -/
def hPot (N l : ℕ) (C : Circuit) (v : ℕ) : ℕ :=
  if v < N - l then 0
  else if v < N - l + 2 then 1
  else if v < N - l + 2 + 2 ^ l * C.gates.length then
    dep C N (N + (v - (N - l) - 2) % C.gates.length) + 1
  else dep C N C.output + 2

theorem hPot_copy (N l : ℕ) (C : Circuit) (a j : ℕ) (ha : a < 2 ^ l) (hj : j < C.gates.length) :
    hPot N l C (N - l + 2 + a * C.gates.length + j) = dep C N (N + j) + 1 := by
  have hi := idx_lt a (2 ^ l) j C.gates.length ha hj
  unfold hPot
  rw [ifn _ _ (by omega), ifn _ _ (by omega), ifp _ _ (by omega),
    show N - l + 2 + a * C.gates.length + j - (N - l) - 2 = a * C.gates.length + j by omega,
    mod_idx a j _ hj]

/-- The value of the potential at the place where copy `a` finds wire `i` of `C`. -/
theorem hPot_mp (N l : ℕ) (C : Circuit) (hl : l ≤ N) (a i : ℕ) (ha : a < 2 ^ l)
    (hi : i < N + C.gates.length) :
    hPot N l C (mpW N l C.gates.length a i) ≤ dep C N i + 1 := by
  unfold mpW
  by_cases h1 : i < l
  · rw [ifp _ _ h1]
    unfold hPot
    split
    · rw [ifn _ _ (by omega), ifp _ _ (by omega)]
      omega
    · rw [ifn _ _ (by omega), ifp _ _ (by omega)]
      omega
  · rw [ifn _ _ h1]
    by_cases h2 : i < N
    · rw [ifp _ _ h2]
      unfold hPot
      rw [ifp _ _ (by omega)]
      omega
    · rw [ifn _ _ h2, hPot_copy N l C a (i - N) ha (by omega),
        show N + (i - N) = i by omega]

theorem orCopies_get0 (N l : ℕ) (C : Circuit) :
    (orCopies N l C).gates[0]? = some ⟨GateOp.and, []⟩ := rfl

theorem orCopies_get1 (N l : ℕ) (C : Circuit) :
    (orCopies N l C).gates[1]? = some ⟨GateOp.or, []⟩ := rfl

theorem orCopies_getCopy (N l : ℕ) (C : Circuit) (a j : ℕ) (ha : a < 2 ^ l)
    (hj : j < C.gates.length) :
    (orCopies N l C).gates[2 + (a * C.gates.length + j)]?
      = some (copyG N l C.gates.length a C.gates[j]) := by
  have hS : ∀ a', (C.gates.map (copyG N l C.gates.length a')).length = C.gates.length :=
    fun a' => List.length_map _
  have hi := idx_lt a (2 ^ l) j C.gates.length ha hj
  show ([(⟨GateOp.and, []⟩ : Gate), ⟨GateOp.or, []⟩]
      ++ (List.range (2 ^ l)).flatMap (fun a => C.gates.map (copyG N l C.gates.length a))
      ++ [(⟨GateOp.or, (List.range (2 ^ l)).map
        (fun a => mpW N l C.gates.length a C.output)⟩ : Gate)])[2 + (a * C.gates.length + j)]? = _
  rw [List.append_assoc, List.getElem?_append_right (by simp), 
    show 2 + (a * C.gates.length + j) - ([(⟨GateOp.and, []⟩ : Gate), ⟨GateOp.or, []⟩]).length
      = a * C.gates.length + j by simp,
    List.getElem?_append_left (by rw [flat_len _ _ hS]; exact hi),
    flat_get _ _ hS _ a j ha hj, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem orCopies_getLast (N l : ℕ) (C : Circuit) :
    (orCopies N l C).gates[2 + 2 ^ l * C.gates.length]?
      = some ⟨GateOp.or, (List.range (2 ^ l)).map (fun a => mpW N l C.gates.length a C.output)⟩ := by
  have hS : ∀ a', (C.gates.map (copyG N l C.gates.length a')).length = C.gates.length :=
    fun a' => List.length_map _
  show ([(⟨GateOp.and, []⟩ : Gate), ⟨GateOp.or, []⟩]
      ++ (List.range (2 ^ l)).flatMap (fun a => C.gates.map (copyG N l C.gates.length a))
      ++ [(⟨GateOp.or, (List.range (2 ^ l)).map
        (fun a => mpW N l C.gates.length a C.output)⟩ : Gate)])[2 + 2 ^ l * C.gates.length]? = _
  rw [List.append_assoc, List.getElem?_append_right (by simp),
    show 2 + 2 ^ l * C.gates.length - ([(⟨GateOp.and, []⟩ : Gate), ⟨GateOp.or, []⟩]).length
      = 2 ^ l * C.gates.length by simp,
    List.getElem?_append_right (by rw [flat_len _ _ hS]), flat_len _ _ hS, Nat.sub_self]
  rfl

/-- The output depth of `C'` is at most two more than that of `C`. -/
theorem orCopies_depth (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hins : ∀ g ∈ C.gates, ∀ u ∈ g.inputs, u < N + C.gates.length)
    (hout : C.output < N + C.gates.length) :
    (orCopies N l C).depth (N - l) ≤ C.depth N + 2 := by
  have hsize := orCopies_size N l C
  have key := dep_le (orCopies N l C) (N - l) (hPot N l C)
    (fun k hk i hi hik => by
      rw [hsize] at hk
      have hgk := List.getElem?_eq_getElem (l := (orCopies N l C).gates) (by rw [hsize]; exact hk)
      by_cases h0 : k = 0
      · subst h0
        rw [orCopies_get0] at hgk
        rw [← Option.some.inj hgk] at hi
        simp at hi
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_37
      by_cases h1 : k = 1
      · subst h1
        rw [orCopies_get1] at hgk
        rw [← Option.some.inj hgk] at hi
        simp at hi
      by_cases h2 : k < 2 + 2 ^ l * C.gates.length
      · have hSpos : 0 < C.gates.length := by
          rcases Nat.eq_zero_or_pos C.gates.length with h | h
          · rw [h] at h2; omega
          · exact h
        obtain ⟨a, j, hj, rfl⟩ : ∃ a j, j < C.gates.length ∧ k = 2 + (a * C.gates.length + j) :=
          ⟨(k - 2) / C.gates.length, (k - 2) % C.gates.length, Nat.mod_lt _ hSpos, by
            have := Nat.div_add_mod' (k - 2) C.gates.length
            omega⟩
        have ha : a < 2 ^ l := by
          by_contra hc
          have : 2 ^ l * C.gates.length ≤ a * C.gates.length :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        rw [orCopies_getCopy N l C a j ha hj] at hgk
        rw [← Option.some.inj hgk] at hi
        obtain ⟨i0, hi0, rfl⟩ := List.mem_map.mp hi
        rw [show N - l + (2 + (a * C.gates.length + j)) = N - l + 2 + a * C.gates.length + j by omega,
          hPot_copy N l C a j ha hj]
        have hi0v := hins _ (List.getElem_mem hj) i0 hi0
        -- the three places of an input
        unfold mpW at hik ⊢
        by_cases c1 : i0 < l
        · rw [ifp _ _ c1] at hik ⊢
          have hp := dep_gate_pos C N j hj
          unfold hPot
          split
          · rw [ifn _ _ (by omega), ifp _ _ (by omega)]; omega
          · rw [ifn _ _ (by omega), ifp _ _ (by omega)]; omega
        · rw [ifn _ _ c1] at hik ⊢
          by_cases c2 : i0 < N
          · rw [ifp _ _ c2] at hik ⊢
            unfold hPot
            rw [ifp _ _ (by omega)]
            omega
          · rw [ifn _ _ c2] at hik ⊢
            rw [hPot_copy N l C a (i0 - N) ha (by omega), show N + (i0 - N) = i0 by omega]
            have := dep_lt C N j i0 hj hi0 (by omega)
            omega
      · have hk' : k = 2 + 2 ^ l * C.gates.length := by omega
        subst hk'
        rw [orCopies_getLast] at hgk
        rw [← Option.some.inj hgk] at hi
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        have hm := hPot_mp N l C hl a C.output (List.mem_range.mp ha) hout
        have hv : hPot N l C (N - l + (2 + 2 ^ l * C.gates.length)) = dep C N C.output + 2 := by
          unfold hPot
          rw [ifn _ _ (by omega), ifn _ _ (by omega), ifn _ _ (by omega)]
        rw [hv]
        omega)
    (fun k hk => by
      rw [hsize] at hk
      by_cases h2 : k < 2
      · unfold hPot
        rw [ifn _ _ (by omega), ifp _ _ (by omega)]
      · by_cases h3 : k < 2 + 2 ^ l * C.gates.length
        · unfold hPot
          rw [ifn _ _ (by omega), ifn _ _ (by omega), ifp _ _ (by omega)]
          omega
        · unfold hPot
          rw [ifn _ _ (by omega), ifn _ _ (by omega), ifn _ _ (by omega)]
          omega)
    (N - l + 2 + 2 ^ l * C.gates.length) (by rw [hsize]; omega)
  have hv : hPot N l C (N - l + 2 + 2 ^ l * C.gates.length) = dep C N C.output + 2 := by
    unfold hPot
    rw [ifn _ _ (by omega), ifn _ _ (by omega), ifn _ _ (by omega)]
  rw [hv] at key
  exact key

end cpdepth

/-! # The Yates rounds on bit words and on integers

The record's machine `1c2f31e4923a` works on words of `B` bits with addition modulo `2^B`;
the record's `69ce6c98ef77` describes the same rounds on integers. Here: the two agree
modulo `2^B`, entry by entry. -/

section yates

/-- One pair-and-add pass, for any entries. -/
def gPairAdd {α : Type} (d : α) (op : α → α → α) (xs : List α) : List α :=
  (List.range (xs.length / 2)).flatMap
    (fun q => [xs.getD (2 * q) d, op (xs.getD (2 * q) d) (xs.getD (2 * q + 1) d)])

private theorem wm__gh_jkivilin_cd1b96a8_37 : True := trivial

def gUnshuffle {α : Type} (d : α) (xs : List α) : List α :=
  (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q) d)
    ++ (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q + 1) d)

def gStep {α : Type} (d : α) (op : α → α → α) (xs : List α) : List α :=
  gUnshuffle d (gPairAdd d op xs)

variable {α : Type} (d : α) (op : α → α → α)

theorem gPairAdd_length (xs : List α) : (gPairAdd d op xs).length = xs.length / 2 * 2 := by
  unfold gPairAdd
  exact flat_len _ 2 (fun _ => rfl) _

theorem gPairAdd_get (xs : List α) (q : ℕ) (hq : q < xs.length / 2) :
    (gPairAdd d op xs).getD (2 * q) d = xs.getD (2 * q) d ∧
      (gPairAdd d op xs).getD (2 * q + 1) d
        = op (xs.getD (2 * q) d) (xs.getD (2 * q + 1) d) := by
  have h0 := flat_get (fun q => [xs.getD (2 * q) d, op (xs.getD (2 * q) d) (xs.getD (2 * q + 1) d)])
    2 (fun _ => rfl) (xs.length / 2) q 0 hq (by norm_num)
  have h1 := flat_get (fun q => [xs.getD (2 * q) d, op (xs.getD (2 * q) d) (xs.getD (2 * q + 1) d)])
    2 (fun _ => rfl) (xs.length / 2) q 1 hq (by norm_num)
  rw [show q * 2 + 0 = 2 * q by omega] at h0
  rw [show q * 2 + 1 = 2 * q + 1 by omega] at h1
  unfold gPairAdd
  constructor
  · rw [List.getD_eq_getElem?_getD, h0]
    rfl
  · rw [List.getD_eq_getElem?_getD, h1]
    rfl

theorem range_map_getD {β : Type} (f : ℕ → β) (n i : ℕ) (e : β) (hi : i < n) :
    ((List.range n).map f).getD i e = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem gStep_length (xs : List α) : (gStep d op xs).length = xs.length / 2 * 2 := by
  unfold gStep gUnshuffle
  rw [List.length_append, List.length_map, List.length_map, List.length_range, gPairAdd_length,
    Nat.mul_div_cancel _ (by norm_num)]
  omega

theorem gStep_get (xs : List α) (i : ℕ) :
    (i < xs.length / 2 → (gStep d op xs).getD i d = xs.getD (2 * i) d) ∧
      (xs.length / 2 ≤ i → i < xs.length / 2 * 2 → (gStep d op xs).getD i d
        = op (xs.getD (2 * (i - xs.length / 2)) d) (xs.getD (2 * (i - xs.length / 2) + 1) d)) := by
  have hh : (gPairAdd d op xs).length / 2 = xs.length / 2 := by
    rw [gPairAdd_length, Nat.mul_div_cancel _ (by norm_num)]
  unfold gStep gUnshuffle
  rw [hh]
  constructor
  · intro hi
    rw [List.getD_append _ _ _ _ (by simpa using hi), range_map_getD _ _ _ _ hi]
    exact (gPairAdd_get d op xs i hi).1
  · intro h1 h2
    rw [List.getD_append_right _ _ _ _ (by simpa using h1)]
    simp only [List.length_map, List.length_range]
    rw [range_map_getD _ _ _ _ (by omega)]
    exact (gPairAdd_get d op xs (i - xs.length / 2) (by omega)).2

/-! ## Addition of bit words -/

/-- The record's addition of two bit words (lowest bit first, the carry out dropped). -/
def addBits (xs ys : List Bool) : List Bool :=
  ((xs.zip ys).foldl (fun (st : List Bool × Bool) p =>
    (st.1 ++ [(p.1 != p.2) != st.2], (p.1 && p.2) || (st.2 && (p.1 != p.2)))) ([], false)).1

theorem ripple : ∀ (x y acc : List Bool) (c : Bool), x.length = y.length →
    ∃ (s : List Bool) (c' : Bool),
      (x.zip y).foldl (fun (st : List Bool × Bool) p =>
        (st.1 ++ [(p.1 != p.2) != st.2], (p.1 && p.2) || (st.2 && (p.1 != p.2)))) (acc, c)
        = (acc ++ s, c') ∧ s.length = x.length ∧
      numB s + 2 ^ x.length * (if c' = true then 1 else 0)
        = numB x + numB y + (if c = true then 1 else 0)
  | [], [], acc, c, _ => ⟨[], c, by simp, rfl, by simp [numB]⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: x, b :: y, acc, c, h => by
    have hl : x.length = y.length := by simpa using h
    obtain ⟨s, c', h1, h2, h3⟩ := ripple x y (acc ++ [(a != b) != c])
      ((a && b) || (c && (a != b))) hl
    refine ⟨((a != b) != c) :: s, c', ?_, by simp [h2], ?_⟩
    · rw [List.zip_cons_cons, List.foldl_cons, h1, List.append_assoc]
      rfl
    · rw [numB, numB, numB, List.length_cons, pow_succ]
      have hadd : (if ((a != b) != c) = true then 1 else 0)
          + 2 * (if ((a && b) || (c && (a != b))) = true then 1 else 0)
          = (if a = true then 1 else 0) + (if b = true then 1 else 0)
            + (if c = true then 1 else 0) := by
        cases a <;> cases b <;> cases c <;> rfl
      generalize 2 ^ x.length = P at h3 ⊢
      generalize (if c' = true then 1 else 0) = k at h3 ⊢
      have : P * 2 * k = 2 * (P * k) := by ring
      omega

theorem addBits_spec (x y : List Bool) (h : x.length = y.length) :
    (addBits x y).length = x.length ∧
      numB (addBits x y) = (numB x + numB y) % 2 ^ x.length := by
  obtain ⟨s, c', h1, h2, h3⟩ := ripple x y [] false h
  have e : addBits x y = s := by
    unfold addBits
    rw [h1]
    rfl
  rw [e]
  refine ⟨h2, ?_⟩
  have hlt := numB_lt s
  rw [h2] at hlt
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
  rw [← h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## The bit rounds follow the integer rounds modulo `2^B` -/

/-- The record's round on bit words. -/
def bStep (xs : List (List Bool)) : List (List Bool) := gStep ([] : List Bool) addBits xs

/-- The record's round on integers. -/
def zStep (xs : List ℤ) : List ℤ := gStep (0 : ℤ) (· + ·) xs

/-- Words of `B` bits whose numbers are the integers modulo `2^B`. -/
def RelB (B : ℕ) (ws : List (List Bool)) (zs : List ℤ) : Prop :=
  ws.length = zs.length ∧ (∀ w ∈ ws, w.length = B) ∧
    ∀ i, i < ws.length → ((numB (ws.getD i []) : ℕ) : ℤ) ≡ zs.getD i 0 [ZMOD ((2 : ℤ) ^ B)]

theorem getD_mem {β : Type} (l : List β) (i : ℕ) (e : β) (hi : i < l.length) : l.getD i e ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem rel_step (B : ℕ) (ws : List (List Bool)) (zs : List ℤ) (h : RelB B ws zs) :
    RelB B (bStep ws) (zStep zs) := by
  obtain ⟨hl, hB, hc⟩ := h
  have hlen : (bStep ws).length = ws.length / 2 * 2 := gStep_length _ _ ws
  have hlenz : (zStep zs).length = zs.length / 2 * 2 := gStep_length _ _ zs
  have hentry : ∀ i, i < ws.length / 2 * 2 →
      ((bStep ws).getD i []).length = B ∧
      ((numB ((bStep ws).getD i []) : ℕ) : ℤ) ≡ (zStep zs).getD i 0 [ZMOD ((2 : ℤ) ^ B)] := by
    intro i hi
    have gb := gStep_get ([] : List Bool) addBits ws i
    have gz := gStep_get (0 : ℤ) (· + ·) zs i
    by_cases h1 : i < ws.length / 2
    · have e1 : (bStep ws).getD i [] = ws.getD (2 * i) [] := gb.1 h1
      have e2 : (zStep zs).getD i 0 = zs.getD (2 * i) 0 := gz.1 (by rw [← hl]; exact h1)
      rw [e1, e2]
      exact ⟨hB _ (getD_mem ws _ _ (by omega)), hc (2 * i) (by omega)⟩
    · have e1 : (bStep ws).getD i [] = addBits (ws.getD (2 * (i - ws.length / 2)) [])
          (ws.getD (2 * (i - ws.length / 2) + 1) []) := gb.2 (by omega) hi
      have e2 : (zStep zs).getD i 0 = zs.getD (2 * (i - zs.length / 2)) 0
          + zs.getD (2 * (i - zs.length / 2) + 1) 0 :=
        gz.2 (by rw [← hl]; omega) (by rw [← hl]; exact hi)
      have ha := hB _ (getD_mem ws (2 * (i - ws.length / 2)) [] (by omega))
      have hb := hB _ (getD_mem ws (2 * (i - ws.length / 2) + 1) [] (by omega))
      obtain ⟨s1, s2⟩ := addBits_spec _ _ (ha.trans hb.symm)
      rw [e1, e2, s2, ha, ← hl]
      refine ⟨by rw [s1, ha], ?_⟩
      have c1 := hc (2 * (i - ws.length / 2)) (by omega)
      have c2 := hc (2 * (i - ws.length / 2) + 1) (by omega)
      have hm : (((numB (ws.getD (2 * (i - ws.length / 2)) [])
          + numB (ws.getD (2 * (i - ws.length / 2) + 1) [])) % 2 ^ B : ℕ) : ℤ)
          ≡ ((numB (ws.getD (2 * (i - ws.length / 2)) []) : ℕ) : ℤ)
            + ((numB (ws.getD (2 * (i - ws.length / 2) + 1) []) : ℕ) : ℤ)
            [ZMOD ((2 : ℤ) ^ B)] := by
        push_cast
        exact Int.mod_modEq _ _
      exact hm.trans (c1.add c2)
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_38
  refine ⟨by rw [hlen, hlenz, hl], ?_, fun i hi => (hentry i (by rw [← hlen]; exact hi)).2⟩
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have := (hentry i (by rw [← hlen]; exact hi)).1
  rwa [List.getD_eq_getElem _ _ hi] at this

private theorem wm__gh_jkivilin_cd1b96a8_38 : True := trivial

theorem rel_iter (B : ℕ) : ∀ (m : ℕ) (ws : List (List Bool)) (zs : List ℤ), RelB B ws zs →
    RelB B (bStep^[m] ws) (zStep^[m] zs)
  | 0, _, _, h => h
  | m + 1, ws, zs, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact rel_iter B m _ _ (rel_step B ws zs h)

theorem bStep_iter_length (xs : List (List Bool)) (h2 : 2 ∣ xs.length) :
    ∀ m : ℕ, (bStep^[m] xs).length = xs.length
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    have : (bStep (bStep^[m] xs)).length = (bStep^[m] xs).length / 2 * 2 := gStep_length _ _ _
    rw [this, bStep_iter_length xs h2 m]
    exact Nat.div_mul_cancel h2

/-- After `m` rounds on `2^m` words of `B` bits, entry `i` is the sum of the entries `j`
with `j &&& i = j`, modulo `2^B`. The hypothesis `H` is the record's result `69ce6c98ef77`
for the integer rounds. -/
theorem yates_bits (m B : ℕ) (xs : List (List Bool)) (hlen : xs.length = 2 ^ m)
    (hB : ∀ w ∈ xs, w.length = B)
    (H : ∀ i, i < 2 ^ m → (zStep^[m] (xs.map (fun w => ((numB w : ℕ) : ℤ)))).getD i 0
      = ∑ j ∈ (Finset.range (2 ^ m)).filter (fun j => j &&& i = j),
          (xs.map (fun w => ((numB w : ℕ) : ℤ))).getD j 0) :
    ∀ i, i < 2 ^ m → numB ((bStep^[m] xs).getD i [])
      = (∑ j ∈ (Finset.range (2 ^ m)).filter (fun j => j &&& i = j), numB (xs.getD j []))
        % 2 ^ B := by
  have hmap : ∀ j, (xs.map (fun w => ((numB w : ℕ) : ℤ))).getD j 0
      = ((numB (xs.getD j []) : ℕ) : ℤ) := by
    intro j
    by_cases hj : j < xs.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
      rfl
  have hbase : RelB B xs (xs.map (fun w => ((numB w : ℕ) : ℤ))) :=
    ⟨by rw [List.length_map], hB, fun i _ => by rw [hmap]⟩
  obtain ⟨_, hBm, hcm⟩ := rel_iter B m _ _ hbase
  intro i hi
  have hlm : (bStep^[m] xs).length = 2 ^ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact hlen
    · rw [bStep_iter_length xs (by rw [hlen]; exact dvd_pow_self 2 (by omega)) m, hlen]
  have hc := hcm i (by rw [hlm]; exact hi)
  rw [H i hi] at hc
  simp only [hmap] at hc
  rw [← Nat.cast_sum] at hc
  have hc' : numB ((bStep^[m] xs).getD i [])
      ≡ ∑ j ∈ (Finset.range (2 ^ m)).filter (fun j => j &&& i = j), numB (xs.getD j [])
        [MOD 2 ^ B] := by
    apply Int.natCast_modEq_iff.mp
    exact_mod_cast hc
  have hlt : numB ((bStep^[m] xs).getD i []) < 2 ^ B := by
    have := numB_lt ((bStep^[m] xs).getD i [])
    rwa [hBm _ (getD_mem _ i [] (by rw [hlm]; exact hi))] at this
  have := hc'
  unfold Nat.ModEq at this
  rw [Nat.mod_eq_of_lt hlt] at this
  exact this

/-! ## The table: entry `i` after the rounds is the count at the point `i` -/

/-- The index of a monomial: bit `v` is set exactly when `v` is in it. -/
def codeM {b : ℕ} (t : Finset (Fin b)) : ℕ := numB ((List.finRange b).map (fun v => decide (v ∈ t)))

theorem codeM_lt {b : ℕ} (t : Finset (Fin b)) : codeM t < 2 ^ b := by
  have := numB_lt ((List.finRange b).map (fun v => decide (v ∈ t)))
  simpa [codeM] using this

theorem codeM_testBit {b : ℕ} (t : Finset (Fin b)) (u : ℕ) :
    (codeM t).testBit u = true ↔ ∃ h : u < b, (⟨u, h⟩ : Fin b) ∈ t := by
  unfold codeM
  rw [numB_testBit]
  by_cases hu : u < b
  · rw [List.getD_eq_getElem _ _ (by simpa using hu)]
    simp [hu]
  · rw [List.getD_eq_default _ _ (by simpa using hu)]
    simp [hu]

theorem codeM_sub {b : ℕ} (t : Finset (Fin b)) (i : ℕ) :
    codeM t &&& i = codeM t ↔ ∀ v ∈ t, i.testBit v.val = true := by
  constructor
  · intro h v hv
    have h1 := congrArg (fun z => z.testBit v.val) h
    simp only [Nat.testBit_and] at h1
    have h2 : (codeM t).testBit v.val = true := (codeM_testBit t v.val).mpr ⟨v.2, hv⟩
    rw [h2, Bool.true_and] at h1
    exact h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro u
    rw [Nat.testBit_and]
    cases hb : (codeM t).testBit u
    · rfl
    · obtain ⟨hu, hm⟩ := (codeM_testBit t u).mp hb
      rw [h ⟨u, hu⟩ hm]
      rfl

end yates

section mobius
open Finset

variable {α : Type} [DecidableEq α]

/-- The alternating sum over the sets between `A` and `S`, counted from `S`. -/
theorem alt_down (A S : Finset α) (hA : A ⊆ S) :
    ∑ T ∈ S.powerset.filter (fun T => A ⊆ T), (-1 : ℤ) ^ (S.card - T.card)
      = if A = S then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := S \ A) (α := α)
  have hb : ∑ m ∈ (S \ A).powerset, (-1 : ℤ) ^ m.card
      = ∑ T ∈ S.powerset.filter (fun T => A ⊆ T), (-1 : ℤ) ^ (S.card - T.card) := by
    refine Finset.sum_bij' (fun m _ => S \ m) (fun T _ => S \ T) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := Finset.mem_powerset.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hA ha, fun ham => (Finset.mem_sdiff.mp (hm' ham)).2 ha⟩
    · intro T hT
      obtain ⟨_, hT2⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hT2)
    · intro m hm
      have hm' := Finset.mem_powerset.mp hm
      exact Finset.sdiff_sdiff_eq_self (hm'.trans Finset.sdiff_subset)
    · intro T hT
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
    · intro m hm
      have hm' := (Finset.mem_powerset.mp hm).trans Finset.sdiff_subset
      rw [Finset.card_sdiff_of_subset hm']
      have := Finset.card_le_card hm'
      congr 1
      omega
  rw [← hb, h]
  have : (S \ A = ∅) ↔ A = S := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h' => Finset.Subset.antisymm hA h', fun h' => h' ▸ Finset.Subset.refl _⟩
  by_cases hAS : A = S
  · simp [hAS]
  · simp [hAS, this]

/-- The signed sum of the sums over subsets is the function. -/
theorem mobius_zeta (c : Finset α → ℤ) (S : Finset α) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * ∑ A ∈ T.powerset, c A = c S := by
  have h1 : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * ∑ A ∈ T.powerset, c A
      = ∑ T ∈ S.powerset, ∑ A ∈ T.powerset, (-1 : ℤ) ^ (S.card - T.card) * c A := by
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.mul_sum]
  have hswap : ∑ T ∈ S.powerset, ∑ A ∈ T.powerset, (-1 : ℤ) ^ (S.card - T.card) * c A
      = ∑ A ∈ S.powerset, ∑ T ∈ S.powerset.filter (fun T => A ⊆ T),
          (-1 : ℤ) ^ (S.card - T.card) * c A := by
    apply Finset.sum_comm'
    intro T A
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨h1, h2⟩
  rw [h1, hswap]
  have hin : ∀ A ∈ S.powerset, ∑ T ∈ S.powerset.filter (fun T => A ⊆ T),
      (-1 : ℤ) ^ (S.card - T.card) * c A = (if A = S then 1 else 0) * c A := by
    intro A hA
    rw [← Finset.sum_mul, alt_down A S (Finset.mem_powerset.mp hA)]
  rw [Finset.sum_congr rfl hin]
  simp [Finset.sum_ite_eq']

end mobius

/-! # The table of signed coefficients -/

section table

open Finset

variable {ι : Type} {n : ℕ}

/-- The set of inputs of a monomial. -/
def monSet (g : ι → Option (Fin n)) (l : List ι) : Finset (Fin n) := (l.filterMap g).toFinset

/-- The coefficient of the set `S`: the sum over the monomials with this set. -/
def coefOf (g : ι → Option (Fin n)) (F : Form ι) (S : Finset (Fin n)) : ℤ :=
  ((F.filter (fun p => decide (monSet g p.2 = S))).map Prod.fst).sum

theorem coefOf_cons (g : ι → Option (Fin n)) (p : ℤ × List ι) (F : Form ι)
    (S : Finset (Fin n)) :
    coefOf g (p :: F) S = (if monSet g p.2 = S then p.1 else 0) + coefOf g F S := by
  unfold coefOf
  by_cases h : monSet g p.2 = S <;> simp [h]

/-- The value of a form over the inputs is the sum of the coefficients of the sets of true
inputs. -/
theorem val_eq_sum (g : ι → Option (Fin n)) (u : ι → Bool) (x : Fin n → Bool) (F : Form ι)
    (hg : ∀ p ∈ F, ∀ k ∈ p.2, ∃ i, g k = some i ∧ u k = x i) :
    Form.val F u = ∑ S ∈ (univ.filter (fun i => x i = true)).powerset, coefOf g F S := by
  induction F with
  | nil => simp [coefOf, Form.val]
  | cons p F ih =>
    rw [val_cons, ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))]
    simp only [coefOf_cons, sum_add_distrib]
    congr 1
    rw [monTrue_map g u x p.2 (hg p List.mem_cons_self), Finset.sum_ite_eq]
    have e : (monSet g p.2 ∈ (univ.filter (fun i => x i = true)).powerset)
        ↔ ∀ i ∈ (p.2.filterMap g).toFinset, x i = true := by
      rw [mem_powerset]
      constructor
      · intro h i hi
        exact (mem_filter.mp (h hi)).2
      · intro h i hi
        exact mem_filter.mpr ⟨mem_univ i, h i hi⟩
    by_cases h : ∀ i ∈ (p.2.filterMap g).toFinset, x i = true
    · rw [ifp _ _ (e.mpr h), ifp _ _ (decide_eq_true h)]
    · rw [ifn _ _ (fun h' => h (e.mp h')), ifn _ _ (fun h' => h (of_decide_eq_true h'))]

/-- Sets larger than the degree have coefficient zero. -/
theorem coefOf_deg (g : ι → Option (Fin n)) (F : Form ι) (D : ℕ) (hd : F.degLe D)
    (S : Finset (Fin n)) (hS : D < S.card) : coefOf g F S = 0 := by
  unfold coefOf
  have : F.filter (fun p => decide (monSet g p.2 = S)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp h
    have h1 : monSet g p.2 = S := of_decide_eq_true h
    have h2 : (monSet g p.2).card ≤ p.2.length :=
      (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
    have := hd p hp
    rw [h1] at h2
    omega
  rw [this]
  rfl

/-- The coefficients from the values on the sets (interpolation). -/
theorem coef_interp (f a : Finset (Fin n) → ℤ) (h : ∀ T, f T = ∑ S ∈ T.powerset, a S)
    (S : Finset (Fin n)) :
    a S = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * f T := by
  simp only [h]
  exact (mobius_zeta a S).symm

/-- The set of the bits of an index. -/
def setOf (b j : ℕ) : Finset (Fin b) := univ.filter (fun v => j.testBit v.val = true)

theorem setOf_codeM {b : ℕ} (t : Finset (Fin b)) : setOf b (codeM t) = t := by
  ext v
  unfold setOf
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_39
  rw [mem_filter, codeM_testBit]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨mem_univ v, v.2, h⟩

private theorem wm__gh_jkivilin_cd1b96a8_39 : True := trivial

theorem codeM_setOf (b j : ℕ) (hj : j < 2 ^ b) : codeM (setOf b j) = j := by
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Bool.eq_iff_iff, codeM_testBit]
  unfold setOf
  constructor
  · rintro ⟨hu, h⟩
    exact (mem_filter.mp h).2
  · intro h
    have hu : u < b := by
      by_contra hc
      have : j < 2 ^ u := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_eq_false_of_lt this] at h
      exact Bool.false_ne_true h
    exact ⟨hu, mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem sub_iff_setOf (b i j : ℕ) (hj : j < 2 ^ b) :
    j &&& i = j ↔ setOf b j ⊆ setOf b i := by
  have h := codeM_sub (setOf b j) i
  rw [codeM_setOf b j hj] at h
  rw [h]
  constructor
  · intro h' v hv
    exact mem_filter.mpr ⟨mem_univ v, h' v hv⟩
  · intro h' v hv
    exact (mem_filter.mp (h' hv)).2

/-- The table: if entry `j` is the coefficient of the set of `j` modulo `2^B`, with an
offset `Ω` added at the index 0, then the sum of the entries below `i`, modulo `2^B`, is the
offset plus the sum of the coefficients of the subsets, when that lies in `[0, 2^B)`. -/
theorem table_signed (b B : ℕ) (a : Finset (Fin b) → ℤ) (Ω : ℤ) (T : ℕ → ℕ)
    (hT : ∀ j, j < 2 ^ b →
      (T j : ℤ) % 2 ^ B = ((if j = 0 then Ω else 0) + a (setOf b j)) % 2 ^ B)
    (i : ℕ) (h0 : 0 ≤ Ω + ∑ S ∈ (setOf b i).powerset, a S)
    (h1 : Ω + ∑ S ∈ (setOf b i).powerset, a S < 2 ^ B) :
    (((∑ j ∈ (range (2 ^ b)).filter (fun j => j &&& i = j), T j) % 2 ^ B : ℕ) : ℤ)
      = Ω + ∑ S ∈ (setOf b i).powerset, a S := by
  have hsum : ∑ j ∈ (range (2 ^ b)).filter (fun j => j &&& i = j), a (setOf b j)
      = ∑ S ∈ (setOf b i).powerset, a S := by
    refine Finset.sum_bij' (fun j _ => setOf b j) (fun S _ => codeM S) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      exact mem_powerset.mpr ((sub_iff_setOf b i j (mem_range.mp hj1)).mp hj2)
    · intro S hS
      refine mem_filter.mpr ⟨mem_range.mpr (codeM_lt S), ?_⟩
      rw [sub_iff_setOf b i _ (codeM_lt S), setOf_codeM]
      exact mem_powerset.mp hS
    · intro j hj
      exact codeM_setOf b j (mem_range.mp (mem_filter.mp hj).1)
    · intro S _
      exact setOf_codeM S
    · intro j _
      rfl
  have hzero : (0 : ℕ) ∈ (range (2 ^ b)).filter (fun j => j &&& i = j) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.pow_pos (by norm_num)), Nat.zero_and i⟩
  have hΩ : ∑ j ∈ (range (2 ^ b)).filter (fun j => j &&& i = j), (if j = 0 then Ω else 0)
      = Ω := by
    rw [Finset.sum_ite_eq']
    exact ifp _ _ hzero
  have hmod : (∑ j ∈ (range (2 ^ b)).filter (fun j => j &&& i = j), (T j : ℤ)) % 2 ^ B
      = (Ω + ∑ S ∈ (setOf b i).powerset, a S) % 2 ^ B := by
    rw [Finset.sum_int_mod, ← hsum, ← hΩ, ← sum_add_distrib,
      Finset.sum_int_mod _ _ (fun j => (if j = 0 then Ω else 0) + a (setOf b j))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact hT j (mem_range.mp (mem_filter.mp hj).1)
  rw [Int.emod_eq_of_lt h0 h1] at hmod
  rw [← hmod]
  push_cast
  rfl

end table

/-! # Binary arithmetic on bit words (low bit first), in a form that folds over the positions -/

section binary

theorem numB_snoc (l : List Bool) (b : Bool) :
    numB (l ++ [b]) = numB l + 2 ^ l.length * b.toNat := by
  induction l with
  | nil => cases b <;> simp [numB]
  | cons a l ih =>
    rw [List.cons_append, numB, numB, ih, List.length_cons, pow_succ]
    ring

theorem numB_take_succ (x : List Bool) (k : ℕ) :
    numB (x.take (k + 1)) = numB (x.take k) + 2 ^ k * (x.getD k false).toNat := by
  rw [List.take_add_one]
  by_cases h : k < x.length
  · rw [List.getElem?_eq_getElem h, Option.toList_some, numB_snoc, List.length_take,
      min_eq_left h.le, List.getD_eq_getElem _ _ h]
  · rw [List.getElem?_eq_none (by omega), List.getD_eq_default _ _ (by omega)]
    simp

theorem numB_replicate_false (p : ℕ) (w : List Bool) :
    numB (List.replicate p false ++ w) = 2 ^ p * numB w := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, numB, ih, pow_succ]
    simp only [Bool.false_eq_true, ite_false]
    ring

/-- One position of the adder: the state is the carry followed by the sum bits so far. -/
def adcStep (x y : List Bool) (i : ℕ) (st : List Bool) : List Bool :=
  [(x.getD i false && y.getD i false)
      || (st.getD 0 false && ((x.getD i false && !y.getD i false)
        || (!x.getD i false && y.getD i false)))]
    ++ (st.tail ++ [((x.getD i false && !y.getD i false) || (!x.getD i false && y.getD i false))
      != st.getD 0 false])

/-- The adder with carry-in `c0`, after `k` positions. -/
def adc (x y : List Bool) (c0 : Bool) (k : ℕ) : List Bool :=
  (List.range k).foldl (fun st i => adcStep x y i st) [c0]

theorem adc_spec (x y : List Bool) (c0 : Bool) : ∀ k : ℕ, ∃ (c : Bool) (s : List Bool),
    adc x y c0 k = c :: s ∧ s.length = k ∧
      numB s + 2 ^ k * c.toNat = numB (x.take k) + numB (y.take k) + c0.toNat := by
  intro k
  induction k with
  | zero => exact ⟨c0, [], rfl, rfl, by simp [numB]⟩
  | succ k ih =>
    obtain ⟨c, s, h1, h2, h3⟩ := ih
    have e : adc x y c0 (k + 1) = adcStep x y k (adc x y c0 k) := by
      unfold adc
      rw [List.range_succ, List.foldl_append]
      rfl
    have e2 : adcStep x y k (c :: s)
        = ((x.getD k false && y.getD k false)
            || (c && ((x.getD k false && !y.getD k false)
              || (!x.getD k false && y.getD k false))))
          :: (s ++ [((x.getD k false && !y.getD k false)
              || (!x.getD k false && y.getD k false)) != c]) := rfl
    rw [e, h1, e2]
    refine ⟨_, _, rfl, by simp [h2], ?_⟩
    rw [numB_snoc, numB_take_succ, numB_take_succ, h2, pow_succ]
    generalize 2 ^ k = P at h3 ⊢
    generalize numB (x.take k) = X at h3 ⊢
    generalize numB (y.take k) = Y at h3 ⊢
    generalize numB s = S at h3 ⊢
    cases x.getD k false <;> cases y.getD k false <;> cases c <;>
      simp at h3 ⊢ <;> omega

theorem adc_length (x y : List Bool) (c0 : Bool) (k : ℕ) : (adc x y c0 k).length = k + 1 := by
  obtain ⟨c, s, h1, h2, _⟩ := adc_spec x y c0 k
  rw [h1, List.length_cons, h2]

/-- Words of the same length: the sum bits and the carry. -/
theorem adc_full (x y : List Bool) (c0 : Bool) (B : ℕ) (hx : x.length = B) (hy : y.length = B) :
    ∃ (c : Bool) (s : List Bool), adc x y c0 B = c :: s ∧ s.length = B ∧
      numB s + 2 ^ B * c.toNat = numB x + numB y + c0.toNat := by
  obtain ⟨c, s, h1, h2, h3⟩ := adc_spec x y c0 B
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h3
  exact ⟨c, s, h1, h2, h3⟩

/-- The complement of a word. -/
def notW (v : List Bool) : List Bool := (List.range v.length).map (fun i => !v.getD i false)

theorem notW_length (v : List Bool) : (notW v).length = v.length := by simp [notW]

theorem notW_eq (v : List Bool) : notW v = v.map (fun b => !b) := by
  apply List.ext_getElem
  · simp [notW]
  · intro i h1 h2
    simp only [notW, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]

theorem numB_notW (v : List Bool) : numB (notW v) + numB v + 1 = 2 ^ v.length := by
  rw [notW_eq]
  induction v with
  | nil => simp [numB]
  | cons b v ih =>
    rw [List.map_cons, numB, numB, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Subtraction with comparison: the head says `numB v ≤ numB u`, and then the tail is the
difference. -/
theorem sub_spec (u v : List Bool) (B : ℕ) (hu : u.length = B) (hv : v.length = B) :
    ∃ (c : Bool) (s : List Bool), adc u (notW v) true B = c :: s ∧ s.length = B ∧
      (c = true ↔ numB v ≤ numB u) ∧ (numB v ≤ numB u → numB s = numB u - numB v) := by
  obtain ⟨c, s, h1, h2, h3⟩ := adc_full u (notW v) true B hu (by rw [notW_length, hv])
  have hn := numB_notW v
  rw [hv] at hn
  have hs := numB_lt s
  have hul := numB_lt u
  rw [h2] at hs
  rw [hu] at hul
  refine ⟨c, s, h1, h2, ?_, ?_⟩
  · cases c <;> simp at h3 ⊢ <;> omega
  · intro hle
    cases c <;> simp at h3 <;> omega

/-- One step of the remainder: subtract `M 2^(Bq-1-i)` if possible. -/
def modStep (M Bq : ℕ) (r i : ℕ) : ℕ :=
  if M * 2 ^ (Bq - 1 - i) ≤ r then r - M * 2 ^ (Bq - 1 - i) else r

theorem modLoop_inv (M Bq a : ℕ) (ha : a < M * 2 ^ Bq) : ∀ k, k ≤ Bq →
    (List.range k).foldl (modStep M Bq) a < M * 2 ^ (Bq - k) ∧
      (List.range k).foldl (modStep M Bq) a % M = a % M := by
  intro k
  induction k with
  | zero => intro _; exact ⟨ha, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have e : Bq - k = (Bq - 1 - k) + 1 := by omega
    have e2 : Bq - (k + 1) = Bq - 1 - k := by omega
    rw [e, pow_succ] at h1
    rw [e2]
    generalize (List.range k).foldl (modStep M Bq) a = r at h1 h2 ⊢
    have hs : modStep M Bq r k
        = if M * 2 ^ (Bq - 1 - k) ≤ r then r - M * 2 ^ (Bq - 1 - k) else r := rfl
    rw [hs]
    have h1' : r < M * 2 ^ (Bq - 1 - k) * 2 := by rw [mul_assoc]; exact h1
    by_cases h : M * 2 ^ (Bq - 1 - k) ≤ r
    · rw [ifp _ _ h]
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_mul_mod h, h2]
    · rw [ifn _ _ h]
      exact ⟨by omega, h2⟩

/-- The remainder by shift and subtract. -/
theorem modLoop (M Bq a : ℕ) (ha : a < M * 2 ^ Bq) :
    (List.range Bq).foldl (modStep M Bq) a = a % M := by
  obtain ⟨h1, h2⟩ := modLoop_inv M Bq a ha Bq (le_refl _)
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [← h2, Nat.mod_eq_of_lt h1]

theorem numB_take (l : List Bool) : ∀ k : ℕ, numB (l.take k) = numB l % 2 ^ k := by
  induction l with
  | nil => intro k; simp [numB]
  | cons b l ih =>
    intro k
    cases k with
    | zero => simp [numB, Nat.mod_one]
    | succ k =>
      rw [List.take_succ_cons, numB, numB, ih k, pow_succ]
      have h2 : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
      have := Nat.mod_lt (numB l) h2
      have hd := Nat.div_add_mod (numB l) (2 ^ k)
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_40
      generalize numB l % 2 ^ k = rr at *
      generalize numB l / 2 ^ k = qq at *
      generalize 2 ^ k = P at *
      have e : (if b = true then 1 else 0) + 2 * numB l
          = P * 2 * qq + ((if b = true then 1 else 0) + 2 * rr) := by
        rw [← hd]; ring
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by split <;> omega)]

private theorem wm__gh_jkivilin_cd1b96a8_40 : True := trivial

theorem numB_append_false (w : List Bool) (j : ℕ) :
    numB (w ++ List.replicate j false) = numB w := by
  induction w with
  | nil =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.nil_append] at ih ⊢
      rw [List.replicate_succ]
      show (if false = true then 1 else 0) + 2 * numB (List.replicate j false) = numB []
      rw [ih]
      simp [numB]
  | cons b w ih => rw [List.cons_append, numB, numB, ih]

/-- `M` shifted by `p` positions, in `Wd` bits. -/
def shiftW (Wd p : ℕ) (M : List Bool) : List Bool :=
  ((List.replicate p false ++ M) ++ List.replicate Wd false).take Wd

theorem shiftW_length (Wd p : ℕ) (M : List Bool) : (shiftW Wd p M).length = Wd := by
  unfold shiftW
  rw [List.length_take, List.length_append, List.length_replicate]
  omega

theorem numB_shiftW (Wd p : ℕ) (M : List Bool) (h : 2 ^ p * numB M < 2 ^ Wd) :
    numB (shiftW Wd p M) = 2 ^ p * numB M := by
  unfold shiftW
  rw [numB_take, numB_append_false, numB_replicate_false, Nat.mod_eq_of_lt h]

/-- One step of the remainder on words. -/
def modWStep (Wd Bq : ℕ) (M : List Bool) (r : List Bool) (i : ℕ) : List Bool :=
  if (adc r (notW (shiftW Wd (Bq - 1 - i) M)) true Wd).getD 0 false = true
  then (adc r (notW (shiftW Wd (Bq - 1 - i) M)) true Wd).tail else r

/-- The remainder on words of `Wd` bits, for a quotient of at most `Bq` bits. -/
def modW (Wd Bq : ℕ) (a M : List Bool) : List Bool :=
  (List.range Bq).foldl (modWStep Wd Bq M) a

theorem modW_inv (Wd Bq : ℕ) (a M : List Bool) (ha : a.length = Wd)
    (hfit : numB M * 2 ^ Bq ≤ 2 ^ Wd) : ∀ k, k ≤ Bq →
    ((List.range k).foldl (modWStep Wd Bq M) a).length = Wd ∧
      numB ((List.range k).foldl (modWStep Wd Bq M) a)
        = (List.range k).foldl (modStep (numB M) Bq) (numB a) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨ha, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← h2]
    generalize (List.range k).foldl (modWStep Wd Bq M) a = r at h1 ⊢
    have hp : 2 ^ (Bq - 1 - k) * numB M < 2 ^ Wd ∨ numB M = 0 := by
      rcases Nat.eq_zero_or_pos (numB M) with h0 | hpos
      · exact Or.inr h0
      · left
        have h3 : 2 ^ (Bq - 1 - k) * 2 ≤ 2 ^ Bq := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 2 ^ (Bq - 1 - k) * numB M < 2 ^ (Bq - 1 - k) * numB M * 2 := by
              have : 0 < 2 ^ (Bq - 1 - k) * numB M :=
                Nat.mul_pos (Nat.pow_pos (by norm_num)) hpos
              omega
          _ = numB M * (2 ^ (Bq - 1 - k) * 2) := by ring
          _ ≤ numB M * 2 ^ Bq := Nat.mul_le_mul_left _ h3
          _ ≤ 2 ^ Wd := hfit
    have hT : numB (shiftW Wd (Bq - 1 - k) M) = numB M * 2 ^ (Bq - 1 - k) := by
      rcases hp with hp | h0
      · rw [numB_shiftW Wd _ M hp, mul_comm]
      · unfold shiftW
        rw [numB_take, numB_append_false, numB_replicate_false, h0]
        simp
    obtain ⟨c, s, e1, e2, e3, e4⟩ := sub_spec r (shiftW Wd (Bq - 1 - k) M) Wd h1
      (shiftW_length Wd _ M)
    unfold modWStep modStep
    rw [e1, List.getD_cons_zero, List.tail_cons, ← hT]
    by_cases hc : c = true
    · rw [ifp _ _ hc, ifp _ _ (e3.mp hc)]
      exact ⟨e2, e4 (e3.mp hc)⟩
    · rw [ifn _ _ hc, ifn _ _ (fun h => hc (e3.mpr h))]
      exact ⟨h1, rfl⟩

theorem modW_spec (Wd Bq : ℕ) (a M : List Bool) (ha : a.length = Wd)
    (hfit : numB M * 2 ^ Bq ≤ 2 ^ Wd) (hlt : numB a < numB M * 2 ^ Bq) :
    (modW Wd Bq a M).length = Wd ∧ numB (modW Wd Bq a M) = numB a % numB M := by
  obtain ⟨h1, h2⟩ := modW_inv Wd Bq a M ha hfit Bq (le_refl _)
  exact ⟨h1, by rw [← modLoop (numB M) Bq (numB a) hlt]; exact h2⟩

/-- Cutting the adder state to `K + 1` symbols changes nothing in the first `K` rounds. -/
theorem adc_take (x y : List Bool) (c0 : Bool) (K : ℕ) : ∀ k, k ≤ K →
    (List.range k).foldl (fun st i => (adcStep x y i st).take (K + 1)) [c0] = adc x y c0 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have e : adc x y c0 (k + 1) = adcStep x y k (adc x y c0 k) := by
      unfold adc
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← e, List.take_of_length_le (by rw [adc_length]; omega)]

theorem modWStep_len (Wd Bq : ℕ) (M r : List Bool) (i : ℕ) :
    (modWStep Wd Bq M r i).length ≤ max Wd r.length := by
  unfold modWStep
  split
  · rw [List.length_tail, adc_length]
    exact le_max_of_le_left (by omega)
  · exact le_max_right _ _

/-- Cutting the remainder state to a length that is large enough changes nothing. -/
theorem modW_take (Wd Bq : ℕ) (a M : List Bool) (b : ℕ) (hb : max Wd a.length ≤ b) : ∀ k,
    (List.range k).foldl (fun r i => (modWStep Wd Bq M r i).take b) a
        = (List.range k).foldl (modWStep Wd Bq M) a ∧
      ((List.range k).foldl (modWStep Wd Bq M) a).length ≤ max Wd a.length := by
  intro k
  induction k with
  | zero => exact ⟨rfl, le_max_right _ _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_append, h1]
    simp only [List.foldl_cons, List.foldl_nil]
    have h3 := modWStep_len Wd Bq M ((List.range k).foldl (modWStep Wd Bq M) a) k
    have h4 : (modWStep Wd Bq M ((List.range k).foldl (modWStep Wd Bq M) a) k).length
        ≤ max Wd a.length := h3.trans (max_le (le_max_left _ _) h2)
    exact ⟨List.take_of_length_le (h4.trans hb), h4⟩

/-! ## Fixed-width operations -/

/-- Sum in `W` bits. -/
def addW (W : ℕ) (x y : List Bool) : List Bool := (adc x y false W).tail

/-- Difference in `W` bits. -/
def subW (W : ℕ) (x y : List Bool) : List Bool := (adc x (notW y) true W).tail

/-- `numB y ≤ numB x`. -/
def leB (W : ℕ) (y x : List Bool) : Bool := (adc x (notW y) true W).getD 0 false

/-- Twice, in `W` bits. -/
def dblW (W : ℕ) (x : List Bool) : List Bool := (false :: x).take W

/-- Remainder in `W` bits. -/
def modWW (W : ℕ) (a M : List Bool) : List Bool :=
  (modW (2 * W) W (a ++ List.replicate W false) (M ++ List.replicate W false)).take W

theorem addW_spec (W : ℕ) (x y : List Bool) (hx : x.length = W) (hy : y.length = W)
    (h : numB x + numB y < 2 ^ W) :
    (addW W x y).length = W ∧ numB (addW W x y) = numB x + numB y := by
  obtain ⟨c, s, h1, h2, h3⟩ := adc_full x y false W hx hy
  unfold addW
  rw [h1, List.tail_cons]
  refine ⟨h2, ?_⟩
  have hs := numB_lt s
  rw [h2] at hs
  cases c
  · simpa using h3
  · simp at h3
    omega

theorem subW_spec (W : ℕ) (x y : List Bool) (hx : x.length = W) (hy : y.length = W)
    (h : numB y ≤ numB x) :
    (subW W x y).length = W ∧ numB (subW W x y) = numB x - numB y := by
  obtain ⟨c, s, h1, h2, _, h4⟩ := sub_spec x y W hx hy
  unfold subW
  rw [h1, List.tail_cons]
  exact ⟨h2, h4 h⟩

theorem leB_spec (W : ℕ) (x y : List Bool) (hx : x.length = W) (hy : y.length = W) :
    (leB W y x = true ↔ numB y ≤ numB x) := by
  obtain ⟨c, s, h1, _, h3, _⟩ := sub_spec x y W hx hy
  unfold leB
  rw [h1, List.getD_cons_zero]
  exact h3

theorem dblW_spec (W : ℕ) (x : List Bool) (hx : x.length = W) (h : 2 * numB x < 2 ^ W) :
    (dblW W x).length = W ∧ numB (dblW W x) = 2 * numB x := by
  unfold dblW
  refine ⟨by rw [List.length_take, List.length_cons, hx]; omega, ?_⟩
  rw [numB_take, numB]
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
  exact Nat.mod_eq_of_lt h

theorem modWW_spec (W : ℕ) (a M : List Bool) (ha : a.length = W) (hM : M.length = W)
    (hpos : 1 ≤ numB M) :
    (modWW W a M).length = W ∧ numB (modWW W a M) = numB a % numB M := by
  have hal := numB_lt a
  have hMl := numB_lt M
  rw [ha] at hal
  rw [hM] at hMl
  have e2 : (2 : ℕ) ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have hp : 0 < 2 ^ W := Nat.pow_pos (by norm_num)
  obtain ⟨h1, h2⟩ := modW_spec (2 * W) W (a ++ List.replicate W false)
    (M ++ List.replicate W false)
    (by rw [List.length_append, List.length_replicate, ha]; omega)
    (by rw [numB_append_false, e2]; exact Nat.mul_le_mul_right _ hMl.le)
    (by
      rw [numB_append_false, numB_append_false]
      calc numB a < 2 ^ W := hal
        _ = 1 * 2 ^ W := (Nat.one_mul _).symm
        _ ≤ numB M * 2 ^ W := Nat.mul_le_mul_right _ hpos)
  rw [numB_append_false, numB_append_false] at h2
  unfold modWW
  refine ⟨by rw [List.length_take, h1]; omega, ?_⟩
  rw [numB_take, h2]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (Nat.mod_lt _ hpos) hMl.le

end binary

/-! # The evaluator, part 1: arithmetic modulo `M` on natural numbers -/

section modarith

variable (M : ℕ)

/-- `a - b` modulo `M`. -/
def subM (a b : ℕ) : ℕ := (a + (M - b % M)) % M

/-- Toda's polynomial modulo `M`. -/
def QM (x : ℕ) : ℕ := subM M (3 * x ^ 2) (2 * x ^ 3)

/-- Toda's polynomial iterated, modulo `M`. -/
def QtM (t x : ℕ) : ℕ := (List.range t).foldl (fun acc _ => QM M acc) x

/-- A product over a range, modulo `M`. -/
def prodM (n : ℕ) (f : ℕ → ℕ) : ℕ := (List.range n).foldl (fun acc i => acc * f i % M) (1 % M)

/-- A sum over a range. -/
def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumR
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem cast_subM (hM : 0 < M) (a b : ℕ) :
    ((subM M a b : ℕ) : ZMod M) = (a : ZMod M) - (b : ZMod M) := by
  unfold subM
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ hM).le, ZMod.natCast_self,
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_41
    ZMod.natCast_mod]
  ring

private theorem wm__gh_jkivilin_cd1b96a8_41 : True := trivial

theorem cast_QM (hM : 0 < M) (x : ℕ) (z : ℤ) (h : (x : ZMod M) = (z : ZMod M)) :
    ((QM M x : ℕ) : ZMod M) = ((Q z : ℤ) : ZMod M) := by
  unfold QM Q
  rw [cast_subM M hM]
  push_cast
  rw [h]

theorem cast_QtM (hM : 0 < M) (x : ℕ) (z : ℤ) (h : (x : ZMod M) = (z : ZMod M)) : ∀ t : ℕ,
    ((QtM M t x : ℕ) : ZMod M) = ((Qt t z : ℤ) : ZMod M) := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih =>
    have e : QtM M (t + 1) x = QM M (QtM M t x) := by
      unfold QtM
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [e, Qt]
    exact cast_QM M hM _ _ ih

theorem cast_prodM (n : ℕ) (f : ℕ → ℕ) :
    ((prodM M n f : ℕ) : ZMod M) = ((List.range n).map (fun i => (f i : ZMod M))).prod := by
  unfold prodM
  induction n with
  | zero => simp [ZMod.natCast_mod]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.map_append, List.prod_append, ← ih]
    simp [ZMod.natCast_mod]

/-- The elementary symmetric sums by nested sums: order `k`, from the position `s` on. -/
def esN (z : ℕ → ℕ) (L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % M
  | k + 1, s => sumR L (fun i => if s ≤ i then z i * esN z L k (i + 1) else 0) % M

theorem esym_drop (zs : List ℤ) (k : ℕ) : ∀ (d s : ℕ), zs.length - s = d →
    esym (k + 1) (zs.drop s)
      = ∑ i ∈ Finset.range zs.length,
          if s ≤ i then zs.getD i 0 * esym k (zs.drop (i + 1)) else 0 := by
  intro d
  induction d with
  | zero =>
    intro s hs
    rw [List.drop_eq_nil_of_le (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [ifn _ _ (by omega)]
  | succ d ih =>
    intro s hs
    have hlt : s < zs.length := by omega
    rw [List.drop_eq_getElem_cons hlt, esym, ih (s + 1) (by omega)]
    have hsplit : ∀ i ∈ Finset.range zs.length,
        (if s ≤ i then zs.getD i 0 * esym k (zs.drop (i + 1)) else 0)
          = (if i = s then zs.getD s 0 * esym k (zs.drop (s + 1)) else 0)
            + (if s + 1 ≤ i then zs.getD i 0 * esym k (zs.drop (i + 1)) else 0) := by
      intro i _
      by_cases h1 : i = s
      · subst h1
        simp
      · by_cases h2 : s ≤ i
        · rw [ifp _ _ h2, ifn _ _ h1, ifp _ _ (by omega), zero_add]
        · rw [ifn _ _ h2, ifn _ _ h1, ifn _ _ (by omega), zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ifp _ _ (Finset.mem_range.mpr hlt), List.getD_eq_getElem _ _ hlt]

theorem cast_esN (zs : List ℤ) (z : ℕ → ℕ)
    (hz : ∀ i, i < zs.length → (z i : ZMod M) = ((zs.getD i 0 : ℤ) : ZMod M)) : ∀ k s : ℕ,
    ((esN M z zs.length k s : ℕ) : ZMod M) = ((esym k (zs.drop s) : ℤ) : ZMod M) := by
  intro k
  induction k with
  | zero =>
    intro s
    rw [esN, ZMod.natCast_mod]
    cases zs.drop s <;> simp [esym]
  | succ k ih =>
    intro s
    rw [esN, ZMod.natCast_mod, sumR_eq, esym_drop zs k (zs.length - s) s rfl]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : s ≤ i
    · rw [ifp _ _ h, ifp _ _ h, hz i (Finset.mem_range.mp hi), ih]
    · rw [ifn _ _ h, ifn _ _ h]

end modarith

/-! # The evaluator, part 2: seeds as numbers -/

section seednum

theorem difp {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t : c → α) (e : ¬c → α) :
    dite c t e = t hc := by simp [hc]

theorem difn {α : Sort _} {c : Prop} [Decidable c] (hc : ¬c) (t : c → α) (e : ¬c → α) :
    dite c t e = e hc := by simp [hc]

/-- The position of the entry `(ρ, b)` of the matrix of level `j`, trial `l`. -/
def posS (w r j l ρ b : ℕ) : ℕ := ((j * r + l) * (w + 1) + ρ) * w + b

/-- The number of positions. -/
def Kpos (w r : ℕ) : ℕ := (w + 2) * r * (w + 1) * w

theorem posS_dec (w r j l ρ b : ℕ) (hb : b < w) (hρ : ρ < w + 1) (hl : l < r) :
    posS w r j l ρ b % w = b ∧ posS w r j l ρ b / w % (w + 1) = ρ ∧
      posS w r j l ρ b / w / (w + 1) % r = l ∧ posS w r j l ρ b / w / (w + 1) / r = j := by
  have hw : 0 < w := by omega
  have e1 : posS w r j l ρ b / w = (j * r + l) * (w + 1) + ρ := by
    unfold posS
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : ((j * r + l) * (w + 1) + ρ) / (w + 1) = j * r + l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hρ, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold posS
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
  · rw [e1, e2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  · rw [e1, e2, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl,
      Nat.zero_add]

theorem posS_enc (w r p : ℕ) :
    posS w r (p / w / (w + 1) / r) (p / w / (w + 1) % r) (p / w % (w + 1)) (p % w) = p := by
  unfold posS
  rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']

theorem posS_lt (w r j l ρ b : ℕ) (hb : b < w) (hρ : ρ < w + 1) (hl : l < r) (hj : j < w + 2) :
    posS w r j l ρ b < Kpos w r := by
  unfold posS Kpos
  have h1 : (j * r + l) + 1 ≤ (w + 2) * r := by
    have : (j + 1) * r ≤ (w + 2) * r := Nat.mul_le_mul_right _ (by omega)
    have e : (j + 1) * r = j * r + r := by ring
    omega
  have h2 : (j * r + l) * (w + 1) + ρ + 1 ≤ (w + 2) * r * (w + 1) := by
    have : ((j * r + l) + 1) * (w + 1) ≤ (w + 2) * r * (w + 1) := Nat.mul_le_mul_right _ h1
    have e : ((j * r + l) + 1) * (w + 1) = (j * r + l) * (w + 1) + (w + 1) := by ring
    omega
  have h3 : ((j * r + l) * (w + 1) + ρ + 1) * w ≤ (w + 2) * r * (w + 1) * w :=
    Nat.mul_le_mul_right _ h2
  have e : ((j * r + l) * (w + 1) + ρ + 1) * w = ((j * r + l) * (w + 1) + ρ) * w + w := by ring
  omega

theorem Kpos_dec (w r p : ℕ) (hp : p < Kpos w r) :
    p % w < w ∧ p / w % (w + 1) < w + 1 ∧ p / w / (w + 1) % r < r ∧ p / w / (w + 1) / r < w + 2 := by
  unfold Kpos at hp
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hp; simp at hp
    · exact h
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hp; simp at hp
    · exact h
  refine ⟨Nat.mod_lt _ hw, Nat.mod_lt _ (by omega), Nat.mod_lt _ hr, ?_⟩
  rw [Nat.div_lt_iff_lt_mul hr, Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul hw]
  exact hp

/-- The seed of a number: its bits are the entries of the matrices. -/
def seedOf (w r a : ℕ) : Seed w r :=
  fun j l ρ b => if a.testBit (posS w r j.val l.val ρ.val b.val) = true then 1 else 0

/-- No bit outside the positions of matrix entries (`ρ < j`). -/
def canonB (w r a : ℕ) : Bool :=
  (List.range (Kpos w r)).all
    (fun p => !a.testBit p || decide (p / w % (w + 1) < p / w / (w + 1) / r))

/-- The bit of a seed at a position. -/
def bitS {w r : ℕ} (σ : Seed w r) (p : ℕ) : Bool :=
  if h : p / w / (w + 1) / r < w + 2 ∧ p / w / (w + 1) % r < r ∧
      p / w % (w + 1) < p / w / (w + 1) / r ∧ p % w < w then
    decide (σ ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ ⟨_, h.2.2.2⟩ = 1)
  else false

/-- The number of a seed. -/
def numOf {w r : ℕ} (σ : Seed w r) : ℕ := numB ((List.range (Kpos w r)).map (bitS σ))

theorem numOf_testBit {w r : ℕ} (σ : Seed w r) (p : ℕ) :
    (numOf σ).testBit p = (decide (p < Kpos w r) && bitS σ p) := by
  unfold numOf
  rw [numB_testBit]
  by_cases h : p < Kpos w r
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [h]
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp [h]

theorem numOf_lt {w r : ℕ} (σ : Seed w r) : numOf σ < 2 ^ Kpos w r := by
  have := numB_lt ((List.range (Kpos w r)).map (bitS σ))
  simpa [numOf] using this

theorem seed_at {w r : ℕ} (σ : Seed w r) (j : Fin (w + 2)) (l : Fin r) (ρ : Fin j.val)
    (b : Fin w) : ∀ (j' l' ρ' b' : ℕ) (h1 : j' < w + 2) (h2 : l' < r) (h3 : ρ' < j')
    (h4 : b' < w), j' = j.val → l' = l.val → ρ' = ρ.val → b' = b.val →
    σ ⟨j', h1⟩ ⟨l', h2⟩ ⟨ρ', h3⟩ ⟨b', h4⟩ = σ j l ρ b := by
  intro j' l' ρ' b' h1 h2 h3 h4 e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

theorem zmod2_ite (v : ZMod 2) : (if decide (v = 1) = true then (1 : ZMod 2) else 0) = v := by
  revert v
  decide

theorem seedOf_numOf {w r : ℕ} (σ : Seed w r) : seedOf w r (numOf σ) = σ := by
  funext j l ρ b
  have hρ : ρ.val < w + 1 := by have := ρ.2; have := j.2; omega
  obtain ⟨d1, d2, d3, d4⟩ := posS_dec w r j.val l.val ρ.val b.val b.2 hρ l.2
  have hlt := posS_lt w r j.val l.val ρ.val b.val b.2 hρ l.2 j.2
  unfold seedOf
  rw [numOf_testBit]
  have hv : posS w r j.val l.val ρ.val b.val / w / (w + 1) / r < w + 2 ∧
      posS w r j.val l.val ρ.val b.val / w / (w + 1) % r < r ∧
      posS w r j.val l.val ρ.val b.val / w % (w + 1)
        < posS w r j.val l.val ρ.val b.val / w / (w + 1) / r ∧
      posS w r j.val l.val ρ.val b.val % w < w := by
    rw [d1, d2, d3, d4]
    exact ⟨j.2, l.2, ρ.2, b.2⟩
  have hb : bitS σ (posS w r j.val l.val ρ.val b.val) = decide (σ j l ρ b = 1) := by
    unfold bitS
    rw [difp hv]
    rw [seed_at σ j l ρ b _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 d4 d3 d2 d1]
  rw [hb]
  simp only [hlt, decide_true, Bool.true_and]
  exact zmod2_ite _

theorem canonB_iff (w r a : ℕ) : canonB w r a = true ↔
    ∀ p, p < Kpos w r → a.testBit p = true → p / w % (w + 1) < p / w / (w + 1) / r := by
  unfold canonB
  rw [List.all_eq_true]
  constructor
  · intro h p hp hb
    have := h p (List.mem_range.mpr hp)
    rw [hb] at this
    simpa using this
  · intro h p hp
    cases hb : a.testBit p
    · rfl
    · simpa using h p (List.mem_range.mp hp) hb

theorem canonB_numOf {w r : ℕ} (σ : Seed w r) : canonB w r (numOf σ) = true := by
  rw [canonB_iff]
  intro p hp hb
  rw [numOf_testBit] at hb
  simp only [hp, decide_true, Bool.true_and] at hb
  unfold bitS at hb
  by_cases hv : p / w / (w + 1) / r < w + 2 ∧ p / w / (w + 1) % r < r ∧
      p / w % (w + 1) < p / w / (w + 1) / r ∧ p % w < w
  · exact hv.2.2.1
  · rw [difn hv] at hb
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_42
    exact absurd hb Bool.false_ne_true

private theorem wm__gh_jkivilin_cd1b96a8_42 : True := trivial

theorem numOf_seedOf (w r a : ℕ) (ha : a < 2 ^ Kpos w r) (hc : canonB w r a = true) :
    numOf (seedOf w r a) = a := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [numOf_testBit]
  by_cases hp : p < Kpos w r
  · simp only [hp, decide_true, Bool.true_and]
    obtain ⟨k1, k2, k3, k4⟩ := Kpos_dec w r p hp
    unfold bitS
    by_cases hv : p / w / (w + 1) / r < w + 2 ∧ p / w / (w + 1) % r < r ∧
        p / w % (w + 1) < p / w / (w + 1) / r ∧ p % w < w
    · rw [difp hv]
      unfold seedOf
      simp only [posS_enc]
      cases a.testBit p <;> simp
    · rw [difn hv]
      cases hb : a.testBit p
      · rfl
      · exact absurd ⟨k4, k3, (canonB_iff w r a).mp hc p hp hb, k1⟩ hv
  · simp only [hp, decide_false, Bool.false_and]
    have : a < 2 ^ p := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact (Nat.testBit_eq_false_of_lt this).symm

/-- A sum over the seeds is a sum over the canonical numbers. -/
theorem sum_seeds {β : Type} [AddCommMonoid β] (w r : ℕ) (f : Seed w r → β) :
    ∑ σ : Seed w r, f σ
      = ∑ a ∈ (Finset.range (2 ^ Kpos w r)).filter (fun a => canonB w r a = true),
          f (seedOf w r a) := by
  refine Finset.sum_bij' (fun σ _ => numOf σ) (fun a _ => seedOf w r a) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (numOf_lt σ), canonB_numOf σ⟩
  · intro a _
    exact Finset.mem_univ _
  · intro σ _
    exact seedOf_numOf σ
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    exact numOf_seedOf w r a (Finset.mem_range.mp h1) h2
  · intro σ _
    rw [seedOf_numOf]

/-- The hash test on the bits of the seed number: all rows `ρ < j` have even parity. -/
def hsel (w r a j l i : ℕ) : Bool :=
  (List.range j).all (fun ρ => decide (sumR w (fun b =>
    if a.testBit (posS w r j l ρ b) = true ∧ (i + 1).testBit b = true then 1 else 0) % 2 = 0))

theorem hsel_spec (w r a : ℕ) (j : Fin (w + 2)) (l : Fin r) (i : ℕ) :
    hsel w r a j.val l.val i = decide (seedOf w r a j l ∈ surv j.val (bin w i)) := by
  unfold hsel surv
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, Fintype.mem_piFinset]
  have key : ∀ ρ : Fin j.val, (seedOf w r a j l ρ ∈ orth (bin w i)) ↔
      sumR w (fun b => if a.testBit (posS w r j.val l.val ρ.val b) = true
        ∧ (i + 1).testBit b = true then 1 else 0) % 2 = 0 := by
    intro ρ
    unfold orth
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have e : ∑ b : Fin w, seedOf w r a j l ρ b * bin w i b
        = ((sumR w (fun b => if a.testBit (posS w r j.val l.val ρ.val b) = true
          ∧ (i + 1).testBit b = true then 1 else 0) : ℕ) : ZMod 2) := by
      rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
        (fun b => ((if a.testBit (posS w r j.val l.val ρ.val b) = true
          ∧ (i + 1).testBit b = true then 1 else 0 : ℕ) : ZMod 2)) w]
      apply Finset.sum_congr rfl
      intro b _
      unfold seedOf bin
      by_cases h1 : a.testBit (posS w r j.val l.val ρ.val b.val) = true <;>
        by_cases h2 : (i + 1).testBit b.val = true <;> simp [h1, h2]
    rw [e, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h ρ
    exact (key ρ).mpr (by simpa using h ρ.val (List.mem_range.mpr ρ.2))
  · intro h ρ hρ
    have := (key ⟨ρ, List.mem_range.mp hρ⟩).mp (h ⟨ρ, List.mem_range.mp hρ⟩)
    simpa using this

end seednum

/-! # The evaluator, part 3: list lemmas for the gate values -/

section listlemmas

/-- The first occurrence, among the inputs before `v`, sits at position `p`. -/
def firstB (I : List ℕ) (v p : ℕ) : Bool :=
  decide (I.getD p 0 < v) && !((List.range p).any (fun p' => decide (I.getD p' 0 = I.getD p 0)))

theorem sum_filter_ite {β : Type} [AddCommMonoid β] (D : List ℕ) (sel : ℕ → Bool) (f : ℕ → β) :
    ((D.filter sel).map f).sum = (D.map (fun i => if sel i = true then f i else 0)).sum := by
  induction D with
  | nil => rfl
  | cons i D ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    cases h : sel i <;> simp

theorem any_congr' {α : Type} (l : List α) (f g : α → Bool) (h : ∀ a ∈ l, f a = g a) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.any_cons, List.any_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem getD_snoc_lt (I : List ℕ) (z p : ℕ) (hp : p < I.length) :
    (I ++ [z]).getD p 0 = I.getD p 0 := by
  rw [List.getD_append _ _ _ _ hp]

theorem firstB_snoc_lt (I : List ℕ) (z v p : ℕ) (hp : p < I.length) :
    firstB (I ++ [z]) v p = firstB I v p := by
  unfold firstB
  rw [getD_snoc_lt I z p hp]
  have e : (List.range p).any (fun p' => decide ((I ++ [z]).getD p' 0 = I.getD p 0))
      = (List.range p).any (fun p' => decide (I.getD p' 0 = I.getD p 0)) := by
    apply any_congr'
    intro p' hp'
    rw [getD_snoc_lt I z p' (by have := List.mem_range.mp hp'; omega)]
  rw [e]

theorem firstB_snoc_last (I : List ℕ) (z v : ℕ) :
    firstB (I ++ [z]) v I.length = (decide (z < v) && !decide (z ∈ I)) := by
  unfold firstB
  have e : (I ++ [z]).getD I.length 0 = z := by
    rw [List.getD_append_right _ _ _ _ (le_refl _)]
    simp
  rw [e]
  congr 2
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨p', hp', h⟩
    have hp := List.mem_range.mp hp'
    rw [getD_snoc_lt I z p' hp, decide_eq_true_iff] at h
    rw [← h, List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  · intro h
    obtain ⟨p', hp, h'⟩ := List.getElem_of_mem h
    refine ⟨p', List.mem_range.mpr hp, ?_⟩
    rw [getD_snoc_lt I z p' hp, decide_eq_true_iff, List.getD_eq_getElem _ _ hp]
    exact h'

/-- A sum over the earlier inputs without repetitions is a sum over the first occurrences. -/
theorem dedup_sum {β : Type} [AddCommMonoid β] (I : List ℕ) (v : ℕ) (f : ℕ → β) :
    (((I.filter (fun i => decide (i < v))).dedup).map f).sum
      = ∑ p ∈ Finset.range I.length, if firstB I v p = true then f (I.getD p 0) else 0 := by
  have h1 : (((I.filter (fun i => decide (i < v))).dedup).map f).sum
      = ∑ i ∈ (I.filter (fun i => decide (i < v))).toFinset, f i := by
    rw [← List.sum_toFinset f (List.nodup_dedup _)]
    congr 1
    ext i
    simp
  rw [h1]
  clear h1
  induction I using List.reverseRecOn with
  | nil => simp
  | append_singleton I z ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, firstB_snoc_last,
      List.getD_append_right _ _ _ _ (le_refl _)]
    have e1 : ∑ p ∈ Finset.range I.length,
        (if firstB (I ++ [z]) v p = true then f ((I ++ [z]).getD p 0) else 0)
        = ∑ p ∈ Finset.range I.length, if firstB I v p = true then f (I.getD p 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have := Finset.mem_range.mp hp
      rw [firstB_snoc_lt I z v p this, getD_snoc_lt I z p this]
    rw [e1, ← ih, List.filter_append, List.toFinset_append]
    simp only [Nat.sub_self, List.getD_cons_zero]
    by_cases hz : z < v
    · have e2 : ([z].filter (fun i => decide (i < v))).toFinset = {z} := by simp [hz]
      rw [e2]
      by_cases hm : z ∈ I
      · have hm' : z ∈ (I.filter (fun i => decide (i < v))).toFinset := by
          simp [hm, hz]
        rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hm')]
        simp [hm]
      · have hm' : z ∉ (I.filter (fun i => decide (i < v))).toFinset := by
          simp [hm]
        rw [Finset.union_comm, ← Finset.insert_eq, Finset.sum_insert hm', add_comm]
        simp [hm, hz]
    · have e2 : ([z].filter (fun i => decide (i < v))).toFinset = ∅ := by simp [hz]
      rw [e2, Finset.union_empty]
      simp [hz]

/-- A double range as one range. -/
theorem range_prod {β : Type} (A r : ℕ) (g : ℕ → ℕ → β) :
    (List.range A).flatMap (fun j => (List.range r).map (fun l => g j l))
      = (List.range (A * r)).map (fun c => g (c / r) (c % r)) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    apply List.map_congr_left
    intro l hl
    have hl' := List.mem_range.mp hl
    have hr : 0 < r := by omega
    show g A l = g ((A * r + l) / r) ((A * r + l) % r)
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hl', Nat.mod_eq_of_lt hl', Nat.zero_add]

theorem esym_zero_cons (k : ℕ) (l : List ℤ) : esym k (0 :: l) = esym k l := by
  cases k with
  | zero => simp [esym]
  | succ k => rw [esym]; ring

/-- Inputs that do not count may be replaced by zeros. -/
theorem esym_filter (k : ℕ) (I : List ℕ) (p : ℕ → Bool) (f : ℕ → ℤ) :
    esym k ((I.filter p).map f) = esym k (I.map (fun i => if p i = true then f i else 0)) := by
  induction I generalizing k with
  | nil => rfl
  | cons i I ih =>
    rw [List.filter_cons, List.map_cons]
    cases h : p i
    · simp only [Bool.false_eq_true, ite_false]
      rw [esym_zero_cons, ih]
    · simp only [ite_true, List.map_cons]
      cases k with
      | zero => simp [esym]
      | succ k => rw [esym, esym, ih, ih]

end listlemmas

/-! # The evaluator, part 4: wire values modulo `M` on the circuit -/

section evaluator

open PEqualNP.CircuitLowerBounds

theorem fin_map_range {β : Type} (k : ℕ) (G : ℕ → β) :
    (List.finRange k).map (fun i => G i.val) = (List.range k).map G := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem fin_flatMap_range {β : Type} (k : ℕ) (H : ℕ → List β) :
    (List.finRange k).flatMap (fun i => H i.val) = (List.range k).flatMap H := by
  rw [List.flatMap_def, List.flatMap_def, fin_map_range k H]

/-- The hash sets of the seed of a number, as one range. -/
theorem hsets_range (w r a : ℕ) (D : List ℕ) :
    hsets (seedOf w r a) D
      = (List.range ((w + 2) * r)).map
          (fun c => D.filter (fun i => hsel w r a (c / r) (c % r) i)) := by
  unfold hsets
  have e : ∀ j : Fin (w + 2), (List.finRange r).map (fun l => hashSet (seedOf w r a) j l D)
      = (List.range r).map (fun l => D.filter (fun i => hsel w r a j.val l i)) := by
    intro j
    rw [← fin_map_range r (fun l => D.filter (fun i => hsel w r a j.val l i))]
    apply List.map_congr_left
    intro l _
    unfold hashSet
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_43
    apply List.filter_congr
    intro i _
    exact (hsel_spec w r a j l i).symm
  rw [List.flatMap_congr (fun j _ => e j),
    fin_flatMap_range (w + 2)
      (fun j => (List.range r).map (fun l => D.filter (fun i => hsel w r a j l i))),
    range_prod]

variable (M m n w r a : ℕ) (C : Circuit) (x : List Bool) (tM : ℕ → ℕ) (tS : ℕ → ℕ → ℕ)

/-- The sum of the values over hash set number `c` of the earlier inputs. -/
def setSum (val : ℕ → ℕ) (I : List ℕ) (v c : ℕ) : ℕ :=
  sumR I.length (fun p => if firstB I v p = true ∧ hsel w r a (c / r) (c % r) (I.getD p 0) = true
    then val (I.getD p 0) else 0)

/-- The size of hash set number `c`. -/
def setLen (I : List ℕ) (v c : ℕ) : ℕ :=
  sumR I.length (fun p => if firstB I v p = true ∧ hsel w r a (c / r) (c % r) (I.getD p 0) = true
    then 1 else 0)

/-- The amplified parity test of hash set number `c`. -/
def facN (val : ℕ → ℕ) (t : ℕ) (I : List ℕ) (v c : ℕ) : ℕ :=
  QtM M t (subM M 1 (setSum w r a val I v c))

/-- The value of the wire of prime number `s` of a `mod` gate. -/
noncomputable def subN (val : ℕ → ℕ) (I : List ℕ) (v s : ℕ) : ℕ :=
  prodM M (eAt m s) (fun i => QtM M (tS s v) (subM M 1
    ((esN M (fun p => if I.getD p 0 < v then val (I.getD p 0) else 0) I.length
      (qAt m s ^ i) 0) ^ (qAt m s - 1))))

/-- The value of a gate from the values of the earlier wires. -/
noncomputable def gateN (val : ℕ → ℕ) (v : ℕ) : ℕ :=
  match (gAt n C v).op with
  | GateOp.and =>
    if (gAt n C v).inputs.all (fun k => decide (k < v)) = true then
      prodM M ((w + 2) * r) (fun c =>
        if setLen w r a (gAt n C v).inputs v c % 2 = 0
        then facN M w r a val (tM v) (gAt n C v).inputs v c
        else subM M 1 (facN M w r a val (tM v) (gAt n C v).inputs v c))
    else 0
  | GateOp.or => subM M 1 (prodM M ((w + 2) * r)
      (fun c => facN M w r a val (tM v) (gAt n C v).inputs v c))
  | GateOp.not =>
    if 0 < (gAt n C v).inputs.length ∧ (gAt n C v).inputs.getD 0 0 < v
    then subM M 1 (val ((gAt n C v).inputs.getD 0 0)) else 1 % M
  | GateOp.maj => 0
  | GateOp.mod _ => prodM M (qsL m).length (fun s => subN M m tS val (gAt n C v).inputs v s)

/-- The value of an input wire. -/
def inpN (v : ℕ) : ℕ := if v < n ∧ x.getD v false = true then 1 % M else 0

/-- The value of wire `v`, correct when its depth is at most `j`. -/
noncomputable def NV : ℕ → ℕ → ℕ
  | 0, v => inpN M n x v
  | j + 1, v =>
    if v < n then inpN M n x v
    else if v < n + C.gates.length then gateN M m n w r a C tM tS (NV j) v else 0

end evaluator

/-! # The evaluator, part 5: the values are the fixed point modulo `M` -/

section evspec

open PEqualNP.CircuitLowerBounds

variable (M m n w r a : ℕ) (C : Circuit) (x : List Bool) (tM : ℕ → ℕ) (tS : ℕ → ℕ → ℕ)

/-- The 0/1 values of the input wires. -/
def w0x (w r : ℕ) (x : List Bool) : Wr w r → ℤ :=
  fun k => if x.getD k.2.1 false = true then 1 else 0

private theorem wm__gh_jkivilin_cd1b96a8_43 : True := trivial

theorem length_filter_ite (D : List ℕ) (sel : ℕ → Bool) :
    (D.filter sel).length = (D.map (fun i => if sel i = true then 1 else 0)).sum := by
  induction D with
  | nil => rfl
  | cons i D ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    cases h : sel i <;> simp
    omega

theorem setLen_eq (I : List ℕ) (v c : ℕ) :
    setLen w r a I v c
      = ((effIn I v).filter (fun i => hsel w r a (c / r) (c % r) i)).length := by
  rw [length_filter_ite]
  unfold effIn
  rw [dedup_sum I v (fun i => if hsel w r a (c / r) (c % r) i = true then 1 else 0)]
  unfold setLen
  rw [sumR_eq]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : firstB I v p = true
  · by_cases h2 : hsel w r a (c / r) (c % r) (I.getD p 0) = true
    · rw [ifp _ _ ⟨h1, h2⟩, ifp _ _ h1, ifp _ _ h2]
    · rw [ifn _ _ (fun h => h2 h.2), ifp _ _ h1, ifn _ _ h2]
  · rw [ifn _ _ (fun h => h1 h.1), ifn _ _ h1]

theorem setSum_cast (Zm : ℕ → ℤ) (val : ℕ → ℕ) (I : List ℕ) (v c : ℕ)
    (hval : ∀ i ∈ I, i < v → (val i : ZMod M) = ((Zm i : ℤ) : ZMod M)) :
    ((setSum w r a val I v c : ℕ) : ZMod M)
      = (((((effIn I v).filter (fun i => hsel w r a (c / r) (c % r) i)).map Zm).sum : ℤ)
          : ZMod M) := by
  rw [sum_filter_ite]
  unfold effIn
  rw [dedup_sum I v (fun i => if hsel w r a (c / r) (c % r) i = true then Zm i else 0)]
  unfold setSum
  rw [sumR_eq, Nat.cast_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpl := Finset.mem_range.mp hp
  by_cases h1 : firstB I v p = true
  · have hlt : I.getD p 0 < v := by
      unfold firstB at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1
    have hmem : I.getD p 0 ∈ I := by
      rw [List.getD_eq_getElem _ _ hpl]
      exact List.getElem_mem hpl
    by_cases h2 : hsel w r a (c / r) (c % r) (I.getD p 0) = true
    · rw [ifp _ _ ⟨h1, h2⟩, ifp _ _ h1, ifp _ _ h2]
      exact hval _ hmem hlt
    · rw [ifn _ _ (fun h => h2 h.2), ifp _ _ h1, ifn _ _ h2]
      simp
  · rw [ifn _ _ (fun h => h1 h.1), ifn _ _ h1]
    simp

/-- One amplified parity test: the number and the integer agree modulo `M`. -/
theorem fac_cast (hM : 0 < M) (Zf : Wr w r → ℤ) (val : ℕ → ℕ) (t : ℕ) (I : List ℕ) (v c : ℕ)
    (hval : ∀ i ∈ I, i < v →
      (val i : ZMod M) = ((Zf ((seedOf w r a, i, 0) : Wr w r) : ℤ) : ZMod M)) :
    ((facN M w r a val t I v c : ℕ) : ZMod M)
      = ((Qt t (1 - ((((effIn I v).filter (fun i => hsel w r a (c / r) (c % r) i)).map
          (fun k => ((seedOf w r a, k, 0) : Wr w r))).map Zf).sum ^ (2 - 1)) : ℤ) : ZMod M) := by
  unfold facN
  apply cast_QtM M hM
  rw [cast_subM M hM,
    setSum_cast M w r a (fun i => Zf ((seedOf w r a, i, 0) : Wr w r)) val I v c hval,
    List.map_map]
  push_cast
  simp [Function.comp_def]

/-- The value of the wire of prime number `s` of a `mod` gate. -/
theorem subN_cast (hM : 0 < M) (Zf : Wr w r → ℤ) (val : ℕ → ℕ) (I : List ℕ) (v s t : ℕ)
    (ht : tS s v = t)
    (hval : ∀ i ∈ I, i < v →
      (val i : ZMod M) = ((Zf ((seedOf w r a, i, 0) : Wr w r) : ℤ) : ZMod M)) :
    ((subN M m tS val I v s : ℕ) : ZMod M)
      = ((Form.valZ (ppForm (qAt m s) (eAt m s) t (inW (seedOf w r a) I v)) Zf : ℤ)
          : ZMod M) := by
  unfold subN
  rw [cast_prodM, valZ_ppForm, Int.cast_list_prod, List.map_map, ht]
  congr 1
  apply List.map_congr_left
  intro i _
  show _ = ((Qt t (1 - esym (qAt m s ^ i) ((inW (seedOf w r a) I v).map Zf) ^ (qAt m s - 1)) : ℤ)
    : ZMod M)
  apply cast_QtM M hM
  rw [cast_subM M hM]
  have e1 : (inW (seedOf w r a) I v).map Zf
      = (I.filter (fun i => decide (i < v))).map
          (fun i => Zf ((seedOf w r a, i, 0) : Wr w r)) := by
    unfold inW
    rw [List.map_map]
    rfl
  rw [e1, esym_filter]
  obtain ⟨zs, hzs⟩ : ∃ zs : List ℤ, zs = I.map (fun i => if decide (i < v) = true
      then Zf ((seedOf w r a, i, 0) : Wr w r) else 0) := ⟨_, rfl⟩
  have hlen : zs.length = I.length := by rw [hzs, List.length_map]
  have hz : ∀ p, p < zs.length →
      ((if I.getD p 0 < v then val (I.getD p 0) else 0 : ℕ) : ZMod M)
        = ((zs.getD p 0 : ℤ) : ZMod M) := by
    intro p hp
    have hp' : p < I.length := by omega
    have hmem : I.getD p 0 ∈ I := by
      rw [List.getD_eq_getElem _ _ hp']
      exact List.getElem_mem hp'
    have e : zs.getD p 0 = if decide (I.getD p 0 < v) = true
        then Zf ((seedOf w r a, I.getD p 0, 0) : Wr w r) else 0 := by
      rw [List.getD_eq_getElem _ _ hp]
      simp only [hzs, List.getElem_map]
      rw [List.getD_eq_getElem _ _ hp']
    rw [e]
    by_cases h : I.getD p 0 < v
    · rw [ifp _ _ h, ifp _ _ (decide_eq_true h)]
      exact hval _ hmem h
    · rw [ifn _ _ h, ifn _ _ (fun h' => h (of_decide_eq_true h'))]
      simp
  have hes := cast_esN M zs (fun p => if I.getD p 0 < v then val (I.getD p 0) else 0) hz
    (qAt m s ^ i) 0
  rw [hlen, List.drop_zero] at hes
  rw [← hzs]
  push_cast
  rw [hes]

/-- The evaluator computes the wire values modulo `M`. -/
theorem nv_spec (hM : 0 < M) (R : ℕ) (τ : ℕ → ℕ) (dmax : ℕ)
    (hRP : (qsL m).length + 1 ≤ R)
    (hrank : ∀ (σ : Seed w r) (v s : ℕ), dep C n v ≤ dmax →
      rkW m n C ((σ, v, s) : Wr w r) ≤ R)
    (htM : ∀ v, tM v = τ (rkW m n C ((seedOf w r a, v, 0) : Wr w r)))
    (htS : ∀ s v, tS s v = τ (rkW m n C ((seedOf w r a, v, s + 1) : Wr w r))) :
    ∀ j, j ≤ dmax → ∀ v, (v < n ∨ n + C.gates.length ≤ v ∨ dep C n v ≤ j) →
      ((NV M m n w r a C x tM tS j v : ℕ) : ZMod M)
        = ((Zval (rkW m n C) (fun _ t i => gForm m n C t i) τ (w0x w r x) R
            ((seedOf w r a, v, 0) : Wr w r) : ℤ) : ZMod M) := by
  obtain ⟨Zf, hZf⟩ : ∃ Zf : Wr w r → ℤ,
      Zf = Zval (rkW m n C) (fun _ t i => gForm m n C t i) τ (w0x w r x) R := ⟨_, rfl⟩
  rw [← hZf]
  have hGrank : ∀ (ρ t : ℕ) (i : Wr w r), rkW m n C i = ρ → ∀ p ∈ gForm m n C t i, ∀ k ∈ p.2,
      rkW m n C k < ρ := by
    intro ρ t i hρ
    subst hρ
    exact gForm_rank m n C t i
  have hfix : ∀ i : Wr w r, 1 ≤ rkW m n C i → rkW m n C i ≤ R →
      Zf i = Form.valZ (gForm m n C (τ (rkW m n C i)) i) Zf := by
    intro i h1 h2
    rw [hZf]
    exact Zval_eq (rkW m n C) (fun _ t i => gForm m n C t i) τ (w0x w r x) hGrank i R h1 h2
  have hzero : ∀ i : Wr w r, rkW m n C i = 0 → Zf i = w0x w r x i := by
    intro i h
    rw [hZf]
    exact Zval_zero _ _ τ _ i R h
  have hin : ∀ j v, v < n → ((NV M m n w r a C x tM tS j v : ℕ) : ZMod M)
      = ((Zf ((seedOf w r a, v, 0) : Wr w r) : ℤ) : ZMod M) := by
    intro j v hv
    have e1 : NV M m n w r a C x tM tS j v = inpN M n x v := by
      cases j with
      | zero => rfl
      | succ j =>
        show (if v < n then _ else _) = _
        rw [ifp _ _ hv]
    have e2 : rkW m n C ((seedOf w r a, v, 0) : Wr w r) = 0 := by
      show (if v < n then 0 else _) = 0
      rw [ifp _ _ hv]
    rw [e1, hzero _ e2]
    unfold inpN w0x
    by_cases hb : x.getD v false = true
    · rw [ifp _ _ ⟨hv, hb⟩, ifp _ _ hb, ZMod.natCast_mod]
      simp
    · rw [ifn _ _ (fun h => hb h.2), ifn _ _ hb]
      simp
  have hout : ∀ j v, n + C.gates.length ≤ v → ((NV M m n w r a C x tM tS j v : ℕ) : ZMod M)
      = ((Zf ((seedOf w r a, v, 0) : Wr w r) : ℤ) : ZMod M) := by
    intro j v hv
    have e1 : NV M m n w r a C x tM tS j v = 0 := by
      cases j with
      | zero =>
        show inpN M n x v = 0
        unfold inpN
        rw [ifn _ _ (fun h => by omega)]
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_44
      | succ j =>
        show (if v < n then _ else if v < n + C.gates.length then _ else 0) = 0
        rw [ifn _ _ (by omega), ifn _ _ (by omega)]
    have e2 : 1 ≤ rkW m n C ((seedOf w r a, v, 0) : Wr w r) := by
      show 1 ≤ (if v < n then 0 else if v < n + C.gates.length then _ else (qsL m).length + 1)
      rw [ifn _ _ (by omega), ifn _ _ (by omega)]
      omega
    have e2' : rkW m n C ((seedOf w r a, v, 0) : Wr w r) ≤ R := by
      show (if v < n then 0 else if v < n + C.gates.length then _ else (qsL m).length + 1) ≤ R
      rw [ifn _ _ (by omega), ifn _ _ (by omega)]
      exact hRP
    have e3 : ∀ t, gForm m n C t ((seedOf w r a, v, 0) : Wr w r) = [] := by
      intro t
      show (if n ≤ v ∧ v < n + C.gates.length then _ else []) = []
      rw [ifn _ _ (fun h => by omega)]
    rw [e1, hfix _ e2 e2', e3]
    simp [Form.valZ]
  intro j
  induction j with
  | zero =>
    intro _ v hv
    by_cases h1 : v < n
    · exact hin 0 v h1
    · by_cases h2 : n + C.gates.length ≤ v
      · exact hout 0 v h2
      · exfalso
        have hd : dep C n v ≤ 0 := by
          rcases hv with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        have := dep_gate_pos C n (v - n) (by omega)
        rw [show n + (v - n) = v by omega] at this
        omega
  | succ j ih =>
    intro hj v hv
    by_cases h1 : v < n
    · exact hin _ v h1
    by_cases h2 : n + C.gates.length ≤ v
    · exact hout _ v h2
    have hd : dep C n v ≤ j + 1 := by
      rcases hv with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    obtain ⟨k, hk⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
    have hkl : k < C.gates.length := by omega
    have hg : gAt n C v = C.gates[k] := by rw [hk]; exact gAt_eq n C k hkl
    have hval : ∀ i ∈ (gAt n C v).inputs, i < v →
        ((NV M m n w r a C x tM tS j i : ℕ) : ZMod M)
          = ((Zf ((seedOf w r a, i, 0) : Wr w r) : ℤ) : ZMod M) := by
      intro i hi hlt
      apply ih (by omega)
      by_cases h3 : i < n
      · left; exact h3
      · right; right
        have := dep_lt C n k i hkl (by rw [← hg]; exact hi) (by omega)
        rw [← hk] at this
        omega
    have e1 : NV M m n w r a C x tM tS (j + 1) v
        = gateN M m n w r a C tM tS (NV M m n w r a C x tM tS j) v := by
      show (if v < n then _ else if v < n + C.gates.length then _ else 0) = _
      rw [ifn _ _ h1, ifp _ _ (by omega)]
    have e2 : 1 ≤ rkW m n C ((seedOf w r a, v, 0) : Wr w r) := by
      show 1 ≤ (if v < n then 0 else if v < n + C.gates.length then _ + 1 else _)
      rw [ifn _ _ h1, ifp _ _ (by omega)]
      omega
    have e3 : gForm m n C (τ (rkW m n C ((seedOf w r a, v, 0) : Wr w r)))
        ((seedOf w r a, v, 0) : Wr w r)
        = mainForm m (tM v) (seedOf w r a) v (gAt n C v).inputs (gAt n C v).op := by
      rw [htM v]
      show (if n ≤ v ∧ v < n + C.gates.length then _ else []) = _
      rw [ifp _ _ ⟨by omega, by omega⟩]
    rw [e1, hfix _ e2 (hrank _ v 0 (by omega)), e3]
    unfold gateN
    obtain ⟨I, hI⟩ : ∃ I, I = (gAt n C v).inputs := ⟨_, rfl⟩
    rw [← hI] at hval ⊢
    have hfacs : ∀ F : ℤ → ℤ, ((setsW (seedOf w r a) I v).map
        (fun S => F (Qt (tM v) (1 - (S.map Zf).sum ^ (2 - 1)))))
        = (List.range ((w + 2) * r)).map (fun c => F (Qt (tM v)
            (1 - ((((effIn I v).filter (fun i => hsel w r a (c / r) (c % r) i)).map
              (fun k => ((seedOf w r a, k, 0) : Wr w r))).map Zf).sum ^ (2 - 1)))) := by
      intro F
      unfold setsW
      rw [hsets_range, List.map_map, List.map_map]
      rfl
    cases hop : (gAt n C v).op with
    | and =>
      show ((if I.all (fun k => decide (k < v)) = true then _ else 0 : ℕ) : ZMod M)
        = ((Form.valZ (if ∀ k ∈ I, k < v then andForm (tM v) (setsW (seedOf w r a) I v) else [])
            Zf : ℤ) : ZMod M)
      by_cases hall : ∀ k ∈ I, k < v
      · have hall' : I.all (fun k => decide (k < v)) = true :=
          List.all_eq_true.mpr (fun k hk => decide_eq_true (hall k hk))
        rw [ifp _ _ hall, ifp _ _ hall', cast_prodM, valZ_andForm, Int.cast_list_prod,
          List.map_map]
        have e : (setsW (seedOf w r a) I v).map
            ((Int.cast : ℤ → ZMod M) ∘ fun S => if S.length % 2 = 0
              then Qt (tM v) (1 - (S.map Zf).sum ^ (2 - 1))
              else 1 - Qt (tM v) (1 - (S.map Zf).sum ^ (2 - 1)))
            = (List.range ((w + 2) * r)).map (fun c =>
                ((if setLen w r a I v c % 2 = 0
                  then facN M w r a (NV M m n w r a C x tM tS j) (tM v) I v c
                  else subM M 1 (facN M w r a (NV M m n w r a C x tM tS j) (tM v) I v c) : ℕ)
                  : ZMod M)) := by
          unfold setsW
          rw [hsets_range, List.map_map, List.map_map]
          apply List.map_congr_left
          intro c _
          simp only [Function.comp, List.length_map]
          rw [← setLen_eq w r a I v c]
          have hf := fac_cast M w r a hM Zf (NV M m n w r a C x tM tS j) (tM v) I v c hval
          by_cases hp : setLen w r a I v c % 2 = 0
          · rw [ifp _ _ hp, ifp _ _ hp, hf]
          · rw [ifn _ _ hp, ifn _ _ hp, cast_subM M hM, hf]
            push_cast
            rfl
        rw [e]
      · have hall' : ¬ (I.all (fun k => decide (k < v)) = true) := by
          intro h
          exact hall (fun k hk => of_decide_eq_true (List.all_eq_true.mp h k hk))
        rw [ifn _ _ hall, ifn _ _ hall']
        simp [Form.valZ]
    | or =>
      show ((subM M 1 (prodM M ((w + 2) * r)
          (fun c => facN M w r a (NV M m n w r a C x tM tS j) (tM v) I v c)) : ℕ) : ZMod M)
        = ((Form.valZ (orForm (tM v) (setsW (seedOf w r a) I v)) Zf : ℤ) : ZMod M)
      rw [cast_subM M hM, cast_prodM, valZ_orForm, hfacs (fun z => z)]
      push_cast
      rw [List.map_map]
      congr 2
      apply List.map_congr_left
      intro c _
      exact fac_cast M w r a hM Zf (NV M m n w r a C x tM tS j) (tM v) I v c hval
    | not =>
      show ((if 0 < I.length ∧ I.getD 0 0 < v
          then subM M 1 (NV M m n w r a C x tM tS j (I.getD 0 0)) else 1 % M : ℕ) : ZMod M)
        = ((Form.valZ (match I with
            | [] => Form.one
            | i0 :: _ => if i0 < v then Form.sub1 (Form.var ((seedOf w r a, i0, 0) : Wr w r))
                else Form.one) Zf : ℤ) : ZMod M)
      cases I with
      | nil =>
        rw [ifn _ _ (fun h => by simp at h), ZMod.natCast_mod]
        show _ = ((Form.valZ Form.one Zf : ℤ) : ZMod M)
        rw [valZ_one]
        simp
      | cons i0 I' =>
        show ((if 0 < (i0 :: I').length ∧ i0 < v then _ else 1 % M : ℕ) : ZMod M)
          = ((Form.valZ (if i0 < v then Form.sub1 (Form.var ((seedOf w r a, i0, 0) : Wr w r))
              else Form.one) Zf : ℤ) : ZMod M)
        by_cases h0 : i0 < v
        · rw [ifp _ _ ⟨by simp, h0⟩, ifp _ _ h0, cast_subM M hM, valZ_sub1, valZ_var]
          show _ - ((NV M m n w r a C x tM tS j i0 : ℕ) : ZMod M) = _
          rw [hval i0 List.mem_cons_self h0]
          simp
        · rw [ifn _ _ (fun h => h0 h.2), ifn _ _ h0, valZ_one, ZMod.natCast_mod]
          simp
    | maj =>
      show (((0 : ℕ) : ZMod M)) = ((Form.valZ ([] : Form (Wr w r)) Zf : ℤ) : ZMod M)
      simp [Form.valZ]
    | mod q =>
      show ((prodM M (qsL m).length
          (fun s => subN M m tS (NV M m n w r a C x tM tS j) I v s) : ℕ) : ZMod M)
        = ((Form.valZ (prodF ((List.range (qsL m).length).map
            (fun s => Form.var ((seedOf w r a, v, s + 1) : Wr w r)))) Zf : ℤ) : ZMod M)
      rw [cast_prodM, valZ_prodF, Int.cast_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s hs
      have hsP := List.mem_range.mp hs
      simp only [Function.comp, valZ_var]
      have hcond : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true
          ∧ s < (qsL m).length := ⟨by omega, by omega, by rw [hop]; rfl, hsP⟩
      have r1 : 1 ≤ rkW m n C ((seedOf w r a, v, s + 1) : Wr w r) := by
        show 1 ≤ (if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true
          ∧ s < (qsL m).length then _ + 1 else 1)
        rw [ifp _ _ hcond]
        omega
      have r2 : ∀ t, gForm m n C t ((seedOf w r a, v, s + 1) : Wr w r)
          = ppForm (qAt m s) (eAt m s) t (inW (seedOf w r a) (gAt n C v).inputs v) := by
        intro t
        show (if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true
          ∧ s < (qsL m).length then _ else []) = _
        rw [ifp _ _ hcond]
      rw [hfix _ r1 (hrank _ v (s + 1) (by omega)), r2, ← hI]
      exact subN_cast M m w r a tS hM Zf (NV M m n w r a C x tM tS j) I v s _ (htS s v) hval

end evspec

/-! # The evaluator, part 6: the value of the polynomial at a point -/

section point

open PEqualNP.CircuitLowerBounds

variable (M m n w r : ℕ) (C : Circuit) (x : List Bool) (tM : ℕ → ℕ) (tS : ℕ → ℕ → ℕ)

/-- The value of the polynomial at the point `x`, modulo `M`: the sum over the canonical
seed numbers of the value of the output wire. -/
noncomputable def PT (dmax : ℕ) : ℕ :=
  sumR (2 ^ Kpos w r)
    (fun a => if canonB w r a = true then NV M m n w r a C x tM tS dmax C.output else 0) % M

private theorem wm__gh_jkivilin_cd1b96a8_44 : True := trivial

theorem valZ_topForm (Zf : Wr w r → ℤ) :
    Form.valZ (topForm C w r) Zf = ∑ σ : Seed w r, Zf ((σ, C.output, 0) : Wr w r) := by
  unfold topForm
  have key : ∀ L : List (Seed w r),
      Form.valZ (L.map (fun σ => ((1 : ℤ), [((σ, C.output, 0) : Wr w r)]))) Zf
        = (L.map (fun σ => Zf ((σ, C.output, 0) : Wr w r))).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons σ L ih =>
      rw [List.map_cons, valZ_cons, ih]
      simp
  rw [key, Finset.sum_map_toList]

/-- The wires of the top form have rank at most `R`. -/
theorem top_rank (R dmax : ℕ) (hRP : (qsL m).length + 1 ≤ R)
    (hrank : ∀ (σ : Seed w r) (v s : ℕ), dep C n v ≤ dmax →
      rkW m n C ((σ, v, s) : Wr w r) ≤ R)
    (hd : C.output < n ∨ n + C.gates.length ≤ C.output ∨ dep C n C.output ≤ dmax) :
    Form.rankLe (rkW m n C) (topForm C w r) R := by
  intro p hp k hk
  unfold topForm at hp
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hp
  have e : k = (σ, C.output, 0) := by simpa using hk
  rw [e]
  rcases hd with h | h | h
  · show (if C.output < n then 0 else _) ≤ R
    rw [ifp _ _ h]
    exact Nat.zero_le _
  · show (if C.output < n then 0 else if C.output < n + C.gates.length then _
      else (qsL m).length + 1) ≤ R
    rw [ifn _ _ (by omega), ifn _ _ (by omega)]
    exact hRP
  · exact hrank σ C.output 0 h

/-- The point value is the value of the final form modulo `M`. -/
theorem pt_spec (hM : 0 < M) (R : ℕ) (τ : ℕ → ℕ) (hx : x.length = n) (dmax : ℕ)
    (hRP : (qsL m).length + 1 ≤ R)
    (hrank : ∀ (σ : Seed w r) (v s : ℕ), dep C n v ≤ dmax →
      rkW m n C ((σ, v, s) : Wr w r) ≤ R)
    (htM : ∀ (σ : Seed w r) (v : ℕ), tM v = τ (rkW m n C ((σ, v, 0) : Wr w r)))
    (htS : ∀ (σ : Seed w r) (s v : ℕ), tS s v = τ (rkW m n C ((σ, v, s + 1) : Wr w r)))
    (hd : C.output < n ∨ n + C.gates.length ≤ C.output ∨ dep C n C.output ≤ dmax) :
    ((PT M m n w r C x tM tS dmax : ℕ) : ZMod M)
      = ((Form.val (finG m n C w r R τ) (uAll m n C x) : ℤ) : ZMod M) := by
  have hGrank : ∀ (ρ t : ℕ) (i : Wr w r), rkW m n C i = ρ → ∀ p ∈ gForm m n C t i, ∀ k ∈ p.2,
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_45
      rkW m n C k < ρ := by
    intro ρ t i hρ
    subst hρ
    exact gForm_rank m n C t i
  have hE0 : Form.rankLe (rkW m n C) (finG m n C w r R τ) 0 :=
    elimT_rank (rkW m n C) (fun _ t i => gForm m n C t i) τ hGrank R _
      (top_rank m n w r C R dmax hRP hrank hd)
  have s1 : Form.val (finG m n C w r R τ) (uAll m n C x)
      = Form.valZ (finG m n C w r R τ) (w0x w r x) := by
    rw [← valZ_bool]
    apply valZ_congr
    intro p hp k hk
    obtain ⟨h0, hv⟩ := rk_zero m n C k (Nat.le_zero.mp (hE0 p hp k hk))
    obtain ⟨σ, v, sub⟩ := k
    simp only at h0 hv
    subst h0
    have e : uAll m n C x ((σ, v, 0) : Wr w r) = x.getD v false := by
      show uMain C σ x v = _
      unfold uMain wiresR
      rw [snoc_prefix (fun (g' : Gate) W => gateR σ g'.op g'.inputs W) false _ _ v
        (by rw [hx]; exact hv)]
    rw [e]
    rfl
  have s2 : Form.valZ (finG m n C w r R τ) (w0x w r x)
      = Form.valZ (topForm C w r)
          (Zval (rkW m n C) (fun _ t i => gForm m n C t i) τ (w0x w r x) R) :=
    elimT_valZ (rkW m n C) (fun _ t i => gForm m n C t i) τ (w0x w r x) R (topForm C w r)
  rw [s1, s2, valZ_topForm, Int.cast_sum,
    sum_seeds w r (fun σ => ((Zval (rkW m n C) (fun _ t i => gForm m n C t i) τ (w0x w r x) R
      ((σ, C.output, 0) : Wr w r) : ℤ) : ZMod M))]
  unfold PT
  rw [ZMod.natCast_mod, sumR_eq, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hc : canonB w r a = true
  · rw [ifp _ _ hc, ifp _ _ hc]
    exact nv_spec M m n w r a C x tM tS hM R τ dmax hRP hrank (fun v => htM _ v)
      (fun s v => htS _ s v) dmax (le_refl _) C.output hd
  · rw [ifn _ _ hc, ifn _ _ hc]
    simp

end point

/-! # The evaluator, part 7: the coefficient of a set by interpolation over numbers -/

section coefficient

open Finset

/-- The positions of the ones of a word. -/
def onesOf (s : List Bool) : List ℕ := (List.range s.length).filter (fun v => s.getD v false)

/-- The point of the subset number `u` of the ones of `s`. -/
def xU (s : List Bool) (u : ℕ) : List Bool :=
  (List.range s.length).map (fun v => (List.range (onesOf s).length).any
    (fun i => decide ((onesOf s).getD i 0 = v) && u.testBit i))

/-- The number of ones among the low `h` bits. -/
def pcN (h u : ℕ) : ℕ := sumR h (fun i => if u.testBit i = true then 1 else 0)

/-- The set of the ones of a word. -/
def setL (n : ℕ) (s : List Bool) : Finset (Fin n) := univ.filter (fun v => s.getD v.val false = true)

/-- The subset number `u` of the ones of `s`. -/
def TU (n : ℕ) (s : List Bool) (u : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => (xU s u).getD v.val false = true)

private theorem wm__gh_jkivilin_cd1b96a8_45 : True := trivial

theorem onesOf_nodup (s : List Bool) : (onesOf s).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem onesOf_mem (s : List Bool) (v : ℕ) :
    v ∈ onesOf s ↔ v < s.length ∧ s.getD v false = true := by
  unfold onesOf
  rw [List.mem_filter, List.mem_range]

theorem onesOf_lt (s : List Bool) (i : ℕ) (hi : i < (onesOf s).length) :
    (onesOf s).getD i 0 < s.length := by
  rw [List.getD_eq_getElem _ _ hi]
  exact ((onesOf_mem s _).mp (List.getElem_mem hi)).1

theorem onesOf_inj (s : List Bool) (i i' : ℕ) (hi : i < (onesOf s).length)
    (hi' : i' < (onesOf s).length) (h : (onesOf s).getD i 0 = (onesOf s).getD i' 0) : i = i' := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  exact (List.Nodup.getElem_inj_iff (onesOf_nodup s)).mp h

theorem setL_mem (n : ℕ) (s : List Bool) (hs : s.length = n) (v : Fin n) :
    v ∈ setL n s ↔ ∃ i, i < (onesOf s).length ∧ (onesOf s).getD i 0 = v.val := by
  unfold setL
  rw [mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · intro h
    have hm : v.val ∈ onesOf s := (onesOf_mem s v.val).mpr ⟨by rw [hs]; exact v.2, h⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact he⟩
  · rintro ⟨i, hi, he⟩
    have hm : (onesOf s).getD i 0 ∈ onesOf s := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    rw [he] at hm
    exact ((onesOf_mem s _).mp hm).2

theorem TU_mem (n : ℕ) (s : List Bool) (hs : s.length = n) (u : ℕ) (v : Fin n) :
    v ∈ TU n s u ↔ ∃ i, i < (onesOf s).length ∧ (onesOf s).getD i 0 = v.val
      ∧ u.testBit i = true := by
  unfold TU xU
  rw [mem_filter]
  simp only [mem_univ, true_and]
  rw [List.getD_eq_getElem _ _ (by simp [hs]), List.getElem_map, List.getElem_range,
    List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨i, List.mem_range.mp hi, h.1, h.2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨i, List.mem_range.mpr hi, by
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, h2⟩⟩

theorem TU_sub (n : ℕ) (s : List Bool) (hs : s.length = n) (u : ℕ) : TU n s u ⊆ setL n s := by
  intro v hv
  obtain ⟨i, hi, h1, _⟩ := (TU_mem n s hs u v).mp hv
  exact (setL_mem n s hs v).mpr ⟨i, hi, h1⟩

/-- The positions of the ones as an embedding. -/
def onesE (n : ℕ) (s : List Bool) (hs : s.length = n) : Fin (onesOf s).length ↪ Fin n :=
  ⟨fun i => ⟨(onesOf s).getD i.val 0, by rw [← hs]; exact onesOf_lt s i.val i.2⟩,
    fun i i' h => Fin.ext (onesOf_inj s i.val i'.val i.2 i'.2 (by simpa using congrArg Fin.val h))⟩

theorem setL_eq_map (n : ℕ) (s : List Bool) (hs : s.length = n) :
    setL n s = (univ : Finset (Fin (onesOf s).length)).map (onesE n s hs) := by
  ext v
  rw [setL_mem n s hs, mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, mem_univ _, Fin.ext he⟩
  · rintro ⟨i, _, he⟩
    exact ⟨i.val, i.2, congrArg Fin.val he⟩

theorem TU_eq_map (n : ℕ) (s : List Bool) (hs : s.length = n) (u : ℕ) :
    TU n s u = (setOf (onesOf s).length u).map (onesE n s hs) := by
  ext v
  rw [TU_mem n s hs, mem_map]
  constructor
  · rintro ⟨i, hi, he, hb⟩
    exact ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, Fin.ext he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i.val, i.2, congrArg Fin.val he, (mem_filter.mp hi).2⟩

theorem setL_card (n : ℕ) (s : List Bool) (hs : s.length = n) :
    (setL n s).card = (onesOf s).length := by
  rw [setL_eq_map n s hs, card_map, card_univ, Fintype.card_fin]

theorem TU_card (n : ℕ) (s : List Bool) (hs : s.length = n) (u : ℕ) :
    (TU n s u).card = pcN (onesOf s).length u := by
  rw [TU_eq_map n s hs, card_map]
  unfold setOf pcN
  rw [card_filter, sumR_eq, ← Fin.sum_univ_eq_sum_range
    (fun i => if u.testBit i = true then 1 else 0)]

/-- The signed sum over the subsets of the ones is a signed sum over numbers. -/
theorem mobius_num (n : ℕ) (s : List Bool) (hs : s.length = n) (f : Finset (Fin n) → ℤ) :
    ∑ T ∈ (setL n s).powerset, (-1 : ℤ) ^ ((setL n s).card - T.card) * f T
      = ∑ u ∈ range (2 ^ (onesOf s).length),
          (-1 : ℤ) ^ ((onesOf s).length - pcN (onesOf s).length u) * f (TU n s u) := by
  symm
  refine Finset.sum_bij' (fun u _ => TU n s u)
    (fun T _ => codeM (univ.filter (fun i : Fin (onesOf s).length => onesE n s hs i ∈ T)))
    ?_ ?_ ?_ ?_ ?_
  · intro u _
    exact mem_powerset.mpr (TU_sub n s hs u)
  · intro T _
    exact mem_range.mpr (codeM_lt _)
  · intro u hu
    have e : (univ.filter (fun i : Fin (onesOf s).length => onesE n s hs i ∈ TU n s u))
        = setOf (onesOf s).length u := by
      ext i
      rw [mem_filter, TU_eq_map n s hs, mem_map' ]
      simp
    rw [e]
    exact codeM_setOf _ u (mem_range.mp hu)
  · intro T hT
    have hTS := mem_powerset.mp hT
    rw [TU_eq_map n s hs]
    ext v
    rw [mem_map]
    constructor
    · rintro ⟨i, hi, he⟩
      have := (mem_filter.mp hi).2
      rw [codeM_testBit] at this
      obtain ⟨hlt, hm⟩ := this
      have hm' := (mem_filter.mp hm).2
      rw [← he]
      exact hm'
    · intro hv
      have hvS := hTS hv
      rw [setL_eq_map n s hs, mem_map] at hvS
      obtain ⟨i, _, he⟩ := hvS
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
      rw [codeM_testBit]
      exact ⟨i.2, mem_filter.mpr ⟨mem_univ _, by rw [he]; exact hv⟩⟩
  · intro u _
    rw [setL_card n s hs, TU_card n s hs]

end coefficient

/-! # The evaluator, part 8: the coefficients and the table decide the circuit -/

section coefspec

open PEqualNP.CircuitLowerBounds Finset

variable (M m n w r : ℕ) (C : Circuit) (tM : ℕ → ℕ) (tS : ℕ → ℕ → ℕ)

/-- The coefficient of the set of the ones of `s`, computed on numbers modulo `M`. -/
noncomputable def cfN (dmax : ℕ) (s : List Bool) : ℕ :=
  sumR (2 ^ (onesOf s).length) (fun u =>
    if ((onesOf s).length - pcN (onesOf s).length u) % 2 = 0
    then PT M m n w r C (xU s u) tM tS dmax
    else subM M 0 (PT M m n w r C (xU s u) tM tS dmax)) % M

/-- The input of an input wire. -/
def gmapW (n w r : ℕ) : Wr w r → Option (Fin n) :=
  fun k => if h : k.2.1 < n then some ⟨k.2.1, h⟩ else none

/-- The point of a set. -/
def xL (n : ℕ) (T : Finset (Fin n)) : List Bool := (List.finRange n).map (fun v => decide (v ∈ T))

theorem xU_eq (s : List Bool) (hs : s.length = n) (u : ℕ) : xU s u = xL n (TU n s u) := by
  apply List.ext_getElem
  · simp [xU, xL, hs]
  · intro i h1 h2
    have hi : i < n := by simpa [xL] using h2
    have e : (xL n (TU n s u))[i] = decide ((⟨i, hi⟩ : Fin n) ∈ TU n s u) := by
      simp [xL]
    rw [e]
    unfold TU
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_filter]
    simp only [mem_univ, true_and]
    rw [List.getD_eq_getElem _ _ h1]

/-- The value of a form over the inputs at the point of a set. -/
theorem fT_sum (E : Form (Wr w r)) (hE0 : Form.rankLe (rkW m n C) E 0) (T : Finset (Fin n)) :
    Form.val E (uAll m n C (xL n T)) = ∑ A ∈ T.powerset, coefOf (gmapW n w r) E A := by
  have hxl : (xL n T).length = n := by simp [xL]
  have hg : ∀ p ∈ E, ∀ k ∈ p.2, ∃ i, gmapW n w r k = some i
      ∧ uAll m n C (xL n T) k = decide (i ∈ T) := by
    intro p hp k hk
    obtain ⟨h0, hv⟩ := rk_zero m n C k (Nat.le_zero.mp (hE0 p hp k hk))
    obtain ⟨σ, v, sub⟩ := k
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_46
    simp only at h0 hv
    subst h0
    refine ⟨⟨v, hv⟩, ?_, ?_⟩
    · unfold gmapW
      exact difp hv _ _
    · show uMain C σ (xL n T) v = _
      unfold uMain wiresR
      rw [snoc_prefix (fun (g' : Gate) W => gateR σ g'.op g'.inputs W) false _ _ v
          (by rw [hxl]; exact hv),
        List.getD_eq_getElem _ _ (by rw [hxl]; exact hv)]
      simp [xL]
  have h := val_eq_sum (gmapW n w r) (uAll m n C (xL n T)) (fun i => decide (i ∈ T)) E hg
  have e : (univ.filter (fun i : Fin n => decide (i ∈ T) = true)) = T := by
    ext i
    simp
  rw [e] at h
  exact h

/-- The numbers computed for a set are its coefficient modulo `M`. -/
theorem coef_spec (hM : 0 < M) (R : ℕ) (τ : ℕ → ℕ) (dmax : ℕ)
    (hRP : (qsL m).length + 1 ≤ R)
    (hrank : ∀ (σ : Seed w r) (v s : ℕ), dep C n v ≤ dmax →
      rkW m n C ((σ, v, s) : Wr w r) ≤ R)
    (htM : ∀ (σ : Seed w r) (v : ℕ), tM v = τ (rkW m n C ((σ, v, 0) : Wr w r)))
    (htS : ∀ (σ : Seed w r) (s v : ℕ), tS s v = τ (rkW m n C ((σ, v, s + 1) : Wr w r)))
    (hd : C.output < n ∨ n + C.gates.length ≤ C.output ∨ dep C n C.output ≤ dmax)
    (s : List Bool) (hs : s.length = n) :
    ((cfN M m n w r C tM tS dmax s : ℕ) : ZMod M)
      = ((coefOf (gmapW n w r) (finG m n C w r R τ) (setL n s) : ℤ) : ZMod M) := by
  have hGrank : ∀ (ρ t : ℕ) (i : Wr w r), rkW m n C i = ρ → ∀ p ∈ gForm m n C t i, ∀ k ∈ p.2,
      rkW m n C k < ρ := by
    intro ρ t i hρ
    subst hρ
    exact gForm_rank m n C t i
  have hE0 : Form.rankLe (rkW m n C) (finG m n C w r R τ) 0 :=
    elimT_rank (rkW m n C) (fun _ t i => gForm m n C t i) τ hGrank R _
      (top_rank m n w r C R dmax hRP hrank hd)
  have hint := coef_interp (fun T => Form.val (finG m n C w r R τ) (uAll m n C (xL n T)))
    (coefOf (gmapW n w r) (finG m n C w r R τ))
    (fun T => fT_sum m n w r C _ hE0 T) (setL n s)
  rw [hint, mobius_num n s hs]
  unfold cfN
  rw [ZMod.natCast_mod, sumR_eq, Nat.cast_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hp := pt_spec M m n w r C (xU s u) tM tS hM R τ (by simp [xU, hs]) dmax hRP hrank
    htM htS hd
  rw [← xU_eq n s hs u]
  by_cases he : ((onesOf s).length - pcN (onesOf s).length u) % 2 = 0
  · rw [ifp _ _ he, hp, Even.neg_one_pow (Nat.even_iff.mpr he), one_mul]
  · rw [ifn _ _ he, cast_subM M hM, hp, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
    push_cast
    ring

private theorem wm__gh_jkivilin_cd1b96a8_46 : True := trivial

theorem setL_bitsOf (j : ℕ) : setL n (bitsOf n j) = setOf n j := by
  unfold setL setOf bitsOf
  ext v
  rw [mem_filter, mem_filter, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range]

theorem xL_setOf (i : ℕ) : xL n (setOf n i) = bitsOf n i := by
  apply List.ext_getElem
  · simp [xL, bitsOf]
  · intro v h1 h2
    simp [xL, bitsOf, setOf]

end coefspec

/-! # The table decides the circuit -/

section decides

open PEqualNP.CircuitLowerBounds Finset

/-- Unsatisfiability is a statement about the indices below `2^n`. -/
theorem unsat_iff_bits (n : ℕ) (C : Circuit) :
    (∀ x : List Bool, x.length = n → C.eval x = false)
      ↔ ∀ i, i < 2 ^ n → C.eval (bitsOf n i) = false := by
  constructor
  · intro h i _
    exact h _ (by simp [bitsOf])
  · intro h x hx
    have h1 := bitsOf_numB x
    have h2 := numB_lt x
    rw [hx] at h1 h2
    rw [← h1]
    exact h _ h2

end decides

/-! # The evaluator with accessor functions (the form the calculus terms follow) -/

section evc

open PEqualNP.CircuitLowerBounds

/-- The code of a gate kind, as in the encoding of the statement. -/
def opCode : GateOp → ℕ
  | GateOp.and => 0
  | GateOp.or => 1
  | GateOp.not => 2
  | GateOp.maj => 3
  | GateOp.mod q => q + 4

variable (M n glen w r a P : ℕ) (qs es : ℕ → ℕ) (xb : ℕ → Bool) (opc : ℕ → ℕ)
  (ins : ℕ → List ℕ) (tM : ℕ → ℕ) (tS : ℕ → ℕ → ℕ)

def subNc (val : ℕ → ℕ) (I : List ℕ) (v s : ℕ) : ℕ :=
  prodM M (es s) (fun i => QtM M (tS s v) (subM M 1
    ((esN M (fun p => if I.getD p 0 < v then val (I.getD p 0) else 0) I.length
      (qs s ^ i) 0) ^ (qs s - 1))))

def gateNc (val : ℕ → ℕ) (v : ℕ) : ℕ :=
  if opc v = 0 then
    (if (List.range (ins v).length).all (fun p => decide ((ins v).getD p 0 < v)) = true then
      prodM M ((w + 2) * r) (fun c =>
        if setLen w r a (ins v) v c % 2 = 0
        then facN M w r a val (tM v) (ins v) v c
        else subM M 1 (facN M w r a val (tM v) (ins v) v c))
    else 0)
  else if opc v = 1 then
    subM M 1 (prodM M ((w + 2) * r) (fun c => facN M w r a val (tM v) (ins v) v c))
  else if opc v = 2 then
    (if 0 < (ins v).length ∧ (ins v).getD 0 0 < v
     then subM M 1 (val ((ins v).getD 0 0)) else 1 % M)
  else if opc v = 3 then 0
  else prodM M P (fun s => subNc M qs es tS val (ins v) v s)

def NVc : ℕ → ℕ → ℕ
  | 0, v => if v < n ∧ xb v = true then 1 % M else 0
  | j + 1, v =>
    if v < n then (if v < n ∧ xb v = true then 1 % M else 0)
    else if v < n + glen then gateNc M w r a P qs es opc ins tM tS (NVc j) v else 0

theorem all_range (I : List ℕ) (f : ℕ → Bool) :
    (List.range I.length).all (fun p => f (I.getD p 0)) = I.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h k hk
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hk
    have := h p (List.mem_range.mpr hp)
    rwa [List.getD_eq_getElem _ _ hp] at this
  · intro h p hp
    have hp' := List.mem_range.mp hp
    rw [List.getD_eq_getElem _ _ hp']
    exact h _ (List.getElem_mem hp')

/-- With the accessors of a circuit, this is the evaluator `NV`. -/
theorem NVc_eq (m : ℕ) (C : Circuit) (x : List Bool) : ∀ j v,
    NVc M n C.gates.length w r a (qsL m).length (qAt m) (eAt m) (fun v => x.getD v false)
        (fun v => opCode (gAt n C v).op) (fun v => (gAt n C v).inputs) tM tS j v
      = NV M m n w r a C x tM tS j v := by
  have hg : ∀ (val : ℕ → ℕ) (v : ℕ),
      gateNc M w r a (qsL m).length (qAt m) (eAt m) (fun v => opCode (gAt n C v).op)
          (fun v => (gAt n C v).inputs) tM tS val v
        = gateN M m n w r a C tM tS val v := by
    intro val v
    unfold gateNc gateN
    simp only [all_range (gAt n C v).inputs (fun k => decide (k < v))]
    cases (gAt n C v).op <;> simp [opCode, subNc, subN]
  intro j
  induction j with
  | zero => intro v; rfl
  | succ j ih =>
    intro v
    show (if v < n then _ else if v < n + C.gates.length then _ else 0)
      = (if v < n then _ else if v < n + C.gates.length then _ else 0)
    have e : (NVc M n C.gates.length w r a (qsL m).length (qAt m) (eAt m)
        (fun v => x.getD v false) (fun v => opCode (gAt n C v).op)
        (fun v => (gAt n C v).inputs) tM tS j) = NV M m n w r a C x tM tS j := funext ih
    rw [e, hg]
    rfl

/-- The point value over accessor functions. -/
def PTc (dmax out : ℕ) : ℕ :=
  sumR (2 ^ Kpos w r) (fun a => if canonB w r a = true
    then NVc M n glen w r a P qs es xb opc ins tM tS dmax out else 0) % M

/-- A bit of the point of the subset number `u` of the ones of `s`. -/
def xbU (s : List Bool) (u v : ℕ) : Bool :=
  decide (v < s.length) && (List.range (onesOf s).length).any
    (fun i => decide ((onesOf s).getD i 0 = v) && u.testBit i)

theorem xU_getD (s : List Bool) (u v : ℕ) : (xU s u).getD v false = xbU s u v := by
  unfold xU xbU
  by_cases hv : v < s.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
    simp [hv]
  · rw [List.getD_eq_default _ _ (by simpa using hv)]
    simp [hv]

/-- The coefficient over accessor functions. -/
def cfNc (dmax out : ℕ) (s : List Bool) : ℕ :=
  sumR (2 ^ (onesOf s).length) (fun u =>
    if ((onesOf s).length - pcN (onesOf s).length u) % 2 = 0
    then PTc M n glen w r P qs es (xbU s u) opc ins tM tS dmax out
    else subM M 0 (PTc M n glen w r P qs es (xbU s u) opc ins tM tS dmax out)) % M

theorem PTc_eq (m : ℕ) (C : Circuit) (x : List Bool) (dmax : ℕ) :
    PTc M n C.gates.length w r (qsL m).length (qAt m) (eAt m) (fun v => x.getD v false)
        (fun v => opCode (gAt n C v).op) (fun v => (gAt n C v).inputs) tM tS dmax C.output
      = PT M m n w r C x tM tS dmax := by
  unfold PTc PT
  congr 2
  funext a
  rw [NVc_eq]

theorem cfNc_eq (m : ℕ) (C : Circuit) (dmax : ℕ) (s : List Bool) :
    cfNc M n C.gates.length w r (qsL m).length (qAt m) (eAt m)
        (fun v => opCode (gAt n C v).op) (fun v => (gAt n C v).inputs) tM tS dmax C.output s
      = cfN M m n w r C tM tS dmax s := by
  unfold cfNc cfN
  congr 2
  funext u
  have e : (xbU s u) = (fun v => (xU s u).getD v false) := funext (fun v => (xU_getD s u v).symm)
  rw [e, PTc_eq]

theorem prodM_congr (k : ℕ) (f f' : ℕ → ℕ) (h : ∀ i, i < k → f i = f' i) :
    prodM M k f = prodM M k f' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : ∀ g : ℕ → ℕ, prodM M (k + 1) g = prodM M k g * g k % M := by
      intro g
      unfold prodM
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [e f, e f', ih (fun i hi => h i (by omega)), h k (by omega)]

/-- The evaluator reads the exponents only at gate wires (and `tS s` only for `s < P`). -/
theorem NVc_congr (tM' : ℕ → ℕ) (tS' : ℕ → ℕ → ℕ)
    (h : ∀ v, n ≤ v → v < n + glen → tM v = tM' v ∧ ∀ s, s < P → tS s v = tS' s v) :
    ∀ j v, NVc M n glen w r a P qs es xb opc ins tM tS j v
      = NVc M n glen w r a P qs es xb opc ins tM' tS' j v := by
  intro j
  induction j with
  | zero => intro v; rfl
  | succ j ih =>
    intro v
    show (if v < n then _ else if v < n + glen then _ else 0)
      = (if v < n then _ else if v < n + glen then _ else 0)
    by_cases h1 : v < n
    · rw [ifp _ _ h1, ifp _ _ h1]
    · rw [ifn _ _ h1, ifn _ _ h1]
      by_cases h2 : v < n + glen
      · rw [ifp _ _ h2, ifp _ _ h2]
        obtain ⟨hm, hs⟩ := h v (by omega) h2
        have e : NVc M n glen w r a P qs es xb opc ins tM tS j
            = NVc M n glen w r a P qs es xb opc ins tM' tS' j := funext ih
        unfold gateNc
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_47
        rw [e, hm]
        have e2 : prodM M P (fun s => subNc M qs es tS
              (NVc M n glen w r a P qs es xb opc ins tM' tS' j) (ins v) v s)
            = prodM M P (fun s => subNc M qs es tS'
              (NVc M n glen w r a P qs es xb opc ins tM' tS' j) (ins v) v s) := by
          apply prodM_congr
          intro s hsP
          unfold subNc
          rw [hs s hsP]
        rw [e2]
      · rw [ifn _ _ h2, ifn _ _ h2]

private theorem wm__gh_jkivilin_cd1b96a8_47 : True := trivial

theorem cfNc_congr (tM' : ℕ → ℕ) (tS' : ℕ → ℕ → ℕ)
    (h : ∀ v, n ≤ v → v < n + glen → tM v = tM' v ∧ ∀ s, s < P → tS s v = tS' s v)
    (dmax out : ℕ) (s : List Bool) :
    cfNc M n glen w r P qs es opc ins tM tS dmax out s
      = cfNc M n glen w r P qs es opc ins tM' tS' dmax out s := by
  have e : ∀ xb : ℕ → Bool, PTc M n glen w r P qs es xb opc ins tM tS dmax out
      = PTc M n glen w r P qs es xb opc ins tM' tS' dmax out := by
    intro xb
    unfold PTc
    congr 2
    funext a
    rw [NVc_congr M n glen w r a P qs es xb opc ins tM tS tM' tS' h]
  unfold cfNc
  congr 2
  funext u
  rw [e]

end evc

/-! # The parameters of the algorithm and its correctness on `C'` -/

section cprimeAlg

open PEqualNP.CircuitLowerBounds Finset

/-- The rank of a wire without the seed. -/
noncomputable def rkN (m n : ℕ) (C : Circuit) (v : ℕ) : ℕ → ℕ
  | 0 =>
    if v < n then 0
    else if v < n + C.gates.length then
      (dep C n v - 1) * ((qsL m).length + 3) + kOff (qsL m).length (gAt n C v).op + 1
    else (qsL m).length + 1
  | s + 1 =>
    if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length then
      (dep C n v - 1) * ((qsL m).length + 3) + s + 1
    else 1

theorem rkW_eq (m n : ℕ) (C : Circuit) {w r : ℕ} (σ : Seed w r) (v s : ℕ) :
    rkW m n C ((σ, v, s) : Wr w r) = rkN m n C v s := by
  cases s <;> rfl

/-- Wires of depth at most `J` have rank at most `J (P + 3) + P + 1`. -/
theorem rkN_le (m n : ℕ) (C : Circuit) (v s J : ℕ) (hd : dep C n v ≤ J) :
    rkN m n C v s ≤ J * ((qsL m).length + 3) + (qsL m).length + 1 := by
  have hmul : ∀ k, k < C.gates.length → v = n + k →
      (dep C n v - 1) * ((qsL m).length + 3) + ((qsL m).length + 3)
        ≤ J * ((qsL m).length + 3) := by
    intro k hk hv
    have h1 : 1 ≤ dep C n v := by rw [hv]; exact dep_gate_pos C n k hk
    have h2 : (dep C n v - 1) * ((qsL m).length + 3) + ((qsL m).length + 3)
        = dep C n v * ((qsL m).length + 3) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    rw [h2]
    exact Nat.mul_le_mul_right _ hd
  cases s with
  | zero =>
    show (if v < n then 0 else if v < n + C.gates.length then _ else (qsL m).length + 1) ≤ _
    by_cases h1 : v < n
    · rw [ifp _ _ h1]
      exact Nat.zero_le _
    · rw [ifn _ _ h1]
      by_cases h2 : v < n + C.gates.length
      · rw [ifp _ _ h2]
        have hb := (kOff_bounds (qsL m).length (gAt n C v).op).2
        have := hmul (v - n) (by omega) (by omega)
        omega
      · rw [ifn _ _ h2]
        omega
  | succ s =>
    show (if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true
      ∧ s < (qsL m).length then _ else 1) ≤ _
    by_cases h : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true
        ∧ s < (qsL m).length
    · rw [ifp _ _ h]
      have := hmul (v - n) (by omega) (by omega)
      omega
    · rw [ifn _ _ h]
      omega

/-- The size measure the machine computes: all input lists and the gates. -/
def sOfC (C : Circuit) : ℕ := (C.gates.map (fun g => g.inputs.length)).sum + C.gates.length

theorem fan_le_sOfC (C : Circuit) (g : Gate) (hg : g ∈ C.gates) : g.inputs.length ≤ sOfC C := by
  unfold sOfC
  have : g.inputs.length ≤ (C.gates.map (fun g => g.inputs.length)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  omega

/-- The parameters, as functions of `N`, `l` and the circuit. -/
def spP (l : ℕ) (C : Circuit) : ℕ := 2 ^ l * (sOfC C + 1) + 3

def LP (N l : ℕ) (C : Circuit) : ℕ := Nat.clog 2 ((N - l) + spP l C + 2)

def rP (N l : ℕ) (C : Circuit) : ℕ := 6 * (LP N l C + 2)

noncomputable def KcP (m N l : ℕ) (C : Circuit) : ℕ :=
  (m + (LP N l C + 2) * rP N l C + 1) * (LP N l C * (m * m) + 5)
    + (m * (m * m) + (LP N l C + 2) * rP N l C + (qsL m).length + 1)

def X0P (N l : ℕ) (C : Circuit) : ℕ :=
  LP N l C * (LP N l C + 1) * rP N l C * (LP N l C + 2) + 1

noncomputable def RP (m d : ℕ) : ℕ := (d + 2) * ((qsL m).length + 3) + (qsL m).length + 1

/-- The exponent of the final bounds. -/
noncomputable def XRP (m d N l : ℕ) (C : Circuit) : ℕ := Xs (KcP m N l C) (X0P N l C) (RP m d)

/-- The exponents of the wires of `C'`. -/
noncomputable def tauP (m d N l : ℕ) (C : Circuit) : ℕ → ℕ :=
  tauX (KcP m N l C) (X0P N l C) (RP m d)

end cprimeAlg

/-! # The predicate in binary -/

section chainbin

/-- The chain on words of `W` bits. -/
def chainB (W : ℕ) (Mf : ℕ → List Bool) : ℕ → List Bool × List Bool → List Bool × List Bool
  | 0, st => st
  | R + 1, st =>
    (modWW W (addW W (chainB W Mf R st).1
        (subW W (Mf (R + 1)) (modWW W (chainB W Mf R st).2 (Mf (R + 1))))) (Mf (R + 1)),
      if leB W (Mf (R + 1)) (dblW W (modWW W (addW W (chainB W Mf R st).1
          (subW W (Mf (R + 1)) (modWW W (chainB W Mf R st).2 (Mf (R + 1))))) (Mf (R + 1)))) = true
      then Mf (R + 1) else List.replicate W false)

theorem numB_zeros (W : ℕ) : numB (List.replicate W false) = 0 := by
  have := numB_append_false [] W
  simpa [numB] using this

theorem chainB_spec (W1 : ℕ) (Mf : ℕ → List Bool) (R : ℕ)
    (hM : ∀ ρ, 1 ≤ ρ → ρ ≤ R →
      (Mf ρ).length = W1 + 2 ∧ 1 ≤ numB (Mf ρ) ∧ numB (Mf ρ) < 2 ^ W1)
    (st : List Bool × List Bool) (h1 : st.1.length = W1 + 2) (h2 : st.2.length = W1 + 2)
    (h3 : numB st.1 < 2 ^ W1) (h4 : numB st.2 < 2 ^ W1) : ∀ k, k ≤ R →
    (chainB (W1 + 2) Mf k st).1.length = W1 + 2 ∧ (chainB (W1 + 2) Mf k st).2.length = W1 + 2 ∧
      numB (chainB (W1 + 2) Mf k st).1 < 2 ^ W1 ∧ numB (chainB (W1 + 2) Mf k st).2 < 2 ^ W1 ∧
      (numB (chainB (W1 + 2) Mf k st).1, numB (chainB (W1 + 2) Mf k st).2)
        = chainN (fun ρ => numB (Mf ρ)) k (numB st.1, numB st.2) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨h1, h2, h3, h4, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    obtain ⟨m1, m2, m3⟩ := hM (k + 1) (by omega) hk
    have e4 : (2 : ℕ) ^ (W1 + 2) = 4 * 2 ^ W1 := by rw [pow_add]; ring
    have hp : 0 < 2 ^ W1 := Nat.pow_pos (by norm_num)
    obtain ⟨p, hp'⟩ : ∃ p, p = chainB (W1 + 2) Mf k st := ⟨_, rfl⟩
    rw [← hp'] at i1 i2 i3 i4 i5
    obtain ⟨a1l, a1n⟩ := modWW_spec (W1 + 2) p.2 (Mf (k + 1)) i2 m1 m2
    have hmod := Nat.mod_lt (numB p.2) m2
    obtain ⟨a2l, a2n⟩ := subW_spec (W1 + 2) (Mf (k + 1)) _ m1 a1l (by rw [a1n]; omega)
    obtain ⟨a3l, a3n⟩ := addW_spec (W1 + 2) p.1 _ i1 a2l (by rw [a2n, a1n, e4]; omega)
    obtain ⟨rl, rn⟩ := modWW_spec (W1 + 2) _ (Mf (k + 1)) a3l m1 m2
    rw [a3n, a2n, a1n] at rn
    have hr := Nat.mod_lt (numB p.1 + (numB (Mf (k + 1)) - numB p.2 % numB (Mf (k + 1)))) m2
    obtain ⟨dl, dn⟩ := dblW_spec (W1 + 2) _ rl (by rw [rn, e4]; omega)
    have hc := leB_spec (W1 + 2) _ (Mf (k + 1)) dl m1
    rw [dn, rn] at hc
    have ec : chainB (W1 + 2) Mf (k + 1) st
        = (modWW (W1 + 2) (addW (W1 + 2) p.1
            (subW (W1 + 2) (Mf (k + 1)) (modWW (W1 + 2) p.2 (Mf (k + 1))))) (Mf (k + 1)),
          if leB (W1 + 2) (Mf (k + 1)) (dblW (W1 + 2) (modWW (W1 + 2) (addW (W1 + 2) p.1
              (subW (W1 + 2) (Mf (k + 1)) (modWW (W1 + 2) p.2 (Mf (k + 1)))))
              (Mf (k + 1)))) = true
          then Mf (k + 1) else List.replicate (W1 + 2) false) := by
      rw [hp']; rfl
    have en : chainN (fun ρ => numB (Mf ρ)) (k + 1) (numB st.1, numB st.2)
        = ((numB p.1 + (numB (Mf (k + 1)) - numB p.2 % numB (Mf (k + 1)))) % numB (Mf (k + 1)),
          if 2 * ((numB p.1 + (numB (Mf (k + 1)) - numB p.2 % numB (Mf (k + 1))))
            % numB (Mf (k + 1))) < numB (Mf (k + 1)) then 0 else numB (Mf (k + 1))) := by
      show (((chainN (fun ρ => numB (Mf ρ)) k (numB st.1, numB st.2)).1 + _) % _, _) = _
      rw [← i5]
    rw [ec, en]
    by_cases hlt : 2 * ((numB p.1 + (numB (Mf (k + 1)) - numB p.2 % numB (Mf (k + 1))))
        % numB (Mf (k + 1))) < numB (Mf (k + 1))
    · have hcf : ¬ (leB (W1 + 2) (Mf (k + 1)) (dblW (W1 + 2) (modWW (W1 + 2) (addW (W1 + 2) p.1
          (subW (W1 + 2) (Mf (k + 1)) (modWW (W1 + 2) p.2 (Mf (k + 1)))))
          (Mf (k + 1)))) = true) := fun h => by have := hc.mp h; omega
      rw [ifn _ _ hcf, ifp _ _ hlt]
      refine ⟨rl, by simp, by rw [rn]; omega, by rw [numB_zeros]; exact hp, ?_⟩
      rw [rn, numB_zeros]
    · have hct := hc.mpr (by omega)
      rw [ifp _ _ hct, ifn _ _ hlt]
      refine ⟨rl, m1, by rw [rn]; omega, m3, ?_⟩
      rw [rn]

/-- The predicate on words. -/
def predB (W : ℕ) (card : List Bool) (Mf : ℕ → List Bool) (R : ℕ)
    (st : List Bool × List Bool) : Bool :=
  !(leB W (dblW W (chainB W Mf R st).1) (addW W card (dblW W (chainB W Mf R st).2)))

theorem predB_spec (W1 : ℕ) (card : List Bool) (Mf : ℕ → List Bool) (R : ℕ)
    (hM : ∀ ρ, 1 ≤ ρ → ρ ≤ R →
      (Mf ρ).length = W1 + 2 ∧ 1 ≤ numB (Mf ρ) ∧ numB (Mf ρ) < 2 ^ W1)
    (hc1 : card.length = W1 + 2) (hc2 : numB card < 2 ^ W1)
    (st : List Bool × List Bool) (h1 : st.1.length = W1 + 2) (h2 : st.2.length = W1 + 2)
    (h3 : numB st.1 < 2 ^ W1) (h4 : numB st.2 < 2 ^ W1) :
    predB (W1 + 2) card Mf R st
      = predN (numB card) (fun ρ => numB (Mf ρ)) R (numB st.1) (numB st.2) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := chainB_spec W1 Mf R hM st h1 h2 h3 h4 R (le_refl _)
  have e4 : (2 : ℕ) ^ (W1 + 2) = 4 * 2 ^ W1 := by rw [pow_add]; ring
  obtain ⟨d1l, d1n⟩ := dblW_spec (W1 + 2) _ i1 (by rw [e4]; omega)
  obtain ⟨d2l, d2n⟩ := dblW_spec (W1 + 2) _ i2 (by rw [e4]; omega)
  obtain ⟨al, an⟩ := addW_spec (W1 + 2) card _ hc1 d2l (by rw [d2n, e4]; omega)
  have hc := leB_spec (W1 + 2) _ _ al d1l
  rw [an, d1n, d2n] at hc
  unfold predB predN
  have e1 := congrArg Prod.fst i5
  have e2 := congrArg Prod.snd i5
  simp only at e1 e2
  rw [← e1, ← e2]
  by_cases h : 2 * numB (chainB (W1 + 2) Mf R st).1
      ≤ numB card + 2 * numB (chainB (W1 + 2) Mf R st).2
  · rw [hc.mpr h]
    symm
    rw [Bool.not_true, decide_eq_false_iff_not]
    omega
  · have : leB (W1 + 2) (dblW (W1 + 2) (chainB (W1 + 2) Mf R st).1)
        (addW (W1 + 2) card (dblW (W1 + 2) (chainB (W1 + 2) Mf R st).2)) = false := by
      rw [Bool.eq_false_iff]
      exact fun h' => h (hc.mp h')
    rw [this]
    symm
    rw [Bool.not_false, decide_eq_true_iff]
    omega

end chainbin

/-! # Words: number lemmas, the entry words, and the final statement on words -/

section words

open PEqualNP.CircuitLowerBounds Finset
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_48

private theorem wm__gh_jkivilin_cd1b96a8_48 : True := trivial

theorem numB_append (a b : List Bool) : numB (a ++ b) = numB a + 2 ^ a.length * numB b := by
  induction a with
  | nil => simp [numB]
  | cons x a ih =>
    rw [List.cons_append, numB, numB, ih, List.length_cons, pow_succ]
    ring

theorem numB_ones (k : ℕ) : numB (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => simp [numB]
  | succ k ih =>
    rw [List.replicate_succ, numB, pow_succ]
    simp only [ite_true]
    omega

theorem numB_bitsOf (W c : ℕ) (hc : c < 2 ^ W) : numB (bitsOf W c) = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [numB_testBit]
  unfold bitsOf
  by_cases hi : i < W
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    have : c < 2 ^ i := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact (Nat.testBit_eq_false_of_lt this).symm

/-- Words of the same length with the same number are equal. -/
theorem numB_inj (a b : List Bool) (hl : a.length = b.length) (hn : numB a = numB b) : a = b := by
  rw [← bitsOf_numB a, ← bitsOf_numB b, hl, hn]

theorem top_bit (W1 c : ℕ) (hW : 1 ≤ W1) (hc : c < 2 ^ W1) :
    c.testBit (W1 - 1) = decide (2 ^ (W1 - 1) ≤ c) := by
  have e : (2 : ℕ) ^ W1 = 2 ^ (W1 - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hp : 0 < 2 ^ (W1 - 1) := Nat.pow_pos (by norm_num)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
  by_cases h : 2 ^ (W1 - 1) ≤ c
  · have : c / 2 ^ (W1 - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]
    simp [h]
  · have : c / 2 ^ (W1 - 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]
    simp [h]

/-- Sign extension: the low `W1` bits of a small integer, extended by the top bit, are the
integer modulo `2^(W1 + k)`. -/
theorem sign_ext (W1 k : ℕ) (hW : 1 ≤ W1) (x : ℤ) (c : ℕ) (hc : c < 2 ^ W1)
    (hcx : (2 : ℤ) ^ W1 ∣ (c : ℤ) - x) (hx1 : -((2 ^ (W1 - 1) : ℕ) : ℤ) < x)
    (hx2 : x < ((2 ^ (W1 - 1) : ℕ) : ℤ)) :
    ((numB (bitsOf W1 c ++ List.replicate k (c.testBit (W1 - 1))) : ℕ) : ℤ) % 2 ^ (W1 + k)
      = x % 2 ^ (W1 + k) := by
  obtain ⟨q, hq⟩ := hcx
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ (W1 - 1) := ⟨_, rfl⟩
  have e : (2 : ℕ) ^ W1 = 2 * H := by
    rw [hH, ← pow_succ']
    congr 1
    omega
  have eZ : (2 : ℤ) ^ W1 = 2 * (H : ℤ) := by exact_mod_cast e
  have hHpos : 0 < H := by rw [hH]; exact Nat.pow_pos (by norm_num)
  have hHZ : (0 : ℤ) < (H : ℤ) := by exact_mod_cast hHpos
  rw [← hH] at hx1 hx2
  rw [eZ] at hq
  have hcZ : (c : ℤ) < 2 * (H : ℤ) := by exact_mod_cast (e ▸ hc)
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
  rw [numB_append, numB_bitsOf W1 c hc, top_bit W1 c hW hc, ← hH]
  have hlen : (bitsOf W1 c).length = W1 := by simp [bitsOf]
  rw [hlen]
  by_cases hb : H ≤ c
  · have hq1 : q = 1 := by
      have hbZ : (H : ℤ) ≤ (c : ℤ) := by exact_mod_cast hb
      have h1 : q < 2 := by
        by_contra h
        push Not at h
        nlinarith
      have h2 : 0 < q := by
        by_contra h
        push Not at h
        nlinarith
      omega
    rw [hq1, mul_one] at hq
    simp only [hb, decide_true]
    have ho := numB_ones k
    have hx : x = (c : ℤ) - 2 * (H : ℤ) := by linarith
    have e2 : ((c + 2 ^ W1 * numB (List.replicate k true) : ℕ) : ℤ)
        = x + 2 ^ (W1 + k) := by
      have h3 : numB (List.replicate k true) = 2 ^ k - 1 := by omega
      have hk : 1 ≤ 2 ^ k := Nat.pow_pos (by norm_num)
      rw [h3, hx, pow_add, eZ]
      push_cast [Nat.cast_sub hk]
      rw [eZ]
      ring
    rw [e2, Int.add_emod_right]
  · have hq0 : q = 0 := by
      have hbZ : (c : ℤ) < (H : ℤ) := by exact_mod_cast (Nat.lt_of_not_le hb)
      have h1 : q < 1 := by
        by_contra h
        push Not at h
        nlinarith
      have h2 : -1 < q := by
        by_contra h
        push Not at h
        nlinarith
      omega
    rw [hq0, mul_zero] at hq
    simp only [hb, decide_false]
    rw [numB_zeros, Nat.mul_zero, Nat.add_zero]
    have hx : x = (c : ℤ) := by linarith
    rw [hx]

theorem coefOf_abs {ι : Type} {n : ℕ} (g : ι → Option (Fin n)) (F : Form ι)
    (S : Finset (Fin n)) : (coefOf g F S).natAbs ≤ Form.norm F := by
  induction F with
  | nil => simp [coefOf, Form.norm]
  | cons p F ih =>
    rw [coefOf_cons, norm_cons]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    split
    · exact le_refl _
    · simp

/-- Digits of `W1` bits, as one word. -/
def digW (W1 : ℕ) (ds : List ℕ) : List Bool := ds.flatMap (bitsOf W1)

theorem digW_length (W1 : ℕ) (ds : List ℕ) : (digW W1 ds).length = ds.length * W1 := by
  induction ds with
  | nil => simp [digW]
  | cons d ds ih =>
    have e : digW W1 (d :: ds) = bitsOf W1 d ++ digW W1 ds := rfl
    rw [e, List.length_append, ih, List.length_cons, Nat.succ_mul]
    simp [bitsOf]
    omega

/-- Field `k` of a word of digits. -/
theorem digW_field (W1 : ℕ) : ∀ (ds : List ℕ) (k : ℕ), k < ds.length →
    ((digW W1 ds).drop (k * W1)).take W1 = bitsOf W1 (ds.getD k 0)
  | [], k, h => by simp at h
  | d :: ds, 0, _ => by
    have e : digW W1 (d :: ds) = bitsOf W1 d ++ digW W1 ds := rfl
    rw [e, Nat.zero_mul, List.drop_zero, List.take_left' (by simp [bitsOf])]
    rfl
  | d :: ds, k + 1, h => by
    have e : digW W1 (d :: ds) = bitsOf W1 d ++ digW W1 ds := rfl
    have hl : (bitsOf W1 d).length = W1 := by simp [bitsOf]
    have e2 : (k + 1) * W1 = (bitsOf W1 d).length + k * W1 := by rw [hl]; ring
    rw [e, e2, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.nil_append, digW_field W1 ds k (by simpa using h)]
    rfl

end words

/-! # The entry words and the final statement on words -/

section entrywords

open PEqualNP.CircuitLowerBounds Finset

/-- The final form for `C'`. -/
noncomputable def EP (m d N l : ℕ) (C : Circuit) : Form (Wr (LP N l C) (rP N l C)) :=
  finG m (N - l) (orCopies N l C) (LP N l C) (rP N l C) (RP m d) (tauP m d N l C)

/-- The coefficient of the set of index `j`. -/
noncomputable def cP (m d N l : ℕ) (C : Circuit) (j : ℕ) : ℤ :=
  coefOf (gmapW (N - l) (LP N l C) (rP N l C)) (EP m d N l C) (setOf (N - l) j)

/-- The coefficient as computed, modulo `2^W1`. -/
noncomputable def cfP (m d N l : ℕ) (C : Circuit) (W1 j : ℕ) : ℕ :=
  cfN (2 ^ W1) m (N - l) (LP N l C) (rP N l C) (orCopies N l C)
    (fun v => tauP m d N l C (rkN m (N - l) (orCopies N l C) v 0))
    (fun s v => tauP m d N l C (rkN m (N - l) (orCopies N l C) v (s + 1)))
    (d + 2) (bitsOf (N - l) j)

/-- What the algorithm needs about `C'`. -/
theorem cprime_facts (m d : ℕ) (hm : 1 ≤ m) (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hg : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ ∀ u ∈ g.inputs, u < N + C.size)
    (hout : C.output < N + C.size) (hdepth : C.depth N ≤ d) :
    Form.norm (EP m d N l C) ≤ 2 ^ XRP m d N l C ∧
      (EP m d N l C).degLe (XRP m d N l C) ∧
      (∀ x : List Bool, x.length = N - l →
        (orCopies N l C).eval x = decide ((Fintype.card (Seed (LP N l C) (rP N l C)) : ℤ)
          < 2 * decT (qfW m) (tauP m d N l C) (RP m d)
              (Form.val (EP m d N l C) (uAll m (N - l) (orCopies N l C) x)))) ∧
      (∀ T : Finset (Fin (N - l)),
        Form.val (EP m d N l C) (uAll m (N - l) (orCopies N l C) (xL (N - l) T))
          = ∑ A ∈ T.powerset, coefOf (gmapW (N - l) (LP N l C) (rP N l C)) (EP m d N l C) A) ∧
      (∀ W1 j : ℕ, ((cfP m d N l C W1 j : ℕ) : ZMod (2 ^ W1))
        = ((cP m d N l C j : ℤ) : ZMod (2 ^ W1))) ∧
      Fintype.card (Seed (LP N l C) (rP N l C)) ≤ 2 ^ XRP m d N l C := by
  have hp2 : 0 < 2 ^ l := Nat.pow_pos (by norm_num)
  have hprom := orCopies_promise N l m (sOfC C) C
    (fun g0 hg0 => ⟨(hg g0 hg0).1, fan_le_sOfC C g0 hg0⟩)
  have hfan : ∀ g ∈ (orCopies N l C).gates, g.inputs.length ≤ spP l C := by
    intro g hgm
    refine (hprom g hgm).2.trans (max_le ?_ ?_)
    · calc sOfC C ≤ 1 * (sOfC C + 1) := by omega
        _ ≤ 2 ^ l * (sOfC C + 1) := Nat.mul_le_mul_right _ hp2
        _ ≤ _ := Nat.le_add_right _ _
    · calc 2 ^ l = 2 ^ l * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ l * (sOfC C + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
  have hsize : (orCopies N l C).gates.length ≤ spP l C := by
    rw [orCopies_size]
    have h1 : C.gates.length ≤ sOfC C + 1 := by unfold sOfC; omega
    have : 2 ^ l * C.gates.length ≤ 2 ^ l * (sOfC C + 1) := Nat.mul_le_mul_left _ h1
    unfold spP
    omega
  have hdep : dep (orCopies N l C) (N - l) (orCopies N l C).output ≤ d + 2 :=
    (orCopies_depth N l C hl (fun g hgm u hu => (hg g hgm).2 u hu) hout).trans
      (Nat.add_le_add_right hdepth 2)
  have hpow : (N - l) + spP l C + 2 ≤ 2 ^ LP N l C := Nat.le_pow_clog (by norm_num) _
  have hR : dep (orCopies N l C) (N - l) (orCopies N l C).output * ((qsL m).length + 3)
      + (qsL m).length + 1 ≤ RP m d := by
    unfold RP
    have := Nat.mul_le_mul_right ((qsL m).length + 3) hdep
    omega
  have hX0 : Fintype.card (Seed (LP N l C) (rP N l C)) ≤ 2 ^ X0P N l C :=
    (seed_card_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by unfold X0P; omega))
  have hbt := bt_x m (N - l) (spP l C) (orCopies N l C) hm (fun g hgm => (hprom g hgm).1)
    hfan hsize (LP N l C + 2) (LP N l C) (rP N l C) rfl
    (by rw [pow_add]; omega) (by omega) (RP m d) hR (LP N l C * (m * m) + 5) (X0P N l C)
    (KcP m N l C) (Bb_le m _ _ (by omega)) rfl hX0 (by unfold X0P; omega)
  have hrank : ∀ (σ : Seed (LP N l C) (rP N l C)) (v s : ℕ),
      dep (orCopies N l C) (N - l) v ≤ d + 2 →
      rkW m (N - l) (orCopies N l C) ((σ, v, s) : Wr (LP N l C) (rP N l C)) ≤ RP m d := by
    intro σ v s hv
    rw [rkW_eq]
    exact rkN_le m (N - l) (orCopies N l C) v s (d + 2) hv
  refine ⟨hbt.1, hbt.2.1, hbt.2.2.2.2, fun T => fT_sum m (N - l) _ _ _ _ hbt.2.2.2.1 T, ?_, ?_⟩
  · intro W1 j
    have hc := coef_spec (2 ^ W1) m (N - l) (LP N l C) (rP N l C) (orCopies N l C)
      (fun v => tauP m d N l C (rkN m (N - l) (orCopies N l C) v 0))
      (fun s v => tauP m d N l C (rkN m (N - l) (orCopies N l C) v (s + 1)))
      (Nat.pow_pos (by norm_num)) (RP m d) (tauP m d N l C) (d + 2) (by unfold RP; omega) hrank
      (fun σ v => by rw [rkW_eq]) (fun σ s v => by rw [rkW_eq]) (Or.inr (Or.inr hdep))
      (bitsOf (N - l) j) (by simp [bitsOf])
    rw [setL_bitsOf] at hc
    exact hc
  · refine hX0.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold XRP Xs
    have hmono : ∀ j X, X ≤ (gS (KcP m N l C))^[j] X := by
      intro j
      induction j with
      | zero => intro X; exact le_refl _
      | succ j ih =>
        intro X
        rw [Function.iterate_succ_apply']
        exact (ih X).trans (by unfold gS; exact Nat.le_add_right _ _)
    exact hmono _ _

theorem chainN_congr (Ms Ms' : ℕ → ℕ) (R : ℕ) (h : ∀ ρ, 1 ≤ ρ → ρ ≤ R → Ms ρ = Ms' ρ)
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_49
    (st : ℕ × ℕ) : chainN Ms R st = chainN Ms' R st := by
  induction R with
  | zero => rfl
  | succ R ih =>
    have e := ih (fun ρ h1 h2 => h ρ h1 (by omega))
    show (((chainN Ms R st).1 + (Ms (R + 1) - (chainN Ms R st).2 % Ms (R + 1))) % Ms (R + 1), _)
      = (((chainN Ms' R st).1 + (Ms' (R + 1) - (chainN Ms' R st).2 % Ms' (R + 1))) % Ms' (R + 1), _)
    rw [e, h (R + 1) (by omega) (le_refl _)]

/-- The context digits: the number of seeds, the offset, the moduli of the ranks. -/
noncomputable def ctxP (m d N l : ℕ) (C : Circuit) : List ℕ :=
  Fintype.card (Seed (LP N l C) (rP N l C)) :: 2 ^ XRP m d N l C ::
    (List.range (RP m d)).map (fun i => qfW m (i + 1) ^ 2 ^ tauP m d N l C (i + 1))

/-- The table entry of index `j` as a word of `(R + 3) W1` bits. -/
noncomputable def entW (m d N l : ℕ) (C : Circuit) (W1 j : ℕ) : List Bool :=
  if (onesOf (bitsOf (N - l) j)).length ≤ XRP m d N l C then
    if j = 0 then
      bitsOf W1 ((2 ^ XRP m d N l C + cfP m d N l C W1 j) % 2 ^ W1) ++ digW W1 (ctxP m d N l C)
    else
      bitsOf W1 (cfP m d N l C W1 j)
        ++ List.replicate ((RP m d + 2) * W1) ((cfP m d N l C W1 j).testBit (W1 - 1))
  else List.replicate ((RP m d + 3) * W1) false

/-- A field of a word, widened by two zero bits. -/
def fieldW (W1 k : ℕ) (word : List Bool) : List Bool :=
  (word.drop (k * W1)).take W1 ++ [false, false]

private theorem wm__gh_jkivilin_cd1b96a8_49 : True := trivial

theorem cfP_lt (m d N l : ℕ) (C : Circuit) (W1 j : ℕ) : cfP m d N l C W1 j < 2 ^ W1 := by
  unfold cfP cfN
  exact Nat.mod_lt _ (Nat.pow_pos (by norm_num))

theorem ctxP_length (m d N l : ℕ) (C : Circuit) : (ctxP m d N l C).length = RP m d + 2 := by
  simp [ctxP]

/-- The entry words are the coefficients modulo `2^((R+3) W1)`, with the offset and the
context at index 0. -/
theorem entW_spec (m d : ℕ) (hm : 1 ≤ m) (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hg : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ ∀ u ∈ g.inputs, u < N + C.size)
    (hout : C.output < N + C.size) (hdepth : C.depth N ≤ d)
    (W1 : ℕ) (hW : XRP m d N l C + 2 ≤ W1) (j : ℕ) :
    ((numB (entW m d N l C W1 j) : ℕ) : ℤ) % 2 ^ ((RP m d + 3) * W1)
      = ((if j = 0 then (((2 ^ XRP m d N l C + 2 ^ W1 * numB (digW W1 (ctxP m d N l C)) : ℕ)) : ℤ)
          else 0) + cP m d N l C j) % 2 ^ ((RP m d + 3) * W1) := by
  obtain ⟨hnorm, hdeg, _, _, hcf, _⟩ := cprime_facts m d hm N l C hl hg hout hdepth
  have hcard := setL_card (N - l) (bitsOf (N - l) j) (by simp [bitsOf])
  rw [setL_bitsOf] at hcard
  have habs : (cP m d N l C j).natAbs ≤ 2 ^ XRP m d N l C := (coefOf_abs _ _ _).trans hnorm
  have hX : 2 * 2 ^ XRP m d N l C ≤ 2 ^ (W1 - 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW1 : (2 : ℕ) ^ W1 = 2 * 2 ^ (W1 - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hp : 0 < 2 ^ XRP m d N l C := Nat.pow_pos (by norm_num)
  have hc1 : -((2 ^ XRP m d N l C : ℕ) : ℤ) ≤ cP m d N l C j := by
    have h2 : ((cP m d N l C j).natAbs : ℤ) ≤ ((2 ^ XRP m d N l C : ℕ) : ℤ) := by exact_mod_cast habs
    have h4 : -((cP m d N l C j).natAbs : ℤ) ≤ cP m d N l C j := by
      rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
    linarith
  have hc2 : cP m d N l C j ≤ ((2 ^ XRP m d N l C : ℕ) : ℤ) := by
    have h2 : ((cP m d N l C j).natAbs : ℤ) ≤ ((2 ^ XRP m d N l C : ℕ) : ℤ) := by exact_mod_cast habs
    have h4 : cP m d N l C j ≤ ((cP m d N l C j).natAbs : ℤ) := by
      rw [← Int.abs_eq_natAbs]; exact le_abs_self _
    linarith
  have hdvd : (2 : ℤ) ^ W1 ∣ (cfP m d N l C W1 j : ℤ) - cP m d N l C j := by
    have h := hcf W1 j
    rw [← Int.cast_natCast (cfP m d N l C W1 j)] at h
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    have e : ((2 ^ W1 : ℕ) : ℤ) = (2 : ℤ) ^ W1 := by push_cast; rfl
    rw [e] at h2
    have := dvd_neg.mpr h2
    rwa [neg_sub] at this
  have hlt := cfP_lt m d N l C W1 j
  have h5 : 2 * ((2 ^ XRP m d N l C : ℕ) : ℤ) ≤ ((2 ^ (W1 - 1) : ℕ) : ℤ) := by exact_mod_cast hX
  have h6 : (0 : ℤ) < ((2 ^ XRP m d N l C : ℕ) : ℤ) := by exact_mod_cast hp
  have h7 : ((2 ^ W1 : ℕ) : ℤ) = 2 * ((2 ^ (W1 - 1) : ℕ) : ℤ) := by exact_mod_cast hW1
  unfold entW
  by_cases hle : (onesOf (bitsOf (N - l) j)).length ≤ XRP m d N l C
  · rw [ifp _ _ hle]
    by_cases h0 : j = 0
    · rw [ifp _ _ h0, ifp _ _ h0]
      have hXZ : ((2 ^ XRP m d N l C : ℕ) : ℤ) + cP m d N l C j < ((2 ^ W1 : ℕ) : ℤ) := by
        rw [h7]
        linarith
      have hmod : (((2 ^ XRP m d N l C + cfP m d N l C W1 j) % 2 ^ W1 : ℕ) : ℤ)
          = ((2 ^ XRP m d N l C : ℕ) : ℤ) + cP m d N l C j := by
        rw [Int.natCast_mod]
        have e : ((2 ^ W1 : ℕ) : ℤ) = (2 : ℤ) ^ W1 := by push_cast; rfl
        rw [e] at hXZ ⊢
        rw [← Int.emod_eq_of_lt (by linarith) hXZ]
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        have : ((2 ^ XRP m d N l C + cfP m d N l C W1 j : ℕ) : ℤ)
            - (((2 ^ XRP m d N l C : ℕ) : ℤ) + cP m d N l C j)
            = (cfP m d N l C W1 j : ℤ) - cP m d N l C j := by push_cast; ring
        rw [this]
        exact hdvd
      rw [numB_append, numB_bitsOf W1 _ (Nat.mod_lt _ (Nat.pow_pos (by norm_num)))]
      have hl' : (bitsOf W1 ((2 ^ XRP m d N l C + cfP m d N l C W1 j) % 2 ^ W1)).length = W1 := by
        simp [bitsOf]
      rw [hl']
      congr 1
      push_cast at hmod ⊢
      rw [hmod]
      ring
    · rw [ifn _ _ h0, ifn _ _ h0, zero_add]
      have hs := sign_ext W1 ((RP m d + 2) * W1) (by omega) (cP m d N l C j)
        (cfP m d N l C W1 j) hlt hdvd
        (by linarith) (by linarith)
      have eW : W1 + (RP m d + 2) * W1 = (RP m d + 3) * W1 := by ring
      rw [eW] at hs
      exact hs
  · rw [ifn _ _ hle]
    have hz : cP m d N l C j = 0 := coefOf_deg _ _ _ hdeg _ (by omega)
    have h0 : j ≠ 0 := by
      intro h
      apply hle
      rw [h]
      have : onesOf (bitsOf (N - l) 0) = [] := by
        unfold onesOf
        rw [List.filter_eq_nil_iff]
        intro v hv
        have hv' : v < N - l := by simpa [bitsOf] using List.mem_range.mp hv
        simp [bitsOf, hv']
      rw [this]
      exact Nat.zero_le _
    rw [ifn _ _ h0, hz, numB_zeros]
    simp

theorem numB_field (W1 d : ℕ) (hd : d < 2 ^ W1) :
    (bitsOf W1 d ++ [false, false]).length = W1 + 2 ∧ numB (bitsOf W1 d ++ [false, false]) = d := by
  refine ⟨by simp [bitsOf], ?_⟩
  have := numB_append_false (bitsOf W1 d) 2
  rw [numB_bitsOf W1 d hd] at this
  exact this

/-- The final statement on words: a word of `(R + 3) W1` bits whose number is the sum of the
entry words below `i`, modulo `2^((R + 3) W1)` (what the Yates rounds produce), satisfies the
binary predicate exactly when `C'` is true at the point of `i`. -/
theorem words_decide (m d : ℕ) (hm : 1 ≤ m) (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hg : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ ∀ u ∈ g.inputs, u < N + C.size)
    (hout : C.output < N + C.size) (hdepth : C.depth N ≤ d)
    (W1 : ℕ) (hW : XRP m d N l C + 2 ≤ W1) (hctx : ∀ x ∈ ctxP m d N l C, x < 2 ^ W1)
    (word : List Bool) (i : ℕ) (hlen : word.length = (RP m d + 3) * W1)
    (hnum : numB word = (∑ j ∈ (range (2 ^ (N - l))).filter (fun j => j &&& i = j),
      numB (entW m d N l C W1 j)) % 2 ^ ((RP m d + 3) * W1)) :
    predB (W1 + 2) (fieldW W1 1 word) (fun ρ => fieldW W1 (ρ + 2) word) (RP m d)
        (fieldW W1 0 word, fieldW W1 2 word)
      = (orCopies N l C).eval (bitsOf (N - l) i) := by
  obtain ⟨hnorm, _, heval, hsum, _, _⟩ := cprime_facts m d hm N l C hl hg hout hdepth
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = Form.val (EP m d N l C)
      (uAll m (N - l) (orCopies N l C) (bitsOf (N - l) i)) := ⟨_, rfl⟩
  have hval := hsum (setOf (N - l) i)
  rw [xL_setOf, ← hP] at hval
  have habs : |P| ≤ ((2 ^ XRP m d N l C : ℕ) : ℤ) := by
    rw [hP, Int.abs_eq_natAbs]
    exact_mod_cast (abs_val_le _ _).trans hnorm
  obtain ⟨hb1, hb2⟩ := abs_le.mp habs
  have hX : 2 * 2 ^ XRP m d N l C < 2 ^ W1 := by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hXZ : 2 * ((2 ^ XRP m d N l C : ℕ) : ℤ) < ((2 ^ W1 : ℕ) : ℤ) := by exact_mod_cast hX
  obtain ⟨cn, hcn⟩ : ∃ cn, cn = numB (digW W1 (ctxP m d N l C)) := ⟨_, rfl⟩
  have hcnl : cn < 2 ^ ((RP m d + 2) * W1) := by
    have := numB_lt (digW W1 (ctxP m d N l C))
    rw [digW_length, ctxP_length] at this
    rw [hcn]
    exact this
  have ePow : (2 : ℕ) ^ ((RP m d + 3) * W1) = 2 ^ W1 * 2 ^ ((RP m d + 2) * W1) := by
    rw [← pow_add]
    congr 1
    ring
  have ht := table_signed (N - l) ((RP m d + 3) * W1)
    (fun S => coefOf (gmapW (N - l) (LP N l C) (rP N l C)) (EP m d N l C) S)
    (((2 ^ XRP m d N l C + 2 ^ W1 * cn : ℕ)) : ℤ)
    (fun j => numB (entW m d N l C W1 j))
    (fun j _ => by
      have := entW_spec m d hm N l C hl hg hout hdepth W1 hW j
      rw [← hcn] at this
      exact this)
    i
    (by
      rw [← hval]
      push_cast
      have : (0 : ℤ) ≤ (2 : ℤ) ^ W1 * (cn : ℤ) := by positivity
      push_cast at hb1
      linarith)
    (by
      rw [← hval]
      have h1 : ((2 ^ XRP m d N l C + 2 ^ W1 * cn : ℕ) : ℤ) + P
          < ((2 ^ W1 * (1 + cn) : ℕ) : ℤ) := by
        push_cast at hXZ hb2 ⊢
        linarith
      have h2 : 2 ^ W1 * (1 + cn) ≤ 2 ^ ((RP m d + 3) * W1) := by
        rw [ePow]
        exact Nat.mul_le_mul_left _ (by omega)
      have h3 : ((2 ^ W1 * (1 + cn) : ℕ) : ℤ) ≤ ((2 ^ ((RP m d + 3) * W1) : ℕ) : ℤ) := by
        exact_mod_cast h2
      have e : ((2 ^ ((RP m d + 3) * W1) : ℕ) : ℤ) = (2 : ℤ) ^ ((RP m d + 3) * W1) := by
        push_cast; rfl
      rw [e] at h3
      linarith)
  rw [← hnum, ← hval] at ht
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℕ, (v0 : ℤ) = ((2 ^ XRP m d N l C : ℕ) : ℤ) + P :=
    ⟨(((2 ^ XRP m d N l C : ℕ) : ℤ) + P).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hv0l : v0 < 2 ^ W1 := by
    have : (v0 : ℤ) < ((2 ^ W1 : ℕ) : ℤ) := by rw [hv0]; linarith
    exact_mod_cast this
  have hnw : numB word = v0 + 2 ^ W1 * cn := by
    have : ((numB word : ℕ) : ℤ) = ((v0 + 2 ^ W1 * cn : ℕ) : ℤ) := by
      rw [ht]
      push_cast
      push_cast at hv0
      rw [hv0]
      ring
    exact_mod_cast this
  have hword : word = digW W1 (v0 :: ctxP m d N l C) := by
    apply numB_inj
    · rw [hlen, digW_length, List.length_cons, ctxP_length]
    · have e : digW W1 (v0 :: ctxP m d N l C) = bitsOf W1 v0 ++ digW W1 (ctxP m d N l C) := rfl
      rw [e, numB_append, numB_bitsOf W1 v0 hv0l, ← hcn, hnw]
      simp [bitsOf]
  have hfield : ∀ k, k < RP m d + 3 →
      fieldW W1 k word = bitsOf W1 ((v0 :: ctxP m d N l C).getD k 0) ++ [false, false] := by
    intro k hk
    unfold fieldW
    rw [hword, digW_field W1 _ k (by rw [List.length_cons, ctxP_length]; exact hk)]
  have hMs : ∀ ρ, 1 ≤ ρ → ρ ≤ RP m d →
      (v0 :: ctxP m d N l C).getD (ρ + 2) 0 = qfW m ρ ^ 2 ^ tauP m d N l C ρ := by
    intro ρ h1 h2
    obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by omega⟩
    show ((List.range (RP m d)).map
      (fun i => qfW m (i + 1) ^ 2 ^ tauP m d N l C (i + 1))).getD ρ' 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using h2), List.getElem_map, List.getElem_range]
  have hMlt : ∀ ρ, 1 ≤ ρ → ρ ≤ RP m d → qfW m ρ ^ 2 ^ tauP m d N l C ρ < 2 ^ W1 := by
    intro ρ h1 h2
    obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by omega⟩
    apply hctx
    unfold ctxP
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ρ', ?_, rfl⟩))
    exact List.mem_range.mpr (by omega)
  have hcardlt : Fintype.card (Seed (LP N l C) (rP N l C)) < 2 ^ W1 :=
    hctx _ (by unfold ctxP; exact List.mem_cons_self)
  have hΩlt : 2 ^ XRP m d N l C < 2 ^ W1 :=
    hctx _ (by unfold ctxP; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hf0 := hfield 0 (by omega)
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_50
  have hf1 := hfield 1 (by omega)
  have hf2 := hfield 2 (by omega)
  have e0 : (v0 :: ctxP m d N l C).getD 0 0 = v0 := rfl
  have e1 : (v0 :: ctxP m d N l C).getD 1 0 = Fintype.card (Seed (LP N l C) (rP N l C)) := rfl
  have e2 : (v0 :: ctxP m d N l C).getD 2 0 = 2 ^ XRP m d N l C := rfl
  rw [e0] at hf0
  rw [e1] at hf1
  rw [e2] at hf2
  obtain ⟨l0, n0⟩ := numB_field W1 v0 hv0l
  obtain ⟨l1, n1⟩ := numB_field W1 _ hcardlt
  obtain ⟨l2, n2⟩ := numB_field W1 _ hΩlt
  have hpb := predB_spec W1 (fieldW W1 1 word) (fun ρ => fieldW W1 (ρ + 2) word) (RP m d)
    (fun ρ h1 h2 => by
      have hf := hfield (ρ + 2) (by omega)
      rw [hMs ρ h1 h2] at hf
      obtain ⟨lM, nM⟩ := numB_field W1 _ (hMlt ρ h1 h2)
      show (fieldW W1 (ρ + 2) word).length = W1 + 2 ∧ 1 ≤ numB (fieldW W1 (ρ + 2) word)
        ∧ numB (fieldW W1 (ρ + 2) word) < 2 ^ W1
      rw [hf]
      refine ⟨lM, ?_, ?_⟩
      · rw [nM]
        exact Nat.pow_pos (by have := qfW_two_le m ρ; omega)
      · rw [nM]
        exact hMlt ρ h1 h2)
    (by rw [hf1]; exact l1) (by rw [hf1, n1]; exact hcardlt)
    (fieldW W1 0 word, fieldW W1 2 word) (by rw [hf0]; exact l0) (by rw [hf2]; exact l2)
    (by show numB (fieldW W1 0 word) < _; rw [hf0, n0]; exact hv0l)
    (by show numB (fieldW W1 2 word) < _; rw [hf2, n2]; exact hΩlt)
  rw [hpb]
  have hcong : chainN (fun ρ => numB (fieldW W1 (ρ + 2) word)) (RP m d)
      (numB (fieldW W1 0 word), numB (fieldW W1 2 word))
      = chainN (fun ρ => qfW m ρ ^ 2 ^ tauP m d N l C ρ) (RP m d) (v0, 2 ^ XRP m d N l C) := by
    rw [hf0, hf2, n0, n2]
    apply chainN_congr
    intro ρ h1 h2
    have hf := hfield (ρ + 2) (by omega)
    rw [hMs ρ h1 h2] at hf
    show numB (fieldW W1 (ρ + 2) word) = _
    rw [hf]
    exact (numB_field W1 _ (hMlt ρ h1 h2)).2
  have hpn : predN (numB (fieldW W1 1 word)) (fun ρ => numB (fieldW W1 (ρ + 2) word)) (RP m d)
      (numB (fieldW W1 0 word)) (numB (fieldW W1 2 word))
      = predN (Fintype.card (Seed (LP N l C) (rP N l C)))
          (fun ρ => qfW m ρ ^ 2 ^ tauP m d N l C ρ) (RP m d) v0 (2 ^ XRP m d N l C) := by
    unfold predN
    rw [hcong, hf1, n1]
  rw [hpn, predN_spec _ (qfW m) (tauP m d N l C) (fun ρ => by have := qfW_two_le m ρ; omega)
    (RP m d) v0 (2 ^ XRP m d N l C), hv0, add_sub_cancel_left, hP]
  exact (heval (bitsOf (N - l) i) (by simp [bitsOf])).symm

/-! ## The width of the fields -/

theorem qfW_le (m ρ : ℕ) (hm : 1 ≤ m) : qfW m ρ ≤ m + 2 := by
  unfold qfW
  split
  · rename_i h
    have hp := qAt_mem m _ h
    have := Nat.le_of_mem_primeFactors hp
    omega
  · omega

private theorem wm__gh_jkivilin_cd1b96a8_50 : True := trivial

theorem Xs_mono (Kc X0 : ℕ) : ∀ j k, j ≤ k → Xs Kc X0 j ≤ Xs Kc X0 k := by
  intro j k hjk
  induction k with
  | zero =>
    have : j = 0 := by omega
    rw [this]
  | succ k ih =>
    by_cases h : j = k + 1
    · rw [h]
    · have e : Xs Kc X0 (k + 1) = gS Kc (Xs Kc X0 k) := by
        unfold Xs
        rw [Function.iterate_succ_apply']
      rw [e]
      exact (ih (by omega)).trans (by unfold gS; exact Nat.le_add_right _ _)

/-- The width of a field: enough for the offset, the number of seeds and every modulus. -/
noncomputable def W1P (m d N l : ℕ) (C : Circuit) : ℕ :=
  Nat.clog 2 (m + 2) * (2 * XRP m d N l C + 4) + 2

theorem W1P_ge (m d N l : ℕ) (C : Circuit) : XRP m d N l C + 2 ≤ W1P m d N l C := by
  unfold W1P
  have h1 : 1 ≤ Nat.clog 2 (m + 2) := Nat.clog_pos (by norm_num) (by omega)
  have : 1 * (2 * XRP m d N l C + 4) ≤ Nat.clog 2 (m + 2) * (2 * XRP m d N l C + 4) :=
    Nat.mul_le_mul_right _ h1
  omega

/-- All context digits fit into a field. -/
theorem ctxP_lt (m d : ℕ) (hm : 1 ≤ m) (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hg : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ ∀ u ∈ g.inputs, u < N + C.size)
    (hout : C.output < N + C.size) (hdepth : C.depth N ≤ d) :
    ∀ x ∈ ctxP m d N l C, x < 2 ^ W1P m d N l C := by
  obtain ⟨_, _, _, _, _, hcard⟩ := cprime_facts m d hm N l C hl hg hout hdepth
  have hge := W1P_ge m d N l C
  have hXlt : 2 ^ XRP m d N l C < 2 ^ W1P m d N l C :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  intro x hx
  unfold ctxP at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact lt_of_le_of_lt hcard hXlt
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hXlt
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hiR := List.mem_range.mp hi
  have hq : qfW m (i + 1) ≤ 2 ^ Nat.clog 2 (m + 2) :=
    (qfW_le m (i + 1) hm).trans (Nat.le_pow_clog (by norm_num) _)
  have ht : 2 ^ tauP m d N l C (i + 1) ≤ 2 * XRP m d N l C + 3 := by
    unfold tauP tauX tX
    have hmono : Xs (KcP m N l C) (X0P N l C) (RP m d - (i + 1)) ≤ XRP m d N l C :=
      Xs_mono _ _ _ _ (Nat.sub_le _ _)
    obtain ⟨X, hXdef⟩ : ∃ X, X = Xs (KcP m N l C) (X0P N l C) (RP m d - (i + 1)) := ⟨_, rfl⟩
    rw [← hXdef] at hmono ⊢
    have hc := Nat.pow_pred_clog_lt_self (b := 2) (x := X + 2) (by omega)
    have hpos : 1 ≤ Nat.clog 2 (X + 2) := Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ Nat.clog 2 (X + 2) = 2 * 2 ^ (Nat.clog 2 (X + 2) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [Nat.pred_eq_sub_one] at hc
    omega
  calc qfW m (i + 1) ^ 2 ^ tauP m d N l C (i + 1)
      ≤ (2 ^ Nat.clog 2 (m + 2)) ^ 2 ^ tauP m d N l C (i + 1) := Nat.pow_le_pow_left hq _
    _ = 2 ^ (Nat.clog 2 (m + 2) * 2 ^ tauP m d N l C (i + 1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (Nat.clog 2 (m + 2) * (2 * XRP m d N l C + 3)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ht)
    _ < 2 ^ W1P m d N l C := by
        apply Nat.pow_lt_pow_right (by norm_num)
        unfold W1P
        have : Nat.clog 2 (m + 2) * (2 * XRP m d N l C + 3)
            ≤ Nat.clog 2 (m + 2) * (2 * XRP m d N l C + 4) := Nat.mul_le_mul_left _ (by omega)
        omega

end entrywords

/-! # A dummy input: the circuit on `N + 1` inputs that ignores the last one -/

section addinput

open PEqualNP.CircuitLowerBounds

/-- Wire `u` of `C` in the circuit with one more input. -/
def shW (N u : ℕ) : ℕ := if u < N then u else u + 1

/-- A gate with its inputs moved. -/
def shG (N : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (shW N)⟩

/-- The circuit with a dummy input at index `N`. -/
def addIn (N : ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (shG N), shW N C.output⟩

theorem read_sh {β : Type} (d : β) (N : ℕ) (z : List β) (hz : z.length = N) (b : β) (T : List β)
    (i : ℕ) : (z ++ b :: T).getD (shW N i) d = (z ++ T).getD i d := by
  unfold shW
  by_cases h : i < N
  · rw [ifp _ _ h, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [ifn _ _ h, List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), hz,
      show i + 1 - N = (i - N) + 1 by omega, List.getD_cons_succ]

theorem addIn_wires (N : ℕ) (z : List Bool) (hz : z.length = N) (b : Bool) :
    ∀ (gs : List Gate) (T : List Bool), ∃ T' : List Bool,
      wiresV gs (z ++ T) = z ++ T' ∧ wiresV (gs.map (shG N)) (z ++ b :: T) = z ++ b :: T'
  | [], T => ⟨T, rfl, rfl⟩
  | g :: gs, T => by
    have e : gateV (shG N g).op (shG N g).inputs (z ++ b :: T) = gateV g.op g.inputs (z ++ T) := by
      unfold gateV shG
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact read_sh false N z hz b T i
    obtain ⟨T', h1, h2⟩ := addIn_wires N z hz b gs (T ++ [gateV g.op g.inputs (z ++ T)])
    refine ⟨T', ?_, ?_⟩
    · show wiresV gs (z ++ T ++ [gateV g.op g.inputs (z ++ T)]) = _
      rw [List.append_assoc]
      exact h1
    · show wiresV (gs.map (shG N))
        (z ++ b :: T ++ [gateV (shG N g).op (shG N g).inputs (z ++ b :: T)]) = _
      rw [e, List.append_assoc, List.cons_append]
      exact h2

/-- The circuit with the dummy input computes `C` on the other inputs. -/
theorem addIn_eval (N : ℕ) (C : Circuit) (z : List Bool) (hz : z.length = N) (b : Bool) :
    (addIn N C).eval (z ++ [b]) = C.eval z := by
  obtain ⟨T', h1, h2⟩ := addIn_wires N z hz b C.gates []
  rw [List.append_nil] at h1
  show (wiresV (C.gates.map (shG N)) (z ++ [b])).getD (shW N C.output) false
    = (wiresV C.gates z).getD C.output false
  rw [h1, h2]
  exact read_sh false N z hz b T' C.output

theorem addIn_depths (N : ℕ) : ∀ (gs : List Gate) (T : List ℕ), ∃ T' : List ℕ,
    gs.foldl (fun D g => D ++ [depF g D]) (List.replicate N 0 ++ T) = List.replicate N 0 ++ T' ∧
      (gs.map (shG N)).foldl (fun D g => D ++ [depF g D]) (List.replicate N 0 ++ 0 :: T)
        = List.replicate N 0 ++ 0 :: T'
  | [], T => ⟨T, rfl, rfl⟩
  | g :: gs, T => by
    have e : depF (shG N g) (List.replicate N 0 ++ 0 :: T) = depF g (List.replicate N 0 ++ T) := by
      unfold depF shG
      rw [List.map_map]
      congr 2
      apply List.map_congr_left
      intro i _
      exact read_sh 0 N (List.replicate N 0) (by simp) 0 T i
    obtain ⟨T', h1, h2⟩ := addIn_depths N gs (T ++ [depF g (List.replicate N 0 ++ T)])
    refine ⟨T', ?_, ?_⟩
    · rw [List.foldl_cons, List.append_assoc]
      exact h1
    · rw [List.map_cons, List.foldl_cons, e, List.append_assoc, List.cons_append]
      exact h2

theorem addIn_depth (N : ℕ) (C : Circuit) : (addIn N C).depth (N + 1) = C.depth N := by
  obtain ⟨T', h1, h2⟩ := addIn_depths N C.gates []
  rw [List.append_nil] at h1
  have e : List.replicate (N + 1) 0 = List.replicate N 0 ++ [0] := List.replicate_succ'
  show ((C.gates.map (shG N)).foldl (fun D g => D ++ [depF g D]) (List.replicate (N + 1) 0)).getD
      (shW N C.output) 0
    = (C.gates.foldl (fun D g => D ++ [depF g D]) (List.replicate N 0)).getD C.output 0
  rw [e, h1, h2]
  exact read_sh 0 N (List.replicate N 0) (by simp) 0 T' C.output

/-- Unsatisfiability is the same for the two circuits. -/
theorem addIn_unsat (N : ℕ) (C : Circuit) :
    (∀ z : List Bool, z.length = N → C.eval z = false)
      ↔ ∀ y : List Bool, y.length = N + 1 → (addIn N C).eval y = false := by
  constructor
  · intro h y hy
    have e : y = y.take N ++ [y.getD N false] := by
      have h1 : N < y.length := by omega
      have h2 := List.take_append_drop N y
      rw [List.drop_eq_getElem_cons h1, List.drop_eq_nil_of_le (by omega)] at h2
      rw [List.getD_eq_getElem _ _ h1]
      exact h2.symm
    rw [e, addIn_eval N C _ (by simp [hy]) _]
    exact h _ (by simp [hy])
  · intro h z hz
    rw [← addIn_eval N C z hz false]
    exact h _ (by simp [hz])

/-- The promise passes to the circuit with the dummy input. -/
theorem addIn_promise (N m : ℕ) (C : Circuit)
    (hg : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ ∀ u ∈ g.inputs, u < N + C.size)
    (hout : C.output < N + C.size) :
    (∀ g ∈ (addIn N C).gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
        ∧ ∀ u ∈ g.inputs, u < N + 1 + (addIn N C).size)
      ∧ (addIn N C).output < N + 1 + (addIn N C).size := by
  have hs : (addIn N C).size = C.size := by
    show (C.gates.map (shG N)).length = C.gates.length
    rw [List.length_map]
  have hsh : ∀ u, u < N + C.size → shW N u < N + 1 + C.size := by
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_51
    intro u hu
    unfold shW
    split <;> omega
  rw [hs]
  refine ⟨?_, hsh _ hout⟩
  intro g hgm
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hgm
  refine ⟨(hg g0 hg0).1, ?_⟩
  intro u hu
  obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
  exact hsh u0 ((hg g0 hg0).2 u0 hu0)

end addinput

/-! # The lists of `C'` and of the circuit with the dummy input, as the start writes them -/

section shapes

open PEqualNP.CircuitLowerBounds

private theorem wm__gh_jkivilin_cd1b96a8_51 : True := trivial

theorem addIn_ops (N : ℕ) (C : Circuit) :
    (addIn N C).gates.map (fun g => opCode g.op) = C.gates.map (fun g => opCode g.op) := by
  show (C.gates.map (shG N)).map (fun g => opCode g.op) = _
  rw [List.map_map]
  rfl

theorem addIn_ins (N : ℕ) (C : Circuit) :
    (addIn N C).gates.map (fun g => g.inputs)
      = (C.gates.map (fun g => g.inputs)).map (List.map (shW N)) := by
  show (C.gates.map (shG N)).map (fun g => g.inputs) = _
  rw [List.map_map, List.map_map]
  rfl

theorem orC_ops (N l : ℕ) (C : Circuit) :
    (orCopies N l C).gates.map (fun g => opCode g.op)
      = [0, 1] ++ (List.range (2 ^ l)).flatMap (fun _ => C.gates.map (fun g => opCode g.op))
        ++ [1] := by
  unfold orCopies
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.map_map]
  rfl

theorem orC_ins (N l : ℕ) (C : Circuit) :
    (orCopies N l C).gates.map (fun g => g.inputs)
      = [[], []] ++ (List.range (2 ^ l)).flatMap (fun a =>
          (C.gates.map (fun g => g.inputs)).map (List.map (mpW N l C.gates.length a)))
        ++ [(List.range (2 ^ l)).map (fun a => mpW N l C.gates.length a C.output)] := by
  unfold orCopies
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.map_map]
  rfl

/-- The depths of the wires from the list of input lists. -/
def depsL (inss : List (List ℕ)) (n : ℕ) : List ℕ :=
  inss.foldl (fun D ins => D ++ [(ins.map (fun i => D.getD i 0)).foldr max 0 + 1])
    (List.replicate n 0)

theorem depths_depsL (C : Circuit) (n : ℕ) :
    C.depths n = depsL (C.gates.map (fun g => g.inputs)) n := by
  unfold depsL
  rw [List.foldl_map]
  rfl

end shapes

/-! # The depths as a fold over the gate index, with the maximum as a count -/

section depthfold

theorem lt_foldr_max (l : List ℕ) (t : ℕ) : t < l.foldr max 0 ↔ ∃ a ∈ l, t < a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons, lt_max_iff, ih]
    simp

/-- The maximum of a list as a count of the thresholds below it. -/
theorem max_count (l : List ℕ) (B : ℕ) (hB : ∀ a ∈ l, a ≤ B) :
    l.foldr max 0
      = sumR B (fun t => if (List.range l.length).any (fun p => decide (t < l.getD p 0)) = true
          then 1 else 0) := by
  have hM : l.foldr max 0 ≤ B := by
    by_contra h
    obtain ⟨a, ha, hlt⟩ := (lt_foldr_max l B).mp (by omega)
    have := hB a ha
    omega
  rw [sumR_eq]
  have hterm : ∀ t ∈ Finset.range B,
      (if (List.range l.length).any (fun p => decide (t < l.getD p 0)) = true then 1 else 0)
        = if t < l.foldr max 0 then 1 else 0 := by
    intro t _
    have : ((List.range l.length).any (fun p => decide (t < l.getD p 0)) = true)
        ↔ t < l.foldr max 0 := by
      rw [lt_foldr_max, List.any_eq_true]
      constructor
      · rintro ⟨p, hp, h⟩
        have hp' := List.mem_range.mp hp
        rw [List.getD_eq_getElem _ _ hp'] at h
        exact ⟨_, List.getElem_mem hp', of_decide_eq_true h⟩
      · rintro ⟨a, ha, h⟩
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
        exact ⟨p, List.mem_range.mpr hp, by rw [List.getD_eq_getElem _ _ hp]; exact decide_eq_true h⟩
    by_cases h : t < l.foldr max 0
    · rw [ifp _ _ h, ifp _ _ (this.mpr h)]
    · rw [ifn _ _ h, ifn _ _ (fun h' => h (this.mp h'))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_one]
  have : (Finset.range B).filter (fun t => t < l.foldr max 0) = Finset.range (l.foldr max 0) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [this, Finset.card_range]

/-- One step of the depth list: the depth of gate `k`, with thresholds up to `B`. -/
def depStep (inss : List (List ℕ)) (B : ℕ) (D : List ℕ) (k : ℕ) : List ℕ :=
  D ++ [sumR B (fun t => if (List.range (inss.getD k []).length).any
    (fun p => decide (t < D.getD ((inss.getD k []).getD p 0) 0)) = true then 1 else 0) + 1]

/-- All entries after `k` gates are at most `k`, and the fold with thresholds is `depsL`. -/
theorem depsL_fold (inss : List (List ℕ)) (n B : ℕ) : ∀ k, k ≤ inss.length → k ≤ B →
    (List.range k).foldl (depStep inss B) (List.replicate n 0) = depsL (inss.take k) n
      ∧ (depsL (inss.take k) n).length = n + k ∧ ∀ a ∈ depsL (inss.take k) n, a ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _ _
    refine ⟨rfl, by simp [depsL], ?_⟩
    intro a ha
    simp [depsL] at ha
    omega
  | succ k ih =>
    intro hk hB
    obtain ⟨h1, h2, h3⟩ := ih (by omega) (by omega)
    have hk' : k < inss.length := by omega
    have etake : inss.take (k + 1) = inss.take k ++ [inss.getD k []] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', List.getD_eq_getElem _ _ hk']
      rfl
    have estep : depsL (inss.take (k + 1)) n
        = depsL (inss.take k) n ++ [((inss.getD k []).map
            (fun i => (depsL (inss.take k) n).getD i 0)).foldr max 0 + 1] := by
      unfold depsL
      rw [etake, List.foldl_append]
      rfl
    have hbd : ∀ a ∈ (inss.getD k []).map (fun i => (depsL (inss.take k) n).getD i 0), a ≤ k := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      by_cases hi : i < (depsL (inss.take k) n).length
      · rw [List.getD_eq_getElem _ _ hi]
        exact h3 _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Nat.zero_le _
    have hkB : k ≤ B := by omega
    have hmax := max_count ((inss.getD k []).map
      (fun i => (depsL (inss.take k) n).getD i 0)) B (fun a ha => (hbd a ha).trans hkB)
    have hle : ((inss.getD k []).map
        (fun i => (depsL (inss.take k) n).getD i 0)).foldr max 0 ≤ k := by
      by_contra h
      obtain ⟨a, ha, hlt⟩ := (lt_foldr_max ((inss.getD k []).map
        (fun i => (depsL (inss.take k) n).getD i 0)) k).mp (Nat.lt_of_not_le h)
      have := hbd a ha
      omega
    have efun : (fun t => if (List.range (inss.getD k []).length).any
          (fun p => decide (t < (depsL (inss.take k) n).getD ((inss.getD k []).getD p 0) 0)) = true
          then 1 else 0)
        = (fun t => if (List.range ((inss.getD k []).map
            (fun i => (depsL (inss.take k) n).getD i 0)).length).any
          (fun p => decide (t < ((inss.getD k []).map
            (fun i => (depsL (inss.take k) n).getD i 0)).getD p 0)) = true then 1 else 0) := by
      funext t
      rw [List.length_map]
      have : (List.range (inss.getD k []).length).any
          (fun p => decide (t < (depsL (inss.take k) n).getD ((inss.getD k []).getD p 0) 0))
          = (List.range (inss.getD k []).length).any
          (fun p => decide (t < ((inss.getD k []).map
            (fun i => (depsL (inss.take k) n).getD i 0)).getD p 0)) := by
        apply any_congr'
        intro p hp
        have hp' := List.mem_range.mp hp
        rw [List.getD_eq_getElem ((inss.getD k []).map
            (fun i => (depsL (inss.take k) n).getD i 0)) 0 (by simpa using hp'), List.getElem_map,
          List.getD_eq_getElem (inss.getD k []) 0 hp']
      rw [this]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.range_succ, List.foldl_append, h1, estep, hmax]
      show depsL (inss.take k) n ++ [sumR B _ + 1] = _
      rw [efun]
    · rw [estep, List.length_append, h2]
      simp
      omega
    · intro a ha
      rw [estep] at ha
      rcases List.mem_append.mp ha with h | h
      · exact (h3 a h).trans (by omega)
      · have : a = ((inss.getD k []).map
            (fun i => (depsL (inss.take k) n).getD i 0)).foldr max 0 + 1 := by simpa using h
        rw [this]
        omega

end depthfold

/-! # Number facts the parameter terms use -/

section paramfacts

open PEqualNP.CircuitLowerBounds

/-- The ceiling logarithm as a count of the powers below. -/
theorem clog_count (y : ℕ) : Nat.clog 2 y = sumR y (fun i => if 2 ^ i < y then 1 else 0) := by
  rw [sumR_eq]
  have hle : Nat.clog 2 y ≤ y := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hterm : ∀ i ∈ Finset.range y,
      (if 2 ^ i < y then 1 else 0) = if i < Nat.clog 2 y then 1 else 0 := by
    intro i _
    by_cases h : 2 ^ i < y
    · rw [ifp _ _ h, ifp _ _ ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr h)]
    · rw [ifn _ _ h, ifn _ _ (fun h' => h ((Nat.lt_clog_iff_pow_lt (by norm_num)).mp h'))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_one]
  have : (Finset.range y).filter (fun i => i < Nat.clog 2 y) = Finset.range (Nat.clog 2 y) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [this, Finset.card_range]

/-- The size measure from the list of input lists. -/
theorem sOfC_list (C : Circuit) :
    sOfC C = sumR (C.gates.map (fun g => g.inputs)).length
        (fun k => ((C.gates.map (fun g => g.inputs)).getD k []).length)
      + (C.gates.map (fun g => g.inputs)).length := by
  unfold sOfC sumR
  rw [List.length_map]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < C.gates.length := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

/-- The offset of a gate kind from its code. -/
def kOffC (P c : ℕ) : ℕ := if 4 ≤ c then P else if c ≤ 1 then P + 1 else P + 2

theorem kOff_code (P : ℕ) (op : GateOp) : kOff P op = kOffC P (opCode op) := by
  cases op <;> simp [kOff, kOffC, opCode]

theorem isMod_code (op : GateOp) : isMod op = decide (4 ≤ opCode op) := by
  cases op <;> simp [isMod, opCode]

/-- The rank of a wire from the code and the depth lists. -/
def rkL (P n : ℕ) (ops : List ℕ) (deps : List ℕ) (v : ℕ) : ℕ → ℕ
  | 0 =>
    if v < n then 0
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_52
    else if v < n + ops.length then
      (deps.getD v 0 - 1) * (P + 3) + kOffC P (ops.getD (v - n) 3) + 1
    else P + 1
  | s + 1 =>
    if n ≤ v ∧ v < n + ops.length ∧ 4 ≤ ops.getD (v - n) 3 ∧ s < P then
      (deps.getD v 0 - 1) * (P + 3) + s + 1
    else 1

private theorem wm__gh_jkivilin_cd1b96a8_52 : True := trivial

theorem rkN_list (m n : ℕ) (C : Circuit) (v s : ℕ) :
    rkN m n C v s = rkL (qsL m).length n (C.gates.map (fun g => opCode g.op)) (C.depths n) v s := by
  have hop : (C.gates.map (fun g => opCode g.op)).getD (v - n) 3 = opCode (gAt n C v).op := by
    unfold gAt
    by_cases h : v - n < C.gates.length
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
        List.getD_eq_getElem _ _ h]
    · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]
      rfl
  cases s with
  | zero =>
    show (if v < n then 0 else if v < n + C.gates.length then _ else _)
      = (if v < n then 0 else if v < n + (C.gates.map (fun g => opCode g.op)).length then _ else _)
    rw [List.length_map, hop, kOff_code]
    rfl
  | succ s =>
    show (if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length
        then _ else 1)
      = (if n ≤ v ∧ v < n + (C.gates.map (fun g => opCode g.op)).length
          ∧ 4 ≤ (C.gates.map (fun g => opCode g.op)).getD (v - n) 3 ∧ s < (qsL m).length
        then _ else 1)
    rw [List.length_map, hop, isMod_code]
    simp only [decide_eq_true_eq]
    rfl

/-- The number of seeds. -/
theorem seed_card (w r : ℕ) :
    Fintype.card (Seed w r) = 2 ^ (r * w * ((w + 2) * (w + 1)) / 2) := by
  rw [Fintype.card_pi]
  have hj : ∀ j : Fin (w + 2), Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2)
      = 2 ^ (r * w * j.val) := by
    intro j
    have e : Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2) = ((2 ^ w) ^ j.val) ^ r := by
      simp [ZMod.card]
    rw [e, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [Finset.prod_congr rfl (fun j _ => hj j), Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun j => r * w * j) (w + 2), ← Finset.mul_sum]
  congr 1
  have hg := Finset.sum_range_id_mul_two (w + 2)
  have e2 : w + 2 - 1 = w + 1 := by omega
  rw [e2] at hg
  have : r * w * ((w + 2) * (w + 1)) = (r * w * ∑ i ∈ Finset.range (w + 2), i) * 2 := by
    rw [mul_assoc (r * w), hg]
  rw [this, Nat.mul_div_cancel _ (by norm_num)]

end paramfacts

/-! # The choice of `l` and facts about the dummy-input circuit's parameters -/

section lamfacts

open PEqualNP.CircuitLowerBounds

/-- The number of fixed inputs: `kE` times the logarithm, at most `N`. -/
def lamP (kE N : ℕ) : ℕ := min (kE * Nat.clog 2 (N + 2)) N

theorem lamP_le (kE N : ℕ) : lamP kE N ≤ N := Nat.min_le_right _ _

theorem two_pow_lamP (kE N : ℕ) : 2 ^ lamP kE N ≤ (2 * (N + 2)) ^ kE := by
  have h1 : 2 ^ lamP kE N ≤ 2 ^ (kE * Nat.clog 2 (N + 2)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _)
  have hc := Nat.pow_pred_clog_lt_self (b := 2) (x := N + 2) (by omega)
  have hpos : 1 ≤ Nat.clog 2 (N + 2) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (N + 2) = 2 * 2 ^ (Nat.clog 2 (N + 2) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [Nat.pred_eq_sub_one] at hc
  have h2 : 2 ^ Nat.clog 2 (N + 2) ≤ 2 * (N + 2) := by omega
  calc 2 ^ lamP kE N ≤ 2 ^ (kE * Nat.clog 2 (N + 2)) := h1
    _ = (2 ^ Nat.clog 2 (N + 2)) ^ kE := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (2 * (N + 2)) ^ kE := Nat.pow_le_pow_left h2 _

theorem addIn_len (N : ℕ) (C : Circuit) : (addIn N C).gates.length = C.gates.length := by
  show (C.gates.map (shG N)).length = _
  rw [List.length_map]

theorem sOfC_addIn (N : ℕ) (C : Circuit) : sOfC (addIn N C) = sOfC C := by
  unfold sOfC
  rw [addIn_len]
  congr 2
  show (C.gates.map (shG N)).map (fun g => g.inputs.length) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  show (g.inputs.map (shW N)).length = _
  rw [List.length_map]

end lamfacts

end SP84

namespace SP84.BM

open Turing PEqualNP.Library.Machines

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_53
    Function.update (bstk S i cn t o) (Sum.inr BX.T) t' = bstk S i cn t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

private theorem wm__gh_jkivilin_cd1b96a8_53 : True := trivial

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
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

section run

variable (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

local notation "stp" => flip bind (TM2.step (bmProg M e₀ e₁))

variable (v : M.σ) (S : ∀ k, List (M.Γ k))

/-- A frame: every payload bit after a `true`, then `false false`. -/
def frame (w : List Bool) : List Bool := w.flatMap (fun b => [true, b]) ++ [false, false]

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_54

private theorem wm__gh_jkivilin_cd1b96a8_54 : True := trivial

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

end SP84.BM

namespace SP84.REP

open Turing PEqualNP.Library.Machines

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_55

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

private theorem wm__gh_jkivilin_cd1b96a8_55 : True := trivial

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
    (bstk (fun _ => []) [] [] [] o : ∀ k, List (BΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (BΓ M k)) (Sum.inr BX.O) o :=
  (bstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [bstk_nil])

/-! ## Running the composite -/

theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_56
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

private theorem wm__gh_jkivilin_cd1b96a8_56 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_57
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

end SP84.REP

namespace SP84.Glue

open Turing PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

/-- Composition: the first machine, a transfer linear in the middle encoding, the second. -/
theorem within_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (f : α → β) (g : β → γ) (T1 : α → ℕ) (T2 : β → ℕ)
    (h1 : ComputableWithin ea eb f T1) (h2 : ComputableWithin eb ec g T2) :
    ComputableWithin ea ec (fun a => g (f a))
      (fun a => T1 a + (2 * (eb (f a)).length + 2) + T2 (f a)) := by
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
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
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
  exact ⟨⟨comp c1.tm c2.tm φ d, c1.inputAlphabet, c2.outputAlphabet⟩, fun a =>
    ⟨⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
      (Classical.choose_spec (key a)).1⟩⟩⟩

/-- A larger time bound. -/
theorem within_mono {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (T T' : α → ℕ) (h : ComputableWithin ea eb f T) (hT : ∀ a, T a ≤ T' a) :
    ComputableWithin ea eb f T' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  exact ⟨⟨⟨r.steps, r.evals_in_steps⟩, r.steps_le_m.trans (hT a)⟩⟩

/-- Deciding is computing the answer bit. -/
theorem dec_iff {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) :
    DecidableWithin ea S T ↔ ∃ fb : α → Bool, (∀ a, a ∈ S ↔ fb a = true) ∧
      ComputableWithin ea Computability.encodeBool fb T := by
  constructor
  · rintro ⟨fb, c, h1, h2⟩
    exact ⟨fb, h1, c, h2⟩
  · rintro ⟨fb, h1, c, h2⟩
    exact ⟨fb, c, h1, h2⟩

/-- Polynomial time in the length of the encoding, as a bound on the input. -/
theorem within_of_poly {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (h : PEqualNP.Library.ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, ComputableWithin ea eb f (fun a => p.eval (ea a).length) := by
  obtain ⟨c⟩ := h
  exact ⟨c.time, ⟨c.tm, c.inputAlphabet, c.outputAlphabet⟩, fun a => ⟨c.outputsFun a⟩⟩

end SP84.Glue

namespace SP84.End

open Turing PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

/-- Stack alphabets: input (`false`), output (`true`). -/
@[reducible] def AΓ : Bool → Type := fun _ => Bool

/-- The program. The state is (accumulated bit, whether a symbol was popped). -/
def atProg : Unit → TM2.Stmt AΓ Unit (Bool × Bool) :=
  fun _ => .pop false (fun s o => (s.1 && o.getD true, o.isSome))
    (.branch (fun s => s.2)
      (.goto fun _ => ())
      (.push true (fun s => s.1) (.load (fun _ => (true, false)) .halt)))

/-- The machine. -/
def atM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := AΓ
  Λ := Unit
  main := ()
  σ := Bool × Bool
  initialState := (true, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := atProg

/-- The stacks: input, output. -/
def ast (l u : List Bool) : ∀ k, List (AΓ k)
  | false => l
  | true => u

private theorem wm__gh_jkivilin_cd1b96a8_57 : True := trivial

theorem ast_set_in (l l' u : List Bool) : Function.update (ast l u) false l' = ast l' u := by
  funext k
  cases k <;> simp [ast]

theorem ast_set_out (l u u' : List Bool) : Function.update (ast l u) true u' = ast l u' := by
  funext k
  cases k <;> simp [ast]

theorem ast_start (l : List Bool) :
    ast l [] = Function.update (fun _ => [] : ∀ k, List (AΓ k)) false l := by
  funext k
  cases k <;> simp [ast]

theorem ast_end (u : List Bool) :
    ast [] u = Function.update (fun _ => [] : ∀ k, List (AΓ k)) true u := by
  funext k
  cases k <;> simp [ast]

abbrev ACfg : Type := TM2.Cfg AΓ Unit (Bool × Bool)

theorem at_cons (s : Bool × Bool) (x : Bool) (l u : List Bool) :
    TM2.step atProg (⟨some (), s, ast (x :: l) u⟩ : ACfg) =
      some ⟨some (), (s.1 && x, true), ast l u⟩ := by
  simp [TM2.step, atProg, TM2.stepAux, ast, ast_set_in]

theorem at_nil (s : Bool × Bool) (u : List Bool) :
    TM2.step atProg (⟨some (), s, ast [] u⟩ : ACfg) =
      some ⟨none, (true, false), ast [] (s.1 :: u)⟩ := by
  simp [TM2.step, atProg, TM2.stepAux, ast, ast_set_in, ast_set_out]

theorem at_loop : ∀ (l : List Bool) (s : Bool × Bool),
    (flip bind (TM2.step atProg))^[l.length + 1] (some (⟨some (), s, ast l []⟩ : ACfg)) =
      some ⟨none, (true, false), ast [] [s.1 && l.all id]⟩ := by
  intro l
  induction l with
  | nil =>
    intro s
    have h : (s.1 && ([] : List Bool).all id) = s.1 := by simp
    rw [h]
    exact at_nil s []
  | cons x l ih =>
    intro s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step atProg) (some (⟨some (), s, ast (x :: l) []⟩ : ACfg)) =
        some ⟨some (), (s.1 && x, true), ast l []⟩ := at_cons s x l []
    rw [e, ih]
    simp [Bool.and_assoc]

theorem at_run (l : List Bool) :
    (flip bind (TM2.step atProg))^[l.length + 1] (some (initList atM l))
      = some (haltList atM [l.all id]) := by
  refine (congrArg (fun c => (flip bind (TM2.step atProg))^[l.length + 1]
    (some c)) (initList_eq atM l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq atM [l.all id])).symm)
  show (flip bind (TM2.step atProg))^[l.length + 1]
    (some (⟨some (), (true, false), Function.update (fun _ => []) false l⟩ : ACfg)) =
    some (⟨none, (true, false), Function.update (fun _ => []) true [l.all id]⟩ : ACfg)
  rw [← ast_start, at_loop, ← ast_end]
  simp

/-- Whether every bit is true, in `n + 1` steps. -/
theorem allTrue : ComputableWithin (fun x : List Bool => x) Computability.encodeBool
    (fun x => x.all id) (fun x => x.length + 1) := by
  refine ⟨⟨atM, Equiv.refl _, Equiv.refl _⟩, fun x => ⟨{
    steps := x.length + 1
    evals_in_steps := by
      have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
      exact (congrArg (fun l => (flip bind (TM2.step atProg))^[x.length + 1]
        (some (initList atM l))) (hm x)).trans ((at_run x).trans
        (congrArg (fun l => some (haltList atM l)) (hm [x.all id]).symm))
    steps_le_m := le_refl _ }⟩⟩

/-- The same machine with another description of its output. -/
theorem within_recode {α β β' : Type} (ea : α → List Bool) (eb : β → List Bool)
    (eb' : β' → List Bool) (f : α → β) (f' : α → β') (T : α → ℕ)
    (h : ComputableWithin ea eb f T) (he : ∀ a, eb (f a) = eb' (f' a)) :
    ComputableWithin ea eb' f' T := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  rw [← he a]
  exact hc a

/-- The same machine on another domain. -/
theorem within_pre {α α' β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (T : α → ℕ) (h : ComputableWithin ea eb f T) (g : α' → α) :
    ComputableWithin (fun a => ea (g a)) eb (fun a => f (g a)) (fun a => T (g a)) := by
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_58
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a => hc (g a)⟩

end SP84.End

namespace SP84.Calc

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library

variable {α : Type} {e : α → Word}

/-- The encoding of a word next to an encoded value. -/
noncomputable def ext2 (e : α → Word) (y : Word × α) : Word := pairB y.1 (e y.2)

private theorem wm__gh_jkivilin_cd1b96a8_58 : True := trivial

theorem w2Fst : W (ext2 e) (fun y => y.1) :=
  ⟨_, cpt_unpairB1, fun y => congrArg Prod.fst (unpairB_pairB y.1 (e y.2))⟩

theorem w2Lift {f : α → Word} (hf : W e f) : W (ext2 e) (fun y => f y.2) :=
  wSub hf (a := Prod.snd)
    ⟨_, cpt_unpairB2, fun y => congrArg Prod.snd (unpairB_pairB y.1 (e y.2))⟩

/-- One round of the fold on the state `pairB (un i) (pairB (un b) (pairB a ex))`. -/
noncomputable def foldG (gs : Word → Word) (y : Word) : Word :=
  pairB ([true] ++ (unpair y).1)
    (pairB (unpair (unpair y).2).1
      (pairB ((gs (pairB (unpair y).1 (pairB (unpair (unpair (unpair y).2).2).1
          (unpair (unpair (unpair y).2).2).2))).take (unpair (unpair y).2).1.length)
        (unpair (unpair (unpair y).2).2).2))

theorem foldG_time (gs : Word → Word) (hgs : WordTime gs) : WordTime (foldG gs) := by
  have hy : W (id : Word → Word) id := wId
  have h1 := wFst hy
  have h2 := wSnd hy
  have hb := wFst h2
  have h3 := wSnd h2
  have ha := wFst h3
  have hx := wSnd h3
  exact realize (wPair (wApp (wK [true]) h1)
    (wPair hb (wPair (wTake (wLen hb) (wOne (wPair h1 (wPair ha hx)) hgs)) hx)))

/-- The state of the fold. -/
noncomputable def foldSt (i b : ℕ) (a ex : Word) : Word :=
  pairB (un i) (pairB (un b) (pairB a ex))

theorem foldG_st (gs : Word → Word) (i b : ℕ) (a ex : Word) :
    foldG gs (foldSt i b a ex)
      = foldSt (i + 1) b ((gs (pairB (un i) (pairB a ex))).take b) ex := by
  unfold foldG foldSt
  simp only [unpairB_pairB, un_length]
  rfl

theorem foldG_len (gs : Word → Word) (y : Word) :
    (foldG gs y).length ≤ y.length + (2 * (unpair (unpair y).2).1.length + 5) := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpair y).2
  have h3 := unpairB_length (unpair (unpair y).2).2
  unfold foldG
  simp only [pairB_length, List.length_append, List.length_cons, List.length_nil,
    List.length_take]
  simp only [unpairB] at h1 h2 h3
  omega

theorem foldG_measure (gs : Word → Word) (y : Word) :
    2 * (unpair (unpair (foldG gs y)).2).1.length + 5
      ≤ 2 * (unpair (unpair y).2).1.length + 5 := by
  unfold foldG
  simp only [unpairB_pairB]
  exact le_refl _

/-- A fold over a range with a word state cut to a given length in every round. -/
theorem wFoldW {n b : α → ℕ} {init : α → Word} {step : ℕ → Word → α → Word}
    (hn : N e n) (hb : N e b) (hinit : W e init)
    (hstep : W (extended (ext2 e)) (fun y => step y.1 y.2.1 y.2.2)) :
    W e (fun x => (List.range (n x)).foldl (fun a i => (step i a x).take (b x)) (init x)) := by
  obtain ⟨gs, hgs, egs⟩ := hstep
  obtain ⟨cn, hcn, ecn⟩ := hn
  have harg : W e (fun x => foldSt 0 (b x) (init x) (e x)) :=
    wPair (wK []) (wPair hb (wPair hinit wId))
  obtain ⟨ar, har, ear⟩ := harg
  have hit : WordTime (fun s => (foldG gs)^[(cn s).length] (ar s)) :=
    cpt_iterMeasure (foldG_time gs hgs)
      (fun y => 2 * (unpair (unpair y).2).1.length + 5) 5 (foldG_measure gs) (foldG_len gs)
      (fun y => by
        have h1 := unpairB_length y
        have h2 := unpairB_length (unpair y).2
        simp only [unpairB] at h1 h2
        omega)
      hcn har
  have key : ∀ (x : α) (k : ℕ), (foldG gs)^[k] (foldSt 0 (b x) (init x) (e x))
      = foldSt k (b x)
          ((List.range k).foldl (fun a i => (step i a x).take (b x)) (init x)) (e x) := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, foldG_st, List.range_succ, List.foldl_append]
      have := egs (k, ((List.range k).foldl (fun a i => (step i a x).take (b x)) (init x), x))
      simp only [extended, ext2] at this
      rw [this]
      rfl
  have hall : W e (fun x => foldSt (n x) (b x)
      ((List.range (n x)).foldl (fun a i => (step i a x).take (b x)) (init x)) (e x)) :=
    ⟨_, hit, fun x => by
      show (foldG gs)^[(cn (e x)).length] (ar (e x)) = _
      rw [ecn, ear, un_length, key]⟩
  refine wEq (wFst (wSnd (wSnd hall))) (fun x => ?_)
  unfold foldSt
  simp only [unpairB_pairB]

/-- A fold over a range with a number state kept at most `b`. -/
theorem nFold {n b init : α → ℕ} {step : ℕ → ℕ → α → ℕ}
    (hn : N e n) (hb : N e b) (hinit : N e init)
    (hstep : N (extended (ext2 e)) (fun y => step y.1 y.2.1.length y.2.2))
    (hle : ∀ x i a, step i a x ≤ b x) :
    N e (fun x => (List.range (n x)).foldl (fun a i => step i a x) (init x)) := by
  have h := wFoldW (step := fun i a x => un (step i a.length x)) hn hb hinit hstep
  refine wEq h (fun x => ?_)
  have key : ∀ k : ℕ, (List.range k).foldl
      (fun a i => (un (step i a.length x)).take (b x)) (un (init x))
      = un ((List.range k).foldl (fun a i => step i a x) (init x)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, un_length]
      rw [List.take_replicate, min_eq_right (hle x _ _)]
  exact key (n x)

/-! ## Bits and binary arithmetic as terms -/

theorem bXor {p q : α → Bool} (hp : B e p) (hq : B e q) :
    B e (fun x => (p x && !q x) || (!p x && q x)) :=
  bOr (bAnd hp (bNot hq)) (bAnd (bNot hp) hq)

theorem bNe {p q : α → Bool} (hp : B e p) (hq : B e q) : B e (fun x => p x != q x) :=
  wEq (bXor hp hq) (fun x => by
    show [(p x && !q x) || (!p x && q x)] = [p x != q x]
    cases p x <;> cases q x <;> rfl)

/-- A power with a variable exponent, capped by `b`. -/
theorem nMinExp {a k b : α → ℕ} (ha : N e a) (hk : N e k) (hb : N e b) :
    N e (fun x => min (a x ^ k x) (b x)) := by
  have h := nFold (n := k) (b := b) (init := fun x => min 1 (b x))
    (step := fun _ acc x => min (acc * a x) (b x)) hk hb (nMin (nK 1) hb)
    (nMin (nMul (wLen (wLift w2Fst)) (wLift (w2Lift ha))) (wLift (w2Lift hb)))
    (fun x _ _ => Nat.min_le_right _ _)
  refine wEq h (fun x => congrArg un ?_)
  have key : ∀ j : ℕ, (List.range j).foldl (fun acc _ => min (acc * a x) (b x)) (min 1 (b x))
      = min (a x ^ j) (b x) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [pow_succ]
      rcases le_total (a x ^ j) (b x) with h1 | h1
      · rw [min_eq_left h1]
      · rw [min_eq_right h1]
        rcases Nat.eq_zero_or_pos (a x) with h0 | hpos
        · rw [h0]; simp
        · have h2 : b x ≤ b x * a x := Nat.le_mul_of_pos_right _ hpos
          have h3 : b x ≤ a x ^ j * a x := h1.trans (Nat.le_mul_of_pos_right _ hpos)
          rw [min_eq_right h2, min_eq_right h3]
  exact key (k x)

/-- The adder. -/
theorem wAdc {x y : α → Word} {c0 : α → Bool} {k : α → ℕ} (hx : W e x) (hy : W e y)
    (hc : B e c0) (hk : N e k) : W e (fun a => SP84.adc (x a) (y a) (c0 a) (k a)) := by
  have hX : W (extended (ext2 e)) (fun y => x y.2.2) := wLift (w2Lift hx)
  have hY : W (extended (ext2 e)) (fun z => y z.2.2) := wLift (w2Lift hy)
  have hi : N (extended (ext2 e)) (fun y => y.1) := wIndex
  have hst : W (extended (ext2 e)) (fun y => y.2.1) := wLift w2Fst
  have xa := bGet hX hi
  have yb := bGet hY hi
  have c := bGet hst (nK 0)
  have hstep : W (extended (ext2 e)) (fun z => SP84.adcStep (x z.2.2) (y z.2.2) z.1 z.2.1) :=
    wApp (bOr (bAnd xa yb) (bAnd c (bXor xa yb))) (wApp (wTail hst) (bNe (bXor xa yb) c))
  have h := wFoldW (n := k) (b := fun a => k a + 1) (init := fun a => [c0 a])
    (step := fun i st a => SP84.adcStep (x a) (y a) i st) hk (nAdd hk (nK 1)) hc hstep
  exact wEq h (fun a => SP84.adc_take (x a) (y a) (c0 a) (k a) (k a) (le_refl _))

theorem wNotW {v : α → Word} (hv : W e v) : W e (fun a => SP84.notW (v a)) :=
  bMap (f := fun i a => !(v a).getD i false) (wLen hv) (bNot (bGet (wLift hv) wIndex))

theorem wShiftW {Wd p : α → ℕ} {M : α → Word} (hW : N e Wd) (hp : N e p) (hM : W e M) :
    W e (fun a => SP84.shiftW (Wd a) (p a) (M a)) :=
  wTake hW (wApp (wApp (wRepeat hp false) hM) (wRepeat hW false))

/-- The remainder on words. -/
theorem wModW {Wd Bq : α → ℕ} {a M : α → Word} (hW : N e Wd) (hB : N e Bq) (ha : W e a)
    (hM : W e M) : W e (fun x => SP84.modW (Wd x) (Bq x) (a x) (M x)) := by
  have hr : W (extended (ext2 e)) (fun y => y.2.1) := wLift w2Fst
  have hi : N (extended (ext2 e)) (fun y => y.1) := wIndex
  have hW' : N (extended (ext2 e)) (fun y => Wd y.2.2) := wLift (w2Lift hW)
  have hB' : N (extended (ext2 e)) (fun y => Bq y.2.2) := wLift (w2Lift hB)
  have hM' : W (extended (ext2 e)) (fun y => M y.2.2) := wLift (w2Lift hM)
  have hT := wShiftW hW' (nSub (nSub hB' (nK 1)) hi) hM'
  have hadc := wAdc hr (wNotW hT) (bK true) hW'
  have hstep : W (extended (ext2 e))
      (fun y => SP84.modWStep (Wd y.2.2) (Bq y.2.2) (M y.2.2) y.2.1 y.1) :=
    wIf (bGet hadc (nK 0)) (wTail hadc) hr
  have h := wFoldW (n := Bq) (b := fun x => max (Wd x) (a x).length) (init := a)
    (step := fun i r x => SP84.modWStep (Wd x) (Bq x) (M x) r i) hB (nMax hW (wLen ha)) ha hstep
  exact wEq h (fun x => (SP84.modW_take (Wd x) (Bq x) (a x) (M x) _ (le_refl _) (Bq x)).1)

/-! ## Arithmetic modulo `M` as terms -/

theorem nAt {β : Type} {e' : β → Word} {f : α → ℕ} (hf : N e f) {c : β → α}
    (hc : W e' (fun y => e (c y))) : N e' (fun y => f (c y)) := wSub hf hc

theorem nAt1 {β : Type} {e' : β → Word} {f : ℕ → α → ℕ}
    (hf : N (extended e) (fun y => f y.1 y.2)) {c : β → α} (hc : W e' (fun y => e (c y)))
    {i : β → ℕ} (hi : N e' i) : N e' (fun y => f (i y) (c y)) :=
  wSub hf (a := fun y => (i y, c y)) (wPair hi hc)

/-- A term on (index, context) seen on (index, (state, context)). -/
theorem wUnder {f : ℕ → α → Word} (hf : W (extended e) (fun y => f y.1 y.2)) :
    W (extended (ext2 e)) (fun y => f y.1 y.2.2) :=
  wSub hf (a := fun y : ℕ × (Word × α) => (y.1, y.2.2)) (wPair wIndex (wLift (w2Lift wId)))

theorem nSubM {M a b : α → ℕ} (hM : N e M) (ha : N e a) (hb : N e b) :
    N e (fun x => SP84.subM (M x) (a x) (b x)) :=
  nMod (nAdd ha (nSub hM (nMod hb hM))) hM

theorem nQM {M x : α → ℕ} (hM : N e M) (hx : N e x) : N e (fun c => SP84.QM (M c) (x c)) :=
  nSubM hM (nMul (nK 3) (nPow hx 2)) (nMul (nK 2) (nPow hx 3))

theorem flatMap_un (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).flatMap (fun i => un (f i)) = un (SP84.sumR n f) := by
  unfold SP84.sumR
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.map_append, List.sum_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    exact (List.replicate_add _ _ _).symm

theorem nSumR {n : α → ℕ} {f : ℕ → α → ℕ} (hn : N e n)
    (hf : N (extended e) (fun y => f y.1 y.2)) :
    N e (fun x => SP84.sumR (n x) (fun i => f i x)) :=
  wEq (wRange (f := fun i x => un (f i x)) hn hf) (fun _ => flatMap_un _ _)

/-- A product over a variable range, modulo `M > 0`. -/
theorem nProdM {n M : α → ℕ} {f : ℕ → α → ℕ} (hn : N e n) (hM : N e M)
    (hf : N (extended e) (fun y => f y.1 y.2)) (hpos : ∀ x, 0 < M x) :
    N e (fun x => SP84.prodM (M x) (n x) (fun i => f i x)) :=
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_59
  nFold (n := n) (b := M) (init := fun x => 1 % M x)
    (step := fun i acc x => acc * f i x % M x) hn hM (nMod (nK 1) hM)
    (nMod (nMul (wLen (wLift w2Fst)) (wUnder (f := fun i x => un (f i x)) hf)) (wLift (w2Lift hM)))
    (fun x _ _ => (Nat.mod_lt _ (hpos x)).le)

private theorem wm__gh_jkivilin_cd1b96a8_59 : True := trivial

theorem prodM_succ (M k : ℕ) (f : ℕ → ℕ) :
    SP84.prodM M (k + 1) f = SP84.prodM M k f * f k % M := by
  unfold SP84.prodM
  rw [List.range_succ, List.foldl_append]
  rfl

/-- A product over a constant range. -/
theorem nProdMc (k : ℕ) {M : α → ℕ} {f : ℕ → α → ℕ} (hM : N e M)
    (hf : ∀ i, i < k → N e (f i)) : N e (fun x => SP84.prodM (M x) k (fun i => f i x)) := by
  induction k with
  | zero => exact nMod (nK 1) hM
  | succ k ih =>
    exact wEq (nMod (nMul (ih (fun i hi => hf i (by omega))) (hf k (by omega))) hM)
      (fun x => congrArg un (prodM_succ (M x) k (fun i => f i x)).symm)

/-- Toda's polynomial iterated a variable number of times, modulo `M > 0`. -/
theorem nQtM {M t x : α → ℕ} (hM : N e M) (ht : N e t) (hx : N e x) (hpos : ∀ c, 0 < M c) :
    N e (fun c => SP84.QtM (M c) (t c) (x c)) :=
  nFold (n := t) (b := M) (init := x)
    (step := fun _ acc c => SP84.QM (M c) acc) ht hM hx
    (nQM (wLift (w2Lift hM)) (wLen (wLift w2Fst)))
    (fun c _ _ => (Nat.mod_lt _ (hpos c)).le)

/-- The nested elementary symmetric sums of a constant order. -/
theorem nEsN (k : ℕ) {M L : α → ℕ} {z : ℕ → α → ℕ} (hM : N e M) (hL : N e L)
    (hz : N (extended e) (fun y => z y.1 y.2)) :
    ∀ {β : Type} {e' : β → Word} (c : β → α) (_ : W e' (fun y => e (c y))) (s : β → ℕ)
      (_ : N e' s),
      N e' (fun y => SP84.esN (M (c y)) (fun i => z i (c y)) (L (c y)) k (s y)) := by
  induction k with
  | zero =>
    intro β e' c hc s _
    exact nMod (nK 1) (nAt hM hc)
  | succ k ih =>
    intro β e' c hc s hs
    exact nMod (nSumR (nAt hL hc)
      (nIf (p := fun y : ℕ × β => s y.2 ≤ y.1) (nLe (wLift hs) wIndex)
        (nMul (nAt1 hz (c := fun y : ℕ × β => c y.2) (wLift hc) (i := fun y => y.1) wIndex)
          (ih (fun y : ℕ × β => c y.2) (wLift hc) (fun y => y.1 + 1) (nAdd wIndex (nK 1))))
        (nK 0))) (nAt hM hc)

/-! ## The evaluator as terms -/

/-- A bit of a number (no bound needed: the power is capped by the number plus one). -/
theorem bBit {a p : α → ℕ} (ha : N e a) (hp : N e p) : B e (fun x => (a x).testBit (p x)) :=
  wEq (nEq (nMod (nDiv ha (nMinExp (nK 2) hp (nAdd ha (nK 1)))) (nK 2)) (nK 1)) (fun x => by
    show [decide (a x / min (2 ^ p x) (a x + 1) % 2 = 1)] = [(a x).testBit (p x)]
    by_cases h : 2 ^ p x ≤ a x + 1
    · rw [min_eq_left h, Nat.testBit_eq_decide_div_mod_eq]
    · have h1 : a x < 2 ^ p x := by omega
      rw [min_eq_right (by omega), Nat.testBit_eq_false_of_lt h1,
        Nat.div_eq_of_lt (Nat.lt_succ_self _)]
      rfl)

theorem bAt1 {β : Type} {e' : β → Word} {f : ℕ → α → Bool}
    (hf : B (extended e) (fun y => f y.1 y.2)) {c : β → α} (hc : W e' (fun y => e (c y)))
    {i : β → ℕ} (hi : N e' i) : B e' (fun y => f (i y) (c y)) :=
  wSub hf (a := fun y => (i y, c y)) (wPair hi hc)

theorem lAt1 {β : Type} {e' : β → Word} {f : ℕ → α → List ℕ}
    (hf : L (extended e) un (fun y => f y.1 y.2)) {c : β → α} (hc : W e' (fun y => e (c y)))
    {i : β → ℕ} (hi : N e' i) : L e' un (fun y => f (i y) (c y)) :=
  wSub hf (a := fun y => (i y, c y)) (wPair hi hc)

/-- A value term on (wire, context), one range deeper. -/
theorem valLift {val : ℕ → α → ℕ} (hval : N (extended e) (fun y => val y.1 y.2)) :
    N (extended (extended e)) (fun z => val z.1 z.2.2) :=
  wSub hval (a := fun z : ℕ × (ℕ × α) => (z.1, z.2.2)) (wPair wIndex (wLift (wLift wId)))

theorem tHsel {w r a j l i : α → ℕ} (hw : N e w) (hr : N e r) (ha : N e a) (hj : N e j)
    (hl : N e l) (hi : N e i) :
    B e (fun x => SP84.hsel (w x) (r x) (a x) (j x) (l x) (i x)) := by
  have A : N (extended (extended e)) (fun z => a z.2.2) := wLift (wLift ha)
  have Wt : N (extended (extended e)) (fun z => w z.2.2) := wLift (wLift hw)
  have Rt : N (extended (extended e)) (fun z => r z.2.2) := wLift (wLift hr)
  have Jt : N (extended (extended e)) (fun z => j z.2.2) := wLift (wLift hj)
  have Lt : N (extended (extended e)) (fun z => l z.2.2) := wLift (wLift hl)
  have It : N (extended (extended e)) (fun z => i z.2.2) := wLift (wLift hi)
  have RHO : N (extended (extended e)) (fun z => z.2.1) := wLift wIndex
  have Bt : N (extended (extended e)) (fun z => z.1) := wIndex
  have POS : N (extended (extended e))
      (fun z => SP84.posS (w z.2.2) (r z.2.2) (j z.2.2) (l z.2.2) z.2.1 z.1) :=
    nAdd (nMul (nAdd (nMul (nAdd (nMul Jt Rt) Lt) (nAdd Wt (nK 1))) RHO) Wt) Bt
  have inner : N (extended (extended e)) (fun z =>
      if (a z.2.2).testBit (SP84.posS (w z.2.2) (r z.2.2) (j z.2.2) (l z.2.2) z.2.1 z.1) = true
        ∧ (i z.2.2 + 1).testBit z.1 = true then 1 else 0) :=
    nIf (tAnd (bTrue (bBit A POS)) (bTrue (bBit (nAdd It (nK 1)) Bt))) (nK 1) (nK 0)
  exact wForall hj (nEq (nMod (nSumR (wLift hw) inner) (nK 2)) (nK 0))

theorem tFirstB {I : α → List ℕ} {v p : α → ℕ} (hI : L e un I) (hv : N e v) (hp : N e p) :
    B e (fun x => SP84.firstB (I x) (v x) (p x)) := by
  have g1 : N e (fun x => (I x).getD (p x) 0) := lGet hI hp 0
  have hI' : L (extended e) un (fun y => I y.2) := wLift hI
  have g2 : N (extended e) (fun y => (I y.2).getD y.1 0) := lGet hI' wIndex 0
  have g3 : N (extended e) (fun y => (I y.2).getD (p y.2) 0) := wLift g1
  exact bAnd (nLt g1 hv) (bNot (wExists hp (nEq g2 g3)))

theorem tSetSum {w r a : α → ℕ} {val : ℕ → α → ℕ} {I : α → List ℕ} {v c : α → ℕ}
    (hw : N e w) (hr : N e r) (ha : N e a) (hval : N (extended e) (fun y => val y.1 y.2))
    (hI : L e un I) (hv : N e v) (hc : N e c) :
    N e (fun x => SP84.setSum (w x) (r x) (a x) (fun i => val i x) (I x) (v x) (c x)) := by
  have hI' : L (extended e) un (fun y => I y.2) := wLift hI
  have G : N (extended e) (fun y => (I y.2).getD y.1 0) := lGet hI' wIndex 0
  exact nSumR (lLen hI)
    (nIf (tAnd (bTrue (tFirstB hI' (wLift hv) wIndex))
        (bTrue (tHsel (wLift hw) (wLift hr) (wLift ha) (nDiv (wLift hc) (wLift hr))
          (nMod (wLift hc) (wLift hr)) G)))
      (nAt1 hval (c := fun y : ℕ × α => y.2) (wLift wId) G) (nK 0))

theorem tSetLen {w r a : α → ℕ} {I : α → List ℕ} {v c : α → ℕ}
    (hw : N e w) (hr : N e r) (ha : N e a) (hI : L e un I) (hv : N e v) (hc : N e c) :
    N e (fun x => SP84.setLen (w x) (r x) (a x) (I x) (v x) (c x)) := by
  have hI' : L (extended e) un (fun y => I y.2) := wLift hI
  have G : N (extended e) (fun y => (I y.2).getD y.1 0) := lGet hI' wIndex 0
  exact nSumR (lLen hI)
    (nIf (tAnd (bTrue (tFirstB hI' (wLift hv) wIndex))
        (bTrue (tHsel (wLift hw) (wLift hr) (wLift ha) (nDiv (wLift hc) (wLift hr))
          (nMod (wLift hc) (wLift hr)) G)))
      (nK 1) (nK 0))

theorem tFacN {M w r a t : α → ℕ} {val : ℕ → α → ℕ} {I : α → List ℕ} {v c : α → ℕ}
    (hM : N e M) (hpos : ∀ x, 0 < M x) (hw : N e w) (hr : N e r) (ha : N e a) (ht : N e t)
    (hval : N (extended e) (fun y => val y.1 y.2)) (hI : L e un I) (hv : N e v) (hc : N e c) :
    N e (fun x => SP84.facN (M x) (w x) (r x) (a x) (fun i => val i x) (t x) (I x) (v x) (c x)) :=
  nQtM hM ht (nSubM hM (nK 1) (tSetSum hw hr ha hval hI hv hc)) hpos

theorem tSubNc (qs es : ℕ → ℕ) (s : ℕ) {M : α → ℕ} {tS : ℕ → α → ℕ → ℕ}
    {val : ℕ → α → ℕ} {I : α → List ℕ} {v : α → ℕ}
    (hM : N e M) (hpos : ∀ x, 0 < M x) (ht : N e (fun x => tS s x (v x)))
    (hval : N (extended e) (fun y => val y.1 y.2)) (hI : L e un I) (hv : N e v) :
    N e (fun x => SP84.subNc (M x) qs es (fun s' v' => tS s' x v') (fun i => val i x)
      (I x) (v x) s) := by
  have hI' : L (extended e) un (fun y => I y.2) := wLift hI
  have G : N (extended e) (fun y => (I y.2).getD y.1 0) := lGet hI' wIndex 0
  have hz : N (extended e) (fun y =>
      if (I y.2).getD y.1 0 < v y.2 then val ((I y.2).getD y.1 0) y.2 else 0) :=
    nIf (nLt G (wLift hv)) (nAt1 hval (c := fun y : ℕ × α => y.2) (wLift wId) G) (nK 0)
  exact nProdMc (es s) hM (fun i _ =>
    nQtM hM ht (nSubM hM (nK 1)
      (nPow (nEsN (qs s ^ i) (z := fun p x =>
          if (I x).getD p 0 < v x then val ((I x).getD p 0) x else 0) hM (lLen hI) hz
        (fun x => x) wId (fun _ => 0) (nK 0)) (qs s - 1))) hpos)

theorem tGateNc (P : ℕ) (qs es : ℕ → ℕ) {M w r a v : α → ℕ} {opc : α → ℕ → ℕ}
    {ins : α → ℕ → List ℕ} {tM : α → ℕ → ℕ} {tS : ℕ → α → ℕ → ℕ} {val : ℕ → α → ℕ}
    (hM : N e M) (hpos : ∀ x, 0 < M x) (hw : N e w) (hr : N e r) (ha : N e a) (hv : N e v)
    (hop : N e (fun x => opc x (v x))) (hI : L e un (fun x => ins x (v x)))
    (htM : N e (fun x => tM x (v x))) (htS : ∀ s, N e (fun x => tS s x (v x)))
    (hval : N (extended e) (fun y => val y.1 y.2)) :
    N e (fun x => SP84.gateNc (M x) (w x) (r x) (a x) P qs es (opc x) (ins x) (tM x)
      (fun s' v' => tS s' x v') (fun i => val i x) (v x)) := by
  have hI' : L (extended e) un (fun y => ins y.2 (v y.2)) := wLift hI
  have G : N (extended e) (fun y => (ins y.2 (v y.2)).getD y.1 0) := lGet hI' wIndex 0
  have hK : N e (fun x => (w x + 2) * r x) := nMul (nAdd hw (nK 2)) hr
  have hfac : N (extended e) (fun y => SP84.facN (M y.2) (w y.2) (r y.2) (a y.2)
      (fun i => val i y.2) (tM y.2 (v y.2)) (ins y.2 (v y.2)) (v y.2) y.1) :=
    tFacN (wLift hM) (fun y => hpos y.2) (wLift hw) (wLift hr) (wLift ha) (wLift htM)
      (valLift hval) hI' (wLift hv) wIndex
  have hlen : N (extended e) (fun y => SP84.setLen (w y.2) (r y.2) (a y.2)
      (ins y.2 (v y.2)) (v y.2) y.1) :=
    tSetLen (wLift hw) (wLift hr) (wLift ha) hI' (wLift hv) wIndex
  have hand : N e (fun x => SP84.prodM (M x) ((w x + 2) * r x) (fun c =>
      if SP84.setLen (w x) (r x) (a x) (ins x (v x)) (v x) c % 2 = 0
      then SP84.facN (M x) (w x) (r x) (a x) (fun i => val i x) (tM x (v x)) (ins x (v x)) (v x) c
      else SP84.subM (M x) 1 (SP84.facN (M x) (w x) (r x) (a x) (fun i => val i x) (tM x (v x))
        (ins x (v x)) (v x) c))) :=
    nProdM hK hM (nIf (nEq (nMod hlen (nK 2)) (nK 0)) hfac
      (nSubM (wLift hM) (nK 1) hfac)) hpos
  have hor : N e (fun x => SP84.subM (M x) 1 (SP84.prodM (M x) ((w x + 2) * r x) (fun c =>
      SP84.facN (M x) (w x) (r x) (a x) (fun i => val i x) (tM x (v x)) (ins x (v x)) (v x) c))) :=
    nSubM hM (nK 1) (nProdM hK hM hfac hpos)
  have g0 : N e (fun x => (ins x (v x)).getD 0 0) := lGet hI (nK 0) 0
  have hnot : N e (fun x => if 0 < (ins x (v x)).length ∧ (ins x (v x)).getD 0 0 < v x
      then SP84.subM (M x) 1 (val ((ins x (v x)).getD 0 0) x) else 1 % M x) :=
    nIf (tAnd (nLt (nK 0) (lLen hI)) (nLt g0 hv))
      (nSubM hM (nK 1) (nAt1 hval (c := fun x : α => x) wId g0)) (nMod (nK 1) hM)
  have hmod : N e (fun x => SP84.prodM (M x) P (fun s => SP84.subNc (M x) qs es
      (fun s' v' => tS s' x v') (fun i => val i x) (ins x (v x)) (v x) s)) :=
    nProdMc P hM (fun s _ => tSubNc qs es s hM hpos (htS s) hval hI hv)
  have hall : Test e (fun x => (List.range (ins x (v x)).length).all
      (fun p => decide ((ins x (v x)).getD p 0 < v x)) = true) :=
    bTrue (wForall (lLen hI) (nLt G (wLift hv)))
  exact nIf (nEq hop (nK 0)) (nIf hall hand (nK 0))
    (nIf (nEq hop (nK 1)) hor
      (nIf (nEq hop (nK 2)) hnot
        (nIf (nEq hop (nK 3)) (nK 0) hmod)))

/-- The evaluator as a term, by recursion of the proof on the depth bound. -/
theorem tNVc (P : ℕ) (qs es : ℕ → ℕ) {M n glen w r a : α → ℕ} {xb : α → ℕ → Bool}
    {opc : α → ℕ → ℕ} {ins : α → ℕ → List ℕ} {tM : α → ℕ → ℕ} {tS : ℕ → α → ℕ → ℕ}
    (hM : N e M) (hpos : ∀ x, 0 < M x) (hn : N e n) (hg : N e glen) (hw : N e w) (hr : N e r)
    (ha : N e a) (hxb : B (extended e) (fun y => xb y.2 y.1))
    (hopc : N (extended e) (fun y => opc y.2 y.1))
    (hins : L (extended e) un (fun y => ins y.2 y.1))
    (htM : N (extended e) (fun y => tM y.2 y.1))
    (htS : ∀ s, N (extended e) (fun y => tS s y.2 y.1)) (j : ℕ) :
    ∀ {β : Type} {e' : β → Word} (c : β → α) (_ : W e' (fun y => e (c y))) (v : β → ℕ)
      (_ : N e' v),
      N e' (fun y => SP84.NVc (M (c y)) (n (c y)) (glen (c y)) (w (c y)) (r (c y)) (a (c y)) P
        qs es (xb (c y)) (opc (c y)) (ins (c y)) (tM (c y)) (fun s' v' => tS s' (c y) v') j
        (v y)) := by
  induction j with
  | zero =>
    intro β e' c hc v hv
    exact nIf (tAnd (nLt hv (nAt hn hc)) (bTrue (bAt1 (f := fun i x => xb x i) hxb hc hv))) (nMod (nK 1) (nAt hM hc)) (nK 0)
  | succ j ih =>
    intro β e' c hc v hv
    have hin : N e' (fun y => if v y < n (c y) ∧ xb (c y) (v y) = true then 1 % M (c y) else 0) :=
      nIf (tAnd (nLt hv (nAt hn hc)) (bTrue (bAt1 (f := fun i x => xb x i) hxb hc hv))) (nMod (nK 1) (nAt hM hc)) (nK 0)
    have hval : N (extended e') (fun z => SP84.NVc (M (c z.2)) (n (c z.2)) (glen (c z.2))
        (w (c z.2)) (r (c z.2)) (a (c z.2)) P qs es (xb (c z.2)) (opc (c z.2)) (ins (c z.2))
        (tM (c z.2)) (fun s' v' => tS s' (c z.2) v') j z.1) :=
      ih (fun z : ℕ × β => c z.2) (wLift hc) (fun z => z.1) wIndex
    have hgate := tGateNc (e := e') P qs es (M := fun y => M (c y)) (w := fun y => w (c y))
      (r := fun y => r (c y)) (a := fun y => a (c y)) (v := v)
      (opc := fun y => opc (c y)) (ins := fun y => ins (c y)) (tM := fun y => tM (c y))
      (tS := fun s y => tS s (c y))
      (val := fun i y => SP84.NVc (M (c y)) (n (c y)) (glen (c y)) (w (c y)) (r (c y))
        (a (c y)) P qs es (xb (c y)) (opc (c y)) (ins (c y)) (tM (c y))
        (fun s' v' => tS s' (c y) v') j i)
      (nAt hM hc) (fun y => hpos (c y)) (nAt hw hc) (nAt hr hc) (nAt ha hc) hv
      (nAt1 (f := fun i x => opc x i) hopc hc hv) (lAt1 (f := fun i x => ins x i) hins hc hv)
      (nAt1 (f := fun i x => tM x i) htM hc hv)
      (fun s => nAt1 (f := fun i x => tS s x i) (htS s) hc hv) hval
    exact nIf (nLt hv (nAt hn hc)) hin
      (nIf (nLt hv (nAdd (nAt hn hc) (nAt hg hc))) hgate (nK 0))

/-! ## The point value and the coefficient as terms -/

/-- A term on (index, context), with one more range between the index and the context. -/
theorem midLift {g : ℕ × α → Word} (h : W (extended e) g) :
    W (extended (extended e)) (fun z => g (z.1, z.2.2)) :=
  wSub h (a := fun z : ℕ × (ℕ × α) => (z.1, z.2.2)) (wPair wIndex (wLift (wLift wId)))

theorem tCanonB {w r a : α → ℕ} (hw : N e w) (hr : N e r) (ha : N e a) :
    B e (fun x => SP84.canonB (w x) (r x) (a x)) := by
  have hK : N e (fun x => SP84.Kpos (w x) (r x)) :=
    nMul (nMul (nMul (nAdd hw (nK 2)) hr) (nAdd hw (nK 1))) hw
  have p : N (extended e) (fun y => y.1) := wIndex
  have W' : N (extended e) (fun y => w y.2) := wLift hw
  have R' : N (extended e) (fun y => r y.2) := wLift hr
  exact wForall hK (bOr (bNot (bBit (wLift ha) p))
    (nLt (nMod (nDiv p W') (nAdd W' (nK 1))) (nDiv (nDiv (nDiv p W') (nAdd W' (nK 1))) R')))

theorem tPTc (P : ℕ) (qs es : ℕ → ℕ) (dmax : ℕ) {M n glen w r out bound : α → ℕ}
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_60
    {xb : α → ℕ → Bool} {opc : α → ℕ → ℕ} {ins : α → ℕ → List ℕ} {tM : α → ℕ → ℕ}
    {tS : ℕ → α → ℕ → ℕ}
    (hM : N e M) (hpos : ∀ x, 0 < M x) (hn : N e n) (hg : N e glen) (hw : N e w) (hr : N e r)
    (hout : N e out) (hbound : N e bound) (hbd : ∀ x, 2 ^ SP84.Kpos (w x) (r x) ≤ bound x)
    (hxb : B (extended e) (fun y => xb y.2 y.1))
    (hopc : N (extended e) (fun y => opc y.2 y.1))
    (hins : L (extended e) un (fun y => ins y.2 y.1))
    (htM : N (extended e) (fun y => tM y.2 y.1))
    (htS : ∀ s, N (extended e) (fun y => tS s y.2 y.1)) :
    N e (fun x => SP84.PTc (M x) (n x) (glen x) (w x) (r x) P qs es (xb x) (opc x) (ins x)
      (tM x) (fun s' v' => tS s' x v') dmax (out x)) := by
  have hK : N e (fun x => SP84.Kpos (w x) (r x)) :=
    nMul (nMul (nMul (nAdd hw (nK 2)) hr) (nAdd hw (nK 1))) hw
  have h2K : N e (fun x => 2 ^ SP84.Kpos (w x) (r x)) :=
    wEq (nMinExp (nK 2) hK hbound) (fun x => congrArg un (min_eq_left (hbd x)))
  have hNV := tNVc (e := extended e) P qs es (M := fun y => M y.2) (n := fun y => n y.2)
    (glen := fun y => glen y.2) (w := fun y => w y.2) (r := fun y => r y.2)
    (a := fun y => y.1) (xb := fun y => xb y.2) (opc := fun y => opc y.2)
    (ins := fun y => ins y.2) (tM := fun y => tM y.2) (tS := fun s y => tS s y.2)
    (wLift hM) (fun y => hpos y.2) (wLift hn) (wLift hg) (wLift hw) (wLift hr) wIndex
    (midLift hxb) (midLift hopc) (midLift hins) (midLift htM) (fun s => midLift (htS s)) dmax
    (fun y => y) wId (fun y => out y.2) (wLift hout)
  exact nMod (nSumR h2K (nIf (bTrue (tCanonB (wLift hw) (wLift hr) wIndex)) hNV (nK 0))) hM

private theorem wm__gh_jkivilin_cd1b96a8_60 : True := trivial

theorem filter_flatMap {γ : Type} (l : List γ) (p : γ → Bool) :
    l.filter p = l.flatMap (fun a => if p a = true then [a] else []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih]
    cases p a <;> rfl

/-- The positions of the ones of a word, as a list. -/
theorem lOnes {s : α → Word} (hs : W e s) : L e un (fun x => SP84.onesOf (s x)) := by
  have h1 : L (extended e) un (fun y => if (s y.2).getD y.1 false = true then [y.1] else []) :=
    wEq (wIf (bGet (wLift hs) wIndex) (wPair wIndex (wK [])) (wK [])) (fun y => by
      show (if (s y.2).getD y.1 false = true then pairB (un y.1) [] else [])
        = encList un (if (s y.2).getD y.1 false = true then [y.1] else [])
      split <;> simp [encList])
  refine wEq (lJoinRange (f := fun i x => if (s x).getD i false = true then [i] else [])
    (wLen hs) h1) (fun x => ?_)
  exact congrArg (encList un) (filter_flatMap (List.range (s x).length)
    (fun v => (s x).getD v false)).symm

theorem tXbU {s : α → Word} {u v : α → ℕ} (hs : W e s) (hu : N e u) (hv : N e v) :
    B e (fun x => SP84.xbU (s x) (u x) (v x)) := by
  have hones := lOnes hs
  exact bAnd (nLt hv (wLen hs)) (wExists (lLen hones)
    (bAnd (nEq (lGet (l := fun y : ℕ × α => SP84.onesOf (s y.2)) (wLift hones) wIndex 0)
      (wLift hv)) (bBit (wLift hu) wIndex)))

theorem tPcN {h u : α → ℕ} (hh : N e h) (hu : N e u) : N e (fun x => SP84.pcN (h x) (u x)) :=
  nSumR hh (nIf (bTrue (bBit (wLift hu) wIndex)) (nK 1) (nK 0))

theorem tCfNc (P : ℕ) (qs es : ℕ → ℕ) (dmax : ℕ) {M n glen w r out bound : α → ℕ}
    {s : α → Word} {opc : α → ℕ → ℕ} {ins : α → ℕ → List ℕ} {tM : α → ℕ → ℕ}
    {tS : ℕ → α → ℕ → ℕ}
    (hM : N e M) (hpos : ∀ x, 0 < M x) (hn : N e n) (hg : N e glen) (hw : N e w) (hr : N e r)
    (hout : N e out) (hbound : N e bound) (hbd : ∀ x, 2 ^ SP84.Kpos (w x) (r x) ≤ bound x)
    (hs : W e s) (hbd2 : ∀ x, 2 ^ (SP84.onesOf (s x)).length ≤ bound x)
    (hopc : N (extended e) (fun y => opc y.2 y.1))
    (hins : L (extended e) un (fun y => ins y.2 y.1))
    (htM : N (extended e) (fun y => tM y.2 y.1))
    (htS : ∀ s, N (extended e) (fun y => tS s y.2 y.1)) :
    N e (fun x => SP84.cfNc (M x) (n x) (glen x) (w x) (r x) P qs es (opc x) (ins x)
      (tM x) (fun s' v' => tS s' x v') dmax (out x) (s x)) := by
  have H : N e (fun x => (SP84.onesOf (s x)).length) := lLen (lOnes hs)
  have h2H : N e (fun x => 2 ^ (SP84.onesOf (s x)).length) :=
    wEq (nMinExp (nK 2) H hbound) (fun x => congrArg un (min_eq_left (hbd2 x)))
  have hPT := tPTc (e := extended e) P qs es dmax (M := fun y => M y.2) (n := fun y => n y.2)
    (glen := fun y => glen y.2) (w := fun y => w y.2) (r := fun y => r y.2)
    (out := fun y => out y.2) (bound := fun y => bound y.2)
    (xb := fun y v => SP84.xbU (s y.2) y.1 v) (opc := fun y => opc y.2)
    (ins := fun y => ins y.2) (tM := fun y => tM y.2) (tS := fun s y => tS s y.2)
    (wLift hM) (fun y => hpos y.2) (wLift hn) (wLift hg) (wLift hw) (wLift hr) (wLift hout)
    (wLift hbound) (fun y => hbd y.2)
    (tXbU (wLift (wLift hs)) (wLift wIndex) wIndex)
    (midLift hopc) (midLift hins) (midLift htM) (fun s => midLift (htS s))
  exact nMod (nSumR h2H
    (nIf (nEq (nMod (nSub (wLift H) (tPcN (wLift H) wIndex)) (nK 2)) (nK 0)) hPT
      (nSubM (wLift hM) (nK 0) hPT))) hM

/-! ## The binary predicate as a term -/

theorem wAddW {Wd : α → ℕ} {x y : α → Word} (hW : N e Wd) (hx : W e x) (hy : W e y) :
    W e (fun a => SP84.addW (Wd a) (x a) (y a)) :=
  wTail (wAdc hx hy (bK false) hW)

theorem wSubW {Wd : α → ℕ} {x y : α → Word} (hW : N e Wd) (hx : W e x) (hy : W e y) :
    W e (fun a => SP84.subW (Wd a) (x a) (y a)) :=
  wTail (wAdc hx (wNotW hy) (bK true) hW)

theorem bLeB {Wd : α → ℕ} {x y : α → Word} (hW : N e Wd) (hy : W e y) (hx : W e x) :
    B e (fun a => SP84.leB (Wd a) (y a) (x a)) :=
  bGet (wAdc hx (wNotW hy) (bK true) hW) (nK 0)

theorem wDblW {Wd : α → ℕ} {x : α → Word} (hW : N e Wd) (hx : W e x) :
    W e (fun a => SP84.dblW (Wd a) (x a)) :=
  wTake hW (wApp (wK [false]) hx)

theorem wModWW {Wd : α → ℕ} {x M : α → Word} (hW : N e Wd) (hx : W e x) (hM : W e M) :
    W e (fun a => SP84.modWW (Wd a) (x a) (M a)) :=
  wTake hW (wModW (nMul (nK 2) hW) hW (wApp hx (wRepeat hW false)) (wApp hM (wRepeat hW false)))

theorem wFieldW {W1 k : α → ℕ} {word : α → Word} (hW : N e W1) (hk : N e k) (hw : W e word) :
    W e (fun a => SP84.fieldW (W1 a) (k a) (word a)) :=
  wApp (wTake hW (wDrop (nMul hk hW) hw)) (wK [false, false])

/-- The two components of the binary chain, for a constant number of ranks. -/
theorem wChainB {Wd : α → ℕ} {Mf : ℕ → α → Word} {s1 s2 : α → Word} (hW : N e Wd)
    (hMf : ∀ ρ, W e (Mf ρ)) (h1 : W e s1) (h2 : W e s2) : ∀ k : ℕ,
    W e (fun a => (SP84.chainB (Wd a) (fun ρ => Mf ρ a) k (s1 a, s2 a)).1) ∧
      W e (fun a => (SP84.chainB (Wd a) (fun ρ => Mf ρ a) k (s1 a, s2 a)).2) := by
  intro k
  induction k with
  | zero => exact ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    have hr := wModWW hW (wAddW hW i1 (wSubW hW (hMf (k + 1)) (wModWW hW i2 (hMf (k + 1)))))
      (hMf (k + 1))
    exact ⟨hr, wIf (bLeB hW (hMf (k + 1)) (wDblW hW hr)) (hMf (k + 1)) (wRepeat hW false)⟩

theorem bPredB (R : ℕ) {Wd : α → ℕ} {card : α → Word} {Mf : ℕ → α → Word} {s1 s2 : α → Word}
    (hW : N e Wd) (hcard : W e card) (hMf : ∀ ρ, W e (Mf ρ)) (h1 : W e s1) (h2 : W e s2) :
    B e (fun a => SP84.predB (Wd a) (card a) (fun ρ => Mf ρ a) R (s1 a, s2 a)) := by
  obtain ⟨i1, i2⟩ := wChainB hW hMf h1 h2 R
  exact bNot (bLeB hW (wDblW hW i1) (wAddW hW hcard (wDblW hW i2)))

/-- The predicate block: a word of `(R + 3) W1` bits becomes one bit, true when the predicate
fails (so that "all true" means "no point satisfies the circuit"). -/
noncomputable def predBlock (R : ℕ) (word : Word) : Word :=
  [!(SP84.predB (word.length / (R + 3) + 2) (SP84.fieldW (word.length / (R + 3)) 1 word)
      (fun ρ => SP84.fieldW (word.length / (R + 3)) (ρ + 2) word) R
      (SP84.fieldW (word.length / (R + 3)) 0 word, SP84.fieldW (word.length / (R + 3)) 2 word))]

theorem predBlock_time (R : ℕ) : WordTime (predBlock R) := by
  have hw : W (id : Word → Word) id := wId
  have hW1 : N (id : Word → Word) (fun word => word.length / (R + 3)) :=
    nDiv (wLen hw) (nK (R + 3))
  exact realize (bNot (bPredB R (nAdd hW1 (nK 2)) (wFieldW hW1 (nK 1) hw)
    (fun ρ => wFieldW hW1 (nK (ρ + 2)) hw) (wFieldW hW1 (nK 0) hw) (wFieldW hW1 (nK 2) hw)))

/-! ## The context record of a live block -/

/-- The context a live block carries. -/
structure Ctx where
  bound : ℕ
  n : ℕ
  w : ℕ
  r : ℕ
  out : ℕ
  W1 : ℕ
  D : ℕ
  Om : ℕ
  ops : List ℕ
  ins : List (List ℕ)
  tM : List ℕ
  tS : List (List ℕ)
  ctxw : Word

noncomputable def encCtx (c : Ctx) : Word :=
  pairB (un c.bound) (pairB (un c.n) (pairB (un c.w) (pairB (un c.r) (pairB (un c.out)
    (pairB (un c.W1) (pairB (un c.D) (pairB (un c.Om) (pairB (encList un c.ops)
      (pairB (encList (encList un) c.ins) (pairB (encList un c.tM)
        (pairB (encList (encList un) c.tS) c.ctxw)))))))))))

/-- The accessors of the evaluator, read from the lists. -/
def opcC (c : Ctx) (v : ℕ) : ℕ := c.ops.getD (v - c.n) 3
def insC (c : Ctx) (v : ℕ) : List ℕ := c.ins.getD (v - c.n) []
def tMC (c : Ctx) (v : ℕ) : ℕ := c.tM.getD v 0
def tSC (s : ℕ) (c : Ctx) (v : ℕ) : ℕ := (c.tS.getD s []).getD v 0

section ctxterms

variable {c : α → Ctx} (hc : W e (fun x => encCtx (c x)))

include hc

theorem cBound : N e (fun x => (c x).bound) :=
  wEq (wFst hc) (fun x => by simp only [encCtx, unpairB_pairB])

theorem cN : N e (fun x => (c x).n) :=
  wEq (wFst (wSnd hc)) (fun x => by simp only [encCtx, unpairB_pairB])

theorem cW : N e (fun x => (c x).w) :=
  wEq (wFst (wSnd (wSnd hc))) (fun x => by simp only [encCtx, unpairB_pairB])

theorem cR : N e (fun x => (c x).r) :=
  wEq (wFst (wSnd (wSnd (wSnd hc)))) (fun x => by simp only [encCtx, unpairB_pairB])

theorem cOut : N e (fun x => (c x).out) :=
  wEq (wFst (wSnd (wSnd (wSnd (wSnd hc))))) (fun x => by simp only [encCtx, unpairB_pairB])

theorem cW1 : N e (fun x => (c x).W1) :=
  wEq (wFst (wSnd (wSnd (wSnd (wSnd (wSnd hc))))))
    (fun x => by simp only [encCtx, unpairB_pairB])

theorem cOm : N e (fun x => (c x).Om) :=
  wEq (wFst (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd hc))))))))
    (fun x => by simp only [encCtx, unpairB_pairB])

theorem cOps : L e un (fun x => (c x).ops) :=
  wEq (wFst (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd hc)))))))))
    (fun x => by simp only [encCtx, unpairB_pairB])

theorem cIns : L e (encList un) (fun x => (c x).ins) :=
  wEq (wFst (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd hc))))))))))
    (fun x => by simp only [encCtx, unpairB_pairB])

theorem cTM : L e un (fun x => (c x).tM) :=
  wEq (wFst (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd hc)))))))))))
    (fun x => by simp only [encCtx, unpairB_pairB])

theorem cTS : L e (encList un) (fun x => (c x).tS) :=
  wEq (wFst (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd hc))))))))))))
    (fun x => by simp only [encCtx, unpairB_pairB])

theorem cCtxw : W e (fun x => (c x).ctxw) :=
  wEq (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd hc))))))))))))
    (fun x => by simp only [encCtx, unpairB_pairB])

theorem cOpc : N (extended e) (fun y => opcC (c y.2) y.1) :=
  lGet (v := un) (l := fun y : ℕ × α => (c y.2).ops) (i := fun y => y.1 - (c y.2).n)
    (wLift (cOps hc)) (nSub wIndex (wLift (cN hc))) 3

theorem cInsC : L (extended e) un (fun y => insC (c y.2) y.1) :=
  lGet (v := encList un) (l := fun y : ℕ × α => (c y.2).ins) (i := fun y => y.1 - (c y.2).n)
    (wLift (cIns hc)) (nSub wIndex (wLift (cN hc))) []

theorem cTMC : N (extended e) (fun y => tMC (c y.2) y.1) :=
  lGet (v := un) (l := fun y : ℕ × α => (c y.2).tM) (i := fun y => y.1) (wLift (cTM hc)) wIndex 0

theorem cTSC (s : ℕ) : N (extended e) (fun y => tSC s (c y.2) y.1) :=
  lGet (v := un) (l := fun y : ℕ × α => (c y.2).tS.getD s []) (i := fun y => y.1)
    (lGet (v := encList un) (l := fun y : ℕ × α => (c y.2).tS) (i := fun _ => s)
      (wLift (cTS hc)) (nK s) []) wIndex 0

end ctxterms

/-! ## The entry word of a live block as a term -/

/-- The bounds the terms need on a live block. -/
def LiveOK (p : Word × Ctx) : Prop :=
  2 ^ SP84.Kpos p.2.w p.2.r ≤ p.2.bound ∧ 2 ^ p.2.W1 ≤ p.2.bound ∧
    2 ^ (SP84.onesOf p.1).length ≤ p.2.bound

noncomputable def encLive (p : {p : Word × Ctx // LiveOK p}) : Word := pairB p.1.1 (encCtx p.1.2)

/-- The coefficient of a live block. -/
def cfC (P : ℕ) (qs es : ℕ → ℕ) (dmax : ℕ) (s : Word) (c : Ctx) : ℕ :=
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_61
  SP84.cfNc (2 ^ c.W1) c.n c.ops.length c.w c.r P qs es (opcC c) (insC c) (tMC c)
    (fun s' v' => tSC s' c v') dmax c.out s

/-- The entry word of a live block. -/
def entB (P : ℕ) (qs es : ℕ → ℕ) (dmax R : ℕ) (s : Word) (c : Ctx) : Word :=
  if (SP84.onesOf s).length = 0 then
    SP84.bitsOf c.W1 ((c.Om + cfC P qs es dmax s c) % 2 ^ c.W1) ++ c.ctxw
  else
    SP84.bitsOf c.W1 (cfC P qs es dmax s c)
      ++ List.replicate ((R + 2) * c.W1) ((cfC P qs es dmax s c).testBit (c.W1 - 1))

private theorem wm__gh_jkivilin_cd1b96a8_61 : True := trivial

theorem lvS : W encLive (fun p => p.1.1) :=
  ⟨_, cpt_unpairB1, fun p => congrArg Prod.fst (unpairB_pairB p.1.1 (encCtx p.1.2))⟩

theorem lvC : W encLive (fun p => encCtx p.1.2) :=
  ⟨_, cpt_unpairB2, fun p => congrArg Prod.snd (unpairB_pairB p.1.1 (encCtx p.1.2))⟩

theorem lvM : N encLive (fun p => 2 ^ p.1.2.W1) :=
  wEq (nMinExp (nK 2) (cW1 lvC) (cBound lvC)) (fun p => congrArg un (min_eq_left p.2.2.1))

theorem lvCf0 (P : ℕ) (qs es : ℕ → ℕ) (dmax : ℕ) :
    N encLive (fun p => SP84.cfNc (2 ^ p.1.2.W1) p.1.2.n p.1.2.ops.length p.1.2.w p.1.2.r P qs es
      (opcC p.1.2) (insC p.1.2) (tMC p.1.2) (fun s' v' => tSC s' p.1.2 v') dmax p.1.2.out p.1.1) :=
  tCfNc (e := encLive) P qs es dmax (M := fun p => 2 ^ p.1.2.W1) (n := fun p => p.1.2.n)
    (glen := fun p => p.1.2.ops.length) (w := fun p => p.1.2.w) (r := fun p => p.1.2.r)
    (out := fun p => p.1.2.out) (bound := fun p => p.1.2.bound) (s := fun p => p.1.1)
    (opc := fun p => opcC p.1.2) (ins := fun p => insC p.1.2) (tM := fun p => tMC p.1.2)
    (tS := fun s p => tSC s p.1.2)
    lvM (fun p => Nat.pow_pos (by norm_num)) (cN lvC) (lLen (cOps lvC)) (cW lvC) (cR lvC)
    (cOut lvC) (cBound lvC) (fun p => p.2.1) lvS (fun p => p.2.2.2) (cOpc lvC) (cInsC lvC)
    (cTMC lvC) (fun s => cTSC lvC s)

theorem lvCf (P : ℕ) (qs es : ℕ → ℕ) (dmax : ℕ) :
    N encLive (fun p => cfC P qs es dmax p.1.1 p.1.2) := lvCf0 P qs es dmax

theorem lvBits {x : {p : Word × Ctx // LiveOK p} → ℕ} (hx : N encLive x) :
    W encLive (fun p => SP84.bitsOf p.1.2.W1 (x p)) :=
  bMap (f := fun i p => (x p).testBit i) (cW1 lvC) (bBit (wLift hx) wIndex)

theorem replicate_bit (k : ℕ) (b : Bool) :
    (if b = true then List.replicate k true else List.replicate k false) = List.replicate k b := by
  cases b <;> rfl

theorem lvRep (R : ℕ) {x : {p : Word × Ctx // LiveOK p} → ℕ} (hx : N encLive x) :
    W encLive (fun p => List.replicate ((R + 2) * p.1.2.W1) ((x p).testBit (p.1.2.W1 - 1))) :=
  wEq (wIf (bBit hx (nSub (cW1 lvC) (nK 1))) (wRepeat (nMul (nK (R + 2)) (cW1 lvC)) true)
    (wRepeat (nMul (nK (R + 2)) (cW1 lvC)) false)) (fun _ => replicate_bit _ _)

theorem wEntB (P : ℕ) (qs es : ℕ → ℕ) (dmax R : ℕ) :
    W encLive (fun p => entB P qs es dmax R p.1.1 p.1.2) :=
  propIf (nEq (lLen (lOnes lvS)) (nK 0))
    (wApp (lvBits (nMod (nAdd (cOm lvC) (lvCf P qs es dmax)) lvM)) (cCtxw lvC))
    (wApp (lvBits (lvCf P qs es dmax)) (lvRep R (lvCf P qs es dmax)))

theorem flatMap_getD {γ δ : Type} (l : List γ) (d : γ) (f : γ → List δ) :
    (List.range l.length).flatMap (fun i => f (l.getD i d)) = l.flatMap f := by
  have h := rangeGet l d
  calc (List.range l.length).flatMap (fun i => f (l.getD i d))
      = ((List.range l.length).map (fun i => l.getD i d)).flatMap f := by
        rw [List.flatMap_map]
    _ = l.flatMap f := by rw [h]

/-- Framing as a term. -/
theorem wFrame {w : α → Word} (hw : W e w) : W e (fun x => SP84.BM.frame (w x)) :=
  wApp (wEq (wRange (f := fun i x => [true, (w x).getD i false]) (wLen hw)
      (wApp (wK [true]) (bGet (wLift hw) wIndex)))
    (fun x => flatMap_getD (w x) false (fun b => [true, b]))) (wK [false, false])

/-! ## The block functions -/

/-- Field `W1` of a context word. -/
noncomputable def rawW1 (cw : Word) : ℕ :=
  (unpair (unpair (unpair (unpair (unpair (unpair cw).2).2).2).2).2).1.length

/-- Field `D` of a context word. -/
noncomputable def rawD (cw : Word) : ℕ :=
  (unpair (unpair (unpair (unpair (unpair (unpair (unpair cw).2).2).2).2).2).2).1.length

theorem rawW1_enc (c : Ctx) : rawW1 (encCtx c) = c.W1 := by
  simp only [rawW1, encCtx, unpairB_pairB, un_length]

theorem rawD_enc (c : Ctx) : rawD (encCtx c) = c.D := by
  simp only [rawD, encCtx, unpairB_pairB, un_length]

/-- The children of a block in one splitting round: a header stays; a live block gives its
two children (the second is dead if it would have more than `D` ones); a dead block gives two
dead blocks. -/
noncomputable def roundL (R : ℕ) (x : Word) : List Word :=
  if (unpair x).1.length = 0 then [x]
  else if (unpair x).1.length = 1 then
    [pairB (un 1) (pairB ([false] ++ (unpair (unpair x).2).1) (unpair (unpair x).2).2),
      if (SP84.onesOf (unpair (unpair x).2).1).length + 1 ≤ rawD (unpair (unpair x).2).2
        then pairB (un 1) (pairB ([true] ++ (unpair (unpair x).2).1) (unpair (unpair x).2).2)
        else pairB (un 2) (un ((R + 3) * rawW1 (unpair (unpair x).2).2))]
  else [x, x]

/-- The round on a block, as framed output. -/
noncomputable def roundB (R : ℕ) (x : Word) : Word := (roundL R x).flatMap SP84.BM.frame

theorem roundB_time (R : ℕ) : WordTime (roundB R) := by
  have hx : W (id : Word → Word) id := wId
  have htag : N (id : Word → Word) (fun x => (unpair x).1.length) := wLen (wFst hx)
  have hs : W (id : Word → Word) (fun x => (unpair (unpair x).2).1) := wFst (wSnd hx)
  have hcw : W (id : Word → Word) (fun x => (unpair (unpair x).2).2) := wSnd (wSnd hx)
  have hW1 : N (id : Word → Word) (fun x => rawW1 (unpair (unpair x).2).2) :=
    wLen (wFst (wSnd (wSnd (wSnd (wSnd (wSnd hcw))))))
  have hD : N (id : Word → Word) (fun x => rawD (unpair (unpair x).2).2) :=
    wLen (wFst (wSnd (wSnd (wSnd (wSnd (wSnd (wSnd hcw)))))))
  have hlive : ∀ b : Bool, W (id : Word → Word) (fun x =>
      pairB (un 1) (pairB ([b] ++ (unpair (unpair x).2).1) (unpair (unpair x).2).2)) :=
    fun b => wPair (nK 1) (wPair (wApp (wK [b]) hs) hcw)
  have hdead : W (id : Word → Word) (fun x =>
      pairB (un 2) (un ((R + 3) * rawW1 (unpair (unpair x).2).2))) :=
    wPair (nK 2) (nMul (nK (R + 3)) hW1)
  have hsecond := propIf (nLe (nAdd (lLen (lOnes hs)) (nK 1)) hD) (hlive true) hdead
  refine realize (wEq (propIf (nEq htag (nK 0)) (wFrame hx)
    (propIf (nEq htag (nK 1)) (wApp (wFrame (hlive false)) (wFrame hsecond))
      (wApp (wFrame hx) (wFrame hx)))) (fun x => ?_))
  unfold roundB roundL
  split
  · simp
  · split <;> simp

/-- The block of a prefix: live with the context while it has at most `D` ones. -/
noncomputable def blkOf (R : ℕ) (c : Ctx) (s : Word) : Word :=
  if (SP84.onesOf s).length ≤ c.D then pairB (un 1) (pairB s (encCtx c))
  else pairB (un 2) (un ((R + 3) * c.W1))

theorem onesOf_cons (b : Bool) (s : Word) :
    (SP84.onesOf (b :: s)).length = (if b = true then 1 else 0) + (SP84.onesOf s).length := by
  unfold SP84.onesOf
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have e : (List.range s.length).filter ((fun v => (b :: s).getD v false) ∘ Nat.succ)
      = (List.range s.length).filter (fun v => s.getD v false) := by
    apply List.filter_congr
    intro v _
    simp
  rw [e]
  cases b
  · simp
  · simp
    omega

theorem roundL_header (R b : ℕ) : roundL R (pairB (un 0) (un b)) = [pairB (un 0) (un b)] := by
  unfold roundL
  simp only [unpairB_pairB, un_length, ↓reduceIte]

theorem roundL_blk (R : ℕ) (c : Ctx) (s : Word) :
    roundL R (blkOf R c s) = [blkOf R c (false :: s), blkOf R c (true :: s)] := by
  have h0 := onesOf_cons false s
  have h1 := onesOf_cons true s
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add] at h0 h1
  unfold blkOf
  rw [h0, h1]
  by_cases h : (SP84.onesOf s).length ≤ c.D
  · unfold roundL
    simp only [h, ↓reduceIte, unpairB_pairB, un_length, rawD_enc, rawW1_enc, Nat.one_ne_zero]
    by_cases h' : (SP84.onesOf s).length + 1 ≤ c.D
    · have h'' : 1 + (SP84.onesOf s).length ≤ c.D := by omega
      simp [h', h'']
    · have h'' : ¬ (1 + (SP84.onesOf s).length ≤ c.D) := by omega
      simp [h', h'']
  · have h'' : ¬ (1 + (SP84.onesOf s).length ≤ c.D) := by omega
    unfold roundL
    simp [h, h'', unpairB_pairB]

/-- The coefficient stage on a block: the header becomes the Yates header, a live block its
entry word, a dead block the zero word; all framed. -/
theorem coefB_exists (P : ℕ) (qs es : ℕ → ℕ) (dmax R : ℕ) :
    ∃ G : Word → Word, WordTime G ∧
      (∀ b : ℕ, G (pairB (un 0) (un b)) = SP84.BM.frame (List.replicate b true)) ∧
      (∀ p : {p : Word × Ctx // LiveOK p},
        G (pairB (un 1) (encLive p)) = SP84.BM.frame (entB P qs es dmax R p.1.1 p.1.2)) ∧
      (∀ Wt : ℕ, G (pairB (un 2) (un Wt)) = SP84.BM.frame (List.replicate Wt false)) := by
  obtain ⟨gE, hgE, egE⟩ := wFrame (wEntB P qs es dmax R)
  have hx : W (id : Word → Word) id := wId
  have htag : N (id : Word → Word) (fun x => (unpair x).1.length) := wLen (wFst hx)
  have hsnd : W (id : Word → Word) (fun x => (unpair x).2) := wSnd hx
  have hG := realize (propIf (nEq htag (nK 0)) (wFrame (wRepeat (wLen hsnd) true))
    (propIf (nEq htag (nK 1)) (wOne hsnd hgE) (wFrame (wRepeat (wLen hsnd) false))))
  refine ⟨_, hG, ?_, ?_, ?_⟩
  · intro b
    simp only [unpairB_pairB, un_length, ↓reduceIte]
  · intro p
    simp only [unpairB_pairB, un_length, ↓reduceIte, Nat.one_ne_zero]
    exact egE p
  · intro Wt
    simp only [unpairB_pairB, un_length, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]

/-! ## The list of blocks after the rounds -/

theorem pair_range {γ : Type} (g : ℕ → γ) : ∀ k : ℕ,
    (List.range k).flatMap (fun j => [g (2 * j), g (2 * j + 1)]) = (List.range (2 * k)).map g := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      List.range_succ, List.range_succ, List.map_append, List.map_append]
    simp

theorem bitsOf_succ (t a : ℕ) :
    SP84.bitsOf (t + 1) a = a.testBit 0 :: SP84.bitsOf t (a / 2) := by
  unfold SP84.bitsOf
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  show a.testBit (i + 1) = (a / 2).testBit i
  rw [Nat.testBit_succ]

/-- After `t` rounds: the header and the blocks of all prefixes of length `t`, in the order
of their numbers. -/
theorem rounds_list (R : ℕ) (c : Ctx) (b : ℕ) : ∀ t : ℕ,
    (fun ws : List Word => ws.flatMap (roundL R))^[t] [pairB (un 0) (un b), blkOf R c []]
      = pairB (un 0) (un b) :: (List.range (2 ^ t)).map (fun j => blkOf R c (SP84.bitsOf t j)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, List.flatMap_cons, roundL_header, List.flatMap_map]
    have e : (List.range (2 ^ t)).flatMap (fun j => roundL R (blkOf R c (SP84.bitsOf t j)))
        = (List.range (2 ^ t)).flatMap (fun j =>
            [blkOf R c (SP84.bitsOf (t + 1) (2 * j)), blkOf R c (SP84.bitsOf (t + 1) (2 * j + 1))]) := by
      apply List.flatMap_congr
      intro j _
      rw [roundL_blk, bitsOf_succ t (2 * j), bitsOf_succ t (2 * j + 1)]
      have h1 : (2 * j).testBit 0 = false := by simp [Nat.testBit_zero]
      have h2 : (2 * j + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have h3 : 2 * j / 2 = j := by omega
      have h4 : (2 * j + 1) / 2 = j := by omega
      rw [h1, h2, h3, h4]
    rw [e, pair_range (fun a => blkOf R c (SP84.bitsOf (t + 1) a)), pow_succ, Nat.mul_comm]
    rfl

/-! ## A fold with a typed state -/

/-- A fold over a range whose state has an encoding: the step is a term on
(index, (state, context)), and the encoded states stay within `b`. -/
theorem wFoldS {σ : Type} (es : σ → Word) {n b : α → ℕ} {init : α → σ}
    {step : ℕ → σ → α → σ} (hn : N e n) (hb : N e b) (hinit : W e (fun x => es (init x)))
    (hstep : W (fun y : ℕ × (σ × α) => pairB (un y.1) (pairB (es y.2.1) (e y.2.2)))
      (fun y => es (step y.1 y.2.1 y.2.2)))
    (hbd : ∀ x k, k ≤ n x →
      (es ((List.range k).foldl (fun s i => step i s x) (init x))).length ≤ b x) :
    W e (fun x => es ((List.range (n x)).foldl (fun s i => step i s x) (init x))) := by
  obtain ⟨g, hg, eg⟩ := hstep
  have h := wFoldW (n := n) (b := b) (init := fun x => es (init x))
    (step := fun i a x => g (pairB (un i) (pairB a (e x)))) hn hb hinit
    ⟨g, hg, fun _ => rfl⟩
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_62
  refine wEq h (fun x => ?_)
  have key : ∀ k, k ≤ n x →
      (List.range k).foldl (fun a i => (g (pairB (un i) (pairB a (e x)))).take (b x)) (es (init x))
        = es ((List.range k).foldl (fun s i => step i s x) (init x)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have e1 := eg (k, ((List.range k).foldl (fun s i => step i s x) (init x), x))
      simp only at e1
      rw [e1]
      have hl := hbd x (k + 1) hk
      rw [List.range_succ, List.foldl_append] at hl
      exact List.take_of_length_le hl
  exact key (n x) (le_refl _)

end SP84.Calc

namespace SP84.Chain

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library PEqualNP.CircuitLowerBounds
open SP84.Calc

/-- What the chain needs of the root context. -/
def RootOK (R : ℕ) (c : Ctx) : Prop :=
  2 ^ SP84.Kpos c.w c.r ≤ c.bound ∧ 2 ^ c.W1 ≤ c.bound ∧ 2 ^ c.D ≤ c.bound ∧ 1 ≤ c.n ∧
    1 ≤ c.W1 ∧ c.ctxw.length = (R + 2) * c.W1

/-- The header block. -/
noncomputable def hdr (b : ℕ) : Word := pairB (un 0) (un b)

/-- The blocks after `t` rounds. -/
noncomputable def blocksAt (R : ℕ) (c : Ctx) (t : ℕ) : List Word :=
  hdr c.n :: (List.range (2 ^ t)).map (fun j => blkOf R c (SP84.bitsOf t j))

/-- The input of the chain: the number of rounds in unary, then the header and the root. -/
noncomputable def eRoot (R : ℕ) (c : Ctx) : Word :=
  List.replicate c.n true ++ false :: ([hdr c.n, blkOf R c []].flatMap SP84.BM.frame)

variable (P : ℕ) (qs es : ℕ → ℕ) (dmax R : ℕ)

/-- The table entry of index `j`. -/
def tableW (c : Ctx) (j : ℕ) : Word :=
  if (SP84.onesOf (SP84.bitsOf c.n j)).length ≤ c.D
  then entB P qs es dmax R (SP84.bitsOf c.n j) c
  else List.replicate ((R + 3) * c.W1) false

/-- The table. -/
def tableOf (c : Ctx) : List Word := (List.range (2 ^ c.n)).map (tableW P qs es dmax R c)

/-- The answer bit: no word of the transformed table satisfies the predicate. -/
noncomputable def ansOf (c : Ctx) : Bool :=
  ((SP84.bStep^[c.n] (tableOf P qs es dmax R c)).flatMap (predBlock R)).all id

private theorem wm__gh_jkivilin_cd1b96a8_62 : True := trivial

theorem tableW_length (c : Ctx) (hc : RootOK R c) (j : ℕ) :
    (tableW P qs es dmax R c j).length = (R + 3) * c.W1 := by
  unfold tableW
  split
  · unfold entB
    split
    · rw [List.length_append, hc.2.2.2.2.2]
      simp [SP84.bitsOf]
      ring
    · rw [List.length_append, List.length_replicate]
      simp [SP84.bitsOf]
      ring
  · exact List.length_replicate

/-- The record's Yates machine, as a hypothesis. -/
def YatesH : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (D : ℕ), ∀ (m B : ℕ) (xs : List (List Bool)),
    1 ≤ m → 1 ≤ B → xs.length = 2 ^ m → (∀ w ∈ xs, w.length = B) →
    Nonempty (Turing.TM2OutputsInTime M.tm
      ((SP84.BM.frame (List.replicate m true) ++ xs.flatMap SP84.BM.frame).map
        M.inputAlphabet.invFun)
      (some (((SP84.bStep^[m] xs).flatMap SP84.BM.frame).map M.outputAlphabet.invFun))
      (D * (m + 1) * ((xs.flatMap SP84.BM.frame).length + 1)))

/-- The time of the chain. -/
noncomputable def Tback (pR pC pP : Polynomial ℕ) (Gc : Word → Word) (DY : ℕ) (c : Ctx) : ℕ :=
  (SP84.REP.rcostE (fun ws : List Word => ws.flatMap SP84.BM.frame)
      (fun ws => ws.flatMap (roundL R))
      (fun ws => SP84.BM.cost (fun w => pR.eval w.length) (roundB R) ws
        + (ws.flatMap (roundB R)).length + 2) c.n [hdr c.n, blkOf R c []]
    + c.n + 2 * ([hdr c.n, blkOf R c []].flatMap SP84.BM.frame).length
    + 2 * ((blocksAt R c c.n).flatMap SP84.BM.frame).length + 6)
  + (2 * ((blocksAt R c c.n).flatMap SP84.BM.frame).length + 2)
  + (SP84.BM.cost (fun w => pC.eval w.length) Gc (blocksAt R c c.n)
      + ((blocksAt R c c.n).flatMap Gc).length + 2)
  + (2 * (SP84.BM.frame (List.replicate c.n true)
        ++ (tableOf P qs es dmax R c).flatMap SP84.BM.frame).length + 2)
  + DY * (c.n + 1) * (((tableOf P qs es dmax R c).flatMap SP84.BM.frame).length + 1)
  + (2 * ((SP84.bStep^[c.n] (tableOf P qs es dmax R c)).flatMap SP84.BM.frame).length + 2)
  + (SP84.BM.cost (fun w => pP.eval w.length) (predBlock R)
        (SP84.bStep^[c.n] (tableOf P qs es dmax R c))
      + ((SP84.bStep^[c.n] (tableOf P qs es dmax R c)).flatMap (predBlock R)).length + 2)
  + (2 * ((SP84.bStep^[c.n] (tableOf P qs es dmax R c)).flatMap (predBlock R)).length + 2)
  + (((SP84.bStep^[c.n] (tableOf P qs es dmax R c)).flatMap (predBlock R)).length + 1)

theorem coef_blocks (Gc : Word → Word)
    (g1 : ∀ b : ℕ, Gc (pairB (un 0) (un b)) = SP84.BM.frame (List.replicate b true))
    (g2 : ∀ p : {p : Word × Ctx // LiveOK p},
      Gc (pairB (un 1) (encLive p)) = SP84.BM.frame (entB P qs es dmax R p.1.1 p.1.2))
    (g3 : ∀ Wt : ℕ, Gc (pairB (un 2) (un Wt)) = SP84.BM.frame (List.replicate Wt false))
    (c : Ctx) (hc : RootOK R c) :
    (blocksAt R c c.n).flatMap Gc
      = SP84.BM.frame (List.replicate c.n true)
        ++ (tableOf P qs es dmax R c).flatMap SP84.BM.frame := by
  unfold blocksAt tableOf
  rw [List.flatMap_cons, List.flatMap_map, List.flatMap_map]
  congr 1
  · exact g1 c.n
  · apply List.flatMap_congr
    intro j _
    unfold blkOf tableW
    by_cases h : (SP84.onesOf (SP84.bitsOf c.n j)).length ≤ c.D
    · rw [SP84.ifp _ _ h, SP84.ifp _ _ h]
      have hok : LiveOK (SP84.bitsOf c.n j, c) :=
        ⟨hc.1, hc.2.1, (Nat.pow_le_pow_right (by norm_num) h).trans hc.2.2.1⟩
      exact g2 ⟨(SP84.bitsOf c.n j, c), hok⟩
    · rw [SP84.ifn _ _ h, SP84.ifn _ _ h]
      exact g3 _

/-- The chain: from the root to the answer bit. -/
theorem back_chain (HY : YatesH) :
    ∃ (pR pC pP : Polynomial ℕ) (Gc : Word → Word) (DY : ℕ),
      (∀ b : ℕ, Gc (pairB (un 0) (un b)) = SP84.BM.frame (List.replicate b true)) ∧
      (∀ p : {p : Word × Ctx // LiveOK p},
        Gc (pairB (un 1) (encLive p)) = SP84.BM.frame (entB P qs es dmax R p.1.1 p.1.2)) ∧
      (∀ Wt : ℕ, Gc (pairB (un 2) (un Wt)) = SP84.BM.frame (List.replicate Wt false)) ∧
      ComputableWithin (fun c : {c : Ctx // RootOK R c} => eRoot R c.1)
        Computability.encodeBool (fun c => ansOf P qs es dmax R c.1)
        (fun c => Tback P qs es dmax R pR pC pP Gc DY c.1) := by
  obtain ⟨Gc, hGc, g1, g2, g3⟩ := coefB_exists P qs es dmax R
  obtain ⟨pR, hR⟩ := SP84.Glue.within_of_poly (fun w : Word => w) (fun w : Word => w) _
    (roundB_time R)
  obtain ⟨pC, hC⟩ := SP84.Glue.within_of_poly (fun w : Word => w) (fun w : Word => w) _ hGc
  obtain ⟨pP, hP⟩ := SP84.Glue.within_of_poly (fun w : Word => w) (fun w : Word => w) _
    (predBlock_time R)
  obtain ⟨MY, DY, hY⟩ := HY
  refine ⟨pR, pC, pP, Gc, DY, g1, g2, g3, ?_⟩
  -- the rounds
  have b1 := SP84.BM.blockMap (roundB R) _ hR
  have b1' := SP84.End.within_recode _ _ (fun ws : List Word => ws.flatMap SP84.BM.frame) _
    (fun ws : List Word => ws.flatMap (roundL R)) _ b1 (fun ws => by
      show ws.flatMap (roundB R) = (ws.flatMap (roundL R)).flatMap SP84.BM.frame
      rw [List.flatMap_assoc]
      rfl)
  have r1 := SP84.REP.repeatE (fun ws : List Word => ws.flatMap SP84.BM.frame)
    (fun ws => ws.flatMap (roundL R)) _ b1'
  have r2 := SP84.End.within_pre _ _ _ _ r1
    (fun c : {c : Ctx // RootOK R c} => (c.1.n, [hdr c.1.n, blkOf R c.1 []]))
  have s1 := SP84.End.within_recode _ _
    (fun c : {c : Ctx // RootOK R c} => (blocksAt R c.1 c.1.n).flatMap SP84.BM.frame) _
    (fun c => c) _ r2 (fun c => by
      show ((fun ws : List Word => ws.flatMap (roundL R))^[c.1.n]
        [hdr c.1.n, blkOf R c.1 []]).flatMap SP84.BM.frame = _
      unfold hdr
      rw [rounds_list]
      rfl)
  -- the coefficient stage
  have b2 := SP84.BM.blockMap Gc _ hC
  have b2' := SP84.End.within_pre _ _ _ _ b2
    (fun c : {c : Ctx // RootOK R c} => blocksAt R c.1 c.1.n)
  have s2 := SP84.End.within_recode _ _
    (fun c : {c : Ctx // RootOK R c} => SP84.BM.frame (List.replicate c.1.n true)
      ++ (tableOf P qs es dmax R c.1).flatMap SP84.BM.frame) _ (fun c => c) _ b2'
    (fun c => coef_blocks P qs es dmax R Gc g1 g2 g3 c.1 c.2)
  -- Yates
  have s3 : ComputableWithin
      (fun c : {c : Ctx // RootOK R c} => SP84.BM.frame (List.replicate c.1.n true)
        ++ (tableOf P qs es dmax R c.1).flatMap SP84.BM.frame)
      (fun c : {c : Ctx // RootOK R c} =>
        (SP84.bStep^[c.1.n] (tableOf P qs es dmax R c.1)).flatMap SP84.BM.frame)
      (fun c => c)
      (fun c => DY * (c.1.n + 1)
        * (((tableOf P qs es dmax R c.1).flatMap SP84.BM.frame).length + 1)) :=
    ⟨MY, fun c => hY c.1.n ((R + 3) * c.1.W1) (tableOf P qs es dmax R c.1) c.2.2.2.2.1
      (Nat.mul_pos (by omega) c.2.2.2.2.2.1) (by simp [tableOf])
      (fun w hw => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
        exact tableW_length P qs es dmax R c.1 c.2 j)⟩
  -- the predicate stage
  have b4 := SP84.BM.blockMap (predBlock R) _ hP
  have s4 := SP84.End.within_pre _ _ _ _ b4
    (fun c : {c : Ctx // RootOK R c} => SP84.bStep^[c.1.n] (tableOf P qs es dmax R c.1))
  have s4' := SP84.End.within_recode _ _
    (fun c : {c : Ctx // RootOK R c} =>
      (SP84.bStep^[c.1.n] (tableOf P qs es dmax R c.1)).flatMap (predBlock R)) _
    (fun c => c) _ s4 (fun _ => rfl)
  -- the all-true test
  have s5 := SP84.End.within_pre _ _ _ _ SP84.End.allTrue
    (fun c : {c : Ctx // RootOK R c} =>
      (SP84.bStep^[c.1.n] (tableOf P qs es dmax R c.1)).flatMap (predBlock R))
  have c12 := SP84.Glue.within_comp _ _ _ _ _ _ _ s1 s2
  have c123 := SP84.Glue.within_comp _ _ _ _ _ _ _ c12 s3
  have c1234 := SP84.Glue.within_comp _ _ _ _ _ _ _ c123 s4'
  have call := SP84.Glue.within_comp _ _ _ _ _ _ _ c1234 s5
  refine SP84.Glue.within_mono _ _ _ _ _ call (fun c => ?_)
  have e : (fun ws : List Word => ws.flatMap (roundL R))^[c.1.n] [hdr c.1.n, blkOf R c.1 []]
      = blocksAt R c.1 c.1.n := by
    unfold hdr blocksAt
    rw [rounds_list]
    rfl
  unfold Tback
  dsimp only
  rw [coef_blocks P qs es dmax R Gc g1 g2 g3 c.1 c.2, e]

end SP84.Chain

namespace SP84.Fin

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.CircuitLowerBounds SP84.Calc SP84.Chain

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]

/-- The context of the algorithm on `C' = orCopies N l C`, with a given bound. -/
noncomputable def ctxOf (m d N l : ℕ) (C : Circuit) (bound : ℕ) : Ctx where
  bound := bound
  n := N - l
  w := SP84.LP N l C
  r := SP84.rP N l C
  out := (SP84.orCopies N l C).output
  W1 := SP84.W1P m d N l C
  D := SP84.XRP m d N l C
  Om := 2 ^ SP84.XRP m d N l C
  ops := (SP84.orCopies N l C).gates.map (fun g => SP84.opCode g.op)
  ins := (SP84.orCopies N l C).gates.map (fun g => g.inputs)
  tM := (List.range ((N - l) + (SP84.orCopies N l C).gates.length)).map
    (fun v => SP84.tauP m d N l C (SP84.rkN m (N - l) (SP84.orCopies N l C) v 0))
  tS := (List.range (SP84.qsL m).length).map (fun s =>
    (List.range ((N - l) + (SP84.orCopies N l C).gates.length)).map
      (fun v => SP84.tauP m d N l C (SP84.rkN m (N - l) (SP84.orCopies N l C) v (s + 1))))
  ctxw := SP84.digW (SP84.W1P m d N l C) (SP84.ctxP m d N l C)

/-- The coefficient of a block of this context is the coefficient `cfP`. -/
theorem ctx_cf (m d N l : ℕ) (C : Circuit) (bound j : ℕ) :
    cfC (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2) (SP84.bitsOf (N - l) j)
        (ctxOf m d N l C bound)
      = SP84.cfP m d N l C (SP84.W1P m d N l C) j := by
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_63
  unfold cfC SP84.cfP
  rw [← SP84.cfNc_eq]
  have h1 : opcC (ctxOf m d N l C bound)
      = fun v => SP84.opCode (SP84.gAt (N - l) (SP84.orCopies N l C) v).op := by
    funext v
    exact getD_map' (fun g : Gate => SP84.opCode g.op) _ _ ⟨GateOp.maj, []⟩
  have h2 : insC (ctxOf m d N l C bound)
      = fun v => (SP84.gAt (N - l) (SP84.orCopies N l C) v).inputs := by
    funext v
    exact getD_map' (fun g : Gate => g.inputs) _ _ ⟨GateOp.maj, []⟩
  have h3 : (ctxOf m d N l C bound).ops.length = (SP84.orCopies N l C).gates.length := by
    simp [ctxOf]
  rw [h1, h2, h3]
  apply SP84.cfNc_congr
  intro v hv1 hv2
  have hv : v < (N - l) + (SP84.orCopies N l C).gates.length := hv2
  refine ⟨?_, ?_⟩
  · show ((List.range ((N - l) + (SP84.orCopies N l C).gates.length)).map _).getD v 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
  · intro s hs
    have e1 : ((List.range (SP84.qsL m).length).map (fun s =>
        (List.range ((N - l) + (SP84.orCopies N l C).gates.length)).map
          (fun v => SP84.tauP m d N l C (SP84.rkN m (N - l) (SP84.orCopies N l C) v (s + 1))))).getD
          s []
        = (List.range ((N - l) + (SP84.orCopies N l C).gates.length)).map
          (fun v => SP84.tauP m d N l C (SP84.rkN m (N - l) (SP84.orCopies N l C) v (s + 1))) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, List.getElem_range]
    show (((List.range (SP84.qsL m).length).map _).getD s []).getD v 0 = _
    rw [e1, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]

private theorem wm__gh_jkivilin_cd1b96a8_63 : True := trivial

theorem ones_zero_iff (n j : ℕ) (hj : j < 2 ^ n) :
    (SP84.onesOf (SP84.bitsOf n j)).length = 0 ↔ j = 0 := by
  have hc := SP84.setL_card n (SP84.bitsOf n j) (by simp [SP84.bitsOf])
  rw [SP84.setL_bitsOf] at hc
  rw [← hc, Finset.card_eq_zero]
  constructor
  · intro h
    have e := SP84.codeM_setOf n j hj
    rw [h] at e
    rw [← e]
    apply Nat.eq_of_testBit_eq
    intro u
    rw [Nat.zero_testBit, Bool.eq_false_iff]
    intro hb
    obtain ⟨_, hm⟩ := (SP84.codeM_testBit (∅ : Finset (Fin n)) u).mp hb
    exact absurd hm (Finset.notMem_empty _)
  · intro h
    rw [h]
    unfold SP84.setOf
    ext v
    simp

/-- The table of the chain is the table of entry words. -/
theorem ctx_table (m d N l : ℕ) (C : Circuit) (bound j : ℕ) (hj : j < 2 ^ (N - l)) :
    tableW (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2) (SP84.RP m d)
        (ctxOf m d N l C bound) j
      = SP84.entW m d N l C (SP84.W1P m d N l C) j := by
  have hcf : cfC (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2)
      (SP84.bitsOf (ctxOf m d N l C bound).n j) (ctxOf m d N l C bound)
      = SP84.cfP m d N l C (SP84.W1P m d N l C) j := ctx_cf m d N l C bound j
  unfold tableW SP84.entW entB
  show (if (SP84.onesOf (SP84.bitsOf (N - l) j)).length ≤ SP84.XRP m d N l C then _ else _) = _
  by_cases h : (SP84.onesOf (SP84.bitsOf (N - l) j)).length ≤ SP84.XRP m d N l C
  · rw [SP84.ifp _ _ h, SP84.ifp _ _ h]
    show (if (SP84.onesOf (SP84.bitsOf (N - l) j)).length = 0 then _ else _) = _
    by_cases h0 : j = 0
    · rw [SP84.ifp _ _ ((ones_zero_iff (N - l) j hj).mpr h0), SP84.ifp _ _ h0, hcf]
      rfl
    · rw [SP84.ifn _ _ (fun h' => h0 ((ones_zero_iff (N - l) j hj).mp h')), SP84.ifn _ _ h0, hcf]
      rfl
  · rw [SP84.ifn _ _ h, SP84.ifn _ _ h]
    rfl

/-- The context is a valid root when the bound is large enough. -/
theorem ctx_root (m d N l : ℕ) (C : Circuit) (bound : ℕ)
    (hb1 : 2 ^ SP84.Kpos (SP84.LP N l C) (SP84.rP N l C) ≤ bound)
    (hb2 : 2 ^ SP84.W1P m d N l C ≤ bound) (hN : 1 ≤ N - l) :
    RootOK (SP84.RP m d) (ctxOf m d N l C bound) := by
  have hge := SP84.W1P_ge m d N l C
  have hD : 2 ^ SP84.XRP m d N l C ≤ bound :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hb2
  refine ⟨hb1, hb2, hD, hN, by show 1 ≤ SP84.W1P m d N l C; omega, ?_⟩
  show (SP84.digW (SP84.W1P m d N l C) (SP84.ctxP m d N l C)).length = _
  rw [SP84.digW_length, SP84.ctxP_length]
  rfl

/-- The record's statement on the integer rounds (`69ce6c98ef77`), as a hypothesis. -/
def ZetaH : Prop :=
  ∀ (m : ℕ) (f : List ℤ), f.length = 2 ^ m → (SP84.zStep^[m] f).length = 2 ^ m ∧
    ∀ i, i < 2 ^ m → (SP84.zStep^[m] f).getD i 0
      = ∑ j ∈ (Finset.range (2 ^ m)).filter (fun j => j &&& i = j), f.getD j 0

theorem entW_length (m d N l : ℕ) (C : Circuit) (W1 j : ℕ) :
    (SP84.entW m d N l C W1 j).length = (SP84.RP m d + 3) * W1 := by
  unfold SP84.entW
  split
  · split
    · rw [List.length_append, SP84.digW_length, SP84.ctxP_length]
      simp [SP84.bitsOf]
      ring
    · rw [List.length_append, List.length_replicate]
      simp [SP84.bitsOf]
      ring
  · exact List.length_replicate

theorem all_congr' {α : Type} (l : List α) (f g : α → Bool) (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

open Classical in
/-- The answer of the chain on the context of the algorithm: the circuit is unsatisfiable. -/
theorem root_decides (ZH : ZetaH) (m d : ℕ) (hm : 1 ≤ m) (N l : ℕ) (C : Circuit) (hl : l ≤ N)
    (hg : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ ∀ u ∈ g.inputs, u < N + C.size)
    (hout : C.output < N + C.size) (hdepth : C.depth N ≤ d) (bound : ℕ) :
    ansOf (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2) (SP84.RP m d)
        (ctxOf m d N l C bound)
      = decide (∀ z : List Bool, z.length = N → C.eval z = false) := by
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = tableOf (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2)
      (SP84.RP m d) (ctxOf m d N l C bound) := ⟨_, rfl⟩
  have hxs' : xs = (List.range (2 ^ (N - l))).map (SP84.entW m d N l C (SP84.W1P m d N l C)) := by
    rw [hxs]
    unfold tableOf
    apply List.map_congr_left
    intro j hj
    exact ctx_table m d N l C bound j (List.mem_range.mp hj)
  have hlen : xs.length = 2 ^ (N - l) := by rw [hxs']; simp
  have hget : ∀ j, j < 2 ^ (N - l) →
      xs.getD j [] = SP84.entW m d N l C (SP84.W1P m d N l C) j := by
    intro j hj
    rw [hxs', List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getElem_range]
  have hB : ∀ w ∈ xs, w.length = (SP84.RP m d + 3) * SP84.W1P m d N l C := by
    intro w hw
    rw [hxs'] at hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    exact entW_length m d N l C _ j
  have hZ := ZH (N - l) (xs.map (fun w => ((SP84.numB w : ℕ) : ℤ))) (by simp [hlen])
  have hY := SP84.yates_bits (N - l) _ xs hlen hB hZ.2
  have hrel : SP84.RelB ((SP84.RP m d + 3) * SP84.W1P m d N l C) xs
      (xs.map (fun w => ((SP84.numB w : ℕ) : ℤ))) := by
    refine ⟨by simp, hB, fun i hi => ?_⟩
    have e : (xs.map (fun w => ((SP84.numB w : ℕ) : ℤ))).getD i 0
        = ((SP84.numB (xs.getD i []) : ℕ) : ℤ) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    rw [e]
  obtain ⟨ol, oB, _⟩ := SP84.rel_iter _ (N - l) _ _ hrel
  rw [hZ.1] at ol
  obtain ⟨out, hout'⟩ : ∃ out, out = SP84.bStep^[N - l] xs := ⟨_, rfl⟩
  rw [← hout'] at ol oB hY
  have hpred : ∀ i, i < 2 ^ (N - l) →
      predBlock (SP84.RP m d) (out.getD i []) = [!(SP84.orCopies N l C).eval (SP84.bitsOf (N - l) i)] := by
    intro i hi
    have hmem : out.getD i [] ∈ out := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have hwl := oB _ hmem
    have hnum : SP84.numB (out.getD i [])
        = (∑ j ∈ (Finset.range (2 ^ (N - l))).filter (fun j => j &&& i = j),
            SP84.numB (SP84.entW m d N l C (SP84.W1P m d N l C) j))
          % 2 ^ ((SP84.RP m d + 3) * SP84.W1P m d N l C) := by
      rw [hY i hi]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [hget j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)]
    have hw := SP84.words_decide m d hm N l C hl hg hout hdepth (SP84.W1P m d N l C)
      (SP84.W1P_ge m d N l C) (SP84.ctxP_lt m d hm N l C hl hg hout hdepth) (out.getD i []) i
      hwl hnum
    unfold predBlock
    rw [hwl, Nat.mul_div_cancel_left _ (by omega : 0 < SP84.RP m d + 3), hw]
  have hans : ansOf (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2) (SP84.RP m d)
      (ctxOf m d N l C bound)
      = (List.range (2 ^ (N - l))).all
          (fun i => !(SP84.orCopies N l C).eval (SP84.bitsOf (N - l) i)) := by
    unfold ansOf
    show ((SP84.bStep^[N - l] (tableOf _ _ _ _ _ (ctxOf m d N l C bound))).flatMap
      (predBlock (SP84.RP m d))).all id = _
    rw [← hxs, ← hout']
    have e : out = (List.range (2 ^ (N - l))).map (fun i => out.getD i []) := by
      have := rangeGet out ([] : List Bool)
      rw [ol] at this
      exact this.symm
    rw [e, List.flatMap_map, List.all_flatMap]
    apply all_congr'
    intro i hi
    have e2 : ((List.range (2 ^ (N - l))).map (fun i => out.getD i [])).getD i [] = out.getD i [] := by
      rw [← e]
    rw [hpred i (List.mem_range.mp hi)]
    simp
  rw [hans, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff,
    SP84.orCopies_unsat N l C hl hout, SP84.unsat_iff_bits]
  constructor
  · intro h i hi
    have := h i (List.mem_range.mpr hi)
    simpa using this
  · intro h i hi
    rw [h i (List.mem_range.mp hi)]
    rfl

end SP84.Fin

namespace SP84.Dec

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library PEqualNP.CircuitLowerBounds
open SP84.Calc

variable {α : Type} {e : α → Word}

/-! ## Numbers -/

/-- The number of marked bit pairs at the start of a word. -/
def natLen (y : Word) : ℕ :=
  SP84.sumR y.length (fun j => if (List.range (j + 1)).all (fun i => y.getD (2 * i) false) = true
    then 1 else 0)

/-- The value of the number at the start of a word, with powers capped by `cap`. -/
def natVal (y : Word) (cap : ℕ) : ℕ :=
  SP84.sumR (natLen y) (fun i => if y.getD (2 * i + 1) false = true then min (2 ^ i) cap else 0)

/-- The word after the number. -/
def natRest (y : Word) : Word := y.drop (2 * natLen y + 1)

theorem pairs_getD (bs tail : List Bool) :
    (∀ i, i < bs.length → (bs.flatMap (fun b => [true, b]) ++ tail).getD (2 * i) false = true) ∧
    (∀ i, i < bs.length →
      (bs.flatMap (fun b => [true, b]) ++ tail).getD (2 * i + 1) false = bs.getD i false) ∧
    (bs.flatMap (fun b => [true, b]) ++ tail).drop (2 * bs.length) = tail := by
  induction bs with
  | nil => exact ⟨fun i h => by simp at h, fun i h => by simp at h, rfl⟩
  | cons b bs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : (b :: bs).flatMap (fun b => [true, b]) ++ tail
        = true :: b :: (bs.flatMap (fun b => [true, b]) ++ tail) := rfl
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        rw [show 2 * (i + 1) = (2 * i) + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ]
        exact h1 i (by simpa using hi)
    · intro i hi
      cases i with
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_64
      | zero => rfl
      | succ i =>
        rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by ring, List.getD_cons_succ,
          List.getD_cons_succ, List.getD_cons_succ]
        exact h2 i (by simpa using hi)
    · rw [List.length_cons, show 2 * (bs.length + 1) = 2 * bs.length + 1 + 1 by ring,
        List.drop_succ_cons, List.drop_succ_cons]
      exact h3

private theorem wm__gh_jkivilin_cd1b96a8_64 : True := trivial

theorem pairs_length (bs : List Bool) :
    (bs.flatMap (fun b => [true, b])).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp
    omega

theorem numB_bits (m : ℕ) : SP84.numB (Nat.bits m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [SP84.numB_testBit, Nat.testBit_eq_inth]
  rfl

theorem natLen_enc (m : ℕ) (rest : Word) : natLen (encodeNat m ++ rest) = (Nat.bits m).length := by
  have hy : encodeNat m ++ rest
      = (Nat.bits m).flatMap (fun b => [true, b]) ++ (false :: rest) := by
    unfold encodeNat
    simp
  obtain ⟨h1, _, h3⟩ := pairs_getD (Nat.bits m) (false :: rest)
  have hk : (encodeNat m ++ rest).getD (2 * (Nat.bits m).length) false = false := by
    rw [hy, List.getD_append_right _ _ _ _ (by rw [pairs_length]), pairs_length, Nat.sub_self]
    rfl
  have hlen : (Nat.bits m).length ≤ (encodeNat m ++ rest).length := by
    rw [hy]
    simp
    omega
  unfold natLen
  rw [SP84.sumR_eq]
  have hterm : ∀ j ∈ Finset.range (encodeNat m ++ rest).length,
      (if (List.range (j + 1)).all (fun i => (encodeNat m ++ rest).getD (2 * i) false) = true
        then 1 else 0) = if j < (Nat.bits m).length then 1 else 0 := by
    intro j _
    by_cases hj : j < (Nat.bits m).length
    · rw [SP84.ifp _ _ hj, SP84.ifp]
      rw [List.all_eq_true]
      intro i hi
      rw [hy]
      exact h1 i (by have := List.mem_range.mp hi; omega)
    · rw [SP84.ifn _ _ hj, SP84.ifn]
      intro hall
      have := List.all_eq_true.mp hall (Nat.bits m).length (List.mem_range.mpr (by omega))
      rw [hk] at this
      exact Bool.false_ne_true this
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_one]
  have : (Finset.range (encodeNat m ++ rest).length).filter (fun j => j < (Nat.bits m).length)
      = Finset.range (Nat.bits m).length := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hlen, h⟩⟩
  rw [this, Finset.card_range]

theorem natRest_enc (m : ℕ) (rest : Word) : natRest (encodeNat m ++ rest) = rest := by
  unfold natRest
  rw [natLen_enc]
  have hy : encodeNat m ++ rest
      = (Nat.bits m).flatMap (fun b => [true, b]) ++ (false :: rest) := by
    unfold encodeNat
    simp
  rw [hy, ← List.drop_drop, (pairs_getD (Nat.bits m) (false :: rest)).2.2]
  rfl

theorem sum_bits (bs : List Bool) :
    ∑ i ∈ Finset.range bs.length, (if bs.getD i false = true then 2 ^ i else 0) = SP84.numB bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, SP84.numB_snoc]
    have e : ∑ i ∈ Finset.range bs.length, (if (bs ++ [b]).getD i false = true then 2 ^ i else 0)
        = ∑ i ∈ Finset.range bs.length, (if bs.getD i false = true then 2 ^ i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hi)]
    rw [e, ih, List.getD_append_right _ _ _ _ (le_refl _)]
    cases b <;> simp

theorem natVal_enc (m : ℕ) (rest : Word) (cap : ℕ) (hcap : m ≤ cap) :
    natVal (encodeNat m ++ rest) cap = m := by
  have hy : encodeNat m ++ rest
      = (Nat.bits m).flatMap (fun b => [true, b]) ++ (false :: rest) := by
    unfold encodeNat
    simp
  obtain ⟨_, h2, _⟩ := pairs_getD (Nat.bits m) (false :: rest)
  unfold natVal
  rw [natLen_enc, SP84.sumR_eq]
  have hterm : ∀ i ∈ Finset.range (Nat.bits m).length,
      (if (encodeNat m ++ rest).getD (2 * i + 1) false = true then min (2 ^ i) cap else 0)
        = if (Nat.bits m).getD i false = true then 2 ^ i else 0 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hy, h2 i hi']
    by_cases hb : (Nat.bits m).getD i false = true
    · rw [SP84.ifp _ _ hb, SP84.ifp _ _ hb]
      apply min_eq_left
      have h1 : m.testBit i = true := by
        rw [Nat.testBit_eq_inth]
        rw [List.getD_eq_getElem _ _ hi'] at hb
        rw [List.getI_eq_getElem _ hi']
        exact hb
      exact (Nat.ge_two_pow_of_testBit h1).trans hcap
    · rw [SP84.ifn _ _ hb, SP84.ifn _ _ hb]
  rw [Finset.sum_congr rfl hterm, sum_bits, numB_bits]

theorem tNatLen {y : α → Word} (hy : W e y) : N e (fun x => natLen (y x)) :=
  nSumR (wLen hy) (nIf (bTrue (wForall (f := fun i (z : ℕ × α) => (y z.2).getD (2 * i) false)
    (nAdd wIndex (nK 1)) (bGet (wLift (wLift hy)) (nMul (nK 2) wIndex)))) (nK 1) (nK 0))

theorem tNatVal {y : α → Word} {cap : α → ℕ} (hy : W e y) (hcap : N e cap) :
    N e (fun x => natVal (y x) (cap x)) :=
  nSumR (tNatLen hy) (nIf (bTrue (bGet (wLift hy) (nAdd (nMul (nK 2) wIndex) (nK 1))))
    (nMinExp (nK 2) wIndex (wLift hcap)) (nK 0))

theorem wNatRest {y : α → Word} (hy : W e y) : W e (fun x => natRest (y x)) :=
  wDrop (nAdd (nMul (nK 2) (tNatLen hy)) (nK 1)) hy

/-! ## Lists -/

/-- One step of the list decoder on the state `(done, decoded, rest)`. -/
noncomputable def decStep (dv dr : Word → Word) (st : Word) : Word :=
  if (unpair st).1 = [] then
    (if (unpair (unpair st).2).2.getD 0 false = true
      then pairB [] (pairB ((unpair (unpair st).2).1
          ++ pairB (dv (unpair (unpair st).2).2.tail) []) (dr (unpair (unpair st).2).2.tail))
      else pairB [true] (pairB (unpair (unpair st).2).1 (unpair (unpair st).2).2.tail))
  else st

/-- The list decoder: `K` steps, the state cut to `b` symbols. -/
noncomputable def decFold (dv dr : Word → Word) (b K : ℕ) (s0 : Word) : Word :=
  (List.range K).foldl (fun a _ => (decStep dv dr a).take b) s0

theorem foldl_const_iter {γ : Type} (g : γ → γ) (s : γ) : ∀ K : ℕ,
    (List.range K).foldl (fun a _ => g a) s = g^[K] s := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih => rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']; rfl

theorem dec_done (dv dr : Word → Word) (b : ℕ) (X : Word) (hb : (pairB [true] X).length ≤ b) :
    ∀ K : ℕ, (fun a => (decStep dv dr a).take b)^[K] (pairB [true] X) = pairB [true] X := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply]
    have e : decStep dv dr (pairB [true] X) = pairB [true] X := by
      unfold decStep
      simp only [unpairB_pairB]
      rfl
    rw [e, List.take_of_length_le hb, ih]

theorem encList_cons' {γ : Type} (v : γ → Word) (a : γ) (l : List γ) :
    encList v (a :: l) = pairB (v a) [] ++ encList v l := rfl

/-- The decoder reads a list of the house encoding, element by element. -/
theorem decFold_spec {γ : Type} (en : γ → List Bool) (v : γ → Word) (dv dr : Word → Word)
    (b : ℕ) : ∀ (l : List γ) (acc rest : Word) (K : ℕ),
    (∀ a ∈ l, ∀ rest', dv (en a ++ rest') = v a ∧ dr (en a ++ rest') = rest') →
    l.length + 1 ≤ K →
    6 + 2 * acc.length + 2 * (encList v l).length + (encodeList en l ++ rest).length ≤ b →
    decFold dv dr b K (pairB [] (pairB acc (encodeList en l ++ rest)))
      = pairB [true] (pairB (acc ++ encList v l) rest) := by
  intro l
  induction l with
  | nil =>
    intro acc rest K _ hK hb
    unfold decFold
    rw [foldl_const_iter]
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have e0 : encodeList en ([] : List γ) ++ rest = false :: rest := rfl
    rw [e0] at hb ⊢
    have e : decStep dv dr (pairB [] (pairB acc (false :: rest)))
        = pairB [true] (pairB acc rest) := by
      unfold decStep
      simp only [unpairB_pairB]
      rfl
    have hl : (pairB [true] (pairB acc rest)).length ≤ b := by
      simp only [pairB_length, List.length_cons, List.length_nil] at hb ⊢
      omega
    rw [Function.iterate_succ_apply, e, List.take_of_length_le hl, dec_done dv dr b _ hl]
    simp [encList]
  | cons a l ih =>
    intro acc rest K h hK hb
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have e0 : encodeList en (a :: l) ++ rest = true :: (en a ++ (encodeList en l ++ rest)) := by
      unfold encodeList
      simp
    obtain ⟨hv, hr⟩ := h a List.mem_cons_self (encodeList en l ++ rest)
    have e : decStep dv dr (pairB [] (pairB acc (true :: (en a ++ (encodeList en l ++ rest)))))
        = pairB [] (pairB (acc ++ pairB (v a) []) (encodeList en l ++ rest)) := by
      unfold decStep
      simp only [unpairB_pairB, List.getD_cons_zero, List.tail_cons, hv, hr]
      rfl
    rw [encList_cons', List.length_append, e0] at hb
    have hlen : (pairB [] (pairB (acc ++ pairB (v a) []) (encodeList en l ++ rest))).length ≤ b := by
      simp only [pairB_length, List.length_append, List.length_cons, List.length_nil] at hb ⊢
      omega
    have hb' : 6 + 2 * (acc ++ pairB (v a) []).length + 2 * (encList v l).length
        + (encodeList en l ++ rest).length ≤ b := by
      simp only [pairB_length, List.length_append, List.length_cons, List.length_nil] at hb ⊢
      omega
    have ih' := ih (acc ++ pairB (v a) []) rest K'
      (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) (by simpa using hK) hb'
    unfold decFold at ih' ⊢
    rw [foldl_const_iter] at ih' ⊢
    rw [e0, Function.iterate_succ_apply, e, List.take_of_length_le hlen, ih', encList_cons',
      List.append_assoc]

/-- The list decoder as a term; the element decoders may read a parameter word. -/
theorem wDecFold {dv2 dr2 : Word → Word} (hdv : WordTime dv2) (hdr : WordTime dr2)
    {p s0 : α → Word} {b K : α → ℕ} (hp : W e p) (hb : N e b) (hK : N e K) (hs0 : W e s0) :
    W e (fun x => decFold (fun y => dv2 (pairB (p x) y)) (fun y => dr2 (pairB (p x) y))
      (b x) (K x) (s0 x)) := by
  have hst : W (extended (ext2 e)) (fun y => y.2.1) := wLift w2Fst
  have hP : W (extended (ext2 e)) (fun y => p y.2.2) := wLift (w2Lift hp)
  have hflag := wFst hst
  have hacc := wFst (wSnd hst)
  have hrem := wSnd (wSnd hst)
  have htl := wTail hrem
  have hstep : W (extended (ext2 e)) (fun y =>
      decStep (fun z => dv2 (pairB (p y.2.2) z)) (fun z => dr2 (pairB (p y.2.2) z)) y.2.1) :=
    wSel hflag
      (wIf (bGet hrem (nK 0))
        (wPair (wK []) (wPair (wApp hacc (wPair (wOne (wPair hP htl) hdv) (wK [])))
          (wOne (wPair hP htl) hdr)))
        (wPair (wK [true]) (wPair hacc htl)))
      hst
  exact wFoldW (n := K) (b := b) (init := s0)
    (step := fun _ st x => decStep (fun z => dv2 (pairB (p x) z)) (fun z => dr2 (pairB (p x) z)) st)
    hK hb hs0 hstep

/-! ## The decoders of the circuit encoding -/

/-- Number decoder with the cap in the parameter word: the value in unary. -/
noncomputable def dvN (z : Word) : Word := un (natVal (unpair z).2 (unpair z).1.length)

/-- Number decoder: the rest. -/
noncomputable def drN (z : Word) : Word := natRest (unpair z).2

theorem dvN_time : WordTime dvN :=
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_65
  realize (tNatVal (wSnd (wId (e := (id : Word → Word)))) (wLen (wFst wId)))

private theorem wm__gh_jkivilin_cd1b96a8_65 : True := trivial

theorem drN_time : WordTime drN := realize (wNatRest (wSnd (wId (e := (id : Word → Word)))))

theorem dN_spec (cap m : ℕ) (hm : m ≤ cap) (rest : Word) :
    dvN (pairB (un cap) (encodeNat m ++ rest)) = un m
      ∧ drN (pairB (un cap) (encodeNat m ++ rest)) = rest := by
  unfold dvN drN
  simp only [unpairB_pairB, un_length]
  exact ⟨by rw [natVal_enc m rest cap hm], natRest_enc m rest⟩

theorem encList_un_len (cap : ℕ) (l : List ℕ) (h : ∀ a ∈ l, a ≤ cap) :
    (encList un l).length ≤ l.length * (2 * cap + 1) := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    rw [encList_cons', List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have h2 := h a List.mem_cons_self
    simp only [pairB_length, un_length, List.length_nil]
    omega

theorem encodeList_len {γ : Type} (en : γ → List Bool) (l : List γ) :
    l.length + 1 ≤ (encodeList en l).length := by
  unfold encodeList
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- The decoder of a list of numbers: the state after the fold. -/
noncomputable def insDec (z : Word) : Word :=
  decFold (fun y => dvN (pairB (unpair z).1 y)) (fun y => drN (pairB (unpair z).1 y))
    (6 + 2 * ((unpair z).2.length * (2 * (unpair z).1.length + 1)) + (unpair z).2.length)
    ((unpair z).2.length + 1) (pairB [] (pairB [] (unpair z).2))

theorem insDec_time : WordTime insDec := by
  have hz : W (id : Word → Word) id := wId
  have hp := wFst hz
  have hy := wSnd hz
  exact realize (wDecFold dvN_time drN_time hp
    (nAdd (nAdd (nK 6) (nMul (nK 2) (nMul (wLen hy) (nAdd (nMul (nK 2) (wLen hp)) (nK 1)))))
      (wLen hy))
    (nAdd (wLen hy) (nK 1)) (wPair (wK []) (wPair (wK []) hy)))

theorem insDec_spec (cap : ℕ) (l : List ℕ) (h : ∀ a ∈ l, a ≤ cap) (rest : Word) :
    insDec (pairB (un cap) (encodeList encodeNat l ++ rest))
      = pairB [true] (pairB (encList un l) rest) := by
  unfold insDec
  simp only [unpairB_pairB, un_length]
  have hl := encodeList_len encodeNat l
  have hlen : l.length ≤ (encodeList encodeNat l ++ rest).length := by
    rw [List.length_append]; omega
  have he := encList_un_len cap l h
  have hmul : l.length * (2 * cap + 1)
      ≤ (encodeList encodeNat l ++ rest).length * (2 * cap + 1) := Nat.mul_le_mul_right _ hlen
  have := decFold_spec encodeNat un (fun y => dvN (pairB (un cap) y))
    (fun y => drN (pairB (un cap) y))
    (6 + 2 * ((encodeList encodeNat l ++ rest).length * (2 * cap + 1))
      + (encodeList encodeNat l ++ rest).length) l [] rest
    ((encodeList encodeNat l ++ rest).length + 1)
    (fun a ha rest' => dN_spec cap a (h a ha) rest') (by omega)
    (by simp only [List.length_nil]; omega)
  rw [this]
  simp

/-! ## Gates -/

/-- The encoding of a gate in the statement. -/
def enG (g : Gate) : List Bool := encodeNat (SP84.opCode g.op) ++ encodeList encodeNat g.inputs

/-- The state after decoding the inputs of a gate. -/
noncomputable def gAfter (z : Word) : Word := insDec (pairB (unpair z).1 (natRest (unpair z).2))

/-- Gate decoders: the inputs, and the rest. -/
noncomputable def dvIns (z : Word) : Word := (unpair (unpair (gAfter z)).2).1

noncomputable def drG (z : Word) : Word := (unpair (unpair (gAfter z)).2).2

theorem gAfter_time : WordTime gAfter := by
  have hz : W (id : Word → Word) id := wId
  exact realize (wEq (wOne (f := fun z : Word => pairB (unpair z).1 (natRest (unpair z).2))
    (wPair (wFst hz) (wNatRest (wSnd hz))) insDec_time) (fun _ => rfl))

theorem dvIns_time : WordTime dvIns :=
  realize (wFst (wSnd (wOne (wId (e := (id : Word → Word))) gAfter_time)))

theorem drG_time : WordTime drG :=
  realize (wSnd (wSnd (wOne (wId (e := (id : Word → Word))) gAfter_time)))

theorem dG_spec (cap : ℕ) (g : Gate) (hc : SP84.opCode g.op ≤ cap) (hi : ∀ a ∈ g.inputs, a ≤ cap)
    (rest : Word) :
    dvN (pairB (un cap) (enG g ++ rest)) = un (SP84.opCode g.op)
      ∧ dvIns (pairB (un cap) (enG g ++ rest)) = encList un g.inputs
      ∧ drG (pairB (un cap) (enG g ++ rest)) = rest := by
  have e : enG g ++ rest
      = encodeNat (SP84.opCode g.op) ++ (encodeList encodeNat g.inputs ++ rest) := by
    unfold enG
    rw [List.append_assoc]
  have ha : gAfter (pairB (un cap) (enG g ++ rest)) = pairB [true] (pairB (encList un g.inputs) rest) := by
    unfold gAfter
    simp only [unpairB_pairB]
    rw [e, natRest_enc, insDec_spec cap g.inputs hi rest]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact (dN_spec cap _ hc _).1
  · unfold dvIns
    rw [ha]
    simp only [unpairB_pairB]
  · unfold drG
    rw [ha]
    simp only [unpairB_pairB]

theorem encList_map {γ δ : Type} (v : δ → Word) (f : γ → δ) (l : List γ) :
    encList (fun a => v (f a)) l = encList v (l.map f) := by
  unfold encList
  rw [List.flatMap_map]

theorem enG_len (g : Gate) : g.inputs.length + 1 ≤ (enG g).length := by
  unfold enG
  rw [List.length_append]
  have := encodeList_len encodeNat g.inputs
  omega

theorem gates_len (gs : List Gate) : gs.length ≤ (encodeList enG gs).length := by
  have := encodeList_len enG gs
  omega

theorem inss_len (cap : ℕ) (gs : List Gate) (h : ∀ g ∈ gs, ∀ a ∈ g.inputs, a ≤ cap) :
    (encList (encList un) (gs.map (fun g => g.inputs))).length
      ≤ (encodeList enG gs).length * (4 * cap + 3) := by
  induction gs with
  | nil => simp [encList]
  | cons g gs ih =>
    have h1 := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    have h2 := encList_un_len cap g.inputs (h g List.mem_cons_self)
    have h3 := enG_len g
    have e : encodeList enG (g :: gs) = true :: (enG g ++ encodeList enG gs) := by
      unfold encodeList
      simp
    rw [List.map_cons, encList_cons', List.length_append, e, List.length_cons, List.length_append]
    simp only [pairB_length, List.length_nil]
    have h4 : 2 * (g.inputs.length * (2 * cap + 1)) + 1 ≤ (g.inputs.length + 1) * (4 * cap + 3) := by
      have e1 : 2 * (g.inputs.length * (2 * cap + 1)) = 4 * (g.inputs.length * cap) + 2 * g.inputs.length := by
        ring
      have e2 : (g.inputs.length + 1) * (4 * cap + 3)
          = 4 * (g.inputs.length * cap) + 3 * g.inputs.length + 4 * cap + 3 := by ring
      omega
    have h5 : (g.inputs.length + 1) * (4 * cap + 3) ≤ (enG g).length * (4 * cap + 3) :=
      Nat.mul_le_mul_right _ h3
    have e3 : ((enG g).length + (encodeList enG gs).length + 1) * (4 * cap + 3)
        = (enG g).length * (4 * cap + 3) + (encodeList enG gs).length * (4 * cap + 3)
          + (4 * cap + 3) := by ring
    omega

/-- The decoder of the gate list for the codes: the state after the fold. -/
noncomputable def opsDec (z : Word) : Word :=
  decFold (fun y => dvN (pairB (unpair z).1 y)) (fun y => drG (pairB (unpair z).1 y))
    (6 + 2 * ((unpair z).2.length * (2 * (unpair z).1.length + 1)) + (unpair z).2.length)
    ((unpair z).2.length + 1) (pairB [] (pairB [] (unpair z).2))

/-- The decoder of the gate list for the input lists. -/
noncomputable def inssDec (z : Word) : Word :=
  decFold (fun y => dvIns (pairB (unpair z).1 y)) (fun y => drG (pairB (unpair z).1 y))
    (6 + 2 * ((unpair z).2.length * (4 * (unpair z).1.length + 3)) + (unpair z).2.length)
    ((unpair z).2.length + 1) (pairB [] (pairB [] (unpair z).2))

theorem opsDec_time : WordTime opsDec := by
  have hz : W (id : Word → Word) id := wId
  have hp := wFst hz
  have hy := wSnd hz
  exact realize (wDecFold dvN_time drG_time hp
    (nAdd (nAdd (nK 6) (nMul (nK 2) (nMul (wLen hy) (nAdd (nMul (nK 2) (wLen hp)) (nK 1)))))
      (wLen hy))
    (nAdd (wLen hy) (nK 1)) (wPair (wK []) (wPair (wK []) hy)))

theorem inssDec_time : WordTime inssDec := by
  have hz : W (id : Word → Word) id := wId
  have hp := wFst hz
  have hy := wSnd hz
  exact realize (wDecFold dvIns_time drG_time hp
    (nAdd (nAdd (nK 6) (nMul (nK 2) (nMul (wLen hy) (nAdd (nMul (nK 4) (wLen hp)) (nK 3)))))
      (wLen hy))
    (nAdd (wLen hy) (nK 1)) (wPair (wK []) (wPair (wK []) hy)))

theorem opsDec_spec (cap : ℕ) (gs : List Gate) (hc : ∀ g ∈ gs, SP84.opCode g.op ≤ cap)
    (hi : ∀ g ∈ gs, ∀ a ∈ g.inputs, a ≤ cap) (rest : Word) :
    opsDec (pairB (un cap) (encodeList enG gs ++ rest))
      = pairB [true] (pairB (encList un (gs.map (fun g => SP84.opCode g.op))) rest) := by
  unfold opsDec
  simp only [unpairB_pairB, un_length]
  have hlen : gs.length ≤ (encodeList enG gs ++ rest).length := by
    rw [List.length_append]
    have := gates_len gs
    omega
  have he := encList_un_len cap (gs.map (fun g => SP84.opCode g.op)) (fun a ha => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact hc g hg)
  rw [List.length_map] at he
  have hmul : gs.length * (2 * cap + 1)
      ≤ (encodeList enG gs ++ rest).length * (2 * cap + 1) := Nat.mul_le_mul_right _ hlen
  have hv := encList_map un (fun g : Gate => SP84.opCode g.op) gs
  have := decFold_spec enG (fun g => un (SP84.opCode g.op)) (fun y => dvN (pairB (un cap) y))
    (fun y => drG (pairB (un cap) y))
    (6 + 2 * ((encodeList enG gs ++ rest).length * (2 * cap + 1))
      + (encodeList enG gs ++ rest).length) gs [] rest
    ((encodeList enG gs ++ rest).length + 1)
    (fun g hg rest' => ⟨(dG_spec cap g (hc g hg) (hi g hg) rest').1,
      (dG_spec cap g (hc g hg) (hi g hg) rest').2.2⟩) (by omega)
    (by rw [hv]; simp only [List.length_nil]; omega)
  rw [this, hv]
  simp

theorem inssDec_spec (cap : ℕ) (gs : List Gate) (hc : ∀ g ∈ gs, SP84.opCode g.op ≤ cap)
    (hi : ∀ g ∈ gs, ∀ a ∈ g.inputs, a ≤ cap) (rest : Word) :
    inssDec (pairB (un cap) (encodeList enG gs ++ rest))
      = pairB [true] (pairB (encList (encList un) (gs.map (fun g => g.inputs))) rest) := by
  unfold inssDec
  simp only [unpairB_pairB, un_length]
  have hlen : gs.length ≤ (encodeList enG gs ++ rest).length := by
    rw [List.length_append]
    have := gates_len gs
    omega
  have he := inss_len cap gs hi
  have hmul : (encodeList enG gs).length * (4 * cap + 3)
      ≤ (encodeList enG gs ++ rest).length * (4 * cap + 3) :=
    Nat.mul_le_mul_right _ (by rw [List.length_append]; omega)
  have hv := encList_map (encList un) (fun g : Gate => g.inputs) gs
  have := decFold_spec enG (fun g => encList un g.inputs) (fun y => dvIns (pairB (un cap) y))
    (fun y => drG (pairB (un cap) y))
    (6 + 2 * ((encodeList enG gs ++ rest).length * (4 * cap + 3))
      + (encodeList enG gs ++ rest).length) gs [] rest
    ((encodeList enG gs ++ rest).length + 1)
    (fun g hg rest' => (dG_spec cap g (hc g hg) (hi g hg) rest').2) (by omega)
    (by rw [hv]; simp only [List.length_nil]; omega)
  rw [this, hv]
  simp

/-! ## The whole input -/

/-- The encoding of the statement: the number of inputs, the gates, the output wire. -/
def encIn (q : ℕ × Circuit) : List Bool :=
  encodeNat q.1 ++ encodeList enG q.2.gates ++ encodeNat q.2.output

/-- The gate codes of the input `pairB (un cap) x`. -/
noncomputable def pOps (z : Word) : Word :=
  (unpair (unpair (opsDec (pairB (unpair z).1 (natRest (unpair z).2)))).2).1

/-- The input lists. -/
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_66
noncomputable def pIns (z : Word) : Word :=
  (unpair (unpair (inssDec (pairB (unpair z).1 (natRest (unpair z).2)))).2).1

/-- The output wire, in unary. -/
noncomputable def pOut (z : Word) : Word :=
  un (natVal (unpair (unpair (opsDec (pairB (unpair z).1 (natRest (unpair z).2)))).2).2
    (unpair z).1.length)

private theorem wm__gh_jkivilin_cd1b96a8_66 : True := trivial

theorem pOps_time : WordTime pOps := by
  have hz : W (id : Word → Word) id := wId
  exact realize (wFst (wSnd (wOne (f := fun z : Word => pairB (unpair z).1 (natRest (unpair z).2))
    (wPair (wFst hz) (wNatRest (wSnd hz))) opsDec_time)))

theorem pIns_time : WordTime pIns := by
  have hz : W (id : Word → Word) id := wId
  exact realize (wFst (wSnd (wOne (f := fun z : Word => pairB (unpair z).1 (natRest (unpair z).2))
    (wPair (wFst hz) (wNatRest (wSnd hz))) inssDec_time)))

theorem pOut_time : WordTime pOut := by
  have hz : W (id : Word → Word) id := wId
  exact realize (tNatVal (wSnd (wSnd (wOne
    (f := fun z : Word => pairB (unpair z).1 (natRest (unpair z).2))
    (wPair (wFst hz) (wNatRest (wSnd hz))) opsDec_time))) (wLen (wFst hz)))

/-- The parse of the input, for a cap above every number in the circuit. -/
theorem parse_spec (cap : ℕ) (q : ℕ × Circuit) (hc : ∀ g ∈ q.2.gates, SP84.opCode g.op ≤ cap)
    (hi : ∀ g ∈ q.2.gates, ∀ a ∈ g.inputs, a ≤ cap) (ho : q.2.output ≤ cap) :
    pOps (pairB (un cap) (encIn q)) = encList un (q.2.gates.map (fun g => SP84.opCode g.op))
      ∧ pIns (pairB (un cap) (encIn q)) = encList (encList un) (q.2.gates.map (fun g => g.inputs))
      ∧ pOut (pairB (un cap) (encIn q)) = un q.2.output := by
  have e : encIn q = encodeNat q.1 ++ (encodeList enG q.2.gates ++ encodeNat q.2.output) := by
    unfold encIn
    rw [List.append_assoc]
  have h1 := opsDec_spec cap q.2.gates hc hi (encodeNat q.2.output)
  have h2 := inssDec_spec cap q.2.gates hc hi (encodeNat q.2.output)
  refine ⟨?_, ?_, ?_⟩
  · unfold pOps
    simp only [unpairB_pairB]
    rw [e, natRest_enc, h1]
    simp only [unpairB_pairB]
  · unfold pIns
    simp only [unpairB_pairB]
    rw [e, natRest_enc, h2]
    simp only [unpairB_pairB]
  · unfold pOut
    simp only [unpairB_pairB, un_length]
    rw [e, natRest_enc, h1]
    simp only [unpairB_pairB]
    have := natVal_enc q.2.output [] cap ho
    rw [List.append_nil] at this
    rw [this]

/-! ## The number of inputs in unary: Horner's rule on the bits -/

/-- The state of the Horner rounds: the bits still to read (highest first), the value so far,
the payload. -/
abbrev HSt := List Bool × ℕ × Word

noncomputable def encH (s : HSt) : Word := pairB s.1 (pairB (un s.2.1) s.2.2)

/-- One Horner round. -/
def fH (s : HSt) : HSt := (s.1.tail, 2 * s.2.1 + (s.1.getD 0 false).toNat, s.2.2)

theorem fH_iter (x : Word) : ∀ (rs : List Bool) (a : ℕ),
    fH^[rs.length] (rs, a, x) = ([], rs.foldl (fun a b => 2 * a + b.toNat) a, x)
  | [], _ => rfl
  | b :: rs, a => by
    rw [List.length_cons, Function.iterate_succ_apply]
    exact fH_iter x rs (2 * a + b.toNat)

theorem horner_rev (bs : List Bool) :
    bs.reverse.foldl (fun a b => 2 * a + b.toNat) 0 = SP84.numB bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, SP84.numB]
    cases b <;> simp
    omega

/-- The Horner round on encodings. -/
theorem wFH : W encH (fun s => encH (fH s)) := by
  have hbs : W encH (fun s : HSt => s.1) :=
    ⟨_, cpt_unpairB1, fun s => congrArg Prod.fst (unpairB_pairB s.1 (pairB (un s.2.1) s.2.2))⟩
  have hr : W encH (fun s : HSt => pairB (un s.2.1) s.2.2) :=
    ⟨_, cpt_unpairB2, fun s => congrArg Prod.snd (unpairB_pairB s.1 (pairB (un s.2.1) s.2.2))⟩
  have ha : N encH (fun s : HSt => s.2.1) :=
    wEq (wFst hr) (fun s => by simp only [unpairB_pairB])
  have hx : W encH (fun s : HSt => s.2.2) :=
    wEq (wSnd hr) (fun s => by simp only [unpairB_pairB])
  have hbit : N encH (fun s : HSt => (s.1.getD 0 false).toNat) :=
    wEq (nIf (bTrue (bGet hbs (nK 0))) (nK 1) (nK 0)) (fun s => by
      show un (if s.1.getD 0 false = true then 1 else 0) = un (s.1.getD 0 false).toNat
      cases s.1.getD 0 false <;> rfl)
  exact wPair (wTail hbs) (wPair (nAdd (nMul (nK 2) ha) hbit) hx)

/-- The bits of the first number of a word, highest first. -/
def bitsRev (x : Word) : Word :=
  (List.range (natLen x)).map (fun i => x.getD (2 * (natLen x - 1 - i) + 1) false)

theorem bitsRev_enc (m : ℕ) (rest : Word) : bitsRev (encodeNat m ++ rest) = (Nat.bits m).reverse := by
  have hy : encodeNat m ++ rest
      = (Nat.bits m).flatMap (fun b => [true, b]) ++ (false :: rest) := by
    unfold encodeNat
    simp
  obtain ⟨_, h2, _⟩ := pairs_getD (Nat.bits m) (false :: rest)
  unfold bitsRev
  rw [natLen_enc]
  apply List.ext_getElem
  · simp
  · intro i h1 h3
    have hi : i < (Nat.bits m).length := by simpa using h1
    rw [List.getElem_map, List.getElem_range, hy, h2 _ (by omega), List.getElem_reverse,
      List.getD_eq_getElem _ _ (by omega)]

/-- The input of the Horner rounds: the number of rounds, then the state. -/
noncomputable def startH (x : Word) : Word :=
  List.replicate (natLen x) true ++ ([false] ++ encH (bitsRev x, 0, x))

theorem startH_time : WordTime startH := by
  have hx : W (id : Word → Word) id := wId
  have hk := tNatLen hx
  have hbits : W (id : Word → Word) bitsRev :=
    bMap (f := fun i (x : Word) => x.getD (2 * (natLen x - 1 - i) + 1) false) hk
      (bGet (wLift hx) (nAdd (nMul (nK 2) (nSub (nSub (wLift hk) (nK 1)) wIndex)) (nK 1)))
  exact realize (wApp (wRepeat hk true) (wApp (wK [false]) (wPair hbits (wPair (nK 0) hx))))

/-- After the rounds on the encoding of `(N, C)`: `N` in unary next to the input. -/
theorem horner_spec (q : ℕ × Circuit) :
    startH (encIn q) = List.replicate (Nat.bits q.1).length true
        ++ false :: encH ((Nat.bits q.1).reverse, 0, encIn q)
      ∧ fH^[(Nat.bits q.1).length] ((Nat.bits q.1).reverse, 0, encIn q) = ([], q.1, encIn q) := by
  have e : encIn q = encodeNat q.1 ++ (encodeList enG q.2.gates ++ encodeNat q.2.output) := by
    unfold encIn
    rw [List.append_assoc]
  refine ⟨?_, ?_⟩
  · unfold startH
    rw [e, natLen_enc, bitsRev_enc]
    rfl
  · have := fH_iter (encIn q) (Nat.bits q.1).reverse 0
    rw [List.length_reverse, horner_rev, numB_bits] at this
    exact this

end SP84.Dec

namespace SP84.Prm

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library PEqualNP.CircuitLowerBounds
open SP84.Calc

variable {α : Type} {e : α → Word}

/-! ## The circuit with the dummy input and `C'` -/

theorem tShW {Nn u : α → ℕ} (hN : N e Nn) (hu : N e u) : N e (fun x => SP84.shW (Nn x) (u x)) :=
  nIf (nLt hu hN) hu (nAdd hu (nK 1))

theorem lShIns {Nn : α → ℕ} {inss : α → List (List ℕ)} (hN : N e Nn)
    (hins : L e (encList un) inss) :
    L e (encList un) (fun x => (inss x).map (List.map (SP84.shW (Nn x)))) :=
  lMap (z := encList un) (f := fun x => List.map (SP84.shW (Nn x))) hins []
    (fun i hi => lMap (e := extended e) (v := un) (z := un) (l := i)
      (f := fun (y : ℕ × α) u => SP84.shW (Nn y.2) u) hi 0
      (fun _ hi2 => tShW (wLift (wLift hN)) hi2))

theorem tMpW {Nn l S a i : α → ℕ} (hN : N e Nn) (hl : N e l) (hS : N e S) (ha : N e a)
    (hi : N e i) : N e (fun x => SP84.mpW (Nn x) (l x) (S x) (a x) (i x)) :=
  nIf (nLt hi hl) (nIf (bTrue (bBit ha hi)) (nSub hN hl) (nAdd (nSub hN hl) (nK 1)))
    (nIf (nLt hi hN) (nSub hi hl)
      (nAdd (nAdd (nAdd (nSub hN hl) (nK 2)) (nMul ha hS)) (nSub hi hN)))

/-- The gate codes of `C'`. -/
theorem lOrOps {l : α → ℕ} {ops : α → List ℕ} (h2l : N e (fun x => 2 ^ l x))
    (hops : L e un ops) :
    L e un (fun x => [0, 1] ++ (List.range (2 ^ l x)).flatMap (fun _ => ops x) ++ [1]) :=
  lApp (lApp (lCons (v := un) (a := fun _ => 0) (nK 0)
      (lCons (v := un) (a := fun _ => 1) (nK 1) (wK [])))
    (lJoinRange (f := fun _ x => ops x) h2l (wLift hops)))
    (lCons (v := un) (a := fun _ => 1) (nK 1) (wK []))

/-- The input lists of `C'`. -/
theorem lOrIns {Nn l S out : α → ℕ} {inss : α → List (List ℕ)} (hN : N e Nn) (hl : N e l)
    (hS : N e S) (hout : N e out) (h2l : N e (fun x => 2 ^ l x))
    (hins : L e (encList un) inss) :
    L e (encList un) (fun x => [[], []] ++ (List.range (2 ^ l x)).flatMap (fun a =>
        (inss x).map (List.map (SP84.mpW (Nn x) (l x) (S x) a)))
      ++ [(List.range (2 ^ l x)).map (fun a => SP84.mpW (Nn x) (l x) (S x) a (out x))]) := by
  have hinner : L (extended e) (encList un)
      (fun y => (inss y.2).map (List.map (SP84.mpW (Nn y.2) (l y.2) (S y.2) y.1))) :=
    lMap (z := encList un) (f := fun (y : ℕ × α) => List.map (SP84.mpW (Nn y.2) (l y.2) (S y.2) y.1))
      (wLift hins) []
      (fun i hi => lMap (e := extended (extended e)) (v := un) (z := un) (l := i)
        (f := fun (z : ℕ × (ℕ × α)) u => SP84.mpW (Nn z.2.2) (l z.2.2) (S z.2.2) z.2.1 u) hi 0
        (fun _ hi2 => tMpW (wLift (wLift (wLift hN))) (wLift (wLift (wLift hl)))
          (wLift (wLift (wLift hS))) (wLift (wLift wIndex)) hi2))
  have hlast : L e un (fun x => (List.range (2 ^ l x)).map
      (fun a => SP84.mpW (Nn x) (l x) (S x) a (out x))) :=
    lRange (f := fun a x => SP84.mpW (Nn x) (l x) (S x) a (out x)) h2l
      (tMpW (wLift hN) (wLift hl) (wLift hS) wIndex (wLift hout))
  exact lApp (lApp (lCons (v := encList un) (a := fun _ => []) (wK [])
      (lCons (v := encList un) (a := fun _ => []) (wK []) (wK [])))
    (lJoinRange (f := fun a x => (inss x).map (List.map (SP84.mpW (Nn x) (l x) (S x) a)))
      h2l hinner))
    (lCons (v := encList un) hlast (wK []))

/-! ## The depths of the wires -/

theorem replicate_range (n : ℕ) : (List.range n).map (fun _ => (0 : ℕ)) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, ih, List.replicate_succ']; rfl

/-- The depth list of a circuit given by its input lists. -/
theorem lDeps {n glen B : α → ℕ} {inss : α → List (List ℕ)} (hn : N e n) (hg : N e glen)
    (hB : N e B) (hins : L e (encList un) inss) (hlen : ∀ x, glen x = (inss x).length)
    (hBge : ∀ x, glen x ≤ B x) : L e un (fun x => SP84.depsL (inss x) (n x)) := by
  have h0 : W (fun y : ℕ × (List ℕ × α) => pairB (un y.1) (pairB (encList un y.2.1) (e y.2.2)))
      (fun y => pairB (un y.1) (pairB (encList un y.2.1) (e y.2.2))) := wId
  have hI : N (fun y : ℕ × (List ℕ × α) => pairB (un y.1) (pairB (encList un y.2.1) (e y.2.2)))
      (fun y => y.1) := wEq (wFst h0) (fun y => by simp only [unpairB_pairB])
  have hD : L (fun y : ℕ × (List ℕ × α) => pairB (un y.1) (pairB (encList un y.2.1) (e y.2.2)))
      un (fun y => y.2.1) := wEq (wFst (wSnd h0)) (fun y => by simp only [unpairB_pairB])
  have hX : W (fun y : ℕ × (List ℕ × α) => pairB (un y.1) (pairB (encList un y.2.1) (e y.2.2)))
      (fun y => e y.2.2) := wEq (wSnd (wSnd h0)) (fun y => by simp only [unpairB_pairB])
  have hINS := wSub hins (a := fun y : ℕ × (List ℕ × α) => y.2.2) hX
  have hBt := wSub hB (a := fun y : ℕ × (List ℕ × α) => y.2.2) hX
  have hK : L (fun y : ℕ × (List ℕ × α) => pairB (un y.1) (pairB (encList un y.2.1) (e y.2.2)))
      un (fun y => (inss y.2.2).getD y.1 []) :=
    lGet (v := encList un) (l := fun y : ℕ × (List ℕ × α) => inss y.2.2) (i := fun y => y.1)
      hINS hI []
  have hentry := nAdd (nSumR (n := fun y : ℕ × (List ℕ × α) => B y.2.2)
    (f := fun t (y : ℕ × (List ℕ × α)) =>
      if (List.range ((inss y.2.2).getD y.1 []).length).any
        (fun p => decide (t < y.2.1.getD (((inss y.2.2).getD y.1 []).getD p 0) 0)) = true
      then 1 else 0) hBt
    (nIf (bTrue (wExists (f := fun p (z : ℕ × (ℕ × (List ℕ × α))) =>
        decide (z.1 < z.2.2.1.getD (((inss z.2.2.2).getD z.2.1 []).getD p 0) 0))
      (lLen (wLift hK))
      (nLt (wLift wIndex)
        (lGet (v := un) (l := fun z : ℕ × (ℕ × (ℕ × (List ℕ × α))) => z.2.2.2.1)
          (i := fun z => ((inss z.2.2.2.2).getD z.2.2.1 []).getD z.1 0)
          (wLift (wLift hD))
          (lGet (v := un) (l := fun z : ℕ × (ℕ × (ℕ × (List ℕ × α))) =>
              (inss z.2.2.2.2).getD z.2.2.1 []) (i := fun z => z.1)
            (wLift (wLift hK)) wIndex 0) 0)))) (nK 1) (nK 0))) (nK 1)
  have hstep : W (fun y : ℕ × (List ℕ × α) => pairB (un y.1) (pairB (encList un y.2.1) (e y.2.2)))
      (fun y => encList un (SP84.depStep (inss y.2.2) (B y.2.2) y.2.1 y.1)) :=
    lApp hD (lCons (v := un) hentry (wK []))
  have hinit : L e un (fun x => List.replicate (n x) 0) :=
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_67
    wEq (lRange (v := un) (f := fun _ _ => 0) hn (nK 0))
      (fun x => congrArg (encList un) (replicate_range (n x)))
  have hfold := wFoldS (encList un) (n := glen)
    (b := fun x => (n x + glen x) * (2 * glen x + 1))
    (init := fun x => List.replicate (n x) 0)
    (step := fun k D x => SP84.depStep (inss x) (B x) D k) hg
    (nMul (nAdd hn hg) (nAdd (nMul (nK 2) hg) (nK 1))) hinit hstep
    (fun x k hk => by
      obtain ⟨h1, h2, h3⟩ := SP84.depsL_fold (inss x) (n x) (B x) k
        (by rw [← hlen x]; exact hk) (hk.trans (hBge x))
      rw [h1]
      refine (SP84.Dec.encList_un_len (glen x) _ (fun a ha => (h3 a ha).trans hk)).trans ?_
      rw [h2]
      exact Nat.mul_le_mul_right _ (by omega))
  refine wEq hfold (fun x => ?_)
  have := (SP84.depsL_fold (inss x) (n x) (B x) (glen x) (by rw [hlen x]) (hBge x)).1
  rw [this, hlen x, List.take_length]

/-! ## Numbers: logarithm, exponent sequence, ranks -/

theorem tClog {y : α → ℕ} (hy : N e y) : N e (fun x => Nat.clog 2 (y x)) := by
  refine wEq (nSumR (f := fun i x => if min (2 ^ i) (y x) < y x then 1 else 0) hy
    (nIf (nLt (nMinExp (nK 2) wIndex (wLift hy)) (wLift hy)) (nK 1) (nK 0)))
    (fun x => congrArg un ?_)
  dsimp only
  rw [SP84.clog_count]
  unfold SP84.sumR
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases h : 2 ^ i < y x
  · rw [SP84.ifp _ _ h, SP84.ifp _ _ (by rw [min_eq_left h.le]; exact h)]
  · rw [SP84.ifn _ _ h, SP84.ifn _ _ (by rw [min_eq_right (Nat.le_of_not_lt h)]; exact lt_irrefl _)]

private theorem wm__gh_jkivilin_cd1b96a8_67 : True := trivial

theorem tGS {Kc X : α → ℕ} (hK : N e Kc) (hX : N e X) : N e (fun x => SP84.gS (Kc x) (X x)) :=
  nAdd hX (nMul (nMul hX (nMul (nK 4) (nPow (nAdd hX (nK 2)) 2))) hK)

theorem tXs {Kc X0 : α → ℕ} (hK : N e Kc) (hX : N e X0) : ∀ j : ℕ,
    N e (fun x => SP84.Xs (Kc x) (X0 x) j) := by
  intro j
  induction j with
  | zero => exact hX
  | succ j ih =>
    refine wEq (tGS hK ih) (fun x => congrArg un ?_)
    dsimp only
    unfold SP84.Xs
    rw [Function.iterate_succ_apply']

theorem tTX {X : α → ℕ} (hX : N e X) : N e (fun x => SP84.tX (X x)) := tClog (nAdd hX (nK 2))

/-- The exponent of a rank given as a term: a selection among the `R + 1` values. -/
theorem tTauSel (R : ℕ) {Kc X0 ρ : α → ℕ} (hK : N e Kc) (hX : N e X0) (hρ : N e ρ) : ∀ J : ℕ,
    N e (fun x => if R - ρ x < J then SP84.tX (SP84.Xs (Kc x) (X0 x) (R - ρ x)) else 0) := by
  intro J
  induction J with
  | zero => exact wEq (nK 0) (fun x => by simp)
  | succ J ih =>
    refine wEq (nIf (nEq (nSub (nK R) hρ) (nK J)) (tTX (tXs hK hX J)) ih) (fun x => congrArg un ?_)
    dsimp only
    by_cases h1 : R - ρ x = J
    · rw [SP84.ifp _ _ h1, SP84.ifp _ _ (by omega), h1]
    · rw [SP84.ifn _ _ h1]
      by_cases h2 : R - ρ x < J
      · rw [SP84.ifp _ _ h2, SP84.ifp _ _ (by omega)]
      · rw [SP84.ifn _ _ h2, SP84.ifn _ _ (by omega)]

theorem tTauX (R : ℕ) {Kc X0 ρ : α → ℕ} (hK : N e Kc) (hX : N e X0) (hρ : N e ρ) :
    N e (fun x => SP84.tauX (Kc x) (X0 x) R (ρ x)) :=
  wEq (tTauSel R hK hX hρ (R + 1)) (fun x => congrArg un (by
    dsimp only
    rw [SP84.ifp _ _ (by omega)]
    rfl))

theorem tKOffC (P : ℕ) {c : α → ℕ} (hc : N e c) : N e (fun x => SP84.kOffC P (c x)) :=
  nIf (nLe (nK 4) hc) (nK P) (nIf (nLe hc (nK 1)) (nK (P + 1)) (nK (P + 2)))

/-- The rank of a wire from the lists, for a constant sub-index. -/
theorem tRkL (P s : ℕ) {n v : α → ℕ} {ops deps : α → List ℕ} (hn : N e n) (hv : N e v)
    (hops : L e un ops) (hdeps : L e un deps) :
    N e (fun x => SP84.rkL P (n x) (ops x) (deps x) (v x) s) := by
  have hcode : N e (fun x => (ops x).getD (v x - n x) 3) := lGet hops (nSub hv hn) 3
  have hdep : N e (fun x => (deps x).getD (v x) 0) := lGet hdeps hv 0
  have hend : N e (fun x => n x + (ops x).length) := nAdd hn (lLen hops)
  cases s with
  | zero =>
    exact nIf (nLt hv hn) (nK 0)
      (nIf (nLt hv hend)
        (nAdd (nAdd (nMul (nSub hdep (nK 1)) (nK (P + 3))) (tKOffC P hcode)) (nK 1))
        (nK (P + 1)))
  | succ s =>
    exact nIf (tAnd (nLe hn hv) (tAnd (nLt hv hend)
        (tAnd (nLe (nK 4) hcode) (nLt (f := fun _ => s) (g := fun _ => P) (nK s) (nK P)))))
      (nAdd (nAdd (nMul (nSub hdep (nK 1)) (nK (P + 3))) (nK s)) (nK 1)) (nK 1)

/-! ## The parameters of the context, from `N` and the input lists -/

section ctxnum

variable (m d kE : ℕ) {Nn : α → ℕ} {C : α → Circuit} (hN : N e Nn)
  (hins : L e (encList un) (fun x => (C x).gates.map (fun g => g.inputs)))

include hN

theorem pL : N e (fun x => SP84.lamP kE (Nn x)) :=
  nMin (nMul (nK kE) (tClog (nAdd hN (nK 2)))) hN

theorem p2L : N e (fun x => 2 ^ SP84.lamP kE (Nn x)) :=
  wEq (nMinExp (nK 2) (pL kE hN) (nPow (nMul (nK 2) (nAdd hN (nK 2))) kE))
    (fun x => congrArg un (min_eq_left (SP84.two_pow_lamP kE (Nn x))))

include hins

omit hN in
theorem pS : N e (fun x => (C x).gates.length) :=
  wEq (lLen hins) (fun _ => congrArg un (List.length_map _))

omit hN in
theorem pSof : N e (fun x => SP84.sOfC (SP84.addIn (Nn x) (C x))) :=
  wEq (nAdd (nSumR (f := fun k x => (((C x).gates.map (fun g => g.inputs)).getD k []).length)
      (lLen hins)
      (lLen (lGet (v := encList un)
        (l := fun y : ℕ × α => (C y.2).gates.map (fun g => g.inputs)) (i := fun y => y.1)
        (wLift hins) wIndex [])))
    (lLen hins))
    (fun x => congrArg un (by dsimp only; rw [SP84.sOfC_addIn, SP84.sOfC_list]))

theorem pLP : N e (fun x => SP84.LP (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) :=
  tClog (nAdd (nAdd (nSub (nAdd hN (nK 1)) (pL kE hN))
    (nAdd (nMul (p2L kE hN) (nAdd (pSof (Nn := Nn) hins) (nK 1))) (nK 3))) (nK 2))

theorem pRP : N e (fun x => SP84.rP (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) :=
  nMul (nK 6) (nAdd (pLP kE hN hins) (nK 2))

theorem pKc : N e (fun x =>
    SP84.KcP m (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) :=
  nAdd (nMul (nAdd (nAdd (nK m) (nMul (nAdd (pLP kE hN hins) (nK 2)) (pRP kE hN hins))) (nK 1))
      (nAdd (nMul (pLP kE hN hins) (nK (m * m))) (nK 5)))
    (nAdd (nAdd (nAdd (nK (m * (m * m))) (nMul (nAdd (pLP kE hN hins) (nK 2)) (pRP kE hN hins)))
      (nK (SP84.qsL m).length)) (nK 1))

theorem pX0 : N e (fun x =>
    SP84.X0P (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) :=
  nAdd (nMul (nMul (nMul (pLP kE hN hins) (nAdd (pLP kE hN hins) (nK 1))) (pRP kE hN hins))
    (nAdd (pLP kE hN hins) (nK 2))) (nK 1)

theorem pXR : N e (fun x =>
    SP84.XRP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) :=
  tXs (pKc m kE hN hins) (pX0 kE hN hins) (SP84.RP m d)

theorem pW1 : N e (fun x =>
    SP84.W1P m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) :=
  nAdd (nMul (nK (Nat.clog 2 (m + 2))) (nAdd (nMul (nK 2) (pXR m d kE hN hins)) (nK 4))) (nK 2)

theorem pKpos : N e (fun x =>
    SP84.Kpos (SP84.LP (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)))
      (SP84.rP (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)))) :=
  nMul (nMul (nMul (nAdd (pLP kE hN hins) (nK 2)) (pRP kE hN hins))
    (nAdd (pLP kE hN hins) (nK 1))) (pLP kE hN hins)

end ctxnum

/-! ## The lists of the context -/

/-- A list of constantly many elements, each a term. -/
theorem lConstRange {γ : Type} {v : γ → Word} {f : ℕ → α → γ} : ∀ P : ℕ,
    (∀ s, s < P → W e (fun x => v (f s x))) →
    L e v (fun x => (List.range P).map (fun s => f s x)) := by
  intro P
  induction P with
  | zero => intro _; exact (show L e v (fun _ => ([] : List γ)) from wK [])
  | succ P ih =>
    intro h
    refine wEq (lApp (ih (fun s hs => h s (by omega)))
      (lCons (v := v) (h P (by omega)) (show L e v (fun _ => ([] : List γ)) from wK [])))
      (fun x => congrArg (encList v) ?_)
    dsimp only
    rw [List.range_succ, List.map_append]
    rfl

/-- A concatenation of constantly many words, each a term. -/
theorem wConstFlat {g : ℕ → α → Word} : ∀ P : ℕ, (∀ s, s < P → W e (g s)) →
    W e (fun x => (List.range P).flatMap (fun s => g s x)) := by
  intro P
  induction P with
  | zero => intro _; exact wK []
  | succ P ih =>
    intro h
    refine wEq (wApp (ih (fun s hs => h s (by omega))) (h P (by omega))) (fun x => ?_)
    rw [List.range_succ, List.flatMap_append]
    simp

section ctxlists

set_option linter.unusedSectionVars false

variable (m d kE : ℕ) {Nn : α → ℕ} {C : α → Circuit} (hN : N e Nn)
  (hops : L e un (fun x => (C x).gates.map (fun g => SP84.opCode g.op)))
  (hins : L e (encList un) (fun x => (C x).gates.map (fun g => g.inputs)))
  (hout : N e (fun x => (C x).output))

include hN hops hins hout

/-- The codes of `C'`. -/
theorem cOpsP : L e un (fun x =>
    (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))).gates.map
      (fun g => SP84.opCode g.op)) :=
  wEq (lOrOps (p2L kE hN) hops) (fun x => congrArg (encList un) (by
    dsimp only
    rw [SP84.orC_ops, SP84.addIn_ops]))

/-- The input lists of `C'`. -/
theorem cInsP : L e (encList un) (fun x =>
    (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))).gates.map
      (fun g => g.inputs)) :=
  wEq (lOrIns (nAdd hN (nK 1)) (pL kE hN) (pS hins) (tShW hN hout) (p2L kE hN)
      (lShIns hN hins))
    (fun x => congrArg (encList (encList un)) (by
      dsimp only
      rw [SP84.orC_ins, SP84.addIn_ins, SP84.addIn_len]
      rfl))

/-- The number of inputs of `C'`. -/
theorem cNP : N e (fun x => Nn x + 1 - SP84.lamP kE (Nn x)) :=
  nSub (nAdd hN (nK 1)) (pL kE hN)

/-- The number of gates of `C'`. -/
theorem cGP : N e (fun x =>
    (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))).gates.length) :=
  wEq (lLen (cInsP kE hN hops hins hout)) (fun _ => congrArg un (List.length_map _))

/-- The output wire of `C'`. -/
theorem cOutP : N e (fun x =>
    (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))).output) :=
  wEq (nAdd (nAdd (cNP kE hN hops hins hout) (nK 2)) (nMul (p2L kE hN) (pS hins)))
    (fun x => congrArg un (by
      show _ = Nn x + 1 - SP84.lamP kE (Nn x) + 2
        + 2 ^ SP84.lamP kE (Nn x) * (SP84.addIn (Nn x) (C x)).gates.length
      rw [SP84.addIn_len]))

/-- The depths of the wires of `C'`. -/
theorem cDepsP : L e un (fun x =>
    (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))).depths
      (Nn x + 1 - SP84.lamP kE (Nn x))) :=
  wEq (lDeps (cNP kE hN hops hins hout) (cGP kE hN hops hins hout) (cGP kE hN hops hins hout)
      (cInsP kE hN hops hins hout) (fun _ => (List.length_map _).symm) (fun _ => le_refl _))
    (fun _ => congrArg (encList un) (SP84.depths_depsL _ _).symm)

/-- The exponent of the wire `(v, s)` of `C'`, for a constant `s` and a term `v`. -/
theorem cTauP (s : ℕ) {β : Type} {e' : β → Word} (c : β → α) (hc : W e' (fun y => e (c y)))
    (v : β → ℕ) (hv : N e' v) :
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_68
    N e' (fun y => SP84.tauP m d (Nn (c y) + 1) (SP84.lamP kE (Nn (c y)))
      (SP84.addIn (Nn (c y)) (C (c y)))
      (SP84.rkN m (Nn (c y) + 1 - SP84.lamP kE (Nn (c y)))
        (SP84.orCopies (Nn (c y) + 1) (SP84.lamP kE (Nn (c y))) (SP84.addIn (Nn (c y)) (C (c y))))
        (v y) s)) :=
  wEq (tTauX (SP84.RP m d) (wSub (pKc m kE hN hins) hc) (wSub (pX0 kE hN hins) hc)
      (tRkL (SP84.qsL m).length s (wSub (cNP kE hN hops hins hout) hc) hv
        (wSub (cOpsP kE hN hops hins hout) hc) (wSub (cDepsP kE hN hops hins hout) hc)))
    (fun y => congrArg un (by
      dsimp only
      rw [SP84.rkN_list]
      rfl))

/-- The exponents of the main wires of `C'`. -/
theorem cTMP : L e un (fun x =>
    (List.range ((Nn x + 1 - SP84.lamP kE (Nn x))
      + (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))).gates.length)).map
      (fun v => SP84.tauP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))
        (SP84.rkN m (Nn x + 1 - SP84.lamP kE (Nn x))
          (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) v 0))) :=
  lRange (v := un) (nAdd (cNP kE hN hops hins hout) (cGP kE hN hops hins hout))
    (cTauP m d kE hN hops hins hout 0 (fun y : ℕ × α => y.2) (wLift wId) (fun y => y.1) wIndex)

/-- The exponents of the wires of the primes of `C'`. -/
theorem cTSP : L e (encList un) (fun x => (List.range (SP84.qsL m).length).map (fun s =>
    (List.range ((Nn x + 1 - SP84.lamP kE (Nn x))
      + (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))).gates.length)).map
      (fun v => SP84.tauP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))
        (SP84.rkN m (Nn x + 1 - SP84.lamP kE (Nn x))
          (SP84.orCopies (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) v (s + 1))))) :=
  lConstRange (v := encList un) (SP84.qsL m).length (fun s _ =>
    lRange (v := un) (nAdd (cNP kE hN hops hins hout) (cGP kE hN hops hins hout))
      (cTauP m d kE hN hops hins hout (s + 1) (fun y : ℕ × α => y.2) (wLift wId)
        (fun y => y.1) wIndex))

end ctxlists

/-! ## The context record and the root word -/

section ctxfinal

set_option linter.unusedSectionVars false

variable (m d kE : ℕ) {Nn bnd : α → ℕ} {C : α → Circuit} (hN : N e Nn)
  (hops : L e un (fun x => (C x).gates.map (fun g => SP84.opCode g.op)))
  (hins : L e (encList un) (fun x => (C x).gates.map (fun g => g.inputs)))
  (hout : N e (fun x => (C x).output)) (hb : N e bnd)
  (hb2 : ∀ x, 2 ^ SP84.W1P m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)) ≤ bnd x)
  (hctx : ∀ x, ∀ y ∈ SP84.ctxP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)),
    y < 2 ^ SP84.W1P m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)))

include hN hops hins hout hb hb2 hctx

/-- The bits of a number in a field. -/
theorem wBitsW {v : α → ℕ} (hv : N e v) : W e (fun x =>
    SP84.bitsOf (SP84.W1P m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) (v x)) :=
  bMap (f := fun i x => (v x).testBit i) (pW1 m d kE hN hins) (bBit (wLift hv) wIndex)

/-- The number of seeds. -/
theorem cCard : N e (fun x => Fintype.card (SP84.Seed
    (SP84.LP (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)))
    (SP84.rP (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))))) :=
  wEq (nMinExp (nK 2) (nDiv (nMul (nMul (pRP kE hN hins) (pLP kE hN hins))
      (nMul (nAdd (pLP kE hN hins) (nK 2)) (nAdd (pLP kE hN hins) (nK 1)))) (nK 2)) hb)
    (fun x => congrArg un (by
      dsimp only
      rw [← SP84.seed_card]
      exact min_eq_left (((hctx x _ (by unfold SP84.ctxP; exact List.mem_cons_self)).le).trans
        (hb2 x))))

/-- The offset. -/
theorem cOmega : N e (fun x =>
    2 ^ SP84.XRP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x))) :=
  wEq (nMinExp (nK 2) (pXR m d kE hN hins) hb)
    (fun x => congrArg un (min_eq_left (((hctx x _ (by
      unfold SP84.ctxP
      exact List.mem_cons_of_mem _ List.mem_cons_self)).le).trans (hb2 x))))

/-- The modulus of rank `i + 1`. -/
theorem cModulus (i : ℕ) (hi : i < SP84.RP m d) : N e (fun x => SP84.qfW m (i + 1)
    ^ 2 ^ SP84.tauP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)) (i + 1)) := by
  have hmem : ∀ x, SP84.qfW m (i + 1)
      ^ 2 ^ SP84.tauP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)) (i + 1)
      ≤ bnd x := by
    intro x
    refine ((hctx x _ ?_).le).trans (hb2 x)
    unfold SP84.ctxP
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have htau : N e (fun x => SP84.tauP m d (Nn x + 1) (SP84.lamP kE (Nn x))
      (SP84.addIn (Nn x) (C x)) (i + 1)) :=
    tTauX (SP84.RP m d) (pKc m kE hN hins) (pX0 kE hN hins) (nK (i + 1))
  refine wEq (nMinExp (nK (SP84.qfW m (i + 1))) (nMinExp (nK 2) htau hb) hb)
    (fun x => congrArg un ?_)
  dsimp only
  have h2 : 2 ^ SP84.tauP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)) (i + 1)
      ≤ bnd x :=
    ((Nat.lt_pow_self (SP84.qfW_two_le m (i + 1))).le).trans (hmem x)
  rw [min_eq_left h2, min_eq_left (hmem x)]

/-- The context word: the digits in fields. -/
theorem cCtxw : W e (fun x =>
    SP84.digW (SP84.W1P m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)))
      (SP84.ctxP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)))) := by
  have h1 := wBitsW m d kE hN hops hins hout hb hb2 hctx (cCard m d kE hN hops hins hout hb hb2 hctx)
  have h2 := wBitsW m d kE hN hops hins hout hb hb2 hctx (cOmega m d kE hN hops hins hout hb hb2 hctx)
  have h3 := wConstFlat (g := fun i x =>
      SP84.bitsOf (SP84.W1P m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)))
        (SP84.qfW m (i + 1)
          ^ 2 ^ SP84.tauP m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)) (i + 1)))
    (SP84.RP m d) (fun i hi => wBitsW m d kE hN hops hins hout hb hb2 hctx
      (cModulus m d kE hN hops hins hout hb hb2 hctx i hi))
  refine wEq (wApp h1 (wApp h2 h3)) (fun x => ?_)
  unfold SP84.digW SP84.ctxP
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_map]

/-- The context record of the algorithm. -/
theorem wCtxOf : W e (fun x => encCtx (SP84.Fin.ctxOf m d (Nn x + 1) (SP84.lamP kE (Nn x))
    (SP84.addIn (Nn x) (C x)) (bnd x))) :=
  wEq (wPair hb (wPair (cNP kE hN hops hins hout) (wPair (pLP kE hN hins)
    (wPair (pRP kE hN hins) (wPair (cOutP kE hN hops hins hout) (wPair (pW1 m d kE hN hins)
    (wPair (pXR m d kE hN hins) (wPair (cOmega m d kE hN hops hins hout hb hb2 hctx)
    (wPair (cOpsP kE hN hops hins hout) (wPair (cInsP kE hN hops hins hout)
    (wPair (cTMP m d kE hN hops hins hout) (wPair (cTSP m d kE hN hops hins hout)
      (cCtxw m d kE hN hops hins hout hb hb2 hctx)))))))))))))
    (fun _ => rfl)

/-- The input of the chain. -/
theorem wRoot : W e (fun x => SP84.Chain.eRoot (SP84.RP m d)
    (SP84.Fin.ctxOf m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)) (bnd x))) := by
  have hc := wCtxOf m d kE hN hops hins hout hb hb2 hctx
  have hn := cNP kE hN hops hins hout
  refine wEq (wApp (wRepeat hn true) (wApp (wK [false])
    (wApp (wFrame (wPair (nK 0) hn)) (wFrame (wPair (nK 1) (wPair (wK []) hc)))))) (fun x => ?_)
  unfold SP84.Chain.eRoot SP84.Chain.hdr blkOf
  have h0 : (SP84.onesOf ([] : List Bool)).length
      ≤ (SP84.Fin.ctxOf m d (Nn x + 1) (SP84.lamP kE (Nn x)) (SP84.addIn (Nn x) (C x)) (bnd x)).D :=
    Nat.zero_le _
  rw [SP84.ifp _ _ h0]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

end ctxfinal

end SP84.Prm

namespace SP84.Front

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library PEqualNP.CircuitLowerBounds
open SP84.Calc SP84.Dec SP84.Prm

/-- A term gives a machine with a polynomial bound in the length of the input word. -/
theorem within_of_term {α β : Type} (e : α → Word) (eb : β → Word) (f : α → β)
    (h : W e (fun a => eb (f a))) :
    ∃ p : Polynomial ℕ, ComputableWithin e eb f (fun a => p.eval (e a).length) := by
  obtain ⟨g, hg, eg⟩ := h
  obtain ⟨p, hp⟩ := SP84.Glue.within_of_poly (fun w : Word => w) (fun w : Word => w) g hg
  exact ⟨p, SP84.End.within_recode _ _ eb _ f _ (SP84.End.within_pre _ _ _ _ hp e) eg⟩

/-- The promise of the statement. -/
def Prom (m c d : ℕ) (q : ℕ × Circuit) : Prop :=
  (∀ g ∈ q.2.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
    ∧ g.inputs.length ≤ q.1 ^ c + c ∧ ∀ u ∈ g.inputs, u < q.1 + q.2.size)
  ∧ q.2.output < q.1 + q.2.size ∧ q.2.size ≤ q.1 ^ c + c ∧ q.2.depth q.1 ≤ d

/-- A cap above every number of the encoding. -/
def capOf (m : ℕ) (q : ℕ × Circuit) : ℕ := q.1 + (encIn q).length + m + 5

private theorem wm__gh_jkivilin_cd1b96a8_68 : True := trivial

theorem size_le_enc (q : ℕ × Circuit) : q.2.size ≤ (encIn q).length := by
  unfold encIn
  rw [List.length_append, List.length_append]
  have := gates_len q.2.gates
  show q.2.gates.length ≤ _
  omega

theorem cap_facts (m c d : ℕ) (q : ℕ × Circuit) (h : Prom m c d q) :
    (∀ g ∈ q.2.gates, SP84.opCode g.op ≤ capOf m q)
      ∧ (∀ g ∈ q.2.gates, ∀ a ∈ g.inputs, a ≤ capOf m q) ∧ q.2.output ≤ capOf m q := by
  have hs := size_le_enc q
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    have := (h.1 g hg).1
    unfold capOf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h1 | h1 | h1 | h1 <;> (rw [h1]; simp only [SP84.opCode]; omega)
  · intro g hg a ha
    have := (h.1 g hg).2.2 a ha
    unfold capOf
    omega
  · have := h.2.1
    unfold capOf
    omega

/-! ## The stage terms on the promise -/

/-- The inputs of the problem. -/
abbrev Q (m c d : ℕ) := {q : ℕ × Circuit // Prom m c d q}

section stages

variable (m c d kE : ℕ)

/-- The circuit data from terms for `N` and the input word. -/
theorem parsed {eP : Q m c d → Word} (hN : N eP (fun q => q.1.1))
    (hx : W eP (fun q => encIn q.1)) :
    L eP un (fun q => q.1.2.gates.map (fun g => SP84.opCode g.op))
      ∧ L eP (encList un) (fun q => q.1.2.gates.map (fun g => g.inputs))
      ∧ N eP (fun q => q.1.2.output) := by
  have hcap : N eP (fun q => capOf m q.1) := nAdd (nAdd (nAdd hN (wLen hx)) (nK m)) (nK 5)
  have hz : W eP (fun q => pairB (un (capOf m q.1)) (encIn q.1)) := wPair hcap hx
  have hs := fun q : Q m c d => parse_spec (capOf m q.1) q.1 (cap_facts m c d q.1 q.2).1
    (cap_facts m c d q.1 q.2).2.1 (cap_facts m c d q.1 q.2).2.2
  exact ⟨wEq (wOne hz pOps_time) (fun q => (hs q).1), wEq (wOne hz pIns_time) (fun q => (hs q).2.1),
    wEq (wOne hz pOut_time) (fun q => (hs q).2.2)⟩

/-- The number of doublings: the bound is `2^EP`. -/
noncomputable def EP (q : ℕ × Circuit) : ℕ :=
  SP84.Kpos (SP84.LP (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2))
      (SP84.rP (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2))
    + SP84.W1P m d (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2)

theorem tEP {eP : Q m c d → Word} (hN : N eP (fun q => q.1.1))
    (hx : W eP (fun q => encIn q.1)) : N eP (fun q => EP m d kE q.1) := by
  obtain ⟨_, hins, _⟩ := parsed m c d hN hx
  exact nAdd (pKpos kE hN hins) (pW1 m d kE hN hins)

/-- The state of the doubling rounds: the pad and the payload. -/
abbrev DSt := Word × Word

noncomputable def encD (s : DSt) : Word := pairB s.1 s.2

def fD (s : DSt) : DSt := (s.1 ++ s.1, s.2)

theorem wFD : W encD (fun s => encD (fD s)) := by
  have h1 : W encD (fun s : DSt => s.1) :=
    ⟨_, cpt_unpairB1, fun s => congrArg Prod.fst (unpairB_pairB s.1 s.2)⟩
  have h2 : W encD (fun s : DSt => s.2) :=
    ⟨_, cpt_unpairB2, fun s => congrArg Prod.snd (unpairB_pairB s.1 s.2)⟩
  exact wPair (wApp h1 h1) h2

theorem fD_iter (y : Word) : ∀ E : ℕ, fD^[E] ([true], y) = (un (2 ^ E), y) := by
  intro E
  induction E with
  | zero => rfl
  | succ E ih =>
    rw [Function.iterate_succ_apply', ih]
    show (un (2 ^ E) ++ un (2 ^ E), y) = _
    rw [pow_succ, Nat.mul_two]
    exact congrArg (fun l => (l, y)) (List.replicate_add _ _ _).symm
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_69

/-- After the Horner rounds: the word that starts the doubling rounds. -/
theorem wStartD : W (fun q : Q m c d => encH ([], q.1.1, encIn q.1))
    (fun q => List.replicate (EP m d kE q.1) true
      ++ ([false] ++ encD ([true], pairB (un q.1.1) (encIn q.1)))) := by
  have h0 : W (fun q : Q m c d => encH ([], q.1.1, encIn q.1))
      (fun q => encH ([], q.1.1, encIn q.1)) := wId
  have hN : N (fun q : Q m c d => encH ([], q.1.1, encIn q.1)) (fun q => q.1.1) :=
    wEq (wFst (wSnd h0)) (fun q => by simp only [encH, unpairB_pairB])
  have hx : W (fun q : Q m c d => encH ([], q.1.1, encIn q.1)) (fun q => encIn q.1) :=
    wEq (wSnd (wSnd h0)) (fun q => by simp only [encH, unpairB_pairB])
  exact wApp (wRepeat (tEP m c d kE hN hx) true)
    (wApp (wK [false]) (wPair (wK [true]) (wPair hN hx)))

/-- After the doubling rounds: the root word. -/
theorem wStartR (hm : 1 ≤ m) :
    W (fun q : Q m c d => encD (un (2 ^ EP m d kE q.1), pairB (un q.1.1) (encIn q.1)))
      (fun q => SP84.Chain.eRoot (SP84.RP m d)
        (SP84.Fin.ctxOf m d (q.1.1 + 1) (SP84.lamP kE q.1.1) (SP84.addIn q.1.1 q.1.2)
          (2 ^ EP m d kE q.1))) := by
  have h0 : W (fun q : Q m c d => encD (un (2 ^ EP m d kE q.1), pairB (un q.1.1) (encIn q.1)))
      (fun q => encD (un (2 ^ EP m d kE q.1), pairB (un q.1.1) (encIn q.1))) := wId
  have hb : N (fun q : Q m c d => encD (un (2 ^ EP m d kE q.1), pairB (un q.1.1) (encIn q.1)))
      (fun q => 2 ^ EP m d kE q.1) :=
    wEq (wFst h0) (fun q => by simp only [encD, unpairB_pairB])
  have hN : N (fun q : Q m c d => encD (un (2 ^ EP m d kE q.1), pairB (un q.1.1) (encIn q.1)))
      (fun q => q.1.1) :=
    wEq (wFst (wSnd h0)) (fun q => by simp only [encD, unpairB_pairB])
  have hx : W (fun q : Q m c d => encD (un (2 ^ EP m d kE q.1), pairB (un q.1.1) (encIn q.1)))
      (fun q => encIn q.1) :=
    wEq (wSnd (wSnd h0)) (fun q => by simp only [encD, unpairB_pairB])
  obtain ⟨hops, hins, hout⟩ := parsed m c d hN hx
  refine wRoot m d kE hN hops hins hout hb (fun q => ?_) (fun q => ?_)
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  · obtain ⟨hg, hout'⟩ := SP84.addIn_promise q.1.1 m q.1.2
      (fun g hgm => ⟨(q.2.1 g hgm).1, (q.2.1 g hgm).2.2⟩) q.2.2.1
    exact SP84.ctxP_lt m d hm (q.1.1 + 1) (SP84.lamP kE q.1.1) (SP84.addIn q.1.1 q.1.2)
      ((SP84.lamP_le kE q.1.1).trans (Nat.le_succ _)) hg hout'
      (by rw [SP84.addIn_depth]; exact q.2.2.2.2)

end stages

/-! ## The whole machine -/

section whole

variable (m c d kE : ℕ)

/-- The context of an input. -/
noncomputable def ctxQ (q : ℕ × Circuit) : Ctx :=
  SP84.Fin.ctxOf m d (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2) (2 ^ EP m d kE q)

/-- The first Horner state. -/
def st0 (q : ℕ × Circuit) : HSt := ((Nat.bits q.1).reverse, 0, encIn q)

/-- The first doubling state. -/
noncomputable def dt0 (q : ℕ × Circuit) : DSt := ([true], pairB (un q.1) (encIn q))

/-- The time of the whole machine. -/
noncomputable def Tw (p0 pH pD pE pR0 pR pC pP : Polynomial ℕ) (Gc : Word → Word) (DY : ℕ)
    (q : ℕ × Circuit) : ℕ :=
  p0.eval (encIn q).length
  + (2 * (List.replicate (Nat.bits q.1).length true ++ false :: encH (st0 q)).length + 2)
  + (SP84.REP.rcostE encH fH (fun s => pH.eval (encH s).length) (Nat.bits q.1).length (st0 q)
      + (Nat.bits q.1).length + 2 * (encH (st0 q)).length
      + 2 * (encH (fH^[(Nat.bits q.1).length] (st0 q))).length + 6)
  + (2 * (encH ([], q.1, encIn q)).length + 2)
  + pD.eval (encH ([], q.1, encIn q)).length
  + (2 * (List.replicate (EP m d kE q) true ++ ([false] ++ encD (dt0 q))).length + 2)
  + (SP84.REP.rcostE encD fD (fun s => pE.eval (encD s).length) (EP m d kE q) (dt0 q)
      + EP m d kE q + 2 * (encD (dt0 q)).length
      + 2 * (encD (fD^[EP m d kE q] (dt0 q))).length + 6)
  + (2 * (encD (un (2 ^ EP m d kE q), pairB (un q.1) (encIn q))).length + 2)
  + pR0.eval (encD (un (2 ^ EP m d kE q), pairB (un q.1) (encIn q))).length
  + (2 * (SP84.Chain.eRoot (SP84.RP m d) (ctxQ m d kE q)).length + 2)
  + SP84.Chain.Tback (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2) (SP84.RP m d)
      pR pC pP Gc DY (ctxQ m d kE q)

private theorem wm__gh_jkivilin_cd1b96a8_69 : True := trivial

theorem EP_ge (q : ℕ × Circuit) :
    SP84.Kpos (SP84.LP (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2))
        (SP84.rP (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2)) ≤ EP m d kE q
      ∧ SP84.W1P m d (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2) ≤ EP m d kE q :=
  ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem ctxQ_root (q : Q m c d) : SP84.Chain.RootOK (SP84.RP m d) (ctxQ m d kE q.1) := by
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (EP_ge m d kE q.1).1
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (EP_ge m d kE q.1).2
  have h3 : 1 ≤ q.1.1 + 1 - SP84.lamP kE q.1.1 := by
    have := SP84.lamP_le kE q.1.1
    omega
  exact SP84.Fin.ctx_root m d (q.1.1 + 1) (SP84.lamP kE q.1.1) (SP84.addIn q.1.1 q.1.2)
    (2 ^ EP m d kE q.1) h1 h2 h3

open Classical in
/-- The whole machine: from the encoding of `(N, C)` on the promise to the bit that says
whether `C` is unsatisfiable, with its time. The chain of `back_chain` is given, so that its
polynomials do not depend on `kE`. -/
theorem whole (ZH : SP84.Fin.ZetaH) (hm : 1 ≤ m) (pR pC pP : Polynomial ℕ) (Gc : Word → Word)
    (DY : ℕ)
    (hback : ComputableWithin
      (fun c : {c : Ctx // SP84.Chain.RootOK (SP84.RP m d) c} => SP84.Chain.eRoot (SP84.RP m d) c.1)
      Computability.encodeBool
      (fun c => SP84.Chain.ansOf (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2)
        (SP84.RP m d) c.1)
      (fun c => SP84.Chain.Tback (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2)
        (SP84.RP m d) pR pC pP Gc DY c.1)) :
    ∃ (p0 pH pD pE pR0 : Polynomial ℕ),
      ComputableWithin (fun q : Q m c d => encIn q.1) Computability.encodeBool
        (fun q => decide (∀ z : List Bool, z.length = q.1.1 → q.1.2.eval z = false))
        (fun q => Tw m d kE p0 pH pD pE pR0 pR pC pP Gc DY q.1) := by
  obtain ⟨p0, h0⟩ := SP84.Glue.within_of_poly (fun w : Word => w) (fun w : Word => w) _ startH_time
  obtain ⟨pH, hH⟩ := within_of_term encH encH fH wFH
  obtain ⟨pD, hD⟩ := within_of_term _ (fun w : Word => w)
    (fun q : Q m c d => List.replicate (EP m d kE q.1) true
      ++ ([false] ++ encD ([true], pairB (un q.1.1) (encIn q.1)))) (wStartD m c d kE)
  obtain ⟨pE, hE⟩ := within_of_term encD encD fD wFD
  obtain ⟨pR0, hR0⟩ := within_of_term _ (fun w : Word => w)
    (fun q : Q m c d => SP84.Chain.eRoot (SP84.RP m d)
      (SP84.Fin.ctxOf m d (q.1.1 + 1) (SP84.lamP kE q.1.1) (SP84.addIn q.1.1 q.1.2)
        (2 ^ EP m d kE q.1))) (wStartR m c d kE hm)
  refine ⟨p0, pH, pD, pE, pR0, ?_⟩
  -- the start of the Horner rounds
  have s0 := SP84.End.within_recode _ _
    (fun q : Q m c d => List.replicate (Nat.bits q.1.1).length true ++ false :: encH (st0 q.1))
    _ (fun q => q) _ (SP84.End.within_pre _ _ _ _ h0 (fun q : Q m c d => encIn q.1))
    (fun q => (horner_spec q.1).1)
  -- the Horner rounds
  have s1 := SP84.End.within_recode _ _ (fun q : Q m c d => encH ([], q.1.1, encIn q.1)) _
    (fun q => q) _
    (SP84.End.within_pre _ _ _ _ (SP84.REP.repeatE encH fH _ hH)
      (fun q : Q m c d => ((Nat.bits q.1.1).length, st0 q.1)))
    (fun q => congrArg encH (horner_spec q.1).2)
  -- the start of the doubling rounds
  have s2 := SP84.End.within_recode _ _
    (fun q : Q m c d => List.replicate (EP m d kE q.1) true ++ ([false] ++ encD (dt0 q.1)))
    _ (fun q => q) _ hD (fun _ => rfl)
  -- the doubling rounds
  have s3 := SP84.End.within_recode _ _
    (fun q : Q m c d => encD (un (2 ^ EP m d kE q.1), pairB (un q.1.1) (encIn q.1))) _
    (fun q => q) _
    (SP84.End.within_pre _ _ _ _ (SP84.REP.repeatE encD fD _ hE)
      (fun q : Q m c d => (EP m d kE q.1, dt0 q.1)))
    (fun q => congrArg encD (fD_iter _ _))
  -- the root word
  have s4 := SP84.End.within_recode _ _
    (fun q : Q m c d => SP84.Chain.eRoot (SP84.RP m d) (ctxQ m d kE q.1)) _ (fun q => q) _ hR0
    (fun _ => rfl)
  -- the chain
  have s5 := SP84.End.within_recode _ _ Computability.encodeBool _
    (fun q : Q m c d => decide (∀ z : List Bool, z.length = q.1.1 → q.1.2.eval z = false)) _
    (SP84.End.within_pre _ _ _ _ hback
      (fun q : Q m c d => (⟨ctxQ m d kE q.1, ctxQ_root m c d kE q⟩ :
        {c : Ctx // SP84.Chain.RootOK (SP84.RP m d) c})))
    (fun q => by
      obtain ⟨hg, hout'⟩ := SP84.addIn_promise q.1.1 m q.1.2
        (fun g hgm => ⟨(q.2.1 g hgm).1, (q.2.1 g hgm).2.2⟩) q.2.2.1
      have hr := SP84.Fin.root_decides ZH m d hm (q.1.1 + 1) (SP84.lamP kE q.1.1)
        (SP84.addIn q.1.1 q.1.2) ((SP84.lamP_le kE q.1.1).trans (Nat.le_succ _)) hg hout'
        (by rw [SP84.addIn_depth]; exact q.2.2.2.2) (2 ^ EP m d kE q.1)
      show Computability.encodeBool (SP84.Chain.ansOf _ _ _ _ _ (ctxQ m d kE q.1)) = _
      unfold ctxQ
      rw [hr]
      congr 1
      rw [decide_eq_decide]
      exact (SP84.addIn_unsat q.1.1 q.1.2).symm)
  have c01 := SP84.Glue.within_comp _ _ _ _ _ _ _ s0 s1
  have c012 := SP84.Glue.within_comp _ _ _ _ _ _ _ c01 s2
  have c0123 := SP84.Glue.within_comp _ _ _ _ _ _ _ c012 s3
  have c01234 := SP84.Glue.within_comp _ _ _ _ _ _ _ c0123 s4
  have call := SP84.Glue.within_comp _ _ _ _ _ _ _ c01234 s5
  exact SP84.Glue.within_mono _ _ _ _ _ call (fun q => le_refl _)

end whole

end SP84.Front

namespace SP84.Time

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library PEqualNP.CircuitLowerBounds
open SP84.Calc SP84.Dec SP84.Prm SP84.Front SP84.Chain

/-! ## Generic bounds -/

/-- A polynomial is at most a constant times a power of its argument plus one. -/
theorem poly_bound (p : Polynomial ℕ) : ∃ C D : ℕ, ∀ x : ℕ, p.eval x ≤ C * (x + 1) ^ D := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ p.natDegree := by have := Finset.mem_range.mp hi; omega
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ x) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos x) hi'))

/-- The cost of repeated rounds, from bounds on every state. -/
theorem rcostE_le {α : Type} (enc : α → List Bool) (f : α → α) (tG : α → ℕ) (TG EB : ℕ) :
    ∀ (k : ℕ) (a : α),
    (∀ j, j < k → tG (f^[j] a) ≤ TG ∧ (enc (f^[j + 1] a)).length ≤ EB) →
    SP84.REP.rcostE enc f tG k a ≤ k * (TG + 2 * EB + 3) := by
  intro k
  induction k with
  | zero => intro a _; exact Nat.zero_le _
  | succ k ih =>
    intro a h
    have h0 := h 0 (Nat.succ_pos k)
    have hk := ih (f a) (fun j hj => by
      have := h (j + 1) (by omega)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at this
      exact this)
    show tG a + 2 * (enc (f a)).length + 3 + SP84.REP.rcostE enc f tG k (f a) ≤ _
    have e : (k + 1) * (TG + 2 * EB + 3) = k * (TG + 2 * EB + 3) + (TG + 2 * EB + 3) := by ring
    have h1 : tG a ≤ TG := h0.1
    have h2 : (enc (f a)).length ≤ EB := h0.2
    omega

/-- A sum over a list from a bound on every term. -/
theorem sum_le_len {γ : Type} (l : List γ) (g : γ → ℕ) (B : ℕ) (h : ∀ a ∈ l, g a ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have := h a List.mem_cons_self
    omega

/-! ## The form of the bounds on the chain -/

/-- The size of a live block, up to a factor. -/
noncomputable def Sof (c : Ctx) : ℕ := c.n + (encCtx c).length + 2

/-- One plus the bound on the number of live blocks. -/
def Uof (c : Ctx) : ℕ := 1 + (c.n + 1) ^ c.D

/-- The size of a dead block, up to a factor. -/
def Vof (c : Ctx) : ℕ := c.n + c.W1 + 2

/-- A live part `k S^e U` and a table part `2^n k V^e`. -/
noncomputable def Bd (c : Ctx) (k e : ℕ) : ℕ :=
  k * Sof c ^ e * Uof c + 2 ^ c.n * (k * Vof c ^ e)

theorem Sof_pos (c : Ctx) : 1 ≤ Sof c := by unfold Sof; omega

theorem Vof_pos (c : Ctx) : 1 ≤ Vof c := by unfold Vof; omega

theorem Uof_pos (c : Ctx) : 1 ≤ Uof c := by unfold Uof; omega

theorem Bd_mono (c : Ctx) (k k' e e' : ℕ) (hk : k ≤ k') (he : e ≤ e') :
    Bd c k e ≤ Bd c k' e' := by
  unfold Bd
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_70
  have h1 : Sof c ^ e ≤ Sof c ^ e' := Nat.pow_le_pow_right (Sof_pos c) he
  have h2 : Vof c ^ e ≤ Vof c ^ e' := Nat.pow_le_pow_right (Vof_pos c) he
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hk h1))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h2))

private theorem wm__gh_jkivilin_cd1b96a8_70 : True := trivial

theorem Bd_add (c : Ctx) (k1 k2 e : ℕ) : Bd c k1 e + Bd c k2 e = Bd c (k1 + k2) e := by
  unfold Bd
  ring

/-- Functions of the context bounded in the form `Bd`, on valid roots. -/
def IsBd (R : ℕ) (F : Ctx → ℕ) : Prop :=
  ∃ k e : ℕ, ∀ c : Ctx, RootOK R c → F c ≤ Bd c k e

theorem IsBd.mono {R : ℕ} {F G : Ctx → ℕ} (hG : IsBd R G)
    (h : ∀ c, RootOK R c → F c ≤ G c) : IsBd R F := by
  obtain ⟨k, e, hk⟩ := hG
  exact ⟨k, e, fun c hc => (h c hc).trans (hk c hc)⟩

theorem IsBd.add {R : ℕ} {F G : Ctx → ℕ} (hF : IsBd R F) (hG : IsBd R G) :
    IsBd R (fun c => F c + G c) := by
  obtain ⟨k1, e1, h1⟩ := hF
  obtain ⟨k2, e2, h2⟩ := hG
  refine ⟨k1 + k2, max e1 e2, fun c hc => ?_⟩
  rw [← Bd_add]
  exact Nat.add_le_add ((h1 c hc).trans (Bd_mono c _ _ _ _ (le_refl _) (le_max_left _ _)))
    ((h2 c hc).trans (Bd_mono c _ _ _ _ (le_refl _) (le_max_right _ _)))

theorem IsBd.const (R k : ℕ) : IsBd R (fun _ => k) := by
  refine ⟨k, 0, fun c _ => ?_⟩
  show k ≤ Bd c k 0
  unfold Bd
  have := Uof_pos c
  have h1 : k ≤ k * Sof c ^ 0 * Uof c := by
    rw [pow_zero, Nat.mul_one]
    exact Nat.le_mul_of_pos_right _ this
  exact h1.trans (Nat.le_add_right _ _)

/-- Multiplying by a number that is at most `n + 1` raises the exponent by one. -/
theorem IsBd.mul_n {R : ℕ} {F : Ctx → ℕ} (hF : IsBd R F) (a : Ctx → ℕ)
    (ha : ∀ c, a c ≤ c.n + 1) : IsBd R (fun c => a c * F c) := by
  obtain ⟨k, e, h⟩ := hF
  refine ⟨k, e + 1, fun c hc => ?_⟩
  have h1 : a c ≤ Sof c := (ha c).trans (by unfold Sof; omega)
  have h2 : a c ≤ Vof c := (ha c).trans (by unfold Vof; omega)
  calc a c * F c ≤ a c * Bd c k e := Nat.mul_le_mul_left _ (h c hc)
    _ = k * (a c * Sof c ^ e) * Uof c + 2 ^ c.n * (k * (a c * Vof c ^ e)) := by unfold Bd; ring
    _ ≤ k * (Sof c * Sof c ^ e) * Uof c + 2 ^ c.n * (k * (Vof c * Vof c ^ e)) :=
        Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)))
    _ = Bd c k (e + 1) := by unfold Bd; ring

/-- Multiplying by a constant. -/
theorem IsBd.mul_const {R : ℕ} {F : Ctx → ℕ} (hF : IsBd R F) (a : ℕ) :
    IsBd R (fun c => a * F c) := by
  obtain ⟨k, e, h⟩ := hF
  refine ⟨a * k, e, fun c hc => ?_⟩
  calc a * F c ≤ a * Bd c k e := Nat.mul_le_mul_left _ (h c hc)
    _ = Bd c (a * k) e := by unfold Bd; ring

/-- A table part is of the form. -/
theorem IsBd.table (R k e : ℕ) (F : Ctx → ℕ)
    (h : ∀ c, RootOK R c → F c ≤ 2 ^ c.n * (k * Vof c ^ e)) : IsBd R F :=
  ⟨k, e, fun c hc => (h c hc).trans (by unfold Bd; exact Nat.le_add_left _ _)⟩

/-! ## The number of live blocks -/

/-- The number of indices below `2^t` with at most `D` ones. -/
def cntLe (t D : ℕ) : ℕ :=
  ((List.range (2 ^ t)).filter (fun j => decide ((SP84.onesOf (SP84.bitsOf t j)).length ≤ D))).length

theorem filter_pair_len (g : ℕ → Bool) : ∀ k : ℕ,
    ((List.range (2 * k)).filter g).length
      = ((List.range k).filter (fun j => g (2 * j))).length
        + ((List.range k).filter (fun j => g (2 * j + 1))).length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.filter_append, List.filter_append, List.length_append, List.length_append, ih,
      List.range_succ, List.filter_append, List.filter_append, List.length_append,
      List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    cases g (2 * k) <;> cases g (2 * k + 1) <;> simp <;> omega

theorem ones_bits_succ (t j : ℕ) :
    (SP84.onesOf (SP84.bitsOf (t + 1) (2 * j))).length = (SP84.onesOf (SP84.bitsOf t j)).length
      ∧ (SP84.onesOf (SP84.bitsOf (t + 1) (2 * j + 1))).length
        = (SP84.onesOf (SP84.bitsOf t j)).length + 1 := by
  have h1 : (2 * j).testBit 0 = false := by simp [Nat.testBit_zero]
  have h2 : (2 * j + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  have h3 : 2 * j / 2 = j := by omega
  have h4 : (2 * j + 1) / 2 = j := by omega
  rw [bitsOf_succ t (2 * j), bitsOf_succ t (2 * j + 1), h1, h2, h3, h4, onesOf_cons, onesOf_cons]
  simp
  omega

theorem cntLe_bound : ∀ t D : ℕ, cntLe t D ≤ (t + 1) ^ D := by
  intro t
  induction t with
  | zero =>
    intro D
    unfold cntLe
    exact (List.length_filter_le _ _).trans (by simp)
  | succ t ih =>
    intro D
    have hsplit : cntLe (t + 1) D
        = ((List.range (2 ^ t)).filter
            (fun j => decide ((SP84.onesOf (SP84.bitsOf t j)).length ≤ D))).length
          + ((List.range (2 ^ t)).filter
            (fun j => decide ((SP84.onesOf (SP84.bitsOf t j)).length + 1 ≤ D))).length := by
      unfold cntLe
      rw [pow_succ, Nat.mul_comm, filter_pair_len]
      congr 2
      · apply List.filter_congr
        intro j _
        rw [(ones_bits_succ t j).1]
      · apply List.filter_congr
        intro j _
        rw [(ones_bits_succ t j).2]
    rw [hsplit]
    cases D with
    | zero =>
      have e : (List.range (2 ^ t)).filter
          (fun j => decide ((SP84.onesOf (SP84.bitsOf t j)).length + 1 ≤ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j _
        simp
      rw [e]
      exact ih 0
    | succ D =>
      have h1 := ih (D + 1)
      have h2 : ((List.range (2 ^ t)).filter
          (fun j => decide ((SP84.onesOf (SP84.bitsOf t j)).length + 1 ≤ D + 1))).length
          ≤ (t + 1) ^ D := by
        have := ih D
        unfold cntLe at this
        simpa using this
      unfold cntLe at h1
      have h3 : (t + 1) ^ (D + 1) + (t + 1) ^ D ≤ (t + 1 + 1) ^ (D + 1) := by
        have e1 : (t + 1 + 1) ^ (D + 1) = (t + 1 + 1) ^ D * (t + 1) + (t + 1 + 1) ^ D := by ring
        have e2 : (t + 1) ^ (D + 1) = (t + 1) ^ D * (t + 1) := by ring
        have h4 : (t + 1) ^ D ≤ (t + 1 + 1) ^ D := Nat.pow_le_pow_left (Nat.le_succ _) D
        have h5 : (t + 1) ^ D * (t + 1) ≤ (t + 1 + 1) ^ D * (t + 1) := Nat.mul_le_mul_right _ h4
        omega
      omega

/-! ## Sums over the blocks -/

theorem frame_len (w : Word) : (SP84.BM.frame w).length = 2 * w.length + 2 := by
  unfold SP84.BM.frame
  rw [List.length_append, SP84.Dec.pairs_length]
  rfl

theorem sum_ind {γ : Type} (l : List γ) (p : γ → Bool) (A : ℕ) :
    (l.map (fun a => if p a = true then A else 0)).sum = (l.filter p).length * A := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases p a <;> simp [Nat.succ_mul]
    omega

theorem blk_len (R : ℕ) (c : Ctx) (t j : ℕ) :
    (blkOf R c (SP84.bitsOf t j)).length
      ≤ if (SP84.onesOf (SP84.bitsOf t j)).length ≤ c.D then 2 * t + (encCtx c).length + 4
        else (R + 3) * c.W1 + 5 := by
  unfold blkOf
  split
  · simp only [pairB_length, un_length]
    have : (SP84.bitsOf t j).length = t := by simp [SP84.bitsOf]
    omega
  · simp only [pairB_length, un_length]
    omega

/-- A sum of a monotone cost over the blocks after `t` rounds. -/
theorem blk_sum (R : ℕ) (c : Ctx) (t : ℕ) (ht : t ≤ c.n) (g : ℕ → ℕ) (hg : Monotone g) :
    ((blocksAt R c t).map (fun w => g w.length)).sum
      ≤ g (2 * Sof c) * Uof c + 2 ^ c.n * g ((R + 3) * Vof c) := by
  have hh : (hdr c.n).length ≤ 2 * Sof c := by
    unfold hdr Sof
    simp only [pairB_length, un_length]
    omega
  have hterm : ∀ j ∈ List.range (2 ^ t),
      g (blkOf R c (SP84.bitsOf t j)).length
        ≤ (if decide ((SP84.onesOf (SP84.bitsOf t j)).length ≤ c.D) = true then g (2 * Sof c) else 0)
          + g ((R + 3) * Vof c) := by
    intro j _
    have hl := blk_len R c t j
    by_cases h : (SP84.onesOf (SP84.bitsOf t j)).length ≤ c.D
    · rw [SP84.ifp _ _ h] at hl
      rw [SP84.ifp _ _ (decide_eq_true h)]
      exact (hg (hl.trans (by unfold Sof; omega))).trans (Nat.le_add_right _ _)
    · rw [SP84.ifn _ _ h] at hl
      rw [SP84.ifn _ _ (fun h' => h (of_decide_eq_true h'))]
      have : (R + 3) * c.W1 + 5 ≤ (R + 3) * Vof c := by
        unfold Vof
        have e : (R + 3) * (c.n + c.W1 + 2) = (R + 3) * c.n + (R + 3) * c.W1 + (R + 3) * 2 := by ring
        omega
      exact (hg (hl.trans this)).trans (Nat.le_add_left _ _)
  have hsum : ((List.range (2 ^ t)).map (fun j => g (blkOf R c (SP84.bitsOf t j)).length)).sum
      ≤ cntLe t c.D * g (2 * Sof c) + 2 ^ t * g ((R + 3) * Vof c) := by
    have h1 : ((List.range (2 ^ t)).map (fun j => g (blkOf R c (SP84.bitsOf t j)).length)).sum
        ≤ ((List.range (2 ^ t)).map (fun j =>
            (if decide ((SP84.onesOf (SP84.bitsOf t j)).length ≤ c.D) = true then g (2 * Sof c) else 0)
              + g ((R + 3) * Vof c))).sum := List.sum_le_sum hterm
    rw [List.sum_map_add, sum_ind, List.map_const', List.sum_replicate, List.length_range,
      smul_eq_mul] at h1
    exact h1
  unfold blocksAt
  rw [List.map_cons, List.sum_cons, List.map_map]
  have hc1 : cntLe t c.D ≤ (c.n + 1) ^ c.D :=
    (cntLe_bound t c.D).trans (Nat.pow_le_pow_left (by omega) _)
  have hc2 : 2 ^ t ≤ 2 ^ c.n := Nat.pow_le_pow_right (by norm_num) ht
  calc g (hdr c.n).length
        + ((List.range (2 ^ t)).map ((fun w => g w.length) ∘ fun j => blkOf R c (SP84.bitsOf t j))).sum
      ≤ g (2 * Sof c) + (cntLe t c.D * g (2 * Sof c) + 2 ^ t * g ((R + 3) * Vof c)) :=
        Nat.add_le_add (hg hh) hsum
    _ ≤ g (2 * Sof c) + ((c.n + 1) ^ c.D * g (2 * Sof c) + 2 ^ c.n * g ((R + 3) * Vof c)) :=
        Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ hc1)
          (Nat.mul_le_mul_right _ hc2)) _
    _ = g (2 * Sof c) * Uof c + 2 ^ c.n * g ((R + 3) * Vof c) := by unfold Uof; ring

/-- The same with a cost `K (x + 1)^E`, in the form `Bd`. -/
theorem blk_bd (R K E : ℕ) (c : Ctx) (t : ℕ) (ht : t ≤ c.n) :
    ((blocksAt R c t).map (fun w => K * (w.length + 1) ^ E)).sum
      ≤ Bd c (K * (3 ^ E + (R + 4) ^ E)) E := by
  have hg : Monotone (fun x : ℕ => K * (x + 1) ^ E) := fun a b hab =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h := blk_sum R c t ht (fun x => K * (x + 1) ^ E) hg
  have hS := Sof_pos c
  have hV := Vof_pos c
  have h1 : (2 * Sof c + 1) ^ E ≤ 3 ^ E * Sof c ^ E := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h2 : ((R + 3) * Vof c + 1) ^ E ≤ (R + 4) ^ E * Vof c ^ E := by
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    have e : (R + 4) * Vof c = (R + 3) * Vof c + Vof c := by ring
    omega
  refine h.trans ?_
  unfold Bd
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    calc K * (2 * Sof c + 1) ^ E ≤ K * (3 ^ E * Sof c ^ E) := Nat.mul_le_mul_left _ h1
      _ = K * 3 ^ E * Sof c ^ E := by ring
      _ ≤ K * (3 ^ E + (R + 4) ^ E) * Sof c ^ E :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · apply Nat.mul_le_mul_left
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_71
    calc K * ((R + 3) * Vof c + 1) ^ E ≤ K * ((R + 4) ^ E * Vof c ^ E) :=
          Nat.mul_le_mul_left _ h2
      _ = K * (R + 4) ^ E * Vof c ^ E := by ring
      _ ≤ K * (3 ^ E + (R + 4) ^ E) * Vof c ^ E :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-! ## The time of the chain is of the form `Bd` -/

theorem IsBd.bd (R k e : ℕ) : IsBd R (fun c => Bd c k e) := ⟨k, e, fun _ _ => le_refl _⟩

private theorem wm__gh_jkivilin_cd1b96a8_71 : True := trivial

theorem len_flatMap {γ : Type} (l : List γ) (f : γ → Word) :
    (l.flatMap f).length = (l.map (fun w => (f w).length)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]

/-- The length of the framed blocks after `t` rounds. -/
theorem encL_bd (R : ℕ) (c : Ctx) (t : ℕ) (ht : t ≤ c.n) :
    ((blocksAt R c t).flatMap SP84.BM.frame).length ≤ Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 := by
  rw [len_flatMap]
  refine le_trans (List.sum_le_sum (fun w _ => ?_)) (blk_bd R 2 1 c t ht)
  rw [frame_len]
  show 2 * w.length + 2 ≤ 2 * (w.length + 1) ^ 1
  rw [pow_one]
  omega

theorem blocksAt_succ (R : ℕ) (c : Ctx) (t : ℕ) :
    (blocksAt R c t).flatMap (roundL R) = blocksAt R c (t + 1) := by
  have h1 := rounds_list R c c.n t
  have h2 := rounds_list R c c.n (t + 1)
  rw [Function.iterate_succ_apply', h1] at h2
  exact h2

theorem blocksAt_iter (R : ℕ) (c : Ctx) (t : ℕ) :
    (fun ws : List Word => ws.flatMap (roundL R))^[t] [hdr c.n, blkOf R c []] = blocksAt R c t :=
  rounds_list R c c.n t

/-- The table words keep their length through the rounds on bit words. -/
theorem bStep_shape (B n : ℕ) (hn : 1 ≤ n) (xs : List Word) (hlen : xs.length = 2 ^ n)
    (hB : ∀ w ∈ xs, w.length = B) :
    (SP84.bStep^[n] xs).length = 2 ^ n ∧ ∀ w ∈ SP84.bStep^[n] xs, w.length = B := by
  have h2 : 2 ∣ xs.length := by
    rw [hlen]
    exact dvd_pow_self 2 (by omega)
  have hrel : SP84.RelB B xs (xs.map (fun w => ((SP84.numB w : ℕ) : ℤ))) := by
    refine ⟨by simp, hB, fun i hi => ?_⟩
    have e : (xs.map (fun w => ((SP84.numB w : ℕ) : ℤ))).getD i 0
        = ((SP84.numB (xs.getD i []) : ℕ) : ℤ) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    rw [e]
  exact ⟨by rw [SP84.bStep_iter_length xs h2 n, hlen], (SP84.rel_iter B n _ _ hrel).2.1⟩

theorem flatMap_len_const {γ : Type} (l : List γ) (f : γ → Word) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length = B) : (l.flatMap f).length = l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      h a List.mem_cons_self, List.length_cons, Nat.succ_mul]
    omega

/-- The cost of a block stage: the costs of the blocks plus the length of the output. -/
theorem cost_split (tG : Word → ℕ) (G : Word → Word) (ws : List Word) :
    SP84.BM.cost tG G ws
      = (ws.map (fun w => 3 * w.length + tG w + 4)).sum + (ws.flatMap G).length := by
  unfold SP84.BM.cost
  rw [len_flatMap, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro w _
  omega

/-- The time of the chain is a live part plus a table part. -/
theorem Tback_bd (P : ℕ) (qs es : ℕ → ℕ) (dmax R : ℕ) (pR pC pP : Polynomial ℕ)
    (Gc : Word → Word) (DY : ℕ)
    (g1 : ∀ b : ℕ, Gc (pairB (un 0) (un b)) = SP84.BM.frame (List.replicate b true))
    (g2 : ∀ p : {p : Word × Ctx // LiveOK p},
      Gc (pairB (un 1) (encLive p)) = SP84.BM.frame (entB P qs es dmax R p.1.1 p.1.2))
    (g3 : ∀ Wt : ℕ, Gc (pairB (un 2) (un Wt)) = SP84.BM.frame (List.replicate Wt false)) :
    IsBd R (Tback P qs es dmax R pR pC pP Gc DY) := by
  obtain ⟨CR, DR, hpR⟩ := poly_bound pR
  obtain ⟨CC, DC, hpC⟩ := poly_bound pC
  obtain ⟨CP, DP, hpP⟩ := poly_bound pP
  -- the length of the framed table and of the framed transformed table
  have hTab : ∀ c : Ctx, RootOK R c →
      ((tableOf P qs es dmax R c).flatMap SP84.BM.frame).length = 2 ^ c.n * (2 * ((R + 3) * c.W1) + 2)
      ∧ ((SP84.bStep^[c.n] (tableOf P qs es dmax R c)).flatMap SP84.BM.frame).length
        = 2 ^ c.n * (2 * ((R + 3) * c.W1) + 2)
      ∧ ((SP84.bStep^[c.n] (tableOf P qs es dmax R c)).flatMap (predBlock R)).length = 2 ^ c.n
      ∧ (SP84.bStep^[c.n] (tableOf P qs es dmax R c)).length = 2 ^ c.n
      ∧ ∀ w ∈ SP84.bStep^[c.n] (tableOf P qs es dmax R c), w.length = (R + 3) * c.W1 := by
    intro c hc
    have hl : (tableOf P qs es dmax R c).length = 2 ^ c.n := by simp [tableOf]
    have hB : ∀ w ∈ tableOf P qs es dmax R c, w.length = (R + 3) * c.W1 := by
      intro w hw
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      exact tableW_length P qs es dmax R c hc j
    obtain ⟨ol, oB⟩ := bStep_shape ((R + 3) * c.W1) c.n hc.2.2.2.1 _ hl hB
    refine ⟨?_, ?_, ?_, ol, oB⟩
    · rw [flatMap_len_const _ _ (2 * ((R + 3) * c.W1) + 2) (fun w hw => by
        rw [frame_len, hB w hw]), hl]
    · rw [flatMap_len_const _ _ (2 * ((R + 3) * c.W1) + 2) (fun w hw => by
        rw [frame_len, oB w hw]), ol]
    · rw [flatMap_len_const _ _ 1 (fun w _ => rfl), ol, Nat.mul_one]
  -- the bound functions
  have hWV : ∀ c : Ctx, (R + 3) * c.W1 + c.n + 2 ≤ (R + 3) * Vof c := by
    intro c
    unfold Vof
    have e : (R + 3) * (c.n + c.W1 + 2) = (R + 3) * c.n + (R + 3) * c.W1 + (R + 3) * 2 := by ring
    have : c.n ≤ (R + 3) * c.n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- the table length, in table form
  have bT : IsBd R (fun c => 2 ^ c.n * (2 * ((R + 3) * c.W1) + 2)) :=
    IsBd.table R (2 * (R + 3)) 1 _ (fun c _ => by
      apply Nat.mul_le_mul_left
      have := hWV c
      rw [pow_one]
      have e : 2 * (R + 3) * Vof c = 2 * ((R + 3) * Vof c) := by ring
      omega)
  have bPow : IsBd R (fun c => 2 ^ c.n) :=
    IsBd.table R 1 0 _ (fun c _ => by simp)
  have bN : IsBd R (fun c => c.n) :=
    (IsBd.const R 1).mul_n (fun c => c.n) (fun c => Nat.le_succ _) |>.mono (fun c _ => by simp)
  have bL : IsBd R (fun c => Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1) := IsBd.bd R _ _
  -- the rounds
  have bR1 : IsBd R (fun c => c.n * ((Bd c ((3 + CR + 4) * (3 ^ (DR + 1) + (R + 4) ^ (DR + 1))) (DR + 1)
      + Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 2)
      + 2 * Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 3)
      + c.n + 2 * Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 2 * Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 6) :=
    ((((((((IsBd.bd R _ _).add bL).add bL).add (IsBd.const R 2)).add (bL.mul_const 2)).add
      (IsBd.const R 3)).mul_n (fun c => c.n) (fun c => Nat.le_succ _)).add bN).add
      (bL.mul_const 2) |>.add (bL.mul_const 2) |>.add (IsBd.const R 6)
  have hR1 : ∀ c : Ctx, RootOK R c →
      SP84.REP.rcostE (fun ws : List Word => ws.flatMap SP84.BM.frame)
          (fun ws => ws.flatMap (roundL R))
          (fun ws => SP84.BM.cost (fun w => pR.eval w.length) (roundB R) ws
            + (ws.flatMap (roundB R)).length + 2) c.n [hdr c.n, blkOf R c []]
        + c.n + 2 * ([hdr c.n, blkOf R c []].flatMap SP84.BM.frame).length
        + 2 * ((blocksAt R c c.n).flatMap SP84.BM.frame).length + 6
      ≤ c.n * ((Bd c ((3 + CR + 4) * (3 ^ (DR + 1) + (R + 4) ^ (DR + 1))) (DR + 1)
        + Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 2)
        + 2 * Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 3)
        + c.n + 2 * Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 2 * Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 6 := by
    intro c _
    have hrc := rcostE_le (fun ws : List Word => ws.flatMap SP84.BM.frame)
      (fun ws => ws.flatMap (roundL R))
      (fun ws => SP84.BM.cost (fun w => pR.eval w.length) (roundB R) ws
        + (ws.flatMap (roundB R)).length + 2)
      (Bd c ((3 + CR + 4) * (3 ^ (DR + 1) + (R + 4) ^ (DR + 1))) (DR + 1)
        + Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 + 2)
      (Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1) c.n [hdr c.n, blkOf R c []]
      (fun j hj => by
        rw [blocksAt_iter, blocksAt_iter]
        have hfl : (blocksAt R c j).flatMap (roundB R)
            = (blocksAt R c (j + 1)).flatMap SP84.BM.frame := by
          rw [← blocksAt_succ, List.flatMap_assoc]
          rfl
        have hL1 := encL_bd R c (j + 1) (by omega)
        refine ⟨?_, hL1⟩
        rw [cost_split, hfl]
        have hsum : ((blocksAt R c j).map (fun w => 3 * w.length + pR.eval w.length + 4)).sum
            ≤ Bd c ((3 + CR + 4) * (3 ^ (DR + 1) + (R + 4) ^ (DR + 1))) (DR + 1) := by
          refine le_trans (List.sum_le_sum (fun w _ => ?_)) (blk_bd R (3 + CR + 4) (DR + 1) c j (by omega))
          have h1 := hpR w.length
          have h2 : (w.length + 1) ^ DR ≤ (w.length + 1) ^ (DR + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
          have h3 : w.length + 1 ≤ (w.length + 1) ^ (DR + 1) :=
            Nat.le_self_pow (by omega) _
          have h4 : CR * (w.length + 1) ^ DR ≤ CR * (w.length + 1) ^ (DR + 1) :=
            Nat.mul_le_mul_left _ h2
          have e : (3 + CR + 4) * (w.length + 1) ^ (DR + 1)
              = 3 * (w.length + 1) ^ (DR + 1) + CR * (w.length + 1) ^ (DR + 1)
                + 4 * (w.length + 1) ^ (DR + 1) := by ring
          have h5 : 1 ≤ (w.length + 1) ^ (DR + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
          omega
        omega)
    have h0 : ([hdr c.n, blkOf R c []].flatMap SP84.BM.frame).length
        ≤ Bd c (2 * (3 ^ 1 + (R + 4) ^ 1)) 1 := encL_bd R c 0 (Nat.zero_le _)
    have hn := encL_bd R c c.n (le_refl _)
    omega
  -- the coefficient stage
  have bC : IsBd R (fun c => Bd c ((3 + CC + 4) * (3 ^ (DC + 1) + (R + 4) ^ (DC + 1))) (DC + 1)
      + (2 * c.n + 2 + 2 ^ c.n * (2 * ((R + 3) * c.W1) + 2))) :=
    (IsBd.bd R _ _).add (((bN.mul_const 2).add (IsBd.const R 2)).add bT)
  have hC : ∀ c : Ctx, RootOK R c →
      SP84.BM.cost (fun w => pC.eval w.length) Gc (blocksAt R c c.n)
        ≤ Bd c ((3 + CC + 4) * (3 ^ (DC + 1) + (R + 4) ^ (DC + 1))) (DC + 1)
          + (2 * c.n + 2 + 2 ^ c.n * (2 * ((R + 3) * c.W1) + 2))
      ∧ ((blocksAt R c c.n).flatMap Gc).length
        = 2 * c.n + 2 + 2 ^ c.n * (2 * ((R + 3) * c.W1) + 2) := by
    intro c hc
    have hlen : ((blocksAt R c c.n).flatMap Gc).length
        = 2 * c.n + 2 + 2 ^ c.n * (2 * ((R + 3) * c.W1) + 2) := by
      rw [coef_blocks P qs es dmax R Gc g1 g2 g3 c hc, List.length_append, frame_len,
        (hTab c hc).1]
      simp
    refine ⟨?_, hlen⟩
    rw [cost_split, hlen]
    apply Nat.add_le_add_right
    refine le_trans (List.sum_le_sum (fun w _ => ?_)) (blk_bd R (3 + CC + 4) (DC + 1) c c.n (le_refl _))
    have h1 := hpC w.length
    have h2 : (w.length + 1) ^ DC ≤ (w.length + 1) ^ (DC + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    have h3 : w.length + 1 ≤ (w.length + 1) ^ (DC + 1) := Nat.le_self_pow (by omega) _
    have h4 : CC * (w.length + 1) ^ DC ≤ CC * (w.length + 1) ^ (DC + 1) :=
      Nat.mul_le_mul_left _ h2
    have e : (3 + CC + 4) * (w.length + 1) ^ (DC + 1)
        = 3 * (w.length + 1) ^ (DC + 1) + CC * (w.length + 1) ^ (DC + 1)
          + 4 * (w.length + 1) ^ (DC + 1) := by ring
    have h5 : 1 ≤ (w.length + 1) ^ (DC + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  -- the predicate stage
  have bP : IsBd R (fun c => 2 ^ c.n * (3 * ((R + 3) * c.W1) + CP * ((R + 3) * c.W1 + 1) ^ DP + 4)) :=
    IsBd.table R ((3 + CP + 4) * (R + 3) ^ (DP + 1)) (DP + 1) _ (fun c _ => by
      apply Nat.mul_le_mul_left
      have hv := hWV c
      have hV1 := Vof_pos c
      have hx : (R + 3) * c.W1 + 1 ≤ (R + 3) * Vof c := by omega
      have h1 : ((R + 3) * c.W1 + 1) ^ DP ≤ ((R + 3) * Vof c) ^ (DP + 1) :=
        (Nat.pow_le_pow_left hx DP).trans (Nat.pow_le_pow_right (by
          have : 1 ≤ (R + 3) * Vof c := Nat.mul_pos (by omega) hV1
          exact this) (Nat.le_succ _))
      have h2 : (R + 3) * c.W1 ≤ ((R + 3) * Vof c) ^ (DP + 1) :=
        (by omega : (R + 3) * c.W1 ≤ (R + 3) * Vof c).trans (Nat.le_self_pow (by omega) _)
      have h3 : 1 ≤ ((R + 3) * Vof c) ^ (DP + 1) :=
        Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hV1)
      have h4 : CP * ((R + 3) * c.W1 + 1) ^ DP ≤ CP * ((R + 3) * Vof c) ^ (DP + 1) :=
        Nat.mul_le_mul_left _ h1
      have e : (3 + CP + 4) * (R + 3) ^ (DP + 1) * Vof c ^ (DP + 1)
          = 3 * ((R + 3) * Vof c) ^ (DP + 1) + CP * ((R + 3) * Vof c) ^ (DP + 1)
            + 4 * ((R + 3) * Vof c) ^ (DP + 1) := by rw [Nat.mul_pow]; ring
      omega)
  have hPc : ∀ c : Ctx, RootOK R c →
      SP84.BM.cost (fun w => pP.eval w.length) (predBlock R)
          (SP84.bStep^[c.n] (tableOf P qs es dmax R c))
        ≤ 2 ^ c.n * (3 * ((R + 3) * c.W1) + CP * ((R + 3) * c.W1 + 1) ^ DP + 4) + 2 ^ c.n := by
    intro c hc
    obtain ⟨_, _, h3, h4, h5⟩ := hTab c hc
    rw [cost_split, h3]
    apply Nat.add_le_add_right
    have := sum_le_len (SP84.bStep^[c.n] (tableOf P qs es dmax R c))
      (fun w => 3 * w.length + pP.eval w.length + 4)
      (3 * ((R + 3) * c.W1) + CP * ((R + 3) * c.W1 + 1) ^ DP + 4) (fun w hw => by
        rw [h5 w hw]
        have := hpP ((R + 3) * c.W1)
        omega)
    rw [h4] at this
    exact this
  -- all together
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_72
  refine IsBd.mono (((((((((bR1.add ((bL.mul_const 2).add (IsBd.const R 2))).add
    ((bC.add (((bN.mul_const 2).add (IsBd.const R 2)).add bT)).add (IsBd.const R 2))).add
    (((((bN.mul_const 2).add (IsBd.const R 2)).add bT).mul_const 2).add (IsBd.const R 2))).add
    (((bT.add (IsBd.const R 1)).mul_n (fun c => c.n + 1) (fun c => le_refl _)).mul_const DY)).add
    ((bT.mul_const 2).add (IsBd.const R 2))).add
    (((bP.add bPow).add bPow).add (IsBd.const R 2))).add
    ((bPow.mul_const 2).add (IsBd.const R 2))).add (bPow.add (IsBd.const R 1)))) (fun c hc => ?_)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hTab c hc
  obtain ⟨c1, c2⟩ := hC c hc
  have r1 := hR1 c hc
  have p1 := hPc c hc
  have hn := encL_bd R c c.n (le_refl _)
  unfold Tback
  rw [c2, List.length_append, frame_len, List.length_replicate, t1, t2, t3]
  have eDY : DY * (c.n + 1) * (2 ^ c.n * (2 * ((R + 3) * c.W1) + 2) + 1)
      = DY * ((c.n + 1) * (2 ^ c.n * (2 * ((R + 3) * c.W1) + 2) + 1)) := by ring
  rw [eDY]
  omega

/-! ## Sizes on the promise, as functions of `N` -/

theorem encodeNat_len (m : ℕ) : (encodeNat m).length ≤ 2 * m + 3 := by
  unfold encodeNat
  rw [List.length_append, SP84.Dec.pairs_length, Nat.size_eq_bits_len]
  have : Nat.size m ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  simp
  omega

private theorem wm__gh_jkivilin_cd1b96a8_72 : True := trivial

theorem encodeList_len_le {γ : Type} (en : γ → List Bool) (l : List γ) (M : ℕ)
    (h : ∀ a ∈ l, (en a).length ≤ M) : (encodeList en l).length ≤ l.length * (M + 1) + 1 := by
  unfold encodeList
  rw [List.length_append, len_flatMap]
  have := sum_le_len l (fun a => (true :: en a).length) (M + 1) (fun a ha => by
    have := h a ha
    simp
    omega)
  simp at this ⊢
  omega

/-- The bound of the promise on sizes and fan-ins. -/
def Bc (c N : ℕ) : ℕ := N ^ c + c

/-- A bound on the encoding of a gate. -/
def G1 (m c N : ℕ) : ℕ := 2 * (m + 4) + 3 + (Bc c N * (2 * (N + Bc c N) + 4) + 1)

/-- A bound on the length of the input, in `N`. -/
def XLb (m c N : ℕ) : ℕ :=
  (2 * N + 3) + (Bc c N * (G1 m c N + 1) + 1) + (2 * (N + Bc c N) + 3)

theorem code_le (m c d : ℕ) (q : ℕ × Circuit) (h : Prom m c d q) (g : Gate) (hg : g ∈ q.2.gates) :
    SP84.opCode g.op ≤ m + 4 := by
  have := (h.1 g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h1 | h1 | h1 | h1 <;> (rw [h1]; simp only [SP84.opCode]; omega)

theorem enc_len (m c d : ℕ) (q : ℕ × Circuit) (h : Prom m c d q) :
    (encIn q).length ≤ XLb m c q.1 := by
  have hS : q.2.gates.length ≤ Bc c q.1 := h.2.2.1
  have hgate : ∀ g ∈ q.2.gates, (enG g).length ≤ G1 m c q.1 := by
    intro g hg
    unfold enG G1
    rw [List.length_append]
    have h1 := (encodeNat_len (SP84.opCode g.op)).trans
      (by have := code_le m c d q h g hg; omega : 2 * SP84.opCode g.op + 3 ≤ 2 * (m + 4) + 3)
    have h2 := encodeList_len_le encodeNat g.inputs (2 * (q.1 + Bc c q.1) + 3) (fun u hu => by
      have h3 := (h.1 g hg).2.2 u hu
      have h4 : u ≤ q.1 + Bc c q.1 := by
        have : q.2.size ≤ Bc c q.1 := hS
        omega
      exact (encodeNat_len u).trans (by omega))
    have h5 : g.inputs.length ≤ Bc c q.1 := (h.1 g hg).2.1
    have h6 : g.inputs.length * (2 * (q.1 + Bc c q.1) + 3 + 1)
        ≤ Bc c q.1 * (2 * (q.1 + Bc c q.1) + 4) := Nat.mul_le_mul h5 (by omega)
    omega
  have h1 := encodeNat_len q.1
  have h2 := encodeList_len_le enG q.2.gates (G1 m c q.1) hgate
  have h3 : q.2.gates.length * (G1 m c q.1 + 1) ≤ Bc c q.1 * (G1 m c q.1 + 1) :=
    Nat.mul_le_mul_right _ hS
  have h4 : q.2.output ≤ q.1 + Bc c q.1 := by
    have := h.2.1
    have : q.2.size ≤ Bc c q.1 := hS
    omega
  have h5 := (encodeNat_len q.2.output).trans
    (by omega : 2 * q.2.output + 3 ≤ 2 * (q.1 + Bc c q.1) + 3)
  unfold encIn XLb
  rw [List.length_append, List.length_append]
  omega

/-- The parameters as functions of the logarithm `L`. -/
noncomputable def KcL (m L : ℕ) : ℕ :=
  (m + (L + 2) * (6 * (L + 2)) + 1) * (L * (m * m) + 5)
    + (m * (m * m) + (L + 2) * (6 * (L + 2)) + (SP84.qsL m).length + 1)

def X0L (L : ℕ) : ℕ := L * (L + 1) * (6 * (L + 2)) * (L + 2) + 1

noncomputable def EPL (m d L : ℕ) : ℕ :=
  SP84.Kpos L (6 * (L + 2))
    + (Nat.clog 2 (m + 2) * (2 * SP84.Xs (KcL m L) (X0L L) (SP84.RP m d) + 4) + 2)

theorem EP_eq (m d kE : ℕ) (q : ℕ × Circuit) :
    SP84.Front.EP m d kE q = EPL m d (SP84.LP (q.1 + 1) (SP84.lamP kE q.1) (SP84.addIn q.1 q.2)) := rfl

theorem gS_mono (K K' X X' : ℕ) (hK : K ≤ K') (hX : X ≤ X') : SP84.gS K X ≤ SP84.gS K' X' := by
  unfold SP84.gS
  gcongr

theorem Xs_mono2 (K K' X X' : ℕ) (hK : K ≤ K') (hX : X ≤ X') : ∀ j : ℕ,
    SP84.Xs K X j ≤ SP84.Xs K' X' j := by
  intro j
  induction j with
  | zero => exact hX
  | succ j ih =>
    unfold SP84.Xs at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact gS_mono K K' _ _ hK ih

theorem EPL_mono (m d L L' : ℕ) (h : L ≤ L') : EPL m d L ≤ EPL m d L' := by
  have hK : KcL m L ≤ KcL m L' := by unfold KcL; gcongr
  have hX : X0L L ≤ X0L L' := by unfold X0L; gcongr
  have hXs := Xs_mono2 _ _ _ _ hK hX (SP84.RP m d)
  have hP : SP84.Kpos L (6 * (L + 2)) ≤ SP84.Kpos L' (6 * (L' + 2)) := by
    unfold SP84.Kpos
    gcongr
  unfold EPL
  gcongr

/-- A bound on the argument of the logarithm, and on the logarithm. -/
def ArgB (c kE N : ℕ) : ℕ :=
  (N + 1) + ((2 * (N + 2)) ^ kE * (Bc c N * Bc c N + Bc c N + 1) + 3) + 2

def Lb (c kE N : ℕ) : ℕ := Nat.clog 2 (ArgB c kE N)

/-- A bound on the number of doublings, in `N`. -/
noncomputable def EPb (m d c kE N : ℕ) : ℕ := EPL m d (Lb c kE N)

theorem sOfC_le (m c d : ℕ) (q : ℕ × Circuit) (h : Prom m c d q) :
    SP84.sOfC q.2 ≤ Bc c q.1 * Bc c q.1 + Bc c q.1 := by
  have hS : q.2.gates.length ≤ Bc c q.1 := h.2.2.1
  unfold SP84.sOfC
  have h1 := sum_le_len q.2.gates (fun g => g.inputs.length) (Bc c q.1)
    (fun g hg => (h.1 g hg).2.1)
  have h2 : q.2.gates.length * Bc c q.1 ≤ Bc c q.1 * Bc c q.1 := Nat.mul_le_mul_right _ hS
  omega

theorem EP_le (m c d kE : ℕ) (q : ℕ × Circuit) (h : Prom m c d q) :
    SP84.Front.EP m d kE q ≤ EPb m d c kE q.1 := by
  rw [EP_eq]
  apply EPL_mono
  unfold SP84.LP Lb
  apply Nat.clog_mono_right
  unfold SP84.spP ArgB
  rw [SP84.sOfC_addIn]
  have h1 := SP84.two_pow_lamP kE q.1
  have h2 := sOfC_le m c d q h
  have h3 : 2 ^ SP84.lamP kE q.1 * (SP84.sOfC q.2 + 1)
      ≤ (2 * (q.1 + 2)) ^ kE * (Bc c q.1 * Bc c q.1 + Bc c q.1 + 1) :=
    Nat.mul_le_mul h1 (by omega)
  omega

/-! ## The time of the whole machine as a function of `N` -/

/-- The constants of the polynomial bounds. -/
structure Cst where
  C0 : ℕ
  D0 : ℕ
  CH : ℕ
  DH : ℕ
  CD : ℕ
  DD : ℕ
  CE : ℕ
  DE : ℕ
  CR0 : ℕ
  DR0 : ℕ
  CL : ℕ
  DL : ℕ
  kB : ℕ
  eB : ℕ

/-- A bound on every word length before the chain. -/
noncomputable def MLb (m d c kE N : ℕ) : ℕ :=
  2 * 2 ^ EPb m d c kE N + 6 * N + XLb m c N + EPb m d c kE N + 10

/-- The quasi-polynomial part of the time. -/
noncomputable def FQ (m d c kE : ℕ) (K : Cst) (N : ℕ) : ℕ :=
  K.C0 * (MLb m d c kE N + 1) ^ K.D0 + (2 * MLb m d c kE N + 2)
  + (N * (K.CH * (MLb m d c kE N + 1) ^ K.DH + 2 * MLb m d c kE N + 3) + N
      + 2 * MLb m d c kE N + 2 * MLb m d c kE N + 6)
  + (2 * MLb m d c kE N + 2) + K.CD * (MLb m d c kE N + 1) ^ K.DD + (2 * MLb m d c kE N + 2)
  + (EPb m d c kE N * (K.CE * (MLb m d c kE N + 1) ^ K.DE + 2 * MLb m d c kE N + 3)
      + EPb m d c kE N + 2 * MLb m d c kE N + 2 * MLb m d c kE N + 6)
  + (2 * MLb m d c kE N + 2) + K.CR0 * (MLb m d c kE N + 1) ^ K.DR0
  + (2 * (K.CL * (MLb m d c kE N + 1) ^ K.DL) + 2)
  + K.kB * (N + 3 + K.CL * (MLb m d c kE N + 1) ^ K.DL) ^ K.eB * (1 + (N + 2) ^ EPb m d c kE N)

/-- The factor of the table part. -/
noncomputable def FT (m d c kE : ℕ) (K : Cst) (N : ℕ) : ℕ :=
  K.kB * (N + EPb m d c kE N + 3) ^ K.eB

theorem bits_len_le (N : ℕ) : (Nat.bits N).length ≤ N := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem two_pow_bits (N : ℕ) : 2 ^ (Nat.bits N).length ≤ 2 * N + 1 := by
  rw [Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h]
    simp
  · have hs : 0 < Nat.size N := Nat.size_pos.mpr h
    have h1 : 2 ^ (Nat.size N - 1) ≤ N := Nat.lt_size.mp (by omega)
    have e : 2 ^ Nat.size N = 2 * 2 ^ (Nat.size N - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- The Horner states stay small. -/
theorem fH_state (s : HSt) : ∀ j : ℕ,
    (fH^[j] s).1.length ≤ s.1.length ∧ (fH^[j] s).2.1 + 1 ≤ 2 ^ j * (s.2.1 + 1)
      ∧ (fH^[j] s).2.2 = s.2.2 := by
  intro j
  induction j with
  | zero => exact ⟨le_refl _, by simp, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · show (fH^[j] s).1.tail.length ≤ _
      rw [List.length_tail]
      omega
    · show 2 * (fH^[j] s).2.1 + ((fH^[j] s).1.getD 0 false).toNat + 1 ≤ _
      have hb : ((fH^[j] s).1.getD 0 false).toNat ≤ 1 := by
        cases (fH^[j] s).1.getD 0 false <;> simp
      have e : 2 ^ (j + 1) * (s.2.1 + 1) = 2 * (2 ^ j * (s.2.1 + 1)) := by ring
      omega
    · exact h3

theorem encH_len (s : HSt) : (encH s).length = 2 * s.1.length + 2 * s.2.1 + s.2.2.length + 2 := by
  unfold encH
  simp only [pairB_length, un_length]
  omega

theorem encD_len (s : DSt) : (encD s).length = 2 * s.1.length + s.2.length + 1 := by
  unfold encD
  simp only [pairB_length]

theorem encCtx_le_root (R : ℕ) (c : Ctx) : (encCtx c).length ≤ (eRoot R c).length := by
  have h0 : (SP84.onesOf ([] : List Bool)).length ≤ c.D := Nat.zero_le _
  unfold eRoot blkOf
  rw [SP84.ifp _ _ h0]
  simp only [List.length_append, List.length_cons, List.flatMap_cons, List.flatMap_nil,
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_73
    List.append_nil, frame_len, pairB_length, List.length_nil, List.length_replicate]
  omega

/-- The time of the whole machine is at most the quasi-polynomial part plus the table part,
both functions of `N`. -/
theorem Tw_le (m c d kE : ℕ) (p0 pH pD pE pR0 pR pC pP pl : Polynomial ℕ) (Gc : Word → Word)
    (DY : ℕ) (K : Cst)
    (h0 : ∀ x, p0.eval x ≤ K.C0 * (x + 1) ^ K.D0) (hH : ∀ x, pH.eval x ≤ K.CH * (x + 1) ^ K.DH)
    (hD : ∀ x, pD.eval x ≤ K.CD * (x + 1) ^ K.DD) (hE : ∀ x, pE.eval x ≤ K.CE * (x + 1) ^ K.DE)
    (hR0 : ∀ x, pR0.eval x ≤ K.CR0 * (x + 1) ^ K.DR0)
    (hL : ∀ x, pl.eval x ≤ K.CL * (x + 1) ^ K.DL)
    (hBd : ∀ ctx : Ctx, RootOK (SP84.RP m d) ctx →
      Tback (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2) (SP84.RP m d) pR pC pP Gc DY ctx
        ≤ Bd ctx K.kB K.eB)
    (hpl : ∀ q : SP84.Front.Q m c d, (eRoot (SP84.RP m d) (ctxQ m d kE q.1)).length
      ≤ pl.eval (encD (un (2 ^ SP84.Front.EP m d kE q.1), pairB (un q.1.1) (encIn q.1))).length)
    (q : SP84.Front.Q m c d) :
    Tw m d kE p0 pH pD pE pR0 pR pC pP Gc DY q.1
      ≤ FQ m d c kE K q.1.1 + 2 ^ (q.1.1 + 1 - SP84.lamP kE q.1.1) * FT m d c kE K q.1.1 := by
  obtain ⟨ML, hML⟩ : ∃ ML, ML = MLb m d c kE q.1.1 := ⟨_, rfl⟩
  obtain ⟨Eb, hEb⟩ : ∃ Eb, Eb = EPb m d c kE q.1.1 := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, E = SP84.Front.EP m d kE q.1 := ⟨_, rfl⟩
  have hEle : E ≤ Eb := by rw [hEdef, hEb]; exact EP_le m c d kE q.1 q.2
  have hX : (encIn q.1).length ≤ XLb m c q.1.1 := enc_len m c d q.1 q.2
  have hk : (Nat.bits q.1.1).length ≤ q.1.1 := bits_len_le _
  have h2E : 2 ^ E ≤ 2 ^ Eb := Nat.pow_le_pow_right (by norm_num) hEle
  have hMLv : ML = 2 * 2 ^ Eb + 6 * q.1.1 + XLb m c q.1.1 + Eb + 10 := by rw [hML, hEb]; rfl
  have mono : ∀ (C D a : ℕ), a ≤ ML → C * (a + 1) ^ D ≤ C * (ML + 1) ^ D := fun C D a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  -- the Horner states
  have hst : ∀ j, j ≤ (Nat.bits q.1.1).length → (encH (fH^[j] (st0 q.1))).length ≤ ML := by
    intro j hj
    obtain ⟨s1, s2, s3⟩ := fH_state (st0 q.1) j
    rw [encH_len, s3]
    have e1 : (st0 q.1).1.length = (Nat.bits q.1.1).length := by simp [st0]
    have e2 : (st0 q.1).2.1 = 0 := rfl
    have e3 : (st0 q.1).2.2 = encIn q.1 := rfl
    rw [e1] at s1
    rw [e2] at s2
    rw [e3]
    have hp : 2 ^ j ≤ 2 ^ (Nat.bits q.1.1).length := Nat.pow_le_pow_right (by norm_num) hj
    have h2 := two_pow_bits q.1.1
    omega
  -- the doubling states
  have hdt : ∀ j, j ≤ E → (encD (fD^[j] (dt0 q.1))).length ≤ ML := by
    intro j hj
    have e : fD^[j] (dt0 q.1) = (un (2 ^ j), pairB (un q.1.1) (encIn q.1)) := fD_iter _ j
    rw [e, encD_len]
    simp only [un_length, pairB_length]
    have hp : 2 ^ j ≤ 2 ^ Eb := (Nat.pow_le_pow_right (by norm_num) hj).trans h2E
    omega
  have hwD : (encD (un (2 ^ E), pairB (un q.1.1) (encIn q.1))).length ≤ ML := by
    have := hdt E (le_refl _)
    rwa [show fD^[E] (dt0 q.1) = (un (2 ^ E), pairB (un q.1.1) (encIn q.1)) from fD_iter _ E] at this
  have hroot : (eRoot (SP84.RP m d) (ctxQ m d kE q.1)).length ≤ K.CL * (ML + 1) ^ K.DL := by
    refine (hpl q).trans ((hL _).trans (mono _ _ _ ?_))
    rw [← hEdef]
    exact hwD
  -- the pieces
  have t1 : p0.eval (encIn q.1).length ≤ K.C0 * (ML + 1) ^ K.D0 :=
    (h0 _).trans (mono _ _ _ (by omega))
  have t2 : (List.replicate (Nat.bits q.1.1).length true ++ false :: encH (st0 q.1)).length ≤ ML := by
    have := hst 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, encH_len] at this
    rw [List.length_append, List.length_replicate, List.length_cons, encH_len]
    have e1 : (st0 q.1).1.length = (Nat.bits q.1.1).length := by simp [st0]
    have e2 : (st0 q.1).2.1 = 0 := rfl
    have e3 : (st0 q.1).2.2 = encIn q.1 := rfl
    rw [e1, e2, e3]
    omega
  have t3 := rcostE_le encH fH (fun s => pH.eval (encH s).length)
    (K.CH * (ML + 1) ^ K.DH) ML (Nat.bits q.1.1).length (st0 q.1)
    (fun j hj => ⟨(hH _).trans (mono _ _ _ (hst j (by omega))), hst (j + 1) (by omega)⟩)
  have t3' : (Nat.bits q.1.1).length * (K.CH * (ML + 1) ^ K.DH + 2 * ML + 3)
      ≤ q.1.1 * (K.CH * (ML + 1) ^ K.DH + 2 * ML + 3) := Nat.mul_le_mul_right _ hk
  have t3a : (encH (st0 q.1)).length ≤ ML := hst 0 (Nat.zero_le _)
  have t3b := hst (Nat.bits q.1.1).length (le_refl _)
  have t4 : (encH ([], q.1.1, encIn q.1)).length ≤ ML := by
    rw [encH_len]
    simp only [List.length_nil]
    omega
  have t5 : pD.eval (encH ([], q.1.1, encIn q.1)).length ≤ K.CD * (ML + 1) ^ K.DD :=
    (hD _).trans (mono _ _ _ t4)
  have t6 : (List.replicate E true ++ ([false] ++ encD (dt0 q.1))).length ≤ ML := by
    rw [List.length_append, List.length_replicate, List.length_append, encD_len]
    simp only [dt0, List.length_cons, List.length_nil, pairB_length, un_length]
    omega
  have t7 := rcostE_le encD fD (fun s => pE.eval (encD s).length)
    (K.CE * (ML + 1) ^ K.DE) ML E (dt0 q.1)
    (fun j hj => ⟨(hE _).trans (mono _ _ _ (hdt j (by omega))), hdt (j + 1) (by omega)⟩)
  have t7' : E * (K.CE * (ML + 1) ^ K.DE + 2 * ML + 3)
      ≤ Eb * (K.CE * (ML + 1) ^ K.DE + 2 * ML + 3) := Nat.mul_le_mul_right _ hEle
  have t7a : (encD (dt0 q.1)).length ≤ ML := hdt 0 (Nat.zero_le _)
  have t7b := hdt E (le_refl _)
  have t9 : pR0.eval (encD (un (2 ^ E), pairB (un q.1.1) (encIn q.1))).length
      ≤ K.CR0 * (ML + 1) ^ K.DR0 := (hR0 _).trans (mono _ _ _ hwD)
  -- the chain
  have hroot' := ctxQ_root m c d kE q
  have hb := hBd (ctxQ m d kE q.1) hroot'
  have hn : (ctxQ m d kE q.1).n = q.1.1 + 1 - SP84.lamP kE q.1.1 := rfl
  have hDle : (ctxQ m d kE q.1).D ≤ Eb := by
    have h1 := SP84.W1P_ge m d (q.1.1 + 1) (SP84.lamP kE q.1.1) (SP84.addIn q.1.1 q.1.2)
    have h2 := (EP_ge m d kE q.1).2
    show SP84.XRP m d (q.1.1 + 1) (SP84.lamP kE q.1.1) (SP84.addIn q.1.1 q.1.2) ≤ Eb
    rw [← hEdef] at h2
    omega
  have hWle : (ctxQ m d kE q.1).W1 ≤ Eb := by
    have h2 := (EP_ge m d kE q.1).2
    show SP84.W1P m d (q.1.1 + 1) (SP84.lamP kE q.1.1) (SP84.addIn q.1.1 q.1.2) ≤ Eb
    rw [← hEdef] at h2
    omega
  have hS : Sof (ctxQ m d kE q.1) ≤ q.1.1 + 3 + K.CL * (ML + 1) ^ K.DL := by
    unfold Sof
    have := (encCtx_le_root (SP84.RP m d) (ctxQ m d kE q.1)).trans hroot
    omega
  have hU : Uof (ctxQ m d kE q.1) ≤ 1 + (q.1.1 + 2) ^ Eb := by
    unfold Uof
    apply Nat.add_le_add_left
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hDle)
  have hV : Vof (ctxQ m d kE q.1) ≤ q.1.1 + Eb + 3 := by
    unfold Vof
    omega
  have hbd : Bd (ctxQ m d kE q.1) K.kB K.eB
      ≤ K.kB * (q.1.1 + 3 + K.CL * (ML + 1) ^ K.DL) ^ K.eB * (1 + (q.1.1 + 2) ^ Eb)
        + 2 ^ (q.1.1 + 1 - SP84.lamP kE q.1.1) * (K.kB * (q.1.1 + Eb + 3) ^ K.eB) := by
    unfold Bd
    rw [hn]
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _)) hU)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV _)))
  unfold Tw FQ FT
  rw [← hML, ← hEb, ← hEdef]
  omega

/-! ## Polynomial, polylogarithmic and quasi-polynomial bounds in `N` -/

/-- The logarithm that the bounds are measured in. -/
def lam (N : ℕ) : ℕ := Nat.clog 2 (N + 2)

private theorem wm__gh_jkivilin_cd1b96a8_73 : True := trivial

theorem lam_pos (N : ℕ) : 1 ≤ lam N := Nat.clog_pos (by norm_num) (by omega)

theorem le_two_pow_lam (N : ℕ) : N + 2 ≤ 2 ^ lam N := Nat.le_pow_clog (by norm_num) _

theorem lam_le (N : ℕ) : lam N ≤ N + 2 :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

/-- At most a power of `N + 2`. -/
def PP (f : ℕ → ℕ) : Prop := ∃ a : ℕ, ∀ N, f N ≤ (N + 2) ^ a

/-- At most a constant times a power of the logarithm. -/
def PL (g : ℕ → ℕ) : Prop := ∃ a b : ℕ, ∀ N, g N ≤ a * lam N ^ b

/-- At most `N + 2` to a polylogarithmic power. -/
def QP (f : ℕ → ℕ) : Prop := ∃ a b : ℕ, ∀ N, f N ≤ (N + 2) ^ (a * lam N ^ b)

theorem PP.const (k : ℕ) : PP (fun _ => k) :=
  ⟨k, fun N => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem PP.id : PP (fun N => N) := ⟨1, fun N => by show N ≤ (N + 2) ^ 1; rw [pow_one]; omega⟩

theorem PP.mul {f g : ℕ → ℕ} (hf : PP f) (hg : PP g) : PP (fun N => f N * g N) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun N => by rw [pow_add]; exact Nat.mul_le_mul (ha N) (hb N)⟩

theorem PP.add {f g : ℕ → ℕ} (hf : PP f) (hg : PP g) : PP (fun N => f N + g N) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun N => ?_⟩
  have h1 : (N + 2) ^ a ≤ (N + 2) ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (N + 2) ^ b ≤ (N + 2) ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * (N + 2) ^ max a b ≤ (N + 2) ^ (max a b + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have := ha N
  have := hb N
  show f N + g N ≤ _
  omega

theorem PP.pow {f : ℕ → ℕ} (hf : PP f) (e : ℕ) : PP (fun N => f N ^ e) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * e, fun N => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha N) _⟩

theorem PL.const (k : ℕ) : PL (fun _ => k) := ⟨k, 0, fun N => by simp⟩

theorem PL.lamI : PL lam := ⟨1, 1, fun N => by simp⟩

theorem PL.mul {f g : ℕ → ℕ} (hf : PL f) (hg : PL g) : PL (fun N => f N * g N) := by
  obtain ⟨a, b, ha⟩ := hf
  obtain ⟨a', b', hb⟩ := hg
  refine ⟨a * a', b + b', fun N => ?_⟩
  calc f N * g N ≤ (a * lam N ^ b) * (a' * lam N ^ b') := Nat.mul_le_mul (ha N) (hb N)
    _ = a * a' * lam N ^ (b + b') := by rw [pow_add]; ring

theorem PL.add {f g : ℕ → ℕ} (hf : PL f) (hg : PL g) : PL (fun N => f N + g N) := by
  obtain ⟨a, b, ha⟩ := hf
  obtain ⟨a', b', hb⟩ := hg
  refine ⟨a + a', max b b', fun N => ?_⟩
  have h1 : lam N ^ b ≤ lam N ^ max b b' := Nat.pow_le_pow_right (lam_pos N) (le_max_left _ _)
  have h2 : lam N ^ b' ≤ lam N ^ max b b' := Nat.pow_le_pow_right (lam_pos N) (le_max_right _ _)
  calc f N + g N ≤ a * lam N ^ b + a' * lam N ^ b' := Nat.add_le_add (ha N) (hb N)
    _ ≤ a * lam N ^ max b b' + a' * lam N ^ max b b' :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (a + a') * lam N ^ max b b' := by ring

/-- The logarithm of a polynomially bounded function is polylogarithmic. -/
theorem PL.clog {f : ℕ → ℕ} (hf : PP f) : PL (fun N => Nat.clog 2 (f N)) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, 1, fun N => ?_⟩
  rw [pow_one]
  apply Nat.clog_le_of_le_pow
  calc f N ≤ (N + 2) ^ a := ha N
    _ ≤ (2 ^ lam N) ^ a := Nat.pow_le_pow_left (le_two_pow_lam N) _
    _ = 2 ^ (a * lam N) := by rw [← pow_mul, Nat.mul_comm]

theorem QP.of_PP {f : ℕ → ℕ} (hf : PP f) : QP f := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, 0, fun N => by simpa using ha N⟩

theorem QP.mul {f g : ℕ → ℕ} (hf : QP f) (hg : QP g) : QP (fun N => f N * g N) := by
  obtain ⟨a, b, ha⟩ := hf
  obtain ⟨a', b', hb⟩ := hg
  refine ⟨a + a', max b b', fun N => ?_⟩
  have h1 : lam N ^ b ≤ lam N ^ max b b' := Nat.pow_le_pow_right (lam_pos N) (le_max_left _ _)
  have h2 : lam N ^ b' ≤ lam N ^ max b b' := Nat.pow_le_pow_right (lam_pos N) (le_max_right _ _)
  calc f N * g N ≤ (N + 2) ^ (a * lam N ^ b) * (N + 2) ^ (a' * lam N ^ b') :=
        Nat.mul_le_mul (ha N) (hb N)
    _ = (N + 2) ^ (a * lam N ^ b + a' * lam N ^ b') := (pow_add _ _ _).symm
    _ ≤ (N + 2) ^ ((a + a') * lam N ^ max b b') := by
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

theorem QP.add {f g : ℕ → ℕ} (hf : QP f) (hg : QP g) : QP (fun N => f N + g N) := by
  obtain ⟨a, b, ha⟩ := hf
  obtain ⟨a', b', hb⟩ := hg
  refine ⟨a + a' + 1, max b b', fun N => ?_⟩
  have hl := Nat.one_le_pow (max b b') (lam N) (lam_pos N)
  have h1 : lam N ^ b ≤ lam N ^ max b b' := Nat.pow_le_pow_right (lam_pos N) (le_max_left _ _)
  have h2 : lam N ^ b' ≤ lam N ^ max b b' := Nat.pow_le_pow_right (lam_pos N) (le_max_right _ _)
  have e1 : a * lam N ^ b ≤ (a + a') * lam N ^ max b b' :=
    (Nat.mul_le_mul_left _ h1).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have e2 : a' * lam N ^ b' ≤ (a + a') * lam N ^ max b b' :=
    (Nat.mul_le_mul_left _ h2).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have p1 := (ha N).trans (Nat.pow_le_pow_right (by omega : 0 < N + 2) e1)
  have p2 := (hb N).trans (Nat.pow_le_pow_right (by omega : 0 < N + 2) e2)
  have e3 : (a + a' + 1) * lam N ^ max b b' = (a + a') * lam N ^ max b b' + lam N ^ max b b' := by
    ring
  have p3 : 2 * (N + 2) ^ ((a + a') * lam N ^ max b b')
      ≤ (N + 2) ^ ((a + a' + 1) * lam N ^ max b b') := by
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_74
    rw [e3, pow_add, Nat.mul_comm]
    apply Nat.mul_le_mul_left
    exact (by omega : 2 ≤ N + 2).trans (Nat.le_self_pow (by omega) _)
  show f N + g N ≤ _
  omega

private theorem wm__gh_jkivilin_cd1b96a8_74 : True := trivial

theorem QP.pow {f : ℕ → ℕ} (hf : QP f) (e : ℕ) : QP (fun N => f N ^ e) := by
  obtain ⟨a, b, ha⟩ := hf
  refine ⟨a * e, b, fun N => ?_⟩
  calc f N ^ e ≤ ((N + 2) ^ (a * lam N ^ b)) ^ e := Nat.pow_le_pow_left (ha N) _
    _ = (N + 2) ^ (a * e * lam N ^ b) := by rw [← pow_mul]; congr 1; ring

/-- A power of two with a polylogarithmic exponent. -/
theorem QP.two_pow {g : ℕ → ℕ} (hg : PL g) : QP (fun N => 2 ^ g N) := by
  obtain ⟨a, b, ha⟩ := hg
  exact ⟨a, b, fun N => (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (ha N))⟩

/-- A polynomially bounded base with a polylogarithmic exponent. -/
theorem QP.pp_pow {f g : ℕ → ℕ} (hf : PP f) (hg : PL g) : QP (fun N => f N ^ g N) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨a, b, ha⟩ := hg
  refine ⟨c * a, b, fun N => ?_⟩
  calc f N ^ g N ≤ ((N + 2) ^ c) ^ g N := Nat.pow_le_pow_left (hc N) _
    _ = (N + 2) ^ (c * g N) := (pow_mul _ _ _).symm
    _ ≤ (N + 2) ^ (c * a * lam N ^ b) := by
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (ha N)

theorem PP.of_PL {g : ℕ → ℕ} (hg : PL g) : PP g := by
  obtain ⟨a, b, ha⟩ := hg
  refine ⟨a + b, fun N => (ha N).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (lam_le N) _)

theorem QP.of_PL {g : ℕ → ℕ} (hg : PL g) : QP g := QP.of_PP (PP.of_PL hg)

/-! ## The bound functions are of these classes -/

theorem PL.pow {f : ℕ → ℕ} (hf : PL f) (e : ℕ) : PL (fun N => f N ^ e) := by
  obtain ⟨a, b, ha⟩ := hf
  refine ⟨a ^ e, b * e, fun N => ?_⟩
  calc f N ^ e ≤ (a * lam N ^ b) ^ e := Nat.pow_le_pow_left (ha N) _
    _ = a ^ e * lam N ^ (b * e) := by rw [Nat.mul_pow, ← pow_mul]

theorem PL_Xs {K X : ℕ → ℕ} (hK : PL K) (hX : PL X) : ∀ j : ℕ,
    PL (fun N => SP84.Xs (K N) (X N) j) := by
  intro j
  induction j with
  | zero => exact hX
  | succ j ih =>
    have e : (fun N => SP84.Xs (K N) (X N) (j + 1))
        = (fun N => SP84.Xs (K N) (X N) j
          + SP84.Xs (K N) (X N) j * (4 * (SP84.Xs (K N) (X N) j + 2) ^ 2) * K N) := by
      funext N
      unfold SP84.Xs
      rw [Function.iterate_succ_apply']
      rfl
    rw [e]
    exact ih.add ((ih.mul ((PL.const 4).mul ((ih.add (PL.const 2)).pow 2))).mul hK)

theorem PP_Bc (c : ℕ) : PP (Bc c) := (PP.id.pow c).add (PP.const c)

theorem PP_XLb (m c : ℕ) : PP (XLb m c) := by
  have hB := PP_Bc c
  have hG : PP (G1 m c) :=
    (PP.const _).add ((hB.mul (((PP.const 2).mul (PP.id.add hB)).add (PP.const 4))).add (PP.const 1))
  exact ((((PP.const 2).mul PP.id).add (PP.const 3)).add
    ((hB.mul (hG.add (PP.const 1))).add (PP.const 1))).add
    (((PP.const 2).mul (PP.id.add hB)).add (PP.const 3))

theorem PL_Lb (c kE : ℕ) : PL (Lb c kE) := by
  have hB := PP_Bc c
  have hA : PP (ArgB c kE) :=
    ((PP.id.add (PP.const 1)).add
      (((((PP.const 2).mul (PP.id.add (PP.const 2))).pow kE).mul
        (((hB.mul hB).add hB).add (PP.const 1))).add (PP.const 3))).add (PP.const 2)
  exact PL.clog hA

theorem PL_EPb (m d c kE : ℕ) : PL (EPb m d c kE) := by
  have hL := PL_Lb c kE
  have hL2 : PL (fun N => Lb c kE N + 2) := hL.add (PL.const 2)
  have hr : PL (fun N => 6 * (Lb c kE N + 2)) := (PL.const 6).mul hL2
  have hK : PL (fun N => KcL m (Lb c kE N)) :=
    ((((PL.const m).add (hL2.mul hr)).add (PL.const 1)).mul
      ((hL.mul (PL.const (m * m))).add (PL.const 5))).add
      ((((PL.const (m * (m * m))).add (hL2.mul hr)).add (PL.const _)).add (PL.const 1))
  have hX : PL (fun N => X0L (Lb c kE N)) :=
    (((hL.mul (hL.add (PL.const 1))).mul hr).mul hL2).add (PL.const 1)
  have hXs := PL_Xs hK hX (SP84.RP m d)
  have hP : PL (fun N => SP84.Kpos (Lb c kE N) (6 * (Lb c kE N + 2))) :=
    ((hL2.mul hr).mul (hL.add (PL.const 1))).mul hL
  exact hP.add (((PL.const _).mul (((PL.const 2).mul hXs).add (PL.const 4))).add (PL.const 2))

theorem QP.const (k : ℕ) : QP (fun _ => k) := QP.of_PP (PP.const k)

theorem QP.id : QP (fun N => N) := QP.of_PP PP.id

theorem QP_FQ (m d c kE : ℕ) (K : Cst) : QP (FQ m d c kE K) := by
  have hE := PL_EPb m d c kE
  have hEq : QP (EPb m d c kE) := QP.of_PL hE
  have hML : QP (MLb m d c kE) :=
    (((((QP.const 2).mul (QP.two_pow hE)).add ((QP.const 6).mul QP.id)).add
      (QP.of_PP (PP_XLb m c))).add hEq).add (QP.const 10)
  have hML1 : QP (fun N => MLb m d c kE N + 1) := hML.add (QP.const 1)
  have h2ML : QP (fun N => 2 * MLb m d c kE N) := (QP.const 2).mul hML
  have h2ML2 : QP (fun N => 2 * MLb m d c kE N + 2) := h2ML.add (QP.const 2)
  have hp : ∀ C D : ℕ, QP (fun N => C * (MLb m d c kE N + 1) ^ D) :=
    fun C D => (QP.const C).mul (hML1.pow D)
  have hNE : QP (fun N => (N + 2) ^ EPb m d c kE N) :=
    QP.pp_pow (PP.id.add (PP.const 2)) hE
  exact ((((((((((hp K.C0 K.D0).add h2ML2).add
    ((((((QP.id.mul (((hp K.CH K.DH).add h2ML).add (QP.const 3))).add QP.id).add h2ML).add
      h2ML).add (QP.const 6)))).add h2ML2).add (hp K.CD K.DD)).add h2ML2).add
    (((((hEq.mul (((hp K.CE K.DE).add h2ML).add (QP.const 3))).add hEq).add h2ML).add
      h2ML).add (QP.const 6))).add h2ML2).add (hp K.CR0 K.DR0)).add
    (((QP.const 2).mul (hp K.CL K.DL)).add (QP.const 2))).add
    (((QP.const K.kB).mul ((((QP.id.add (QP.const 3)).add (hp K.CL K.DL))).pow K.eB)).mul
      ((QP.const 1).add hNE))

/-! ## The final inequality, from the record's numeric lemma -/

/-- The record's statement `83479e0ef746`, as a hypothesis. -/
def NumH : Prop :=
  ∀ (c d : ℕ), ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    (n + 1) ^ c * (n + 2) ^ ((Nat.clog 2 (n + 2) + 1) ^ d) ≤ 2 ^ (Nat.sqrt n)

theorem polylog_le (a b N : ℕ) : a * lam N ^ b ≤ (lam N + 1) ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (by have := lam_pos N; omega) _)) (Nat.pow_le_pow_left (Nat.le_succ _) _)

/-- A polylogarithmic function is eventually at most `N`. -/
theorem PL.eventually_le (hnum : NumH) {g : ℕ → ℕ} (hg : PL g) : ∃ N0, ∀ N, N0 ≤ N → g N ≤ N := by
  obtain ⟨a, b, ha⟩ := hg
  obtain ⟨N0, h0⟩ := hnum 0 (a + b)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := h0 N hN
  rw [pow_zero, Nat.one_mul] at h1
  have h2 : 2 ^ ((lam N + 1) ^ (a + b)) ≤ 2 ^ Nat.sqrt N :=
    (Nat.pow_le_pow_left (by omega) _).trans h1
  have h3 : (lam N + 1) ^ (a + b) ≤ Nat.sqrt N :=
    (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  exact (ha N).trans ((polylog_le a b N).trans (h3.trans (Nat.sqrt_le_self N)))

/-- A quasi-polynomial function times a polynomial is eventually below `2^N`. -/
theorem QP.eventually (hnum : NumH) {f : ℕ → ℕ} (hf : QP f) (k : ℕ) :
    ∃ N0, ∀ N, N0 ≤ N → f N * (2 * (N + 1) ^ k) ≤ 2 ^ N := by
  obtain ⟨a, b, ha⟩ := hf
  obtain ⟨N0, h0⟩ := hnum (k + 1) (a + b)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have h1 := h0 N (by omega)
  have h2 : f N ≤ (N + 2) ^ ((lam N + 1) ^ (a + b)) :=
    (ha N).trans (Nat.pow_le_pow_right (by omega) (polylog_le a b N))
  have h3 : 2 * (N + 1) ^ k ≤ (N + 1) ^ (k + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  calc f N * (2 * (N + 1) ^ k) ≤ (N + 2) ^ ((lam N + 1) ^ (a + b)) * (N + 1) ^ (k + 1) :=
        Nat.mul_le_mul h2 h3
    _ = (N + 1) ^ (k + 1) * (N + 2) ^ ((Nat.clog 2 (N + 2) + 1) ^ (a + b)) := Nat.mul_comm _ _
    _ ≤ 2 ^ Nat.sqrt N := h1
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (Nat.sqrt_le_self N)

/-- The table part is eventually below `2^N`, for `kE ≥ k + eB + 2`. -/
theorem table_eventually (hnum : NumH) (k kE kB eB : ℕ) (hkE : k + eB + 2 ≤ kE) {Eb : ℕ → ℕ}
    (hE : PL Eb) :
    ∃ N0, ∀ N, N0 ≤ N →
      2 ^ (N + 1 - SP84.lamP kE N) * (kB * (N + Eb N + 3) ^ eB) * (2 * (N + 1) ^ k) ≤ 2 ^ N := by
  obtain ⟨N1, h1⟩ := hE.eventually_le hnum
  obtain ⟨N2, h2⟩ := (((PL.const kE).mul PL.lamI).eventually_le hnum)
  refine ⟨N1 + N2 + 4 * kB * 2 ^ eB, fun N hN => ?_⟩
  have hEb := h1 N (by omega)
  have hl : kE * lam N ≤ N := h2 N (by omega)
  have hlam : SP84.lamP kE N = kE * lam N := by
    unfold SP84.lamP
    exact min_eq_left hl
  have h2l : (N + 2) ^ kE ≤ 2 ^ (kE * lam N) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow_lam N) _
  have hT : kB * (N + Eb N + 3) ^ eB * (4 * (N + 1) ^ k) ≤ (N + 2) ^ kE := by
    have a1 : (N + Eb N + 3) ^ eB ≤ (2 * (N + 2)) ^ eB := Nat.pow_le_pow_left (by omega) _
    have a2 : (N + 1) ^ k ≤ (N + 2) ^ k := Nat.pow_le_pow_left (by omega) _
    have a3 : 4 * kB * 2 ^ eB ≤ (N + 2) ^ 2 := by
      have : N + 2 ≤ (N + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    calc kB * (N + Eb N + 3) ^ eB * (4 * (N + 1) ^ k)
        ≤ kB * (2 * (N + 2)) ^ eB * (4 * (N + 2) ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
      _ = (4 * kB * 2 ^ eB) * (N + 2) ^ (eB + k) := by rw [Nat.mul_pow, pow_add]; ring
      _ ≤ (N + 2) ^ 2 * (N + 2) ^ (eB + k) := Nat.mul_le_mul_right _ a3
      _ = (N + 2) ^ (k + eB + 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ (N + 2) ^ kE := Nat.pow_le_pow_right (by omega) hkE
  rw [hlam]
  have hsplit : 2 ^ (N + 1 - kE * lam N) * 2 ^ (kE * lam N) = 2 ^ (N + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hmain : 2 ^ (N + 1 - kE * lam N) * (kB * (N + Eb N + 3) ^ eB * (4 * (N + 1) ^ k))
      ≤ 2 ^ (N + 1) := by
    rw [← hsplit]
    exact Nat.mul_le_mul_left _ (hT.trans h2l)
  have e1 : 2 ^ (N + 1 - kE * lam N) * (kB * (N + Eb N + 3) ^ eB * (4 * (N + 1) ^ k))
      = 2 * (2 ^ (N + 1 - kE * lam N) * (kB * (N + Eb N + 3) ^ eB) * (2 * (N + 1) ^ k)) := by ring
  have e2 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ, Nat.mul_comm]
  omega

/-- The two parts together are eventually below `2^N / (N + 1)^k`. -/
theorem final_num (hnum : NumH) (k kE kB eB : ℕ) (hkE : k + eB + 2 ≤ kE) {fQ Eb : ℕ → ℕ}
    (hQ : QP fQ) (hE : PL Eb) :
    ∃ N0, ∀ N, N0 ≤ N →
      fQ N + 2 ^ (N + 1 - SP84.lamP kE N) * (kB * (N + Eb N + 3) ^ eB) ≤ 2 ^ N / (N + 1) ^ k := by
  obtain ⟨N1, h1⟩ := hQ.eventually hnum k
  obtain ⟨N2, h2⟩ := table_eventually hnum k kE kB eB hkE hE
  refine ⟨N1 + N2, fun N hN => ?_⟩
  have a1 := h1 N (by omega)
  have a2 := h2 N (by omega)
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < N + 1))]
  have e : (fQ N + 2 ^ (N + 1 - SP84.lamP kE N) * (kB * (N + Eb N + 3) ^ eB)) * (2 * (N + 1) ^ k)
      = fQ N * (2 * (N + 1) ^ k)
        + 2 ^ (N + 1 - SP84.lamP kE N) * (kB * (N + Eb N + 3) ^ eB) * (2 * (N + 1) ^ k) := by ring
  have e2 : (fQ N + 2 ^ (N + 1 - SP84.lamP kE N) * (kB * (N + Eb N + 3) ^ eB)) * (2 * (N + 1) ^ k)
      = 2 * ((fQ N + 2 ^ (N + 1 - SP84.lamP kE N) * (kB * (N + Eb N + 3) ^ eB)) * (N + 1) ^ k) := by
    ring
  have hsum : (fQ N + 2 ^ (N + 1 - SP84.lamP kE N) * (kB * (N + Eb N + 3) ^ eB))
      * (2 * (N + 1) ^ k) ≤ 2 ^ N + 2 ^ N := by
    rw [e]
    exact Nat.add_le_add a1 a2
  rw [e2] at hsum
  omega

end SP84.Time

namespace SP84.Main

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library PEqualNP.CircuitLowerBounds
open SP84.Calc SP84.Dec SP84.Prm SP84.Front SP84.Chain SP84.Time

open Classical in
/-- Unsatisfiability of circuits with AND, OR, NOT and MOD `m` gates of bounded depth, on the
promise of the task, is decided within `2^N / (N+1)^k + (N+1)^K + K` steps. -/
theorem acc0_sat (HY : YatesH) (ZH : SP84.Fin.ZetaH) (hnum : NumH) :
    ∀ (m d c k : ℕ), 1 ≤ m → ∃ K : ℕ,
      DecidableWithin (fun p : SP84.Front.Q m c d => encIn p.1)
        {p | ∀ i : List Bool, i.length = p.1.1 → p.1.2.eval i = false}
        (fun p => 2 ^ p.1.1 / (p.1.1 + 1) ^ k + (p.1.1 + 1) ^ K + K) := by
  intro m d c k hm
  obtain ⟨pR, pC, pP, Gc, DY, g1, g2, g3, hback⟩ :=
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_75
    back_chain (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2) (SP84.RP m d) HY
  obtain ⟨kB, eB, hBd⟩ := Tback_bd (SP84.qsL m).length (SP84.qAt m) (SP84.eAt m) (d + 2)
    (SP84.RP m d) pR pC pP Gc DY g1 g2 g3
  obtain ⟨p0, pH, pD, pE, pR0, hw⟩ :=
    SP84.Front.whole m c d (k + eB + 2) ZH hm pR pC pP Gc DY hback
  obtain ⟨g, hg, eg⟩ := wStartR m c d (k + eB + 2) hm
  obtain ⟨pl, hpl⟩ := Machines.output_length_poly g hg
  obtain ⟨C0, D0, h0⟩ := poly_bound p0
  obtain ⟨CH, DH, hH⟩ := poly_bound pH
  obtain ⟨CD, DD, hD⟩ := poly_bound pD
  obtain ⟨CE, DE, hE⟩ := poly_bound pE
  obtain ⟨CR0, DR0, hR0⟩ := poly_bound pR0
  obtain ⟨CL, DL, hL⟩ := poly_bound pl
  obtain ⟨K, hK⟩ : ∃ K : Cst, K = ⟨C0, D0, CH, DH, CD, DD, CE, DE, CR0, DR0, CL, DL, kB, eB⟩ :=
    ⟨_, rfl⟩
  have hT := fun q : SP84.Front.Q m c d =>
    Tw_le m c d (k + eB + 2) p0 pH pD pE pR0 pR pC pP pl Gc DY K
      (by rw [hK]; exact h0) (by rw [hK]; exact hH) (by rw [hK]; exact hD) (by rw [hK]; exact hE)
      (by rw [hK]; exact hR0) (by rw [hK]; exact hL) (by rw [hK]; exact hBd)
      (fun q => by
        have := hpl (encD (un (2 ^ SP84.Front.EP m d (k + eB + 2) q.1), pairB (un q.1.1) (encIn q.1)))
        rw [eg q] at this
        exact this) q
  obtain ⟨N0, hN0⟩ := final_num hnum k (k + eB + 2) K.kB K.eB (by rw [hK])
    (QP_FQ m d c (k + eB + 2) K) (PL_EPb m d c (k + eB + 2))
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = ∑ N ∈ Finset.range N0,
      (FQ m d c (k + eB + 2) K N
        + 2 ^ (N + 1 - SP84.lamP (k + eB + 2) N) * FT m d c (k + eB + 2) K N) := ⟨_, rfl⟩
  refine ⟨K0, (SP84.Glue.dec_iff _ _ _).mpr
    ⟨fun q => decide (∀ z : List Bool, z.length = q.1.1 → q.1.2.eval z = false),
      fun q => by simp, SP84.Glue.within_mono _ _ _ _ _ hw (fun q => ?_)⟩⟩
  refine (hT q).trans ?_
  by_cases hN : N0 ≤ q.1.1
  · have := hN0 q.1.1 hN
    exact (this.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · have hmem : q.1.1 ∈ Finset.range N0 := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun N => FQ m d c (k + eB + 2) K N
      + 2 ^ (N + 1 - SP84.lamP (k + eB + 2) N) * FT m d c (k + eB + 2) K N)
      (fun i _ => Nat.zero_le _) hmem
    rw [← hK0] at this
    exact this.trans (Nat.le_add_left _ _)

/-- The record's Yates machine gives `YatesH`. -/
theorem bridgeY (h : let addBits : List Bool → List Bool → List Bool := fun xs ys => ((xs.zip ys).foldl (fun (st : List Bool × Bool) p => (st.1 ++ [(p.1 != p.2) != st.2], (p.1 && p.2) || (st.2 && (p.1 != p.2)))) ([], false)).1; let encBit : Bool → List Bool := fun b => [true, b]; let encWord : List Bool → List Bool := fun bs => bs.flatMap encBit ++ [false, false]; let encWords : List (List Bool) → List Bool := fun xs => xs.flatMap encWord; let pairAddBits : List (List Bool) → List (List Bool) := fun xs => (List.range (xs.length / 2)).flatMap (fun q => [xs.getD (2 * q) [], addBits (xs.getD (2 * q) []) (xs.getD (2 * q + 1) [])]); let unshuffleBits : List (List Bool) → List (List Bool) := fun xs => (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q) []) ++ (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q + 1) []); let stepBits : List (List Bool) → List (List Bool) := fun xs => unshuffleBits (pairAddBits xs); ∃ (M : Turing.TM2ComputableAux Bool Bool) (D : ℕ), ∀ (m B : ℕ) (xs : List (List Bool)), 1 ≤ m → 1 ≤ B → xs.length = 2 ^ m → (∀ w ∈ xs, w.length = B) → Nonempty (Turing.TM2OutputsInTime M.tm ((encWord (List.replicate m true) ++ encWords xs).map M.inputAlphabet.invFun) (some ((encWords (Nat.iterate stepBits m xs)).map M.outputAlphabet.invFun)) (D * (m + 1) * ((encWords xs).length + 1)))) : YatesH := h

/-- The record's integer rounds give `ZetaH`. -/
theorem bridgeZ (h : let pairAdd : List ℤ → List ℤ := fun xs => (List.range (xs.length / 2)).flatMap (fun q => [xs.getD (2 * q) 0, xs.getD (2 * q) 0 + xs.getD (2 * q + 1) 0]); let unshuffle : List ℤ → List ℤ := fun xs => (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q) 0) ++ (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q + 1) 0); let step : List ℤ → List ℤ := fun xs => unshuffle (pairAdd xs); ∀ (m : ℕ) (f : List ℤ), f.length = 2 ^ m → (Nat.iterate step m f).length = 2 ^ m ∧ ∀ i < 2 ^ m, (Nat.iterate step m f).getD i 0 = ∑ j ∈ (Finset.range (2 ^ m)).filter (fun j => j &&& i = j), f.getD j 0) : SP84.Fin.ZetaH := h

/-- The statement of the task, from the three statements of the record. -/
theorem statement (hY : let addBits : List Bool → List Bool → List Bool := fun xs ys => ((xs.zip ys).foldl (fun (st : List Bool × Bool) p => (st.1 ++ [(p.1 != p.2) != st.2], (p.1 && p.2) || (st.2 && (p.1 != p.2)))) ([], false)).1; let encBit : Bool → List Bool := fun b => [true, b]; let encWord : List Bool → List Bool := fun bs => bs.flatMap encBit ++ [false, false]; let encWords : List (List Bool) → List Bool := fun xs => xs.flatMap encWord; let pairAddBits : List (List Bool) → List (List Bool) := fun xs => (List.range (xs.length / 2)).flatMap (fun q => [xs.getD (2 * q) [], addBits (xs.getD (2 * q) []) (xs.getD (2 * q + 1) [])]); let unshuffleBits : List (List Bool) → List (List Bool) := fun xs => (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q) []) ++ (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q + 1) []); let stepBits : List (List Bool) → List (List Bool) := fun xs => unshuffleBits (pairAddBits xs); ∃ (M : Turing.TM2ComputableAux Bool Bool) (D : ℕ), ∀ (m B : ℕ) (xs : List (List Bool)), 1 ≤ m → 1 ≤ B → xs.length = 2 ^ m → (∀ w ∈ xs, w.length = B) → Nonempty (Turing.TM2OutputsInTime M.tm ((encWord (List.replicate m true) ++ encWords xs).map M.inputAlphabet.invFun) (some ((encWords (Nat.iterate stepBits m xs)).map M.outputAlphabet.invFun)) (D * (m + 1) * ((encWords xs).length + 1)))) (hZ : let pairAdd : List ℤ → List ℤ := fun xs => (List.range (xs.length / 2)).flatMap (fun q => [xs.getD (2 * q) 0, xs.getD (2 * q) 0 + xs.getD (2 * q + 1) 0]); let unshuffle : List ℤ → List ℤ := fun xs => (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q) 0) ++ (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q + 1) 0); let step : List ℤ → List ℤ := fun xs => unshuffle (pairAdd xs); ∀ (m : ℕ) (f : List ℤ), f.length = 2 ^ m → (Nat.iterate step m f).length = 2 ^ m ∧ ∀ i < 2 ^ m, (Nat.iterate step m f).getD i 0 = ∑ j ∈ (Finset.range (2 ^ m)).filter (fun j => j &&& i = j), f.getD j 0) (hN : ∀ (c d : ℕ), ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → (n + 1) ^ c * (n + 2) ^ ((Nat.clog 2 (n + 2) + 1) ^ d) ≤ 2 ^ (Nat.sqrt n)) :
    ∀ (m d c k : ℕ), 1 ≤ m → ∃ K : ℕ, DecidableWithin (fun p : {q : ℕ × Circuit // (∀ g ∈ q.2.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧ g.inputs.length ≤ q.1 ^ c + c ∧ ∀ u ∈ g.inputs, u < q.1 + q.2.size) ∧ q.2.output < q.1 + q.2.size ∧ q.2.size ≤ q.1 ^ c + c ∧ q.2.depth q.1 ≤ d} => encodeNat p.1.1 ++ encodeList (fun g => encodeNat (match g.op with | GateOp.and => 0 | GateOp.or => 1 | GateOp.not => 2 | GateOp.maj => 3 | GateOp.mod q => q + 4) ++ encodeList encodeNat g.inputs) p.1.2.gates ++ encodeNat p.1.2.output) {p | ∀ i : List Bool, i.length = p.1.1 → p.1.2.eval i = false} (fun p => 2 ^ p.1.1 / (p.1.1 + 1) ^ k + (p.1.1 + 1) ^ K + K) := by
  intro m d c k hm
  obtain ⟨K, hK⟩ := acc0_sat (bridgeY hY) (bridgeZ hZ) hN m d c k hm
  refine ⟨K, ?_⟩
  have e : (fun p : SP84.Front.Q m c d => encIn p.1)
      = (fun p : SP84.Front.Q m c d => encodeNat p.1.1 ++ encodeList (fun g => encodeNat (match g.op with | GateOp.and => 0 | GateOp.or => 1 | GateOp.not => 2 | GateOp.maj => 3 | GateOp.mod q => q + 4) ++ encodeList encodeNat g.inputs) p.1.2.gates ++ encodeNat p.1.2.output) := by
    funext p
    unfold encIn
    congr 3
  rw [e] at hK
  exact hK

end SP84.Main

/-!
# Side project 84: the integer rounds give the subset sums (`ZetaH`)
-/

namespace SP84.Zeta

/-- The sum over the submasks of `hi` below `2^k`, split at the highest bit. -/
def Z : ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, _, F => F 0
  | k + 1, hi, F => Z k (hi % 2 ^ k) F
      + if hi / 2 ^ k = 1 then Z k (hi % 2 ^ k) (fun j => F (2 ^ k + j)) else 0

private theorem wm__gh_jkivilin_cd1b96a8_75 : True := trivial

theorem sub_low (k j hi : ℕ) (hj : j < 2 ^ k) : j &&& hi = j ↔ j &&& (hi % 2 ^ k) = j := by
  have hm : (j &&& hi) % 2 ^ k = j &&& (hi % 2 ^ k) := by
    rw [Nat.and_mod_two_pow, Nat.mod_eq_of_lt hj]
  have hlt : j &&& hi < 2 ^ k := lt_of_le_of_lt Nat.and_le_left hj
  rw [Nat.mod_eq_of_lt hlt] at hm
  rw [hm]

theorem sub_high (k j hi : ℕ) (hj : j < 2 ^ k) (hhi : hi < 2 ^ k * 2) :
    (2 ^ k + j) &&& hi = 2 ^ k + j ↔ hi / 2 ^ k = 1 ∧ j &&& (hi % 2 ^ k) = j := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq : (2 ^ k + j) / 2 ^ k = 1 := by
    rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hj]
  have hr : (2 ^ k + j) % 2 ^ k = j := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  have hd : ((2 ^ k + j) &&& hi) / 2 ^ k = 1 &&& (hi / 2 ^ k) := by
    rw [Nat.and_div_two_pow, hq]
  have hmod : ((2 ^ k + j) &&& hi) % 2 ^ k = j &&& (hi % 2 ^ k) := by
    rw [Nat.and_mod_two_pow, hr]
  have hb : hi / 2 ^ k < 2 := Nat.div_lt_of_lt_mul hhi
  rw [Nat.one_and_eq_mod_two] at hd
  constructor
  · intro h
    have a1 : hi / 2 ^ k % 2 = 1 := by rw [← hd, h, hq]
    have a2 : j &&& (hi % 2 ^ k) = j := by rw [← hmod, h, hr]
    rw [Nat.mod_eq_of_lt hb] at a1
    exact ⟨a1, a2⟩
  · rintro ⟨h1, h2⟩
    have a1 : ((2 ^ k + j) &&& hi) / 2 ^ k = 1 := by rw [hd, h1]
    have a2 : ((2 ^ k + j) &&& hi) % 2 ^ k = j := by rw [hmod, h2]
    have := Nat.div_add_mod ((2 ^ k + j) &&& hi) (2 ^ k)
    rw [a1, a2, Nat.mul_one] at this
    exact this.symm

theorem Z_spec : ∀ (k hi : ℕ) (F : ℕ → ℤ), hi < 2 ^ k →
    Z k hi F = ∑ j ∈ (Finset.range (2 ^ k)).filter (fun j => j &&& hi = j), F j
  | 0, hi, F, h => by
    have h0 : hi = 0 := by simpa using h
    subst h0
    simp [Z, Finset.sum_filter]
  | k + 1, hi, F, h => by
    have hhi : hi < 2 ^ k * 2 := by rw [pow_succ] at h; exact h
    have hml : hi % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    rw [Z, Z_spec k _ F hml, Z_spec k _ _ hml,
      show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; ring]
    simp only [Finset.sum_filter]
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [sub_low k x hi (Finset.mem_range.mp hx)]
    · by_cases hb : hi / 2 ^ k = 1
      · simp only [hb, ite_true]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        simp only [sub_high k x hi (Finset.mem_range.mp hx) hhi, hb, true_and]
      · simp only [hb, ite_false]
        refine (Finset.sum_eq_zero (fun x hx => ?_)).symm
        simp only [sub_high k x hi (Finset.mem_range.mp hx) hhi, hb, false_and, ite_false]

theorem zStep_len (g : List ℤ) (n : ℕ) (h : g.length = 2 * n) :
    (SP84.zStep g).length = 2 * n := by
  unfold SP84.zStep
  rw [SP84.gStep_length, h]
  omega

theorem zStep_get (g : List ℤ) (n : ℕ) (h : g.length = 2 * n) (i : ℕ) :
    (i < n → (SP84.zStep g).getD i 0 = g.getD (2 * i) 0) ∧
      (n ≤ i → i < 2 * n → (SP84.zStep g).getD i 0
        = g.getD (2 * (i - n)) 0 + g.getD (2 * (i - n) + 1) 0) := by
  have hn : g.length / 2 = n := by omega
  have := SP84.gStep_get (0 : ℤ) (· + ·) g i
  rw [hn] at this
  exact ⟨this.1, fun h1 h2 => this.2 h1 (by omega)⟩

/-- After `k` rounds the top `k` index bits are summed over, the rest are shifted down. -/
theorem inv : ∀ (k r : ℕ) (f : List ℤ), f.length = 2 ^ k * 2 ^ r →
    (SP84.zStep^[k] f).length = 2 ^ k * 2 ^ r ∧
      ∀ hi lo, hi < 2 ^ k → lo < 2 ^ r →
        (SP84.zStep^[k] f).getD (hi * 2 ^ r + lo) 0
          = Z k hi (fun j => f.getD (lo * 2 ^ k + j) 0)
  | 0, r, f, hf => by
    refine ⟨hf, fun hi lo hhi hlo => ?_⟩
    have h0 : hi = 0 := by simpa using hhi
    subst h0
    simp [Z]
  | k + 1, r, f, hf => by
    have hf' : f.length = 2 ^ k * 2 ^ (r + 1) := by rw [hf, pow_succ, pow_succ]; ring
    obtain ⟨hl, hg⟩ := inv k (r + 1) f hf'
    rw [Function.iterate_succ_apply']
    generalize SP84.zStep^[k] f = g at hl hg
    have hl2 : g.length = 2 * (2 ^ k * 2 ^ r) := by rw [hl, pow_succ]; ring
    refine ⟨by rw [zStep_len g _ hl2, pow_succ]; ring, fun hi lo hhi hlo => ?_⟩
    have hhi' : hi < 2 ^ k * 2 := by rw [pow_succ] at hhi; exact hhi
    have hsplit := Nat.div_add_mod hi (2 ^ k)
    have hmlt : hi % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hb : hi / 2 ^ k < 2 := Nat.div_lt_of_lt_mul hhi'
    have e2 : ∀ j, 2 * lo * 2 ^ k + j = lo * 2 ^ (k + 1) + j := fun j => by rw [pow_succ]; ring
    have e3 : ∀ j, (2 * lo + 1) * 2 ^ k + j = lo * 2 ^ (k + 1) + (2 ^ k + j) := fun j => by
      rw [pow_succ]; ring
    have hlo0 : 2 * lo < 2 ^ (r + 1) := by rw [pow_succ]; omega
    have hlo1 : 2 * lo + 1 < 2 ^ (r + 1) := by rw [pow_succ]; omega
    rw [Z]
    generalize hi % 2 ^ k = h' at hsplit hmlt ⊢
    generalize hi / 2 ^ k = b at hsplit hb ⊢
    have hq : h' * 2 ^ r + lo < 2 ^ k * 2 ^ r := by
      have h1 : (h' + 1) * 2 ^ r ≤ 2 ^ k * 2 ^ r := Nat.mul_le_mul_right _ hmlt
      have h2 : (h' + 1) * 2 ^ r = h' * 2 ^ r + 2 ^ r := by ring
      omega
    have e1 : 2 * (h' * 2 ^ r + lo) = h' * 2 ^ (r + 1) + 2 * lo := by rw [pow_succ]; ring
    have e1' : 2 * (h' * 2 ^ r + lo) + 1 = h' * 2 ^ (r + 1) + (2 * lo + 1) := by
      rw [pow_succ]; ring
    interval_cases b
    · have hi_eq : hi = h' := by omega
      subst hi_eq
      rw [(zStep_get g _ hl2 _).1 hq, e1, hg hi (2 * lo) hmlt hlo0]
      simp only [e2]
      simp
    · have hi_eq : hi = 2 ^ k + h' := by omega
      subst hi_eq
      have e0 : (2 ^ k + h') * 2 ^ r + lo = 2 ^ k * 2 ^ r + (h' * 2 ^ r + lo) := by ring
      rw [e0, (zStep_get g _ hl2 _).2 (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left,
        e1', e1, hg h' (2 * lo) hmlt hlo0, hg h' (2 * lo + 1) hmlt hlo1]
      simp only [e2, e3]
      simp

/-- The record's statement `69ce6c98ef77`. -/
theorem zetaH : SP84.Fin.ZetaH := by
  intro m f hf
  obtain ⟨h1, h2⟩ := inv m 0 f (by simpa using hf)
  refine ⟨by simpa using h1, fun i hi => ?_⟩
  have := h2 i 0 hi (by norm_num)
  simp only [pow_zero, mul_one, add_zero, zero_mul, zero_add] at this
  rw [this, Z_spec m i _ hi]

end SP84.Zeta

/-!
# Side project 84: the machine of the Yates rounds (`YatesH`)

Seven stacks of bits: the input `I`, the counter `Cn`, two temporary stacks `T`, `T2`, the
stream of even entries `E`, the stream of sums `S`, the output `O`. The state holds one symbol
in transit and the carry.

1. `c0`, `c0b`, `c0c`: read the frame of the unary number of rounds onto `Cn`.
2. `p0`: pop `Cn`. Empty: go to `f0`. Otherwise one round:
   `r0`, `r0b`, `r0c` copy the first word of a pair to `E` and (bits only) to `T`;
   `v0` turns `T` over onto `T2`; `s0`, `s0b`, `s0c` add the second word to it and write the
   sum to `S`. At the end of the input, `m0` and `m1` move `S`, then `E`, back to `I`.
3. `f0`, `f1`: move `I` to `O` through `T` and halt.
-/

namespace SP84.YM

open Turing PEqualNP.Library.Machines SP84.BM

inductive YK
  | I | Cn | T | T2 | E | S | O
  deriving DecidableEq

instance : Fintype YK :=
  Fintype.ofList [YK.I, YK.Cn, YK.T, YK.T2, YK.E, YK.S, YK.O] (fun x => by cases x <;> simp)

inductive YL
  | c0 | c0b | c0c | p0 | r0 | r0b | r0c | v0 | s0 | s0b | s0c | m0 | m1 | f0 | f1
  deriving DecidableEq

instance : Fintype YL :=
  Fintype.ofList [YL.c0, YL.c0b, YL.c0c, YL.p0, YL.r0, YL.r0b, YL.r0c, YL.v0, YL.s0, YL.s0b,
    YL.s0c, YL.m0, YL.m1, YL.f0, YL.f1] (fun x => by cases x <;> simp)

abbrev YΓ : YK → Type := fun _ => Bool

/-- The symbol in transit and the carry. -/
abbrev Yσ : Type := Option Bool × Bool

/-- Move stack `a` onto stack `b`, staying at `l`; when `a` is empty continue with `q`. -/
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_76
def mv (a b : YK) (l : YL) (q : TM2.Stmt YΓ YL Yσ) : TM2.Stmt YΓ YL Yσ :=
  .pop a (fun s o => (o, s.2))
    (.branch (fun s => s.1.isSome)
      (.push b (fun s => s.1.getD false) (.goto fun _ => l)) q)

private theorem wm__gh_jkivilin_cd1b96a8_76 : True := trivial

def yProg : YL → TM2.Stmt YΓ YL Yσ
  | YL.c0 => .pop YK.I (fun s o => (o, s.2))
      (.branch (fun s => s.1.getD false) (.goto fun _ => YL.c0b) (.goto fun _ => YL.c0c))
  | YL.c0b => .pop YK.I (fun s o => (o, s.2))
      (.push YK.Cn (fun _ => true) (.goto fun _ => YL.c0))
  | YL.c0c => .pop YK.I (fun s o => (o, s.2)) (.goto fun _ => YL.p0)
  | YL.p0 => .pop YK.Cn (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome) (.goto fun _ => YL.r0) (.goto fun _ => YL.f0))
  | YL.r0 => .pop YK.I (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.getD false) (.goto fun _ => YL.r0b) (.goto fun _ => YL.r0c))
        (.goto fun _ => YL.m0))
  | YL.r0b => .pop YK.I (fun s o => (o, s.2))
      (.push YK.E (fun _ => true) (.push YK.E (fun s => s.1.getD false)
        (.push YK.T (fun s => s.1.getD false) (.goto fun _ => YL.r0))))
  | YL.r0c => .pop YK.I (fun s o => (o, s.2))
      (.push YK.E (fun _ => false) (.push YK.E (fun _ => false) (.goto fun _ => YL.v0)))
  | YL.v0 => mv YK.T YK.T2 YL.v0 (.goto fun _ => YL.s0)
  | YL.s0 => .pop YK.I (fun s o => (o, s.2))
      (.branch (fun s => s.1.getD false) (.goto fun _ => YL.s0b) (.goto fun _ => YL.s0c))
  | YL.s0b => .pop YK.I (fun s o => (o, s.2))
      (.pop YK.T2 (fun s o =>
          (some ((o.getD false != s.1.getD false) != s.2),
            (o.getD false && s.1.getD false) || (s.2 && (o.getD false != s.1.getD false))))
        (.push YK.S (fun _ => true) (.push YK.S (fun s => s.1.getD false)
          (.goto fun _ => YL.s0))))
  | YL.s0c => .pop YK.I (fun _ o => (o, false))
      (.push YK.S (fun _ => false) (.push YK.S (fun _ => false) (.goto fun _ => YL.r0)))
  | YL.m0 => mv YK.S YK.I YL.m0 (.goto fun _ => YL.m1)
  | YL.m1 => mv YK.E YK.I YL.m1 (.goto fun _ => YL.p0)
  | YL.f0 => mv YK.I YK.T YL.f0 (.goto fun _ => YL.f1)
  | YL.f1 => mv YK.T YK.O YL.f1 (.load (fun _ => (none, false)) .halt)

/-- The machine. -/
def yM : FinTM2 :=
  { K := YK
    k₀ := YK.I
    k₁ := YK.O
    Γ := YΓ
    Λ := YL
    main := YL.c0
    σ := Yσ
    initialState := (none, false)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := yProg }

/-- All stacks. -/
def ystk (i cn t t2 e s o : List Bool) : ∀ k : YK, List (YΓ k)
  | YK.I => i
  | YK.Cn => cn
  | YK.T => t
  | YK.T2 => t2
  | YK.E => e
  | YK.S => s
  | YK.O => o

section stk

variable (i cn t t2 e s o : List Bool)

@[simp] theorem ystk_I : ystk i cn t t2 e s o YK.I = i := rfl
@[simp] theorem ystk_Cn : ystk i cn t t2 e s o YK.Cn = cn := rfl
@[simp] theorem ystk_T : ystk i cn t t2 e s o YK.T = t := rfl
@[simp] theorem ystk_T2 : ystk i cn t t2 e s o YK.T2 = t2 := rfl
@[simp] theorem ystk_E : ystk i cn t t2 e s o YK.E = e := rfl
@[simp] theorem ystk_S : ystk i cn t t2 e s o YK.S = s := rfl
@[simp] theorem ystk_O : ystk i cn t t2 e s o YK.O = o := rfl

@[simp] theorem set_I (x : List Bool) :
    Function.update (ystk i cn t t2 e s o) YK.I x = ystk x cn t t2 e s o := by
  funext j; cases j <;> simp [Function.update, ystk]

@[simp] theorem set_Cn (x : List Bool) :
    Function.update (ystk i cn t t2 e s o) YK.Cn x = ystk i x t t2 e s o := by
  funext j; cases j <;> simp [Function.update, ystk]

@[simp] theorem set_T (x : List Bool) :
    Function.update (ystk i cn t t2 e s o) YK.T x = ystk i cn x t2 e s o := by
  funext j; cases j <;> simp [Function.update, ystk]

@[simp] theorem set_T2 (x : List Bool) :
    Function.update (ystk i cn t t2 e s o) YK.T2 x = ystk i cn t x e s o := by
  funext j; cases j <;> simp [Function.update, ystk]

@[simp] theorem set_E (x : List Bool) :
    Function.update (ystk i cn t t2 e s o) YK.E x = ystk i cn t t2 x s o := by
  funext j; cases j <;> simp [Function.update, ystk]

@[simp] theorem set_S (x : List Bool) :
    Function.update (ystk i cn t t2 e s o) YK.S x = ystk i cn t t2 e x o := by
  funext j; cases j <;> simp [Function.update, ystk]

@[simp] theorem set_O (x : List Bool) :
    Function.update (ystk i cn t t2 e s o) YK.O x = ystk i cn t t2 e s x := by
  funext j; cases j <;> simp [Function.update, ystk]

end stk

abbrev YCfg : Type := TM2.Cfg YΓ YL Yσ

/-- A running configuration. -/
abbrev cf (l : YL) (st : Yσ) (i cn t t2 e s o : List Bool) : Option YCfg :=
  some ⟨some l, st, ystk i cn t t2 e s o⟩

local notation "stp" => flip bind (TM2.step yProg)

theorem it1 {x : YCfg} {y z : Option YCfg} {n : ℕ} (h : TM2.step yProg x = y)
    (h2 : (stp)^[n] y = z) : (stp)^[n + 1] (some x) = z := by
  rw [Function.iterate_succ_apply]
  show (stp)^[n] (TM2.step yProg x) = z
  rw [h]
  exact h2

theorem itT {x y z : Option YCfg} {a b : ℕ} (h₁ : (stp)^[a] x = y) (h₂ : (stp)^[b] y = z) :
    (stp)^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

theorem itC {x z : Option YCfg} {a b : ℕ} (h : (stp)^[a] x = z) (e : a = b) :
    (stp)^[b] x = z := e ▸ h

section steps

variable (b : Option Bool) (c : Bool) (a : Bool) (i cn t t2 e s o : List Bool)

theorem c0_true : TM2.step yProg ⟨some YL.c0, (b, c), ystk (true :: i) cn t t2 e s o⟩
    = cf YL.c0b (some true, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem c0_false : TM2.step yProg ⟨some YL.c0, (b, c), ystk (false :: i) cn t t2 e s o⟩
    = cf YL.c0c (some false, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem c0b_s : TM2.step yProg ⟨some YL.c0b, (b, c), ystk (a :: i) cn t t2 e s o⟩
    = cf YL.c0 (some a, c) i (true :: cn) t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem c0c_s : TM2.step yProg ⟨some YL.c0c, (b, c), ystk (a :: i) cn t t2 e s o⟩
    = cf YL.p0 (some a, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem p0_cons : TM2.step yProg ⟨some YL.p0, (b, c), ystk i (a :: cn) t t2 e s o⟩
    = cf YL.r0 (some a, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem p0_nil : TM2.step yProg ⟨some YL.p0, (b, c), ystk i [] t t2 e s o⟩
    = cf YL.f0 (none, c) i [] t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem r0_true : TM2.step yProg ⟨some YL.r0, (b, c), ystk (true :: i) cn t t2 e s o⟩
    = cf YL.r0b (some true, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem r0_false : TM2.step yProg ⟨some YL.r0, (b, c), ystk (false :: i) cn t t2 e s o⟩
    = cf YL.r0c (some false, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem r0_nil : TM2.step yProg ⟨some YL.r0, (b, c), ystk [] cn t t2 e s o⟩
    = cf YL.m0 (none, c) [] cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem r0b_s : TM2.step yProg ⟨some YL.r0b, (b, c), ystk (a :: i) cn t t2 e s o⟩
    = cf YL.r0 (some a, c) i cn (a :: t) t2 (a :: true :: e) s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem r0c_s : TM2.step yProg ⟨some YL.r0c, (b, c), ystk (a :: i) cn t t2 e s o⟩
    = cf YL.v0 (some a, c) i cn t t2 (false :: false :: e) s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem v0_cons : TM2.step yProg ⟨some YL.v0, (b, c), ystk i cn (a :: t) t2 e s o⟩
    = cf YL.v0 (some a, c) i cn t (a :: t2) e s o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem v0_nil : TM2.step yProg ⟨some YL.v0, (b, c), ystk i cn [] t2 e s o⟩
    = cf YL.s0 (none, c) i cn [] t2 e s o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem s0_true : TM2.step yProg ⟨some YL.s0, (b, c), ystk (true :: i) cn t t2 e s o⟩
    = cf YL.s0b (some true, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem s0_false : TM2.step yProg ⟨some YL.s0, (b, c), ystk (false :: i) cn t t2 e s o⟩
    = cf YL.s0c (some false, c) i cn t t2 e s o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem s0b_s (a' : Bool) :
    TM2.step yProg ⟨some YL.s0b, (b, c), ystk (a' :: i) cn t (a :: t2) e s o⟩
    = cf YL.s0 (some ((a != a') != c), (a && a') || (c && (a != a'))) i cn t t2 e
        (((a != a') != c) :: true :: s) o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem s0c_s : TM2.step yProg ⟨some YL.s0c, (b, c), ystk (a :: i) cn t t2 e s o⟩
    = cf YL.r0 (some a, false) i cn t t2 e (false :: false :: s) o := by
  simp [TM2.step, yProg, TM2.stepAux]

theorem m0_cons : TM2.step yProg ⟨some YL.m0, (b, c), ystk i cn t t2 e (a :: s) o⟩
    = cf YL.m0 (some a, c) (a :: i) cn t t2 e s o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem m0_nil : TM2.step yProg ⟨some YL.m0, (b, c), ystk i cn t t2 e [] o⟩
    = cf YL.m1 (none, c) i cn t t2 e [] o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem m1_cons : TM2.step yProg ⟨some YL.m1, (b, c), ystk i cn t t2 (a :: e) s o⟩
    = cf YL.m1 (some a, c) (a :: i) cn t t2 e s o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem m1_nil : TM2.step yProg ⟨some YL.m1, (b, c), ystk i cn t t2 [] s o⟩
    = cf YL.p0 (none, c) i cn t t2 [] s o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem f0_cons : TM2.step yProg ⟨some YL.f0, (b, c), ystk (a :: i) cn t t2 e s o⟩
    = cf YL.f0 (some a, c) i cn (a :: t) t2 e s o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem f0_nil : TM2.step yProg ⟨some YL.f0, (b, c), ystk [] cn t t2 e s o⟩
    = cf YL.f1 (none, c) [] cn t t2 e s o := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem f1_cons : TM2.step yProg ⟨some YL.f1, (b, c), ystk i cn (a :: t) t2 e s o⟩
    = cf YL.f1 (some a, c) i cn t t2 e s (a :: o) := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

theorem f1_nil : TM2.step yProg ⟨some YL.f1, (b, c), ystk i cn [] t2 e s o⟩
    = some (⟨none, (none, false), ystk i cn [] t2 e s o⟩ : YCfg) := by
  simp [TM2.step, yProg, mv, TM2.stepAux]

end steps

/-! ## The loops -/

/-- The sum of two words with a carry in, lowest bit first. -/
def addC : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | _, _ :: _, [] => []
  | c, a :: x, b :: y => ((a != b) != c) :: addC ((a && b) || (c && (a != b))) x y

theorem addC_len : ∀ (c : Bool) (x y : List Bool), x.length = y.length →
    (addC c x y).length = x.length
  | _, [], _, _ => rfl
  | _, _ :: _, [], h => by simp at h
  | c, a :: x, b :: y, h => by
    rw [addC, List.length_cons, List.length_cons, addC_len _ x y (by simpa using h)]

section loops

-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_77
variable (c : Bool) (i cn t t2 e s o : List Bool)

private theorem wm__gh_jkivilin_cd1b96a8_77 : True := trivial

theorem cloop : ∀ (k : ℕ) (cn : List Bool) (b : Option Bool),
    (stp)^[2 * k + 2] (cf YL.c0 (b, c) (frame (List.replicate k true) ++ i) cn t t2 e s o)
      = cf YL.p0 (some false, c) i (List.replicate k true ++ cn) t t2 e s o
  | 0, cn, b => it1 (c0_false b c (false :: i) cn t t2 e s o)
      (it1 (c0c_s (some false) c false i cn t t2 e s o) rfl)
  | k + 1, cn, b => by
    have ih := cloop k (true :: cn) (some true)
    have e1 : List.replicate k true ++ true :: cn = List.replicate (k + 1) true ++ cn := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [e1] at ih
    exact itC (it1 (c0_true b c (true :: (frame (List.replicate k true) ++ i)) cn t t2 e s o)
      (it1 (c0b_s (some true) c true (frame (List.replicate k true) ++ i) cn t t2 e s o) ih))
      (by ring)

theorem rloop : ∀ (w t e : List Bool) (b : Option Bool),
    (stp)^[2 * w.length + 2] (cf YL.r0 (b, c) (frame w ++ i) cn t t2 e s o)
      = cf YL.v0 (some false, c) i cn (w.reverse ++ t) t2 ((frame w).reverse ++ e) s o
  | [], t, e, b => it1 (r0_false b c (false :: i) cn t t2 e s o)
      (it1 (r0c_s (some false) c false i cn t t2 e s o) rfl)
  | a :: w, t, e, b => by
    have ih := rloop w (a :: t) (a :: true :: e) (some a)
    have e1 : w.reverse ++ a :: t = (a :: w).reverse ++ t := by simp
    have e2 : (frame w).reverse ++ a :: true :: e = (frame (a :: w)).reverse ++ e := by
      rw [frame_cons]
      simp
    rw [e1, e2] at ih
    exact itC (it1 (r0_true b c (a :: (frame w ++ i)) cn t t2 e s o)
      (it1 (r0b_s (some true) c a (frame w ++ i) cn t t2 e s o) ih))
      (by rw [List.length_cons]; ring)

theorem vloop : ∀ (t t2 : List Bool) (b : Option Bool),
    (stp)^[t.length + 1] (cf YL.v0 (b, c) i cn t t2 e s o)
      = cf YL.s0 (none, c) i cn [] (t.reverse ++ t2) e s o
  | [], t2, b => it1 (v0_nil b c i cn t2 e s o) rfl
  | a :: t, t2, b => by
    have ih := vloop t (a :: t2) (some a)
    have e1 : t.reverse ++ a :: t2 = (a :: t).reverse ++ t2 := by simp
    rw [e1] at ih
    exact it1 (v0_cons b c a i cn t t2 e s o) ih

theorem sloop : ∀ (y x s : List Bool) (c : Bool) (b : Option Bool), x.length = y.length →
    (stp)^[2 * y.length + 2] (cf YL.s0 (b, c) (frame y ++ i) cn t x e s o)
      = cf YL.r0 (some false, false) i cn t [] e ((frame (addC c x y)).reverse ++ s) o
  | [], [], s, c, b, _ => it1 (s0_false b c (false :: i) cn t [] e s o)
      (it1 (s0c_s (some false) c false i cn t [] e s o) rfl)
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | a' :: y, a :: x, s, c, b, h => by
    have ih := sloop y x (((a != a') != c) :: true :: s) ((a && a') || (c && (a != a')))
      (some ((a != a') != c)) (by simpa using h)
    have e2 : (frame (addC ((a && a') || (c && (a != a'))) x y)).reverse
        ++ ((a != a') != c) :: true :: s = (frame (addC c (a :: x) (a' :: y))).reverse ++ s := by
      rw [addC, frame_cons]
      simp
    rw [e2] at ih
    exact itC (it1 (s0_true b c (a' :: (frame y ++ i)) cn t (a :: x) e s o)
      (it1 (s0b_s (some true) c a (frame y ++ i) cn t x e s o a') ih))
      (by rw [List.length_cons]; ring)

theorem m0loop : ∀ (s i : List Bool) (b : Option Bool),
    (stp)^[s.length + 1] (cf YL.m0 (b, c) i cn t t2 e s o)
      = cf YL.m1 (none, c) (s.reverse ++ i) cn t t2 e [] o
  | [], i, b => it1 (m0_nil b c i cn t t2 e o) rfl
  | a :: s, i, b => by
    have ih := m0loop s (a :: i) (some a)
    have e1 : s.reverse ++ a :: i = (a :: s).reverse ++ i := by simp
    rw [e1] at ih
    exact it1 (m0_cons b c a i cn t t2 e s o) ih

theorem m1loop : ∀ (e i : List Bool) (b : Option Bool),
    (stp)^[e.length + 1] (cf YL.m1 (b, c) i cn t t2 e s o)
      = cf YL.p0 (none, c) (e.reverse ++ i) cn t t2 [] s o
  | [], i, b => it1 (m1_nil b c i cn t t2 s o) rfl
  | a :: e, i, b => by
    have ih := m1loop e (a :: i) (some a)
    have e1 : e.reverse ++ a :: i = (a :: e).reverse ++ i := by simp
    rw [e1] at ih
    exact it1 (m1_cons b c a i cn t t2 e s o) ih

theorem f0loop : ∀ (i t : List Bool) (b : Option Bool),
    (stp)^[i.length + 1] (cf YL.f0 (b, c) i cn t t2 e s o)
      = cf YL.f1 (none, c) [] cn (i.reverse ++ t) t2 e s o
  | [], t, b => it1 (f0_nil b c cn t t2 e s o) rfl
  | a :: i, t, b => by
    have ih := f0loop i (a :: t) (some a)
    have e1 : i.reverse ++ a :: t = (a :: i).reverse ++ t := by simp
    rw [e1] at ih
    exact it1 (f0_cons b c a i cn t t2 e s o) ih

theorem f1loop : ∀ (t o : List Bool) (b : Option Bool),
    (stp)^[t.length + 1] (cf YL.f1 (b, c) i cn t t2 e s o)
      = some (⟨none, (none, false), ystk i cn [] t2 e s (t.reverse ++ o)⟩ : YCfg)
  | [], o, b => it1 (f1_nil b c i cn t2 e s o) rfl
  | a :: t, o, b => by
    have ih := f1loop t (a :: o) (some a)
    have e1 : t.reverse ++ a :: o = (a :: t).reverse ++ o := by simp
    rw [e1] at ih
    exact it1 (f1_cons b c a i cn t t2 e s o) ih

end loops

/-! ## One round -/

/-- The even entries of a round. -/
def evs : List (List Bool) → List (List Bool)
  | [] => []
  | [_] => []
  | a :: _ :: r => a :: evs r

/-- The sums of a round. -/
def sms : List (List Bool) → List (List Bool)
  | [] => []
  | [_] => []
  | a :: b :: r => addC false a b :: sms r

/-- One round on a list of words. -/
def pstep (xs : List (List Bool)) : List (List Bool) := evs xs ++ sms xs

theorem flen (B : ℕ) : ∀ xs : List (List Bool), (∀ w ∈ xs, w.length = B) →
    (xs.flatMap frame).length = xs.length * (2 * B + 2)
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x.length = B := h x (by simp)
    have ih := flen B xs (fun w hw => h w (by simp [hw]))
    have hf : (frame x).length = 2 * B + 2 := by
      unfold frame
      rw [List.length_append, SP84.Dec.pairs_length, hx]
      rfl
    rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons]
    ring

theorem evs_len : ∀ xs : List (List Bool), xs.length % 2 = 0 → 2 * (evs xs).length = xs.length
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: r, h => by
    have := evs_len r (by simp only [List.length_cons] at h; omega)
    rw [evs, List.length_cons, List.length_cons, List.length_cons]
    omega

theorem sms_len : ∀ xs : List (List Bool), xs.length % 2 = 0 → 2 * (sms xs).length = xs.length
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: r, h => by
    have := sms_len r (by simp only [List.length_cons] at h; omega)
    rw [sms, List.length_cons, List.length_cons, List.length_cons]
    omega

theorem evs_mem (B : ℕ) : ∀ xs : List (List Bool), (∀ w ∈ xs, w.length = B) →
    ∀ w ∈ evs xs, w.length = B
  | [], _ => by simp [evs]
  | [_], _ => by simp [evs]
  | a :: b :: r, h => by
    intro w hw
    rw [evs, List.mem_cons] at hw
    rcases hw with hw | hw
    · rw [hw]
      exact h a (by simp)
    · exact evs_mem B r (fun w hw => h w (by simp [hw])) w hw

theorem sms_mem (B : ℕ) : ∀ xs : List (List Bool), (∀ w ∈ xs, w.length = B) →
    ∀ w ∈ sms xs, w.length = B
  | [], _ => by simp [sms]
  | [_], _ => by simp [sms]
  | a :: b :: r, h => by
    intro w hw
    have ha : a.length = B := h a (by simp)
    have hb : b.length = B := h b (by simp)
    rw [sms, List.mem_cons] at hw
    rcases hw with hw | hw
    · rw [hw, addC_len false a b (by rw [ha, hb]), ha]
    · exact sms_mem B r (fun w hw => h w (by simp [hw])) w hw

/-- The words stay good under a round. -/
theorem pstep_good (B : ℕ) (xs : List (List Bool)) (h1 : xs.length % 2 = 0)
    (h2 : ∀ w ∈ xs, w.length = B) :
    (pstep xs).length = xs.length ∧ ∀ w ∈ pstep xs, w.length = B := by
  unfold pstep
  refine ⟨?_, fun w hw => ?_⟩
  · rw [List.length_append]
    have := evs_len xs h1
    have := sms_len xs h1
    omega
  · rcases List.mem_append.mp hw with hw | hw
    · exact evs_mem B xs h2 w hw
    · exact sms_mem B xs h2 w hw

section round

variable (cn o : List Bool)

/-- One pair of words. -/
theorem pair_run (x y i e s : List Bool) (b : Option Bool) (h : x.length = y.length) :
    (stp)^[2 * y.length + 2 + (x.length + 1 + (2 * x.length + 2))]
        (cf YL.r0 (b, false) (frame x ++ (frame y ++ i)) cn [] [] e s o)
      = cf YL.r0 (some false, false) i cn [] [] ((frame x).reverse ++ e)
          ((frame (addC false x y)).reverse ++ s) o := by
  have q1 := rloop false (frame y ++ i) cn [] s o x [] e b
  have q2 := vloop false (frame y ++ i) cn ((frame x).reverse ++ e) s o (x.reverse ++ []) []
    (some false)
  have q3 := sloop i cn [] ((frame x).reverse ++ e) o y x s false none h
  rw [List.append_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at q2
  rw [List.append_nil] at q1
  exact itT (itT q1 q2) q3

/-- All pairs of a round. -/
theorem stream (B : ℕ) : ∀ (xs : List (List Bool)) (e s : List Bool) (b : Option Bool),
    xs.length % 2 = 0 → (∀ w ∈ xs, w.length = B) →
    ∃ (n : ℕ) (b' : Option Bool), n ≤ 2 * (xs.flatMap frame).length ∧
      (stp)^[n] (cf YL.r0 (b, false) (xs.flatMap frame) cn [] [] e s o)
        = cf YL.r0 (b', false) [] cn [] [] (((evs xs).flatMap frame).reverse ++ e)
            (((sms xs).flatMap frame).reverse ++ s) o
  | [], e, s, b, _, _ => ⟨0, b, Nat.zero_le _, rfl⟩
  | [_], _, _, _, h, _ => by simp at h
  | x :: y :: r, e, s, b, h1, h2 => by
    have hx : x.length = B := h2 x (by simp)
    have hy : y.length = B := h2 y (by simp)
    obtain ⟨n, b', hn, q⟩ := stream B r ((frame x).reverse ++ e)
      ((frame (addC false x y)).reverse ++ s) (some false)
      (by simp only [List.length_cons] at h1; omega) (fun w hw => h2 w (by simp [hw]))
    have q1 := pair_run cn o x y (r.flatMap frame) e s b (by rw [hx, hy])
    refine ⟨n + (2 * y.length + 2 + (x.length + 1 + (2 * x.length + 2))), b', ?_, ?_⟩
    · have hfx : (frame x).length = 2 * x.length + 2 := by
        unfold frame
        rw [List.length_append, SP84.Dec.pairs_length]
        rfl
      have hfy : (frame y).length = 2 * y.length + 2 := by
        unfold frame
        rw [List.length_append, SP84.Dec.pairs_length]
        rfl
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, hfx, hfy]
      omega
    · have q2 := itT q1 q
      rw [List.flatMap_cons, List.flatMap_cons, evs, sms, List.flatMap_cons, List.flatMap_cons,
        List.reverse_append, List.reverse_append, List.append_assoc, List.append_assoc]
      exact q2

/-- One round. -/
theorem round_run (B : ℕ) (xs : List (List Bool)) (cn : List Bool) (b : Option Bool)
    (h1 : xs.length % 2 = 0) (h2 : ∀ w ∈ xs, w.length = B) :
    ∃ n, n ≤ 3 * (xs.length * (2 * B + 2)) + 4 ∧
      (stp)^[n] (cf YL.p0 (b, false) (xs.flatMap frame) (true :: cn) [] [] [] [] o)
        = cf YL.p0 (none, false) ((pstep xs).flatMap frame) cn [] [] [] [] o := by
  unfold pstep
  obtain ⟨n, b', hn, q⟩ := stream cn o B xs [] [] (some true) h1 h2
  rw [List.append_nil, List.append_nil] at q
  have q0 : (stp)^[1] (cf YL.p0 (b, false) (xs.flatMap frame) (true :: cn) [] [] [] [] o)
      = cf YL.r0 (some true, false) (xs.flatMap frame) cn [] [] [] [] o :=
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_78
    it1 (p0_cons b false true (xs.flatMap frame) cn [] [] [] [] o) rfl
  have q2 : (stp)^[1] (cf YL.r0 (b', false) [] cn [] []
        ((evs xs).flatMap frame).reverse ((sms xs).flatMap frame).reverse o)
      = cf YL.m0 (none, false) [] cn [] []
        ((evs xs).flatMap frame).reverse ((sms xs).flatMap frame).reverse o :=
    it1 (r0_nil b' false cn [] [] _ _ o) rfl
  have q3 := m0loop false cn [] [] ((evs xs).flatMap frame).reverse o
    ((sms xs).flatMap frame).reverse [] none
  have q4 := m1loop false cn [] [] [] o ((evs xs).flatMap frame).reverse
    (((sms xs).flatMap frame).reverse.reverse ++ []) none
  rw [List.reverse_reverse, List.reverse_reverse, List.append_nil, ← List.flatMap_append] at q4
  rw [List.length_reverse] at q3 q4
  rw [List.reverse_reverse, List.append_nil] at q3
  have hl := flen B xs h2
  have hE := flen B (evs xs) (evs_mem B xs h2)
  have hS := flen B (sms xs) (sms_mem B xs h2)
  have hel := evs_len xs h1
  have hsl := sms_len xs h1
  refine ⟨((evs xs).flatMap frame).length + 1 + (((sms xs).flatMap frame).length + 1
    + (1 + (n + 1))), ?_, itT (itT (itT (itT q0 q) q2) q3) q4⟩
  rw [hE, hS]
  rw [hl] at hn
  have e1 : 2 * ((evs xs).length * (2 * B + 2)) = xs.length * (2 * B + 2) := by
    rw [← Nat.mul_assoc, hel]
  have e2 : 2 * ((sms xs).length * (2 * B + 2)) = xs.length * (2 * B + 2) := by
    rw [← Nat.mul_assoc, hsl]
  omega

/-- All rounds. -/
theorem rounds_run (B : ℕ) : ∀ (k : ℕ) (xs : List (List Bool)) (b : Option Bool),
    xs.length % 2 = 0 → (∀ w ∈ xs, w.length = B) →
    ∃ (n : ℕ) (b' : Option Bool), n ≤ k * (3 * (xs.length * (2 * B + 2)) + 4) ∧
      (stp)^[n] (cf YL.p0 (b, false) (xs.flatMap frame) (List.replicate k true) [] [] [] [] o)
        = cf YL.p0 (b', false) ((pstep^[k] xs).flatMap frame) [] [] [] [] [] o
  | 0, xs, b, _, _ => ⟨0, b, Nat.zero_le _, rfl⟩
  | k + 1, xs, b, h1, h2 => by
    obtain ⟨g1, g2⟩ := pstep_good B xs h1 h2
    obtain ⟨n1, hn1, q1⟩ := round_run o B xs (List.replicate k true) b h1 h2
    obtain ⟨n2, b', hn2, q2⟩ := rounds_run B k (pstep xs) none (by rw [g1]; exact h1) g2
    rw [g1] at hn2
    refine ⟨n2 + n1, b', ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [Function.iterate_succ_apply, List.replicate_succ]
      exact itT q1 q2

end round

/-- The whole run. -/
theorem run (B m : ℕ) (xs : List (List Bool)) (h1 : xs.length % 2 = 0)
    (h2 : ∀ w ∈ xs, w.length = B) :
    ∃ n, n ≤ 7 * (m + 1) * ((xs.flatMap frame).length + 1) ∧
      (stp)^[n] (some (initList yM (frame (List.replicate m true) ++ xs.flatMap frame)))
        = some (haltList yM ((pstep^[m] xs).flatMap frame)) := by
  have e0 : initList yM (frame (List.replicate m true) ++ xs.flatMap frame)
      = (⟨some YL.c0, (none, false),
        ystk (frame (List.replicate m true) ++ xs.flatMap frame) [] [] [] [] [] []⟩ : YCfg) := by
    refine (initList_eq yM _).trans ?_
    congr 1
    funext j
    cases j <;> simp [Function.update, ystk, yM]
  have e1 : haltList yM ((pstep^[m] xs).flatMap frame)
      = (⟨none, (none, false), ystk [] [] [] [] [] [] ((pstep^[m] xs).flatMap frame)⟩ : YCfg) := by
    refine (haltList_eq yM _).trans ?_
    congr 1
    funext j
    cases j <;> simp [Function.update, ystk, yM]
  rw [e0, e1]
  have q0 := cloop false (xs.flatMap frame) [] [] [] [] [] m [] none
  rw [List.append_nil] at q0
  obtain ⟨n, b', hn, q1⟩ := rounds_run [] B m xs (some false) h1 h2
  have q2 : (stp)^[1] (cf YL.p0 (b', false) ((pstep^[m] xs).flatMap frame) [] [] [] [] [] [])
      = cf YL.f0 (none, false) ((pstep^[m] xs).flatMap frame) [] [] [] [] [] [] :=
    it1 (p0_nil b' false _ [] [] [] [] []) rfl
  have q3 := f0loop false [] [] [] [] [] ((pstep^[m] xs).flatMap frame) [] none
  have q4 := f1loop false [] [] [] [] [] (((pstep^[m] xs).flatMap frame).reverse ++ []) [] none
  rw [List.append_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at q4
  rw [List.append_nil] at q3
  have hgood : ∀ k : ℕ, (pstep^[k] xs).length = xs.length ∧ ∀ w ∈ pstep^[k] xs, w.length = B := by
    intro k
    induction k with
    | zero => exact ⟨rfl, h2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨g1, g2⟩ := pstep_good B (pstep^[k] xs) (by rw [ih.1]; exact h1) ih.2
      exact ⟨g1.trans ih.1, g2⟩
  have hl := flen B xs h2
  have hl' := flen B (pstep^[m] xs) (hgood m).2
  rw [(hgood m).1] at hl'
  refine ⟨((pstep^[m] xs).flatMap frame).length + 1 + (((pstep^[m] xs).flatMap frame).length + 1
    + (1 + (n + (2 * m + 2)))), ?_, itT (itT (itT (itT q0 q1) q2) q3) q4⟩
  rw [hl', hl]
  generalize xs.length * (2 * B + 2) = L at hn ⊢
  have e3 : 7 * (m + 1) * (L + 1) = 7 * (m * L) + 7 * m + 7 * L + 7 := by ring
  have e4 : m * (3 * L + 4) = 3 * (m * L) + 4 * m := by ring
  omega

/-! ## The round is the record's round -/

theorem fold_addC : ∀ (x y acc : List Bool) (c : Bool),
    ((x.zip y).foldl (fun (st : List Bool × Bool) p =>
      (st.1 ++ [(p.1 != p.2) != st.2], (p.1 && p.2) || (st.2 && (p.1 != p.2)))) (acc, c)).1
      = acc ++ addC c x y
  | [], y, acc, c => by simp [addC]
  | _ :: _, [], acc, c => by simp [addC]
  | a :: x, b :: y, acc, c => by
    rw [List.zip_cons_cons, List.foldl_cons, fold_addC x y, addC, List.append_assoc]
    rfl

private theorem wm__gh_jkivilin_cd1b96a8_78 : True := trivial

theorem addBits_eq (x y : List Bool) : SP84.addBits x y = addC false x y := by
  unfold SP84.addBits
  rw [fold_addC]
  rfl

section rec

variable {α : Type} (d : α) (op : α → α → α)

theorem getD_cc (a b : α) (r : List α) (j : ℕ) : (a :: b :: r).getD (j + 2) d = r.getD j d := by
  rw [List.getD_cons_succ, List.getD_cons_succ]

theorem half_cc (a b : α) (r : List α) : (a :: b :: r).length / 2 = r.length / 2 + 1 := by
  rw [List.length_cons, List.length_cons]
  omega

theorem gPairAdd_cc (a b : α) (r : List α) :
    SP84.gPairAdd d op (a :: b :: r) = a :: op a b :: SP84.gPairAdd d op r := by
  unfold SP84.gPairAdd
  rw [half_cc, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have h1 : ∀ q : ℕ, 2 * (q + 1) = 2 * q + 2 := fun q => by ring
  simp only [Nat.succ_eq_add_one, h1, getD_cc]
  rfl

/-- The first half of the unshuffle. -/
def gEv (xs : List α) : List α := (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q) d)

/-- The second half of the unshuffle. -/
def gOd (xs : List α) : List α :=
  (List.range (xs.length / 2)).map (fun q => xs.getD (2 * q + 1) d)

theorem gEv_cc (a b : α) (r : List α) : gEv d (a :: b :: r) = a :: gEv d r := by
  unfold gEv
  rw [half_cc, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

theorem gOd_cc (a b : α) (r : List α) : gOd d (a :: b :: r) = b :: gOd d r := by
  unfold gOd
  rw [half_cc, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

end rec

theorem ev_pair : ∀ xs : List (List Bool),
    gEv [] (SP84.gPairAdd [] SP84.addBits xs) = evs xs ∧
      gOd [] (SP84.gPairAdd [] SP84.addBits xs) = sms xs
  | [] => ⟨rfl, rfl⟩
  | [_] => by constructor <;> simp [gEv, gOd, SP84.gPairAdd, evs, sms]
  | a :: b :: r => by
    obtain ⟨h1, h2⟩ := ev_pair r
    rw [gPairAdd_cc, gEv_cc, gOd_cc, h1, h2, evs, sms, addBits_eq]
    exact ⟨rfl, rfl⟩

theorem bStep_eq : SP84.bStep = pstep := by
  funext xs
  obtain ⟨h1, h2⟩ := ev_pair xs
  show gEv [] (SP84.gPairAdd [] SP84.addBits xs) ++ gOd [] (SP84.gPairAdd [] SP84.addBits xs) = _
  rw [h1, h2]
  rfl

/-- The record's statement `1c2f31e4923a`. -/
theorem yatesH : SP84.Chain.YatesH := by
  refine ⟨⟨yM, Equiv.refl _, Equiv.refl _⟩, 7, fun m B xs hm _ hlen hB => ?_⟩
  have h1 : xs.length % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hlen, hk, pow_succ]
    omega
  obtain ⟨n, hn, q⟩ := run B m xs h1 hB
  rw [← bStep_eq] at q
  refine ⟨⟨⟨n, ?_⟩, hn⟩⟩
  show (stp)^[n] (some (initList yM (List.map id
      (frame (List.replicate m true) ++ xs.flatMap frame))))
    = some (haltList yM (List.map id ((SP84.bStep^[m] xs).flatMap frame)))
  simp only [List.map_id]
  have e : List.map (id : yM.Γ yM.k₀ → yM.Γ yM.k₀)
      (frame (List.replicate m true) ++ xs.flatMap frame)
      = frame (List.replicate m true) ++ xs.flatMap frame := List.map_id _
  exact (congrArg (fun l => (stp)^[n] (some (initList yM l))) e).trans q

end SP84.YM

/-!
# Side project 84: quasi-polynomials are eventually below `2^√n`
-/

namespace SP84.Num

/-- A power of `L + 1` is at most `2^L` from `4 (a+1)^2` on. -/
theorem pow_le_two_pow (a L : ℕ) (hL : 4 * (a + 1) ^ 2 ≤ L) : (L + 1) ^ a ≤ 2 ^ L := by
  obtain ⟨y, hy⟩ : ∃ y, y = L / (2 * (a + 1)) := ⟨_, rfl⟩
  have hpos : 0 < 2 * (a + 1) := by omega
  have h1 : L < 2 * (a + 1) * (y + 1) := by
    rw [hy]
    exact Nat.lt_mul_div_succ L hpos
  have h2 : 2 * (a + 1) * y ≤ L := by
    rw [hy]
    exact Nat.mul_div_le L _
  have h3 : y + 1 ≤ 2 ^ y := Nat.lt_two_pow_self
  have h4 : L + 1 ≤ 2 * (a + 1) * 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * (a + 1)) h3
    omega
  have h5 : 2 * (a + 1) ≤ 2 ^ (2 * (a + 1)) := (Nat.lt_two_pow_self).le
  have e1 : 2 * ((a + 1) * (2 * (a + 1))) = 4 * (a + 1) ^ 2 := by ring
  calc (L + 1) ^ a ≤ (L + 1) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    _ ≤ (2 * (a + 1) * 2 ^ y) ^ (a + 1) := Nat.pow_le_pow_left h4 _
    _ ≤ (2 ^ (2 * (a + 1)) * 2 ^ y) ^ (a + 1) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h5) _
    _ = 2 ^ ((2 * (a + 1) + y) * (a + 1)) := by rw [← pow_add, ← pow_mul]
    _ ≤ 2 ^ L := by
        apply Nat.pow_le_pow_right (by norm_num)
        have e2 : (2 * (a + 1) + y) * (a + 1) = (a + 1) * (2 * (a + 1)) + (a + 1) * y := by ring
        have e3 : 2 * (a + 1) * y = 2 * ((a + 1) * y) := by ring
        omega

/-- A power of the logarithm is eventually at most the square root. -/
theorem polylog_le_sqrt (e : ℕ) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    (Nat.clog 2 (n + 2) + 1) ^ e ≤ Nat.sqrt n := by
  refine ⟨2 ^ (4 * (4 * e + 2 + 1) ^ 2 + 2), fun n hn => ?_⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.clog 2 (n + 2) := ⟨_, rfl⟩
  rw [← hLdef]
  have hLge : 4 * (4 * e + 2 + 1) ^ 2 + 2 ≤ L := by
    rw [hLdef]
    have hle2 : 2 ^ (4 * (4 * e + 2 + 1) ^ 2 + 2) ≤ n + 2 := hn.trans (Nat.le_add_right _ _)
    have : Nat.clog 2 (2 ^ (4 * (4 * e + 2 + 1) ^ 2 + 2)) ≤ Nat.clog 2 (n + 2) :=
      Nat.clog_mono_right _ hle2
    rwa [Nat.clog_pow 2 _ (by norm_num)] at this
  have hlt : 2 ^ (L - 1) < n + 2 := by
    by_contra h
    have h' : n + 2 ≤ 2 ^ (L - 1) := Nat.le_of_not_lt h
    have := Nat.clog_le_of_le_pow h'
    omega
  obtain ⟨M, hM⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  rw [hM] at hlt ⊢
  rw [Nat.add_sub_cancel] at hlt
  have hp := pow_le_two_pow (4 * e + 2) M (by omega)
  have h2 : M + 2 ≤ (M + 1) ^ 2 := by nlinarith
  have h3 : (M + 2) ^ (2 * e + 1) ≤ (M + 1) ^ (4 * e + 2) := by
    calc (M + 2) ^ (2 * e + 1) ≤ ((M + 1) ^ 2) ^ (2 * e + 1) := Nat.pow_le_pow_left h2 _
      _ = (M + 1) ^ (4 * e + 2) := by rw [← pow_mul]; congr 1; ring
  have h4 : (M + 2) ^ (2 * e) + 2 ≤ (M + 2) ^ (2 * e + 1) := by
    rw [pow_succ]
-- github.com/jkivilin/pequalnp-related-findings · acc0-sat/HandIn.lean · wm__gh_jkivilin_cd1b96a8_79
    have : 1 ≤ (M + 2) ^ (2 * e) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  rw [Nat.le_sqrt', ← pow_mul, Nat.mul_comm e 2]
  show (M + 2) ^ (2 * e) ≤ n
  omega

/-- The numeric statement `83479e0ef746` of the record. -/
theorem numH : ∀ (c d : ℕ), ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    (n + 1) ^ c * (n + 2) ^ ((Nat.clog 2 (n + 2) + 1) ^ d) ≤ 2 ^ (Nat.sqrt n) := by
  intro c d
  obtain ⟨N0, h0⟩ := polylog_le_sqrt (c + d + 1)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.clog 2 (n + 2) := ⟨_, rfl⟩
  have h1 := h0 n hn
  rw [← hLdef] at h1 ⊢
  have hle : n + 2 ≤ 2 ^ L := by
    rw [hLdef]
    exact Nat.le_pow_clog (by norm_num) _
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hle
      simp at hle
    · exact h
  have hc : c + 1 ≤ (L + 1) ^ c :=
    (Nat.lt_two_pow_self (n := c)).trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ L + 1) c)
  have hexp : L * c + L * (L + 1) ^ d ≤ (L + 1) ^ (c + d + 1) := by
    have a1 : L * c + L * (L + 1) ^ d ≤ (L + 1) * ((c + 1) * (L + 1) ^ d) := by
      have hP : 1 ≤ (L + 1) ^ d := Nat.one_le_pow _ _ (by omega)
      have b1 : L * c ≤ L * (c * (L + 1) ^ d) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hP)
      have b2 : L * (c * (L + 1) ^ d) + L * (L + 1) ^ d = L * ((c + 1) * (L + 1) ^ d) := by ring
      have b3 : L * ((c + 1) * (L + 1) ^ d) ≤ (L + 1) * ((c + 1) * (L + 1) ^ d) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    have a2 : (L + 1) * ((c + 1) * (L + 1) ^ d) ≤ (L + 1) * ((L + 1) ^ c * (L + 1) ^ d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    have a3 : (L + 1) * ((L + 1) ^ c * (L + 1) ^ d) = (L + 1) ^ (c + d + 1) := by
      rw [pow_succ, pow_add]; ring
    omega
  calc (n + 1) ^ c * (n + 2) ^ ((L + 1) ^ d)
      ≤ (2 ^ L) ^ c * (2 ^ L) ^ ((L + 1) ^ d) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hle _)
    _ = 2 ^ (L * c + L * (L + 1) ^ d) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ Nat.sqrt n := Nat.pow_le_pow_right (by norm_num) (hexp.trans h1)

end SP84.Num

private theorem wm__gh_jkivilin_cd1b96a8_79 : True := trivial

theorem OG.Sd0882063afcf58cb36a9fc3d594a320b : open PEqualNP.CircuitLowerBounds in ∀ (m d c k : ℕ), 1 ≤ m → ∃ K : ℕ, DecidableWithin (fun p : {q : ℕ × Circuit // (∀ g ∈ q.2.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧ g.inputs.length ≤ q.1 ^ c + c ∧ ∀ u ∈ g.inputs, u < q.1 + q.2.size) ∧ q.2.output < q.1 + q.2.size ∧ q.2.size ≤ q.1 ^ c + c ∧ q.2.depth q.1 ≤ d} => encodeNat p.1.1 ++ encodeList (fun g => encodeNat (match g.op with | GateOp.and => 0 | GateOp.or => 1 | GateOp.not => 2 | GateOp.maj => 3 | GateOp.mod q => q + 4) ++ encodeList encodeNat g.inputs) p.1.2.gates ++ encodeNat p.1.2.output) {p | ∀ i : List Bool, i.length = p.1.1 → p.1.2.eval i = false} (fun p => 2 ^ p.1.1 / (p.1.1 + 1) ^ k + (p.1.1 + 1) ^ K + K) :=
  SP84.Main.statement SP84.YM.yatesH SP84.Zeta.zetaH SP84.Num.numH

-- End of acc0-sat/HandIn.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_cd1b96a8
