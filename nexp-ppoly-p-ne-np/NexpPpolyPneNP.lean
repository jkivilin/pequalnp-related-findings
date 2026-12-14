import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.Classes
import PEqualNP.Defs.CircuitLowerBounds

/-
  nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_ad93b6b6.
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_1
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

private theorem wm__gh_jkivilin_ad93b6b6_1 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_2
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

namespace Cpl

private theorem wm__gh_jkivilin_ad93b6b6_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_3
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

private theorem wm__gh_jkivilin_ad93b6b6_3 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_4
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]

private theorem wm__gh_jkivilin_ad93b6b6_4 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_5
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

private theorem wm__gh_jkivilin_ad93b6b6_5 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_6
  | goto f => rfl
  | halt => rfl

private theorem wm__gh_jkivilin_ad93b6b6_6 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_7

private theorem wm__gh_jkivilin_ad93b6b6_7 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_8
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList

private theorem wm__gh_jkivilin_ad93b6b6_8 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_9
    | .or i j => lookup cur i t || lookup cur j t
    | .not i => !lookup cur i t
    | .ex a i => (List.range n).any fun v => lookup cur i (setDig n t a v)
    | .prev i => lookup prv i t)

private theorem wm__gh_jkivilin_ad93b6b6_9 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_10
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

private theorem wm__gh_jkivilin_ad93b6b6_10 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_11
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

private theorem wm__gh_jkivilin_ad93b6b6_11 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_12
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

private theorem wm__gh_jkivilin_ad93b6b6_12 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_13
namespace Table

open Machines Library UniformTemplate

private theorem wm__gh_jkivilin_ad93b6b6_13 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_14
  | nil => simp
  | cons b l => simp

private theorem wm__gh_jkivilin_ad93b6b6_14 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_15
noncomputable abbrev B {α : Type} (e : α → Word) (f : α → Bool) := W e (fun x => [f x])
noncomputable abbrev Test {α : Type} (e : α → Word) (p : α → Prop) [DecidablePred p] :=
  B e (fun x => decide (p x))

variable {α β : Type} {e : α → Word} {d : β → Word}

private theorem wm__gh_jkivilin_ad93b6b6_15 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_16
  simp [encList,List.flatMap_map]
theorem rangeGet (l : List β) (df : β) : (List.range l.length).map (fun i => l.getD i df) = l := by
  apply List.ext_getElem <;> simp_all

end Words

namespace Words

open Table UniformTemplate Machines

variable {α : Type} {e : α → Word}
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

private theorem wm__gh_jkivilin_ad93b6b6_16 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_17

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

private theorem wm__gh_jkivilin_ad93b6b6_17 : True := trivial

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

theorem encNs_append (l m : List ℕ) : encNs (l ++ m) = encNs l ++ encNs m := by
  simp [encNs]

@[simp] theorem encLL_nil : encLL [] = [] := rfl

theorem encLL_cons (a : List ℕ) (S : List (List ℕ)) :
    encLL (a :: S) = encNs a ++ false :: encLL S := by
  simp [encLL, encL]

/-- The numbers of an instruction: `[opcode, k, w, next₁, next₂] ++ table`. -/
def instrNs : Instr → List ℕ
  | .push k tbl next => [0, k, 0, next, 0] ++ tbl
  | .pop k tbl w next => [1, k, w, next, 0] ++ tbl
  | .peek k tbl w next => [2, k, w, next, 0] ++ tbl
  | .load tbl next => [3, 0, 0, next, 0] ++ tbl
  | .branch tbl next₁ next₂ => [4, 0, 0, next₁, next₂] ++ tbl
  | .goto tbl => [5, 0, 0, 0, 0] ++ tbl
  | .halt => [6, 0, 0, 0, 0]

/-- A program. -/
def encP (P : List Instr) : List Bool := encLL (P.map instrNs)

/-- A program counter: empty when halted, `un (n + 1)` at `n`. -/
def encPc : Option ℕ → List Bool
  | none => []
  | some n => un (n + 1)

/-- A configuration, containing the program. -/
def encCfg (P : List Instr) (c : Cfg) : List Bool :=
  pairB (encP P) (pairB (encPc c.pc) (pairB (un c.state) (encLL c.stk)))

/-- A code: the program paired with the header `[nstk, pc₀, state₀, kin, kout]`. -/
def encCode (c : Code) : List Bool :=
  pairB (encP c.prog) (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout])

/-! ## Primitives -/

/-- The leading run of `true`: the first number of a list, as `un (n + 1)`, or empty. -/
def hd (s : List Bool) : List Bool := s.takeWhile id

/-- Drop through the first `false`: drop the first number of a list. -/
def dropN (s : List Bool) : List Bool := (s.dropWhile id).tail

/-- Select: the second argument if the flag is empty, else the third. -/
def sel (f a b : List Bool) : List Bool := if f = [] then a else b

/-- Unary multiplication. -/
def mulU (u v : List Bool) : List Bool := un (u.length * v.length)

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_18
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

/-- Move one inner list across: on the pair (remaining, done), the first inner list of the
remaining part is appended to the done part. -/
def move (y : List Bool) : List Bool :=
  pairB (dropL (unpairB y).1) ((unpairB y).2 ++ headL (unpairB y).1)

/-- Pop the first number of a list, when there is one. -/
def popT : List Bool → List Bool
  | true :: r => dropN (true :: r)
  | s => s

/-- Every `true` becomes `true, false`. -/
def spread (s : List Bool) : List Bool := s.flatMap fun b => if b then [true, false] else [false]

/-- Every `false` becomes `true, false`. -/
def bump (s : List Bool) : List Bool := s.flatMap fun b => if b then [true] else [true, false]

/-- Every symbol becomes `false`. -/
def blank (s : List Bool) : List Bool := s.map fun _ => false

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

private theorem wm__gh_jkivilin_ad93b6b6_18 : True := trivial

theorem dropN_un (n : ℕ) (r : List Bool) : dropN (un n ++ false :: r) = r := by
  induction n with
  | zero => simp [dropN]
  | succ n ih => simpa [dropN, un_succ] using ih

@[simp] theorem hd_encNs_cons (a : ℕ) (l : List ℕ) : hd (encNs (a :: l)) = un (a + 1) := by
  rw [encNs_cons, encN, List.append_assoc]; exact hd_un _ _

@[simp] theorem dropN_encNs_cons (a : ℕ) (l : List ℕ) : dropN (encNs (a :: l)) = encNs l := by
  rw [encNs_cons, encN, List.append_assoc]; exact dropN_un _ _

theorem dropN_iter_encNs (i : ℕ) (l : List ℕ) : dropN^[i] (encNs l) = encNs (l.drop i) := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil => simpa using ih []
    | cons a l => simpa using ih l

/-- Table lookup with default `0`. -/
theorem lookup_spec (i : ℕ) (l : List ℕ) :
    (hd (dropN^[i] (encNs l))).tail = un (l.getD i 0) := by
  rw [dropN_iter_encNs]
  induction i generalizing l with
  | zero => cases l <;> simp [un_succ]
  | succ i ih =>
    cases l with
    | nil => simp
    | cons a l => simpa using ih l

theorem takeLA_un (n : ℕ) (b : Bool) (r : List Bool) :
    takeLA b (un n ++ true :: false :: r) = un n ++ true :: false :: takeLA false r := by
  induction n generalizing b with
  | zero => cases b <;> simp [takeLA]
  | succ n ih => cases b <;> simp [un_succ, takeLA, ih]

theorem dropLA_un (n : ℕ) (b : Bool) (r : List Bool) :
    dropLA b (un n ++ true :: false :: r) = dropLA false r := by
  induction n generalizing b with
  | zero => cases b <;> simp [dropLA]
  | succ n ih => cases b <;> simp [un_succ, dropLA, ih]

theorem headLA_un (n : ℕ) (b : Bool) (r : List Bool) :
    headLA b (un n ++ true :: false :: r) = un n ++ true :: false :: headLA false r := by
  induction n generalizing b with
  | zero => cases b <;> simp [headLA]
  | succ n ih => cases b <;> simp [un_succ, headLA, ih]

theorem encN_eq (a : ℕ) : encN a = un a ++ [true, false] := by
  induction a with
  | zero => rfl
  | succ a ih => rw [encN, un_succ, List.cons_append, ← encN, ih, un_succ]; rfl

theorem takeL_encNs (l : List ℕ) (r : List Bool) : takeL (encNs l ++ false :: r) = encNs l := by
  induction l with
  | nil => simp [takeL, takeLA]
  | cons a l ih =>
    rw [takeL] at ih ⊢
    rw [encNs_cons, encN_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [takeLA_un, ih]

theorem dropL_encNs (l : List ℕ) (r : List Bool) : dropL (encNs l ++ false :: r) = r := by
  induction l with
  | nil => simp [dropL, dropLA]
  | cons a l ih =>
    rw [dropL] at ih ⊢
    rw [encNs_cons, encN_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [dropLA_un, ih]

theorem headL_encNs (l : List ℕ) (r : List Bool) :
    headL (encNs l ++ false :: r) = encNs l ++ [false] := by
  induction l with
  | nil => simp [headL, headLA]
  | cons a l ih =>
    rw [headL] at ih ⊢
    rw [encNs_cons, encN_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [headLA_un, ih]

@[simp] theorem takeL_nil : takeL [] = [] := rfl

@[simp] theorem dropL_nil : dropL [] = [] := rfl

@[simp] theorem headL_nil : headL [] = [] := rfl

theorem dropL_iter_encLL (k : ℕ) (S : List (List ℕ)) :
    dropL^[k] (encLL S) = encLL (S.drop k) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases S with
    | nil => simpa using ih []
    | cons a S => rw [encLL_cons, dropL_encNs]; simpa using ih S

/-- Fetching an instruction: empty outside the program. -/
theorem fetch_spec (P : List Instr) (n : ℕ) :
    takeL (dropL^[n] (encP P)) = match P[n]? with
      | none => []
      | some i => encNs (instrNs i) := by
  rw [encP, dropL_iter_encLL]
  induction P generalizing n with
  | nil => simp
  | cons i P ih =>
    cases n with
    | zero => simp [encLL_cons, takeL_encNs]
    | succ n => simpa using ih n

theorem move_pairB (r d : List Bool) : move (pairB r d) = pairB (dropL r) (d ++ headL r) := by
  simp [move, unpairB_pairB]

theorem move_iter_encLL (k : ℕ) (S : List (List ℕ)) (d : List Bool) :
    move^[k] (pairB (encLL S) d) = pairB (encLL (S.drop k)) (d ++ encLL (S.take k)) := by
  induction k generalizing S d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, move_pairB]
    cases S with
    | nil => simpa using ih [] d
    | cons a S =>
      rw [encLL_cons, dropL_encNs, headL_encNs, ih]
      simp [encLL_cons]

/-- The top index of the `k`-th stack. -/
theorem hd_drop_encLL (S : List (List ℕ)) (k : ℕ) :
    hd (encLL (S.drop k)) = un (topIndex (S.getD k [])) := by
  induction S generalizing k with
  | nil => simp [topIndex]
  | cons a S ih =>
    cases k with
    | zero =>
      cases a with
      | nil => simp [encLL_cons, hd, topIndex]
      | cons s a =>
        simp only [List.drop_zero, encLL_cons, encNs_cons, encN, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [hd_un]; simp [topIndex]
    | succ k => simpa using ih k

/-- Inserting numbers on top of the `k`-th inner list; nothing happens outside the range. -/
theorem ins_spec (l : List ℕ) (S : List (List ℕ)) (k : ℕ) :
    sel (encLL (S.drop k)) (encLL (S.take k))
        (encLL (S.take k) ++ (encNs l ++ encLL (S.drop k))) =
      encLL (S.set k (l ++ S.getD k [])) := by
  induction S generalizing k with
  | nil => simp
  | cons a S ih =>
    cases k with
    | zero =>
      simp [encLL_cons, encNs_append]
      cases h : encNs a <;> simp
    | succ k =>
      have := ih k
      simp only [List.drop_succ_cons, List.take_succ_cons, List.set_cons_succ, encLL_cons,
        List.getD_cons_succ, List.append_assoc, List.cons_append] at this ⊢
      rw [← this]
      unfold sel; split <;> simp

/-- Popping the `k`-th inner list; nothing happens outside the range. -/
theorem pop_spec (S : List (List ℕ)) (k : ℕ) :
    encLL (S.take k) ++ popT (encLL (S.drop k)) = encLL (S.set k (S.getD k []).tail) := by
  induction S generalizing k with
  | nil => simp [popT]
  | cons a S ih =>
    cases k with
    | zero =>
      cases a with
      | nil => simp [encLL_cons, popT]
      | cons s a =>
        simp only [List.take_zero, encLL_nil, List.nil_append, List.drop_zero, List.set_cons_zero,
          List.getD_cons_zero, List.tail_cons]
        rw [encLL_cons, encLL_cons, encNs_cons, encN, un_succ]
        simp only [List.cons_append, List.append_assoc, popT]
        rw [← List.cons_append, ← un_succ, dropN_un]
        simp
    | succ k =>
      have := ih k
      simp only [List.drop_succ_cons, List.take_succ_cons, List.set_cons_succ, encLL_cons,
        List.getD_cons_succ, List.append_assoc, List.cons_append] at this ⊢
      rw [this]

/-! ## Input symbols -/

theorem bump_append (a b : List Bool) : bump (a ++ b) = bump a ++ bump b := by
  simp [bump]

theorem inX_spec (x : List Bool) :
    bump (spread x) = encNs (x.map fun b => cond b 1 0) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have h : spread (b :: x) = (if b then [true, false] else [false]) ++ spread x := by
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_19
      simp [spread]
    rw [h, bump_append, ih, List.map_cons, encNs_cons]
    cases b <;> rfl

private theorem wm__gh_jkivilin_ad93b6b6_19 : True := trivial

theorem inW_spec (w : List Bool) :
    bump (bump (bump (spread w))) = encNs (w.map fun b => cond b 3 2) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : spread (b :: w) = (if b then [true, false] else [false]) ++ spread w := by
      simp [spread]
    rw [h, bump_append, bump_append, bump_append, ih, List.map_cons, encNs_cons]
    cases b <;> rfl

theorem blank_un (n : ℕ) : blank (un n) = encLL (List.replicate n []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [un_succ, List.replicate_succ, encLL_cons, ← ih]; rfl

/-! ## Lengths, on all strings -/

theorem hd_length (s : List Bool) : (hd s).length ≤ s.length :=
  (List.takeWhile_prefix _).length_le

theorem dropN_length (s : List Bool) : (dropN s).length ≤ s.length := by
  have := (List.dropWhile_suffix (l := s) id).length_le
  simp only [dropN, List.length_tail]
  omega

theorem iter_length (g : List Bool → List Bool) (hg : ∀ s, (g s).length ≤ s.length) (k : ℕ)
    (s : List Bool) : (g^[k] s).length ≤ s.length := by
  induction k generalizing s with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (hg s)

theorem takeLA_length (b : Bool) (s : List Bool) : (takeLA b s).length ≤ s.length := by
  induction s generalizing b with
  | nil => simp [takeLA]
  | cons a s ih =>
    cases a <;> cases b <;> simp [takeLA] <;> exact ih _

theorem head_drop_LA (b : Bool) (s : List Bool) : headLA b s ++ dropLA b s = s := by
  induction s generalizing b with
  | nil => simp [headLA, dropLA]
  | cons a s ih =>
    cases a <;> cases b <;> simp [headLA, dropLA] <;> exact ih _

theorem headL_dropL (s : List Bool) : headL s ++ dropL s = s := head_drop_LA false s

theorem headL_dropL_length (s : List Bool) : (headL s).length + (dropL s).length = s.length := by
  have := congrArg List.length (headL_dropL s)
  simpa using this

theorem takeL_length (s : List Bool) : (takeL s).length ≤ s.length := takeLA_length false s

theorem dropL_length (s : List Bool) : (dropL s).length ≤ s.length := by
  have := headL_dropL_length s; omega

theorem popT_length (s : List Bool) : (popT s).length ≤ s.length := by
  unfold popT
  split
  · exact dropN_length _
  · exact le_rfl

theorem sel_length (f a b : List Bool) (B : ℕ) (ha : a.length ≤ B) (hb : b.length ≤ B) :
    (sel f a b).length ≤ B := by
  unfold sel; split <;> assumption

theorem unpairB_length (s : List Bool) :
    2 * (unpairB s).1.length + (unpairB s).2.length ≤ s.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := s))
  simp only [List.length_append] at h
  simp only [unpairB, List.length_take, List.length_drop, List.length_tail]
  omega

theorem pairB_length (a b : List Bool) : (pairB a b).length = 2 * a.length + b.length + 1 := by
  simp [pairB]; omega

/-- The move does not lengthen its input by more than one symbol (and by nothing on a pair). -/
theorem move_length (y : List Bool) : (move y).length ≤ y.length + 1 := by
  have h := unpairB_length y
  have h2 := headL_dropL_length (unpairB y).1
  simp only [move, pairB_length, List.length_append]
  omega

/-- After any number of moves from a pair, the two parts together are no longer than at the
start, and the remaining part is the iterated drop. -/
theorem move_iter (k : ℕ) (r d : List Bool) :
    ∃ d', move^[k] (pairB r d) = pairB (dropL^[k] r) d' ∧
      (dropL^[k] r).length + d'.length ≤ r.length + d.length := by
  induction k generalizing r d with
  | zero => exact ⟨d, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨d', h1, h2⟩ := ih (dropL r) (d ++ headL r)
    refine ⟨d', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, move_pairB, h1, Function.iterate_succ_apply]
    · have := headL_dropL_length r
      rw [Function.iterate_succ_apply]
      simp only [List.length_append] at h2
      omega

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_20
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

private theorem wm__gh_jkivilin_ad93b6b6_20 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_21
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

private theorem wm__gh_jkivilin_ad93b6b6_21 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_22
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

private theorem wm__gh_jkivilin_ad93b6b6_22 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_23
  rw [fst3_snd]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none,
    Bool.cond_false]
  rw [fst3_set_snd]

private theorem wm__gh_jkivilin_ad93b6b6_23 : True := trivial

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
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]

theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]

theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_24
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

private theorem wm__gh_jkivilin_ad93b6b6_24 : True := trivial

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

variable (M : FinTM2)

/-- Stack alphabets of the composite. -/
@[reducible] def FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => Bool ⊕ Bool
  | Sum.inr FX.W => Bool
  | Sum.inr FX.T => Bool
  | Sum.inr FX.O => Bool ⊕ Bool

/-- Labels of the composite. -/
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_25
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

private theorem wm__gh_jkivilin_ad93b6b6_25 : True := trivial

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
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]

theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_26
private theorem wm__gh_jkivilin_ad93b6b6_26 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_27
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

private theorem wm__gh_jkivilin_ad93b6b6_27 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_28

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

private theorem wm__gh_jkivilin_ad93b6b6_28 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_29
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

private theorem wm__gh_jkivilin_ad93b6b6_29 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_30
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

private theorem wm__gh_jkivilin_ad93b6b6_30 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_31
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I]

private theorem wm__gh_jkivilin_ad93b6b6_31 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_32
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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_33
    have h2 := hg (g^[j] y)
    obtain ⟨i1, i2⟩ := ih
    generalize j * m y = A at i2 ⊢
    exact ⟨by omega, by omega⟩

private theorem wm__gh_jkivilin_ad93b6b6_33 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_34
/-! ### Small tools -/

private theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

private theorem wm__gh_jkivilin_ad93b6b6_34 : True := trivial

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
  | nil => rfl
  | cons b u ih => simp [fstRun, mkD, encT] at ih ⊢; exact ih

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_35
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

private theorem wm__gh_jkivilin_ad93b6b6_35 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_36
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

private theorem wm__gh_jkivilin_ad93b6b6_36 : True := trivial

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

namespace PEqualNP.Library.Universal

open PEqualNP.Library PEqualNP.Library.Machines

private theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

/-! ### Transducers with one output per step -/

private def hdD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)

private theorem hdD_run (l : List Bool) :
    fstRun hdD (fun _ => none) false l = [] ∧
      fstRun hdD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, hdD, ih.1, ih.2]

/-- The leading run of `true`. -/
theorem cpt_hd :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) hd :=
  fst_polyTime _ _ _ hdD (fun _ => none) true (fun s => (hdD_run s).2.symm)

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

private def tlD : Bool → Bool → Bool × Option Bool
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

/-- The tail. -/
theorem cpt_tail :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.tail) :=
  fst_polyTime _ _ _ tlD (fun _ => none) false (fun s => (tlD_false s).symm)

private def tkD : Option Bool → Bool → Option Bool × Option Bool
  | none, _ => (none, none)
  | some _, true => (some true, some true)
  | some true, false => (some false, some false)
  | some false, false => (none, none)

private theorem tkD_none (l : List Bool) : fstRun tkD (fun _ => none) none l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, tkD, ih]

private theorem tkD_some (b : Bool) (l : List Bool) :
    fstRun tkD (fun _ => none) (some b) l = takeLA b l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih => cases a <;> cases b <;> simp [fstRun, tkD, takeLA, ih, tkD_none]

/-- The first inner list, without its terminator. -/
theorem cpt_takeL :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) takeL :=
  fst_polyTime _ _ _ tkD (fun _ => none) (some false) (fun s => (tkD_some false s).symm)

private def drD : Option Bool → Bool → Option Bool × Option Bool
  | none, b => (none, some b)
  | some _, true => (some true, none)
  | some true, false => (some false, none)
  | some false, false => (none, none)

private theorem drD_none (l : List Bool) : fstRun drD (fun _ => none) none l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, drD, ih]

private theorem drD_some (b : Bool) (l : List Bool) :
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_37
    fstRun drD (fun _ => none) (some b) l = dropLA b l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih => cases a <;> cases b <;> simp [fstRun, drD, dropLA, ih, drD_none]

/-- Dropping the first inner list. -/
theorem cpt_dropL :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropL :=
  fst_polyTime _ _ _ drD (fun _ => none) (some false) (fun s => (drD_some false s).symm)

private theorem wm__gh_jkivilin_ad93b6b6_37 : True := trivial

private def hlD : Option Bool → Bool → Option Bool × Option Bool
  | none, _ => (none, none)
  | some _, true => (some true, some true)
  | some true, false => (some false, some false)
  | some false, false => (none, some false)

private theorem hlD_none (l : List Bool) : fstRun hlD (fun _ => none) none l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, hlD, ih]

private theorem hlD_some (b : Bool) (l : List Bool) :
    fstRun hlD (fun _ => none) (some b) l = headLA b l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih => cases a <;> cases b <;> simp [fstRun, hlD, headLA, ih, hlD_none]

/-- The first inner list, with its terminator. -/
theorem cpt_headL :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) headL :=
  fst_polyTime _ _ _ hlD (fun _ => none) (some false) (fun s => (hlD_some false s).symm)

/-- State `none`: start; `some false`: dropping the first number; `some true`: copying. -/
private def ppD : Option Bool → Bool → Option Bool × Option Bool
  | none, true => (some false, none)
  | none, false => (some true, some false)
  | some false, true => (some false, none)
  | some false, false => (some true, none)
  | some true, b => (some true, some b)

private theorem ppD_true (l : List Bool) : fstRun ppD (fun _ => none) (some true) l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, ppD, ih]

private theorem ppD_false (l : List Bool) :
    fstRun ppD (fun _ => none) (some false) l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, ppD, ih, ppD_true]

private theorem ppD_none (l : List Bool) : fstRun ppD (fun _ => none) none l = popT l := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp [fstRun, ppD, popT, dropN, ppD_true, ppD_false]

/-- Popping the first number of a list. -/
theorem cpt_popT :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) popT :=
  fst_polyTime _ _ _ ppD (fun _ => none) none (fun s => (ppD_none s).symm)

private theorem blank_run (l : List Bool) :
    fstRun (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) () l = blank l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, blank] at ih ⊢; exact ih

/-- Every symbol becomes `false`. -/
theorem cpt_blank :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) blank :=
  fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) ()
    (fun s => (blank_run s).symm)

/-! ### Transducers with two outputs per step -/

private def spD : Unit → Bool → Unit × Option Bool × Option Bool
  | _, true => ((), some true, some false)
  | _, false => ((), some false, none)

private theorem spD_run (l : List Bool) : fstRun2 spD (fun _ => none) () l = spread l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, spD, spread] at ih ⊢ <;> exact ih

/-- Every `true` becomes `true, false`. -/
theorem cpt_spread :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) spread :=
  fst2_polyTime _ _ _ spD (fun _ => none) () (fun s => (spD_run s).symm)

private def buD : Unit → Bool → Unit × Option Bool × Option Bool
  | _, true => ((), some true, none)
  | _, false => ((), some true, some false)

private theorem buD_run (l : List Bool) : fstRun2 buD (fun _ => none) () l = bump l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, buD, bump] at ih ⊢ <;> exact ih

/-- Every `false` becomes `true, false`. -/
theorem cpt_bump :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) bump :=
  fst2_polyTime _ _ _ buD (fun _ => none) () (fun s => (buD_run s).symm)

/-! ### Combinators -/

/-- A constant string. -/
theorem cpt_const (l : List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun _ : List Bool => l) :=
  constList_polyTime l

/-- Unary multiplication of a pair. -/
theorem cpt_mulU :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => mulU p.1 p.2) :=
  cptc mul_polyTime (fun _ => rfl)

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

/-- Unary multiplication of two functions of a common argument. -/
theorem cpt_mulU2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => mulU (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_mulU) (fun _ => rfl)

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

/-- Moving one inner list across. -/
theorem cpt_move :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) move :=
  cptc (cpt_pairB2 (cpt_comp cpt_unpairB1 cpt_dropL)
    (cpt_app2 cpt_unpairB2 (cpt_comp cpt_unpairB1 cpt_headL))) (fun _ => rfl)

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_38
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

private theorem wm__gh_jkivilin_ad93b6b6_38 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_39

private theorem wm__gh_jkivilin_ad93b6b6_39 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_40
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

private theorem wm__gh_jkivilin_ad93b6b6_40 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_41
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

private theorem wm__gh_jkivilin_ad93b6b6_41 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_42
private theorem wm__gh_jkivilin_ad93b6b6_42 : True := trivial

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
inductive GS : Type
  | U | G | O0 | O1F | O1T | O2 | IL | NA | NB | D
  deriving DecidableEq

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_43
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

private theorem wm__gh_jkivilin_ad93b6b6_43 : True := trivial

theorem runV_rej (r : List Bool) : runV VS.Rej r = VS.Rej := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [δv] using ih

theorem runV_acc (r : List Bool) (h : runV VS.Acc r = VS.Acc) : r = [] := by
  cases r with
  | nil => rfl
  | cons b r => simp [δv, runV_rej] at h

/-! ### The last bit of a number -/

/-- The inside-a-number state after the bits `L`. -/
def lastSt : NSt → List Bool → NSt
  | st, [] => st
  | _, b :: L => lastSt (bitSt b) L

theorem lastSt_ne_nil (L : List Bool) (hL : L ≠ []) (st st' : NSt) :
    lastSt st L = lastSt st' L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b L => rfl

theorem exists_bits (L : List Bool) (h : lastSt NSt.e L ≠ NSt.f) : ∃ k, Nat.bits k = L := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons b L ih =>
    by_cases hL : L = []
    · subst hL
      cases b
      · simp [lastSt, bitSt] at h
      · exact ⟨1, by decide⟩
    · have h' : lastSt NSt.e L ≠ NSt.f := by
        rw [lastSt_ne_nil L hL NSt.e (bitSt b)]
        exact h
      obtain ⟨k, hk⟩ := ih h'
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        exact hL hk
      refine ⟨Nat.bit b k, ?_⟩
      rw [Nat.bits_append_bit k b (fun h0 => absurd h0 hk0), hk]

/-! ### Soundness -/

theorem sound_N (r : List Bool) :
    (∀ (c : Ctx) (st : NSt), runV (VS.N c st) r = VS.Acc →
      ∃ (L r' : List Bool), r = (L.flatMap fun b => [true, b]) ++ false :: r' ∧
        lastSt st L ≠ NSt.f ∧ runV (retV c) r' = VS.Acc) ∧
    (∀ c : Ctx, runV (VS.NB c) r = VS.Acc →
      ∃ (b : Bool) (L r' : List Bool), r = b :: ((L.flatMap fun b => [true, b]) ++ false :: r') ∧
        lastSt (bitSt b) L ≠ NSt.f ∧ runV (retV c) r' = VS.Acc) := by
  induction r with
  | nil =>
    refine ⟨fun c st h => ?_, fun c h => ?_⟩ <;> simp at h
  | cons a r ih =>
    refine ⟨fun c st h => ?_, fun c h => ?_⟩
    · cases a with
      | true =>
        obtain ⟨b, L, r', rfl, hL, hr⟩ := ih.2 c (by simpa [δv] using h)
        exact ⟨b :: L, r', by simp, by simpa [lastSt] using hL, hr⟩
      | false =>
        cases st with
        | f => simp [δv, runV_rej] at h
        | e => exact ⟨[], r, by simp, by simp [lastSt], by simpa [δv] using h⟩
        | t => exact ⟨[], r, by simp, by simp [lastSt], by simpa [δv] using h⟩
    · obtain ⟨L, r', rfl, hL, hr⟩ := ih.1 c (bitSt a) (by simpa [δv] using h)
      exact ⟨a, L, r', rfl, hL, hr⟩

theorem sound_nat (c : Ctx) (r : List Bool) (h : runV (VS.N c NSt.e) r = VS.Acc) :
    ∃ (k : ℕ) (r' : List Bool), r = encodeNat k ++ r' ∧ runV (retV c) r' = VS.Acc := by
  obtain ⟨L, r', rfl, hL, hr⟩ := (sound_N r).1 c NSt.e h
  obtain ⟨k, rfl⟩ := exists_bits L hL
  exact ⟨k, r', by simp [encodeNat], hr⟩

theorem sound_I2 (r : List Bool) (h : runV VS.I2 r = VS.Acc) :
    ∃ r', r = false :: r' ∧ runV VS.G r' = VS.Acc := by
  cases r with
  | nil => simp at h
  | cons a r =>
    cases a
    · exact ⟨r, rfl, by simpa [δv] using h⟩
    · simp [δv, runV_rej] at h

theorem sound_I1 (r : List Bool) (h : runV VS.I1 r = VS.Acc) :
    ∃ (ins : List ℕ) (r' : List Bool), r = encodeList encodeNat ins ++ r' ∧ ins.length ≤ 1 ∧
      runV VS.G r' = VS.Acc := by
  cases r with
  | nil => simp at h
  | cons a r =>
    cases a
    · exact ⟨[], r, by simp [encodeList], by simp, by simpa [δv] using h⟩
    · obtain ⟨k, r1, rfl, h1⟩ := sound_nat Ctx.i2 r (by simpa [δv] using h)
      obtain ⟨r', rfl, h2⟩ := sound_I2 r1 h1
      exact ⟨[k], r', by simp [encodeList], by simp, h2⟩

theorem sound_I0 (r : List Bool) (h : runV VS.I0 r = VS.Acc) :
    ∃ (ins : List ℕ) (r' : List Bool), r = encodeList encodeNat ins ++ r' ∧ ins.length ≤ 2 ∧
      runV VS.G r' = VS.Acc := by
  cases r with
  | nil => simp at h
  | cons a r =>
    cases a
    · exact ⟨[], r, by simp [encodeList], by simp, by simpa [δv] using h⟩
    · obtain ⟨k, r1, rfl, h1⟩ := sound_nat Ctx.i1 r (by simpa [δv] using h)
      obtain ⟨ins, r', rfl, hl, h2⟩ := sound_I1 r1 h1
      refine ⟨k :: ins, r', by simp [encodeList], by simp; omega, h2⟩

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_44
  | cons b L ih => cases m <;> simp_all [fstRun, δe, nxt, outE]

private theorem wm__gh_jkivilin_ad93b6b6_44 : True := trivial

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
      simp [vOf, gval, fl, te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList,
        te_cp, te_nat1, lk_bits, GateOp.eval]
  | [a, b], _ =>
    rcases hop with rfl | rfl | rfl <;>
      simp [vOf, gval, fl, te, fstRun, δe, nxt, outE, encodeGate, encodeGateOp, encodeList,
        te_cp, te_nat1, te_nat2, lk_bits, GateOp.eval]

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_45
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

/-- The number of an output bit. -/
def bitCode (b : Bool) : ℕ := if b then 1 else 0

private theorem wm__gh_jkivilin_ad93b6b6_45 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_46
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

private theorem wm__gh_jkivilin_ad93b6b6_46 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_47
noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin

/-- The flattened statement list of a machine: the blocks of all labels. -/
noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten

private theorem wm__gh_jkivilin_ad93b6b6_47 : True := trivial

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
  k₀ := tm.k₀
  inSym n := eIn.symm (decide (n = 1))
  k₁ := tm.k₁
  outBit y := bitCode (eOut y)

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

/-- The instruction at the program counter: empty outside the program. -/
def fetch (ps pc : List Bool) : List Bool := takeL (dropL^[pc.tail.length] ps)

/-- The opcode, as `un (opcode + 1)`. -/
def fOp (I : List Bool) : List Bool := hd I

/-- The stack index, in unary. -/
def fK (I : List Bool) : List Bool := (hd (dropN I)).tail

/-- The row width, in unary. -/
def fW (I : List Bool) : List Bool := (hd (dropN (dropN I))).tail

/-- The first target, as a program counter string. -/
def fN1 (I : List Bool) : List Bool := hd (dropN (dropN (dropN I)))

/-- The second target, as a program counter string. -/
def fN2 (I : List Bool) : List Bool := hd (dropN (dropN (dropN (dropN I))))

/-- The table. -/
def fTb (I : List Bool) : List Bool := dropN (dropN (dropN (dropN (dropN I))))

/-- Table lookup at the index `idx.length`, in unary, with default `0`. -/
def lookup (tb idx : List Bool) : List Bool := (hd (dropN^[idx.length] tb)).tail

/-- The pair (stack `kf.length` and the following ones, the stacks before it). -/
def splitK (kf sk : List Bool) : List Bool := move^[kf.length] (pairB sk [])

/-! ## The three outputs -/

/-- The new program counter string, by cases on the opcode string `o`. -/
def pcSel (pc o n1 n2 valS : List Bool) : List Bool :=
  sel pc pc (sel o [] (sel o.tail n1 (sel o.tail.tail n1 (sel o.tail.tail.tail n1
    (sel o.tail.tail.tail.tail n1 (sel o.tail.tail.tail.tail.tail (sel valS n2 n1)
      (sel o.tail.tail.tail.tail.tail.tail (true :: valS) [])))))))

/-- The new state string, by cases on the opcode string `o`. -/
def stSel (pc o st valS valT : List Bool) : List Bool :=
  sel pc st (sel o st (sel o.tail st (sel o.tail.tail valT (sel o.tail.tail.tail valT
    (sel o.tail.tail.tail.tail valS st)))))

/-- The new stacks string, by cases on the opcode string `o`. -/
def skSel (pc o sk r d pushed : List Bool) : List Bool :=
  sel pc sk (sel o sk (sel o.tail (sel r d (d ++ (pushed ++ r)))
    (sel o.tail.tail (d ++ popT r) sk)))

/-- The new program counter string. -/
def pcOut (ps pc st : List Bool) : List Bool :=
  pcSel pc (fOp (fetch ps pc)) (fN1 (fetch ps pc)) (fN2 (fetch ps pc))
    (lookup (fTb (fetch ps pc)) st)

/-- The new state string. -/
def stOut (ps pc st sk : List Bool) : List Bool :=
  stSel pc (fOp (fetch ps pc)) st (lookup (fTb (fetch ps pc)) st)
    (lookup (fTb (fetch ps pc))
      (mulU st (fW (fetch ps pc)) ++ hd (unpairB (splitK (fK (fetch ps pc)) sk)).1))

/-- The new stacks string. -/
def skOut (ps pc st sk : List Bool) : List Bool :=
  skSel pc (fOp (fetch ps pc)) sk (unpairB (splitK (fK (fetch ps pc)) sk)).1
    (unpairB (splitK (fK (fetch ps pc)) sk)).2
    (true :: lookup (fTb (fetch ps pc)) st ++ [false])

/-- The string-level step, on program, program counter, state and stacks. -/
def sstepParts (ps pc st sk : List Bool) : List Bool :=
  pairB ps (pairB (pcOut ps pc st) (pairB (stOut ps pc st sk) (skOut ps pc st sk)))

/-- The string-level step. -/
def sstep (y : List Bool) : List Bool :=
  sstepParts (unpairB y).1 (unpairB (unpairB y).2).1 (unpairB (unpairB (unpairB y).2).2).1
    (unpairB (unpairB (unpairB y).2).2).2

/-! ## Correctness on encodings -/

theorem fetch_encP (P : List Instr) (n : ℕ) :
    fetch (encP P) (un (n + 1)) = match P[n]? with
      | none => []
      | some i => encNs (instrNs i) := by
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_48
  rw [fetch, un_succ, List.tail_cons, un_length]
  exact fetch_spec P n

private theorem wm__gh_jkivilin_ad93b6b6_48 : True := trivial

theorem lookup_encNs (tbl : List ℕ) (i : List Bool) :
    lookup (encNs tbl) i = un (tbl.getD i.length 0) := lookup_spec _ _

theorem splitK_encLL (k : ℕ) (S : List (List ℕ)) :
    unpairB (splitK (un k) (encLL S)) = (encLL (S.drop k), encLL (S.take k)) := by
  rw [splitK, un_length, move_iter_encLL, unpairB_pairB, List.nil_append]

section fields

variable (a b c d e : ℕ) (tbl : List ℕ)

theorem fOp_enc : fOp (encNs (a :: b :: c :: d :: e :: tbl)) = un (a + 1) := by simp [fOp]

theorem fK_enc : fK (encNs (a :: b :: c :: d :: e :: tbl)) = un b := by simp [fK, un_succ]

theorem fW_enc : fW (encNs (a :: b :: c :: d :: e :: tbl)) = un c := by simp [fW, un_succ]

theorem fN1_enc : fN1 (encNs (a :: b :: c :: d :: e :: tbl)) = un (d + 1) := by simp [fN1]

theorem fN2_enc : fN2 (encNs (a :: b :: c :: d :: e :: tbl)) = un (e + 1) := by simp [fN2]

theorem fTb_enc : fTb (encNs (a :: b :: c :: d :: e :: tbl)) = encNs tbl := by simp [fTb]

end fields

theorem sel_un (n : ℕ) (a b : List Bool) : sel (un n) a b = if n = 0 then a else b := by
  cases n <;> simp [un_succ]

/-- The three outputs compute the step. -/
theorem out_spec (P : List Instr) (pc : Option ℕ) (v : ℕ) (S : List (List ℕ)) :
    pcOut (encP P) (encPc pc) (un v) = encPc (step P ⟨pc, v, S⟩).pc ∧
    stOut (encP P) (encPc pc) (un v) (encLL S) = un (step P ⟨pc, v, S⟩).state ∧
    skOut (encP P) (encPc pc) (un v) (encLL S) = encLL (step P ⟨pc, v, S⟩).stk := by
  cases pc with
  | none => simp [pcOut, stOut, skOut, pcSel, stSel, skSel, encPc, step]
  | some n =>
    have hf := fetch_encP P n
    simp only [pcOut, stOut, skOut, encPc, step]
    cases h : P[n]? with
    | none =>
      rw [h] at hf
      simp only [hf]
      simp [pcSel, stSel, skSel, fOp, un_succ]
    | some i =>
      rw [h] at hf
      simp only [hf]
      cases i with
      | push k tbl next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · have := ins_spec [tbl.getD v 0] S k
          simp only [encNs_cons, encN, encNs_nil, List.append_nil,
            un_succ, List.cons_append] at this
          simpa [skSel, un_succ] using this
      | pop k tbl w next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length, hd_drop_encLL,
          List.length_append, mulU]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ, pop_spec]
      | peek k tbl w next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length, hd_drop_encLL,
          List.length_append, mulU]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | load tbl next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | branch tbl next₁ next₂ =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp only [pcSel, sel_un]
          by_cases hz : tbl[v]?.getD 0 = 0 <;> simp [hz, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | goto tbl =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | halt =>
        simp only [instrNs, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]

/-- The string-level step commutes with the step of the machine. -/
theorem sstep_encCfg (P : List Instr) (cfg : Cfg) :
    sstep (encCfg P cfg) = encCfg P (step P cfg) := by
  obtain ⟨pc, v, S⟩ := cfg
  obtain ⟨h1, h2, h3⟩ := out_spec P pc v S
  simp only [sstep, encCfg, unpairB_pairB, sstepParts, h1, h2, h3]

theorem sstep_iter (P : List Instr) (cfg : Cfg) (t : ℕ) :
    sstep^[t] (encCfg P cfg) = encCfg P ((step P)^[t] cfg) := by
  induction t generalizing cfg with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sstep_encCfg, ih]

/-! ## The measure, on all strings -/

theorem tail_length_le (s : List Bool) : s.tail.length ≤ s.length := by simp

theorem fetch_length (ps pc : List Bool) : (fetch ps pc).length ≤ ps.length :=
  (takeL_length _).trans (iter_length dropL dropL_length _ _)

theorem lookup_length (tb idx : List Bool) : (lookup tb idx).length ≤ tb.length :=
  (tail_length_le _).trans ((hd_length _).trans (iter_length dropN dropN_length _ _))

theorem fN1_length (I : List Bool) : (fN1 I).length ≤ I.length :=
  (hd_length _).trans ((dropN_length _).trans ((dropN_length _).trans (dropN_length _)))

theorem fN2_length (I : List Bool) : (fN2 I).length ≤ I.length :=
  (hd_length _).trans ((dropN_length _).trans ((dropN_length _).trans
    ((dropN_length _).trans (dropN_length _))))

theorem fTb_length (I : List Bool) : (fTb I).length ≤ I.length :=
  (dropN_length _).trans ((dropN_length _).trans ((dropN_length _).trans
    ((dropN_length _).trans (dropN_length _))))

theorem pcOut_length (ps pc st : List Bool) :
    (pcOut ps pc st).length ≤ pc.length + ps.length + 1 := by
  have h0 := fetch_length ps pc
  have h1 := fN1_length (fetch ps pc)
  have h2 := fN2_length (fetch ps pc)
  have h3 := (lookup_length (fTb (fetch ps pc)) st).trans (fTb_length _)
  unfold pcOut pcSel
  repeat' apply sel_length
  all_goals (try simp only [List.length_cons, List.length_nil]); omega

theorem stOut_length (ps pc st sk : List Bool) :
    (stOut ps pc st sk).length ≤ st.length + ps.length := by
  have h0 := fetch_length ps pc
  have h3 := fun idx => (lookup_length (fTb (fetch ps pc)) idx).trans (fTb_length _)
  have h4 := h3 st
  have h5 := h3 (mulU st (fW (fetch ps pc)) ++ hd (unpairB (splitK (fK (fetch ps pc)) sk)).1)
  unfold stOut stSel
  repeat' apply sel_length
  all_goals omega

theorem skOut_length (ps pc st sk : List Bool) :
    (skOut ps pc st sk).length ≤ sk.length + ps.length + 2 := by
  have h0 := fetch_length ps pc
  have h3 := (lookup_length (fTb (fetch ps pc)) st).trans (fTb_length _)
  obtain ⟨d', e1, e2⟩ := move_iter (fK (fetch ps pc)).length sk []
  have e3 : unpairB (splitK (fK (fetch ps pc)) sk) = (dropL^[(fK (fetch ps pc)).length] sk, d') := by
    rw [splitK, e1, unpairB_pairB]
  have h6 := popT_length (dropL^[(fK (fetch ps pc)).length] sk)
  unfold skOut skSel
  rw [e3]
  repeat' apply sel_length
  all_goals simp only [List.length_cons, List.length_nil, List.length_append] at *; omega

/-- The measure: a multiple of the length of the program part. -/
def smeasure (y : List Bool) : ℕ := 5 * (unpairB y).1.length + 7

theorem smeasure_sstep (y : List Bool) : smeasure (sstep y) ≤ smeasure y := by
  simp [smeasure, sstep, sstepParts, unpairB_pairB]

theorem sstep_length (y : List Bool) : (sstep y).length ≤ y.length + smeasure y := by
  have a1 := unpairB_length y
  have a2 := unpairB_length (unpairB y).2
  have a3 := unpairB_length (unpairB (unpairB y).2).2
  have b1 := pcOut_length (unpairB y).1 (unpairB (unpairB y).2).1
    (unpairB (unpairB (unpairB y).2).2).1
  have b2 := stOut_length (unpairB y).1 (unpairB (unpairB y).2).1
    (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB (unpairB y).2).2).2
  have b3 := skOut_length (unpairB y).1 (unpairB (unpairB y).2).1
    (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB (unpairB y).2).2).2
  simp only [sstep, sstepParts, pairB_length, smeasure]
  omega

theorem smeasure_le (y : List Bool) : smeasure y ≤ 7 * y.length + 7 := by
  have a1 := unpairB_length y
  simp only [smeasure]
  omega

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

/-- The number of stacks, in unary. -/
def hNst (h : List Bool) : List Bool := (hd h).tail

/-- The initial program counter string. -/
def hPc (h : List Bool) : List Bool := hd (dropN h)

/-- The initial state, in unary. -/
def hSt (h : List Bool) : List Bool := (hd (dropN (dropN h))).tail

/-- The input stack, in unary. -/
def hKin (h : List Bool) : List Bool := (hd (dropN (dropN (dropN h)))).tail

/-- The output stack, in unary. -/
def hKout (h : List Bool) : List Bool := (hd (dropN (dropN (dropN (dropN h))))).tail

/-- Insert numbers on top of the stack `kf.length`; nothing happens outside the range. -/
def insK (kf new sk : List Bool) : List Bool :=
  sel (unpairB (splitK kf sk)).1 (unpairB (splitK kf sk)).2
    ((unpairB (splitK kf sk)).2 ++ (new ++ (unpairB (splitK kf sk)).1))

/-- The input symbols: the bits of `x` numbered `0` and `1`, then those of `w` numbered `2`
and `3`. -/
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_49
def inSyms (x w : List Bool) : List Bool := bump (spread x) ++ bump (bump (bump (spread w)))

/-- The initial configuration string, from the code string, the input and the witness. -/
def initS (cs x w : List Bool) : List Bool :=
  pairB (unpairB cs).1 (pairB (hPc (unpairB cs).2) (pairB (hSt (unpairB cs).2)
    (insK (hKin (unpairB cs).2) (inSyms x w) (blank (hNst (unpairB cs).2)))))

/-- The configuration string is halted. -/
def haltedS (y : List Bool) : Bool := (unpairB (unpairB y).2).1.isEmpty

/-- The stacks part of a configuration string. -/
def stkS (y : List Bool) : List Bool := (unpairB (unpairB (unpairB y).2).2).2

/-- The stack `kout.length` is exactly `[1]`. -/
def outOne (kout sk : List Bool) : Bool :=
  decide ((dropL^[kout.length] sk).take 4 = [true, true, false, false])

/-- The verification function: `p = (z, w)` where `z` is the pair of a code string and the pair
of an input and a budget. -/
def V (p : List Bool × List Bool) : Bool :=
  decide (p.2.length ≤ (unpairB (unpairB p.1).2).2.length) &&
    (haltedS (sstep^[(unpairB (unpairB p.1).2).2.length]
      (initS (unpairB p.1).1 (unpairB (unpairB p.1).2).1 p.2)) &&
    outOne (hKout (unpairB (unpairB p.1).1).2)
      (stkS (sstep^[(unpairB (unpairB p.1).2).2.length]
        (initS (unpairB p.1).1 (unpairB (unpairB p.1).2).1 p.2))))

private theorem wm__gh_jkivilin_ad93b6b6_49 : True := trivial

theorem getD_replicate_nil (n k : ℕ) : (List.replicate n ([] : List ℕ)).getD k [] = [] := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => cases k with
    | zero => simp [List.replicate_succ]
    | succ k => simpa [List.replicate_succ] using ih k

theorem insK_spec (k : ℕ) (l : List ℕ) (S : List (List ℕ)) :
    insK (un k) (encNs l) (encLL S) = encLL (S.set k (l ++ S.getD k [])) := by
  rw [insK, splitK_encLL, ins_spec]

theorem inSyms_spec (x w : List Bool) :
    inSyms x w = encNs ((x.map fun b => cond b 1 0) ++ w.map fun b => cond b 3 2) := by
  rw [inSyms, inX_spec, inW_spec, encNs_append]

theorem initS_spec (c : Code) (x w : List Bool) :
    initS (encCode c) x w =
      encCfg c.prog (c.init ((x.map fun b => cond b 1 0) ++ w.map fun b => cond b 3 2)) := by
  have h1 : hNst (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un c.nstk := by
    simp [hNst, un_succ]
  have h2 : hPc (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un (c.pc₀ + 1) := by
    simp [hPc]
  have h3 : hSt (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un c.state₀ := by
    simp [hSt, un_succ]
  have h4 : hKin (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un c.kin := by
    simp [hKin, un_succ]
  simp only [initS, encCode, unpairB_pairB, h1, h2, h3, h4, blank_un, inSyms_spec, insK_spec,
    getD_replicate_nil, List.append_nil, encCfg, Code.init, encPc]

theorem haltedS_encCfg (P : List Instr) (cfg : Cfg) :
    haltedS (encCfg P cfg) = true ↔ cfg.pc = none := by
  obtain ⟨pc, v, S⟩ := cfg
  cases pc <;> simp [haltedS, encCfg, unpairB_pairB, encPc, un_succ]

theorem stkS_encCfg (P : List Instr) (cfg : Cfg) : stkS (encCfg P cfg) = encLL cfg.stk := by
  simp [stkS, encCfg, unpairB_pairB]

theorem outOne_spec (k : ℕ) (S : List (List ℕ)) :
    outOne (un k) (encLL S) = true ↔ S.getD k [] = [1] := by
  rw [outOne, un_length, dropL_iter_encLL, decide_eq_true_eq]
  induction S generalizing k with
  | nil => simp
  | cons a S ih =>
    cases k with
    | zero =>
      rcases a with _ | ⟨s, a⟩
      · simp [encLL_cons]
      · rcases s with _ | _ | s
        · simp [encLL_cons, encNs_cons, encN, un_succ]
        · rcases a with _ | ⟨s', a⟩
          · simp [encLL_cons, encNs_cons, encN, un_succ]
          · simp [encLL_cons, encNs_cons, encN, un_succ]
        · simp [encLL_cons, encNs_cons, encN, un_succ]
    | succ k => simpa using ih k

/-- Correctness of the verification function. -/
theorem V_spec (c : Code) (x w : List Bool) (t : ℕ) :
    V (pairB (encCode c) (pairB x (un t)), w) = true ↔
      (w.length ≤ t ∧ c.outputsWithin
        (x.map (fun b => cond b 1 0) ++ w.map (fun b => cond b 3 2)) t [1]) := by
  have h5 : hKout (unpairB (encCode c)).2 = un c.kout := by
    simp [hKout, encCode, unpairB_pairB, un_succ]
  simp only [V, unpairB_pairB, un_length, initS_spec, sstep_iter, h5, Bool.and_eq_true,
    decide_eq_true_eq, haltedS_encCfg, stkS_encCfg, outOne_spec, Code.outputsWithin, Code.run]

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

private theorem cptv {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

/-! ### Header fields -/

private theorem cpt_hNst {f : List Bool → List Bool} (hf : CPT f) :
    CPT (fun s => hNst (f s)) :=
  cptv (cpt_comp (cpt_comp hf cpt_hd) cpt_tail) (fun _ => rfl)

private theorem cpt_hPc {f : List Bool → List Bool} (hf : CPT f) :
    CPT (fun s => hPc (f s)) :=
  cptv (cpt_comp (cpt_comp hf cpt_dropN) cpt_hd) (fun _ => rfl)

private theorem cpt_hSt {f : List Bool → List Bool} (hf : CPT f) :
    CPT (fun s => hSt (f s)) :=
  cptv (cpt_comp (cpt_comp (cpt_comp (cpt_comp hf cpt_dropN) cpt_dropN) cpt_hd) cpt_tail)
    (fun _ => rfl)

private theorem cpt_hKin {f : List Bool → List Bool} (hf : CPT f) :
    CPT (fun s => hKin (f s)) :=
  cptv (cpt_comp (cpt_comp (cpt_comp (cpt_comp (cpt_comp hf cpt_dropN) cpt_dropN) cpt_dropN)
    cpt_hd) cpt_tail) (fun _ => rfl)

private theorem cpt_hKout {f : List Bool → List Bool} (hf : CPT f) :
    CPT (fun s => hKout (f s)) :=
  cptv (cpt_comp (cpt_comp (cpt_comp (cpt_comp (cpt_comp (cpt_comp hf cpt_dropN) cpt_dropN)
    cpt_dropN) cpt_dropN) cpt_hd) cpt_tail) (fun _ => rfl)

/-! ### Iterations -/

/-- Iterating a function that grows by at most one symbol. -/
private theorem cpt_iterLen1 {g cnt arg : List Bool → List Bool} (hg : CPT g)
    (hgl : ∀ s, (g s).length ≤ s.length + 1) (hcnt : CPT cnt) (harg : CPT arg) :
    CPT (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c 1 hgl
  exact cptv (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)

/-- Iterating the step. -/
private theorem cpt_iterS (hstep : CPT sstep) {cnt arg : List Bool → List Bool}
    (hcnt : CPT cnt) (harg : CPT arg) :
    CPT (fun s => sstep^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hstep
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => sstep^[p.2.length] p.1) :=
    Iter.iter_polyTime_measure sstep c smeasure 7 smeasure_sstep sstep_length smeasure_le
  exact cptv (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)

/-! ### The initial configuration -/

private theorem cpt_splitK_v {kf sk : List Bool → List Bool} (hkf : CPT kf) (hsk : CPT sk) :
    CPT (fun s => splitK (kf s) (sk s)) :=
  cptv (cpt_iterLen1 cpt_move move_length hkf (cpt_pairB2 hsk (cpt_const [])))
    (fun _ => rfl)

private theorem cpt_insK {kf new sk : List Bool → List Bool} (hkf : CPT kf) (hnew : CPT new)
    (hsk : CPT sk) : CPT (fun s => insK (kf s) (new s) (sk s)) := by
  have h := cpt_splitK_v hkf hsk
  have h1 := cpt_comp h cpt_unpairB1
  have h2 := cpt_comp h cpt_unpairB2
  exact cptv (cpt_sel h1 h2 (cpt_app2 h2 (cpt_app2 hnew h1))) (fun _ => rfl)

private theorem cpt_inSyms {x w : List Bool → List Bool} (hx : CPT x) (hw : CPT w) :
    CPT (fun s => inSyms (x s) (w s)) :=
  cptv (cpt_app2 (cpt_comp (cpt_comp hx cpt_spread) cpt_bump)
    (cpt_comp (cpt_comp (cpt_comp (cpt_comp hw cpt_spread) cpt_bump) cpt_bump) cpt_bump))
    (fun _ => rfl)

private theorem cpt_initS {cs x w : List Bool → List Bool} (hcs : CPT cs) (hx : CPT x)
    (hw : CPT w) : CPT (fun s => initS (cs s) (x s) (w s)) := by
  have h1 := cpt_comp hcs cpt_unpairB1
  have h2 := cpt_comp hcs cpt_unpairB2
  exact cptv (cpt_pairB2 h1 (cpt_pairB2 (cpt_hPc h2) (cpt_pairB2 (cpt_hSt h2)
    (cpt_insK (cpt_hKin h2) (cpt_inSyms hx hw) (cpt_comp (cpt_hNst h2) cpt_blank)))))
    (fun _ => rfl)

private theorem cpt_stkS {f : List Bool → List Bool} (hf : CPT f) :
    CPT (fun s => stkS (f s)) :=
  cptv (cpt_comp (cpt_comp (cpt_comp hf cpt_unpairB2) cpt_unpairB2) cpt_unpairB2)
    (fun _ => rfl)

/-! ### The test on the first four symbols -/

private inductive O4 : Type
  | s0 | s1 | s2 | s3 | ok | bad
  deriving DecidableEq

private instance : Fintype O4 :=
  Fintype.ofList [.s0, .s1, .s2, .s3, .ok, .bad] (fun x => by cases x <;> simp)

private def o4D : O4 → Bool → O4 × Option Bool
  | .s0, true => (.s1, none)
  | .s1, true => (.s2, none)
  | .s2, false => (.s3, none)
  | .s3, false => (.ok, none)
  | .ok, _ => (.ok, none)
  | _, _ => (.bad, none)

private def o4F : O4 → Option Bool
  | .ok => some true
  | _ => none

private theorem o4_ok (l : List Bool) : fstRun o4D o4F .ok l = [true] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, o4D, ih]

private theorem o4_bad (l : List Bool) : fstRun o4D o4F .bad l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, o4D, ih]

private theorem o4_run (l : List Bool) :
    fstRun o4D o4F .s0 l = if l.take 4 = [true, true, false, false] then [true] else [] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [fstRun, o4F]
  · cases a <;> simp [fstRun, o4D, o4F]
  · cases a <;> cases b <;> simp [fstRun, o4D, o4F]
  · cases a <;> cases b <;> cases c <;> simp [fstRun, o4D, o4F]
  · cases a <;> cases b <;> cases c <;> cases d <;> simp [fstRun, o4D, o4_ok, o4_bad]

private theorem cpt_o4 :
    CPT (fun l : List Bool => if l.take 4 = [true, true, false, false] then [true] else []) :=
  fst_polyTime _ _ _ o4D o4F .s0 (fun s => (o4_run s).symm)

/-! ### From a flag string to a decision bit -/

private theorem ne_true (l : List Bool) :
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_50
    fstRun (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool))) (fun q => some q) true l =
      [true] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, ih]

private theorem wm__gh_jkivilin_ad93b6b6_50 : True := trivial

private theorem cpt_ne :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun l : List Bool => !l.isEmpty) :=
  fst_polyTime _ _ _ (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool)))
    (fun q => some q) false (fun l => by
      cases l with
      | nil => rfl
      | cons b l => simp [fstRun, ne_true, Computability.encodeBool])

private theorem comb (a : Bool) (A : List Bool) (p : Prop) [Decidable p] :
    (!(sel (if a then [true] else []) []
      (sel (sel A [true] []) [] (sel (if p then [true] else []) [] [true]))).isEmpty) =
      (a && (A.isEmpty && decide p)) := by
  cases a <;> cases A <;> by_cases h : p <;> simp [sel, h]

/-! ### The verification function -/

private theorem cpt_VS (hstep : CPT sstep) :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun s : List Bool => V ((unpairB s).1, (unpairB s).2)) := by
  have hz : CPT (fun s => (unpairB s).1) := cpt_unpairB1
  have hw : CPT (fun s => (unpairB s).2) := cpt_unpairB2
  have hcs : CPT (fun s => (unpairB (unpairB s).1).1) :=
    cptv (cpt_comp hz cpt_unpairB1) (fun _ => rfl)
  have hr : CPT (fun s => (unpairB (unpairB s).1).2) :=
    cptv (cpt_comp hz cpt_unpairB2) (fun _ => rfl)
  have hx : CPT (fun s => (unpairB (unpairB (unpairB s).1).2).1) :=
    cptv (cpt_comp hr cpt_unpairB1) (fun _ => rfl)
  have hb : CPT (fun s => (unpairB (unpairB (unpairB s).1).2).2) :=
    cptv (cpt_comp hr cpt_unpairB2) (fun _ => rfl)
  have hit := cpt_iterS hstep hb (cpt_initS hcs hx hw)
  have hc2 : CPT (fun s => (unpairB (unpairB (unpairB s).1).1).2) :=
    cptv (cpt_comp hcs cpt_unpairB2) (fun _ => rfl)
  have hko := cpt_hKout hc2
  have hD := cpt_iterLen cpt_dropL dropL_length hko (cpt_stkS hit)
  have f3 := cpt_comp hD cpt_o4
  have hA := cpt_comp (cpt_comp hit cpt_unpairB2) cpt_unpairB1
  have f2 := cpt_sel hA (cpt_const [true]) (cpt_const [])
  have f1 := cpt_bitFlag (cpt_comp (cpt_pair hb hw) LenCmp.lenLE_polyTime)
  have all := cpt_sel f1 (cpt_const []) (cpt_sel f2 (cpt_const [])
    (cpt_sel f3 (cpt_const []) (cpt_const [true])))
  exact cptv (cpt_comp all cpt_ne) (fun s => comb _ _ _)

/-- The verification function is polynomial-time computable, given that the step is. -/
theorem cpt_V (hstep : PEqualNP.Library.ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) sstep) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      Computability.encodeBool V :=
  cptv (cpt_comp cpt_pairB (cpt_VS hstep)) (fun p => by
    obtain ⟨z, w⟩ := p
    simp only [unpairB_pairB])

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

private theorem cptE {f f' : List Bool → List Bool} (h : CPTs f) (e : ∀ a, f a = f' a) :
    CPTs f' := by
  obtain rfl : f = f' := funext e
  exact h

/-! ### Unary primitives after a function -/

theorem cpt_hd1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun y => hd (f y)) :=
  cpt_comp hf cpt_hd

theorem cpt_dropN1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun y => dropN (f y)) :=
  cpt_comp hf cpt_dropN

theorem cpt_tail1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun y => (f y).tail) :=
  cpt_comp hf cpt_tail

theorem cpt_takeL1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun y => takeL (f y)) :=
  cpt_comp hf cpt_takeL

theorem cpt_popT1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun y => popT (f y)) :=
  cpt_comp hf cpt_popT

theorem cpt_unpairB1_1 {f : List Bool → List Bool} (hf : CPTs f) :
    CPTs (fun y => (unpairB (f y)).1) :=
  cptE (cpt_comp hf cpt_unpairB1) (fun _ => rfl)

theorem cpt_unpairB2_1 {f : List Bool → List Bool} (hf : CPTs f) :
    CPTs (fun y => (unpairB (f y)).2) :=
  cptE (cpt_comp hf cpt_unpairB2) (fun _ => rfl)

/-- Putting a fixed symbol in front. -/
theorem cpt_cons1 (b : Bool) {f : List Bool → List Bool} (hf : CPTs f) :
    CPTs (fun y => b :: f y) :=
  cptE (cpt_app2 (cpt_const [b]) hf) (fun _ => rfl)

/-- Iterating a function that lengthens by at most a constant, a number of times given by a
second function. -/
theorem cpt_iterGrow {g cnt arg : List Bool → List Bool} (hg : CPTs g) (k : ℕ)
    (hgl : ∀ s, (g s).length ≤ s.length + k) (hcnt : CPTs cnt) (harg : CPTs arg) :
    CPTs (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c k hgl
  exact cptE (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)

/-! ### Reading an instruction -/

theorem cpt_fetch {ps pc : List Bool → List Bool} (hps : CPTs ps) (hpc : CPTs pc) :
    CPTs (fun y => fetch (ps y) (pc y)) := by
  unfold fetch
  exact cpt_takeL1 (cpt_iterLen cpt_dropL dropL_length (cpt_tail1 hpc) hps)

theorem cpt_fOp {I : List Bool → List Bool} (hI : CPTs I) : CPTs (fun y => fOp (I y)) := by
  unfold fOp
  exact cpt_hd1 hI

theorem cpt_fK {I : List Bool → List Bool} (hI : CPTs I) : CPTs (fun y => fK (I y)) := by
  unfold fK
  exact cpt_tail1 (cpt_hd1 (cpt_dropN1 hI))

theorem cpt_fW {I : List Bool → List Bool} (hI : CPTs I) : CPTs (fun y => fW (I y)) := by
  unfold fW
  exact cpt_tail1 (cpt_hd1 (cpt_dropN1 (cpt_dropN1 hI)))

theorem cpt_fN1 {I : List Bool → List Bool} (hI : CPTs I) : CPTs (fun y => fN1 (I y)) := by
  unfold fN1
  exact cpt_hd1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 hI)))

theorem cpt_fN2 {I : List Bool → List Bool} (hI : CPTs I) : CPTs (fun y => fN2 (I y)) := by
  unfold fN2
  exact cpt_hd1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 hI))))

theorem cpt_fTb {I : List Bool → List Bool} (hI : CPTs I) : CPTs (fun y => fTb (I y)) := by
  unfold fTb
  exact cpt_dropN1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 hI))))

theorem cpt_lookup {tb idx : List Bool → List Bool} (htb : CPTs tb) (hidx : CPTs idx) :
    CPTs (fun y => lookup (tb y) (idx y)) := by
  unfold lookup
  exact cpt_tail1 (cpt_hd1 (cpt_iterLen cpt_dropN dropN_length hidx htb))

theorem cpt_splitK {kf sk : List Bool → List Bool} (hkf : CPTs kf) (hsk : CPTs sk) :
    CPTs (fun y => splitK (kf y) (sk y)) := by
  unfold splitK
  exact cpt_iterGrow cpt_move 1 move_length hkf (cpt_pairB2 hsk (cpt_const []))

/-! ### The three selections -/

theorem cpt_pcSel {pc o n1 n2 valS : List Bool → List Bool} (hpc : CPTs pc) (ho : CPTs o)
    (hn1 : CPTs n1) (hn2 : CPTs n2) (hv : CPTs valS) :
    CPTs (fun y => pcSel (pc y) (o y) (n1 y) (n2 y) (valS y)) := by
  unfold pcSel
  have h1 := cpt_tail1 ho
  have h2 := cpt_tail1 h1
  have h3 := cpt_tail1 h2
  have h4 := cpt_tail1 h3
  have h5 := cpt_tail1 h4
  have h6 := cpt_tail1 h5
  exact cpt_sel hpc hpc (cpt_sel ho (cpt_const []) (cpt_sel h1 hn1 (cpt_sel h2 hn1
    (cpt_sel h3 hn1 (cpt_sel h4 hn1 (cpt_sel h5 (cpt_sel hv hn2 hn1)
      (cpt_sel h6 (cpt_cons1 true hv) (cpt_const []))))))))

theorem cpt_stSel {pc o st valS valT : List Bool → List Bool} (hpc : CPTs pc) (ho : CPTs o)
    (hst : CPTs st) (hvS : CPTs valS) (hvT : CPTs valT) :
    CPTs (fun y => stSel (pc y) (o y) (st y) (valS y) (valT y)) := by
  unfold stSel
  have h1 := cpt_tail1 ho
  have h2 := cpt_tail1 h1
  have h3 := cpt_tail1 h2
  have h4 := cpt_tail1 h3
  exact cpt_sel hpc hst (cpt_sel ho hst (cpt_sel h1 hst (cpt_sel h2 hvT (cpt_sel h3 hvT
    (cpt_sel h4 hvS hst)))))

theorem cpt_skSel {pc o sk r d pushed : List Bool → List Bool} (hpc : CPTs pc) (ho : CPTs o)
    (hsk : CPTs sk) (hr : CPTs r) (hd' : CPTs d) (hp : CPTs pushed) :
    CPTs (fun y => skSel (pc y) (o y) (sk y) (r y) (d y) (pushed y)) := by
  unfold skSel
  have h1 := cpt_tail1 ho
  have h2 := cpt_tail1 h1
  exact cpt_sel hpc hsk (cpt_sel ho hsk (cpt_sel h1
    (cpt_sel hr hd' (cpt_app2 hd' (cpt_app2 hp hr)))
    (cpt_sel h2 (cpt_app2 hd' (cpt_popT1 hr)) hsk)))

/-! ### The three outputs -/

theorem cpt_pcOut {ps pc st : List Bool → List Bool} (hps : CPTs ps) (hpc : CPTs pc)
    (hst : CPTs st) : CPTs (fun y => pcOut (ps y) (pc y) (st y)) := by
  unfold pcOut
  have hI := cpt_fetch hps hpc
  exact cpt_pcSel hpc (cpt_fOp hI) (cpt_fN1 hI) (cpt_fN2 hI) (cpt_lookup (cpt_fTb hI) hst)

theorem cpt_stOut {ps pc st sk : List Bool → List Bool} (hps : CPTs ps) (hpc : CPTs pc)
    (hst : CPTs st) (hsk : CPTs sk) : CPTs (fun y => stOut (ps y) (pc y) (st y) (sk y)) := by
  unfold stOut
  have hI := cpt_fetch hps hpc
  have hT := cpt_fTb hI
  exact cpt_stSel hpc (cpt_fOp hI) hst (cpt_lookup hT hst)
    (cpt_lookup hT (cpt_app2 (cpt_mulU2 hst (cpt_fW hI))
      (cpt_hd1 (cpt_unpairB1_1 (cpt_splitK (cpt_fK hI) hsk)))))

theorem cpt_skOut {ps pc st sk : List Bool → List Bool} (hps : CPTs ps) (hpc : CPTs pc)
    (hst : CPTs st) (hsk : CPTs sk) : CPTs (fun y => skOut (ps y) (pc y) (st y) (sk y)) := by
  unfold skOut
  have hI := cpt_fetch hps hpc
  have hS := cpt_splitK (cpt_fK hI) hsk
  exact cpt_skSel hpc (cpt_fOp hI) hsk (cpt_unpairB1_1 hS) (cpt_unpairB2_1 hS)
    (cpt_app2 (cpt_cons1 true (cpt_lookup (cpt_fTb hI) hst)) (cpt_const [false]))

theorem cpt_sstepParts {ps pc st sk : List Bool → List Bool} (hps : CPTs ps) (hpc : CPTs pc)
    (hst : CPTs st) (hsk : CPTs sk) :
    CPTs (fun y => sstepParts (ps y) (pc y) (st y) (sk y)) := by
  unfold sstepParts
  exact cpt_pairB2 hps (cpt_pairB2 (cpt_pcOut hps hpc hst)
    (cpt_pairB2 (cpt_stOut hps hpc hst hsk) (cpt_skOut hps hpc hst hsk)))

/-- The string-level step is polynomial-time computable. -/
theorem cpt_sstep : PEqualNP.Library.ComputableInPolyTime
    (fun x : List Bool => x) (fun x : List Bool => x) sstep := by
  have h2 : CPTs (fun y => (unpairB y).2) := cpt_unpairB2
  have h22 := cpt_unpairB2_1 h2
  have h : CPTs (fun y => sstepParts (unpairB y).1 (unpairB (unpairB y).2).1
      (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB (unpairB y).2).2).2) :=
    cpt_sstepParts cpt_unpairB1 (cpt_unpairB1_1 h2) (cpt_unpairB1_1 h22) (cpt_unpairB2_1 h22)
  exact h

end PEqualNP.Library.Universal

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_51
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

namespace PEqualNP.Library.Machines.ExpPad

open Turing

/-- Exponential padding: `2 ^ length` ones, a separator, then the input itself. -/
def expPad (x : List Bool) : List Bool := List.replicate (2 ^ x.length) true ++ false :: x

/-- The stacks of the padding machine. -/
inductive PadK
  | I | S | A | B | O
  deriving DecidableEq

private theorem wm__gh_jkivilin_ad93b6b6_51 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_52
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

private theorem wm__gh_jkivilin_ad93b6b6_52 : True := trivial

theorem unsaveLoop (a : List Bool) :
    ∀ (s o : List Bool) (st : Option Bool),
      padStep^[s.length + 1] (some ⟨some .unsave, st, pstk [] s a [] o⟩) =
        some ⟨some .fin, none, pstk [] [] a [] (false :: (s.reverse ++ o))⟩ := by
  intro s
  induction s with
  | nil => intro o st; simpa using unsave_nil st [] a [] o
  | cons y s ih =>
    intro o st
    rw [List.length_cons, Function.iterate_succ_apply, unsave_cons, ih]
    simp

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_53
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

namespace PEqualNP.Library.Helpers
open Turing PEqualNP.Library PEqualNP.Library.Machines

/-- An exponential beats a monomial somewhere above any threshold. -/
theorem exists_pow_lt (A D N : ℕ) : ∃ n : ℕ, N ≤ n ∧ A * n ^ D < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt D (show (1 : ℝ) < 2 by norm_num)
  have hpos : (0 : ℝ) < 1 / (A + 1) := by positivity
  have ev := (h.eventually (gt_mem_nhds hpos)).and (Filter.eventually_ge_atTop N)
  obtain ⟨n, hn, hN⟩ := ev.exists
  refine ⟨n, hN, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity)] at hn
  have : ((A * n ^ D : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ D := by positivity
    nlinarith
  exact_mod_cast this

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

/-- The query put to the interpreter, read off a padded string. -/
def expQ (s : List Bool) : List Bool :=
  pairB (unpairB (dropN s)).1 (pairB (dropN s) (hd s))

/-- The acceptance test of the diagonal language, on a padded string. -/
def expG (s : List Bool) : Bool := !V (expQ s, [])

private theorem wm__gh_jkivilin_ad93b6b6_53 : True := trivial

theorem hd_expPad (z : List Bool) : hd (expPad z) = un (2 ^ z.length) :=
  hd_un (2 ^ z.length) z

theorem dropN_expPad (z : List Bool) : dropN (expPad z) = z :=
  dropN_un (2 ^ z.length) z

theorem expQ_expPad (z : List Bool) :
    expQ (expPad z) = pairB (unpairB z).1 (pairB z (un (2 ^ z.length))) := by
  simp only [expQ, hd_expPad, dropN_expPad]

theorem expPad_length (z : List Bool) : (expPad z).length = 2 ^ z.length + z.length + 1 := by
  simp only [expPad, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- The query is polynomial-time computable from the padded string. -/
theorem cpt_expQ :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) expQ :=
  have h1 : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB (dropN s)).1) :=
    cpt_comp (g := fun s : List Bool => (unpairB s).1) cpt_dropN cpt_unpairB1
  cpt_pairB2 h1 (cpt_pairB2 cpt_dropN cpt_hd)

/-- The acceptance test is polynomial-time computable from the padded string. -/
theorem cpt_expG :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool expG := by
  have h1 : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun s : List Bool => V (expQ s, [])) :=
    cpt_comp (cpt_pair cpt_expQ (cpt_const [])) (cpt_V cpt_sstep)
  have h2 : ComputableInPolyTime Computability.encodeBool Computability.encodeBool
      (fun b : Bool => !b) :=
    filterMap_polyTime Computability.encodeBool Computability.encodeBool (fun b => !b)
      (fun b => some (!b)) (fun b => by cases b <;> rfl)
  exact cpt_comp (g := fun b : Bool => !b) h1 h2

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

/-- The diagonal test composed with padding runs within `2 ^ (n ^ k) + k` for some `k`. -/
theorem expG_time : ∃ k : ℕ, ComputableInTime (fun x : List Bool => x) Computability.encodeBool
    (fun z : List Bool => expG (expPad z)) (fun n : ℕ => 2 ^ (n ^ k) + k) := by
  obtain ⟨p, hp⟩ := time_of_polyTime cpt_expG
  obtain ⟨k, hk⟩ := expTime_bound p
  have h := comp_time (fun x : List Bool => x) (fun x : List Bool => x) Computability.encodeBool
    expPad expG (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) (fun n => p.eval n)
    (fun n => 2 ^ n + n + 1) expPad_time hp (fun _ _ hxy => eval_mono p hxy)
    (fun a => (expPad_length a).le)
  exact ⟨k, time_mono h hk⟩

/-- The clock `2 ^ m` dominates the simulated polynomial running time at some length `m` above
any threshold. -/
theorem exp_clock (d : ℕ) (T : Polynomial ℕ) (N : ℕ) :
    ∃ m, N + 1 ≤ m ∧ d * T.eval m + d ≤ 2 ^ m := by
  obtain ⟨j, hj⟩ := PEqualNP.Library.Helpers.polynomial_le_pow_add T
  obtain ⟨m, hm, hlt⟩ := PEqualNP.Library.Helpers.exists_pow_lt (d * (j + 2)) j (N + 1)
  refine ⟨m, hm, ?_⟩
  have hP : 1 ≤ m ^ j := Nat.one_le_pow _ _ (by omega)
  have h1 : d * T.eval m ≤ d * (m ^ j + j) := Nat.mul_le_mul_left d (hj m)
  have h2 : d * (j + 1) * 1 ≤ d * (j + 1) * m ^ j := Nat.mul_le_mul_left _ hP
  have e : d * (j + 2) * m ^ j = d * m ^ j + d * (j + 1) * m ^ j := by ring
  have e2 : d * (m ^ j + j) + d = d * m ^ j + d * (j + 1) * 1 := by ring
  omega

theorem expHierarchy : ∃ L : Language Bool,
    (∃ k : ℕ, L ∈ PEqualNP.Library.DTIME (fun n : ℕ => 2 ^ (n ^ k) + k)) ∧
      L ∉ PEqualNP.Library.P := by
  let A : Language Bool := {z | expG (expPad z) = true}
  have hA : ∀ z, z ∈ A ↔ expG (expPad z) = true := fun _ => Iff.rfl
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := expG_time
    exact ⟨k, fun z => expG (expPad z), fun _ => Iff.rfl, hk⟩
  rintro ⟨f, hf, ⟨cM⟩⟩
  have hf' : ∀ z, z ∈ A ↔ f z = true := hf
  obtain ⟨c, d, hc⟩ := compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time.eval z.length ∧
      c.outputsWithin (z.map (fun b => cond b 1 0)) (d * n + d) [bitCode (f z)] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time.eval z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z (f z) n hev⟩
  obtain ⟨m, hm, hclock⟩ := exp_clock d cM.time (2 * (encCode c).length)
  let z : List Bool := pairB (encCode c) (un (m - (2 * (encCode c).length + 1)))
  have hzl : z.length = m := by
    simp only [z, pairB_length, un, List.length_replicate]
    omega
  have hq : expQ (expPad z) = pairB (encCode c) (pairB z (un (2 ^ m))) := by
    rw [expQ_expPad, hzl]
    simp only [z, unpairB_pairB]
  obtain ⟨n, hn, ho⟩ := hrun z
  have hle : d * n + d ≤ 2 ^ m := by
    rw [hzl] at hn
    have h2 : d * n ≤ d * cM.time.eval m := Nat.mul_le_mul_left d hn
    omega
  have ho' := Code.outputsWithin_mono c _ hle _ ho
  have hV : V (expQ (expPad z), []) = true ↔
      c.outputsWithin (z.map (fun b => cond b 1 0)) (2 ^ m) [1] := by
    rw [hq, V_spec]
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.zero_le, true_and]
  have hiff : V (expQ (expPad z), []) = true ↔ f z = true := by
    rw [hV]
    constructor
    · intro h1
      have heq : [1] = [bitCode (f z)] := h1.2.symm.trans ho'.2
      cases hb : f z with
      | true => rfl
      | false => rw [hb] at heq; simp [bitCode] at heq
    · intro hb
      rw [hb] at ho'
      exact ho'
  have hneg : z ∈ A ↔ V (expQ (expPad z), []) = false := by
    rw [hA]
    simp only [expG, Bool.not_eq_true']
  have hcontra : V (expQ (expPad z), []) = true ↔ V (expQ (expPad z), []) = false :=
    hiff.trans ((hf' z).symm.trans hneg)
  cases hv : V (expQ (expPad z), []) with
  | true => rw [hv] at hcontra; exact Bool.noConfusion (hcontra.1 rfl)
  | false => rw [hv] at hcontra; exact Bool.noConfusion (hcontra.2 rfl)

end PEqualNP.Library.Universal

end

-- ===== the proof =====

-- ===== exp-in-ma/CUT.lean =====

/-!
# EXP ⊆ MA when NEXP ⊆ P/poly (hub 19f700f5b349)

One file, complete: `exp_sub_nexp` (cut 1), `meyer` (cut 2: with circuits, EXP is in the
second level), the arithmetization of the machine checks and the sum-check proof system with
an honest prover in EXP (cut 3), the Merlin guess (cut 4), and `target`, the hub's statement,
from the four.
-/
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_54

namespace SP83

section cut1

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

private theorem wm__gh_jkivilin_ad93b6b6_54 : True := trivial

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

/-- The verifier: the interpreter on the decider's code, with the witness length as budget. -/
noncomputable def chiC (code : List Bool) (p : List Bool × List Bool) : Bool :=
  V (pairB code (pairB p.1 (mulU p.2 [true])), [])

theorem chiC_poly (code : List Bool) :
    ComputableInPolyTime encodePair Computability.encodeBool (chiC code) := by
  have hG : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => pairB code (pairB (unpairB s).1 (mulU (unpairB s).2 [true]))) :=
    cpt_pairB2 (cpt_const code) (cpt_pairB2 cpt_unpairB1 (cpt_mulU2 cpt_unpairB2 (cpt_const [true])))
  have h := cpt_comp cpt_pairB (cpt_comp (cpt_pair hG (cpt_const [])) (cpt_V cpt_sstep))
  have e : (fun p : List Bool × List Bool =>
      V (pairB code (pairB (unpairB (pairB p.1 p.2)).1 (mulU (unpairB (pairB p.1 p.2)).2 [true])),
        [])) = chiC code := by
    funext p
    simp only [unpairB_pairB, chiC]
  rw [← e]
  exact h

/-- Cut 1: deterministic exponential time is inside nondeterministic exponential time. -/
theorem exp_sub_nexp : EXP ⊆ NEXP := by
  rintro L ⟨k, f, hf, cM, htime⟩
  obtain ⟨c, d, hc⟩ := compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time z.length ∧
      c.outputsWithin (z.map (fun b => cond b 1 0)) (d * n + d) [bitCode (f z)] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z (f z) n hev⟩
  have hV : ∀ (x w : List Bool), chiC (encCode c) (x, w) = true ↔
      c.outputsWithin (x.map (fun b => cond b 1 0)) w.length [1] := by
    intro x w
    have e : mulU w [true] = un w.length := by simp [mulU]
    unfold chiC
    rw [e, V_spec]
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.zero_le, true_and]
  obtain ⟨K, hK⟩ := clock_bound d k
  refine ⟨{p | chiC (encCode c) p = true}, K,
    ⟨chiC (encCode c), fun _ => Iff.rfl, chiC_poly _⟩, fun x => ?_⟩
  obtain ⟨n, hn, ho⟩ := hrun x
  constructor
  · intro hx
    have hfx : f x = true := (hf x).mp hx
    refine ⟨un (d * n + d), ?_, ?_⟩
    · have h1 : n ≤ 2 ^ (x.length ^ k) + k := hn.trans (htime x.length)
      have h2 : d * n ≤ d * (2 ^ (x.length ^ k) + k) := Nat.mul_le_mul_left d h1
      have h3 := hK x.length
      simp only [un, List.length_replicate]
      omega
    · show chiC (encCode c) (x, un (d * n + d)) = true
      rw [hV]
      rw [hfx] at ho
      simpa [un, bitCode] using ho
  · rintro ⟨w, _, hw⟩
    have hw' : chiC (encCode c) (x, w) = true := hw
    rw [hV] at hw'
    have h1 := Code.outputsWithin_mono c _ (le_max_left w.length (d * n + d)) _ hw'
    have h2 := Code.outputsWithin_mono c _ (le_max_right w.length (d * n + d)) _ ho
    have heq : [1] = [bitCode (f x)] := h1.2.symm.trans h2.2
    apply (hf x).mpr
    cases hb : f x with
    | true => rfl
    | false => rw [hb] at heq; simp [bitCode] at heq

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_55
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

private theorem wm__gh_jkivilin_ad93b6b6_55 : True := trivial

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

/-! # The oracle-level theorem -/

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_56
  · rename_i k0 _
    rw [getD_set, hl]
    by_cases h : k0 = k ∧ k0 < c.nstk
    · obtain ⟨rfl, h2⟩ := h
      simp [h2]
    · simp [h]

private theorem wm__gh_jkivilin_ad93b6b6_56 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_57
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

private theorem wm__gh_jkivilin_ad93b6b6_57 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_58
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

private theorem wm__gh_jkivilin_ad93b6b6_58 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_59
  · rw [succW_length, binW_length, binW_length]
  · have h1 : num (binW W2 h) = h := num_binW _ _ (by omega)
    rw [num_succW' _ (by rw [h1, binW_length]; exact hh), h1, num_binW _ _ hh]

private theorem wm__gh_jkivilin_ad93b6b6_59 : True := trivial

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
      refine (le_foldr_max 1 _).2 a ?_
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨i, List.mem_of_getElem? hi, ha⟩))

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_60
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

private theorem wm__gh_jkivilin_ad93b6b6_60 : True := trivial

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

def chkFinalB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) : Bool :=
  decide (sv β Bc 0 (binW Wt (2 ^ Wt - 1)) 0 [] = 0) && decide (c.kout < c.nstk) &&
    decide (wv β W2 2 (binW Wt (2 ^ Wt - 1)) c.kout = binW W2 1) &&
    decide (sv β Bc 3 (binW Wt (2 ^ Wt - 1)) c.kout (binW W2 0) = 1)

theorem chkFinalB_iff (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ) :
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_61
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

private theorem wm__gh_jkivilin_ad93b6b6_61 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_62
      (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)
  | halt =>
    exact wEq (wPair (nK 0) (wPair hv (wPair (nK 0) (wPair (nK 0) (nK 0))))) (fun _ => rfl)

/-- The step result by a search through the program for the instruction at `p - 1`. -/
def selI : List Instr → ℕ → ℕ → ℕ → (ℕ → ℕ) → Option ℕ × ℕ × Option (ℕ × Option ℕ)
  | [], _, _, v, _ => (none, v, none)
  | i :: l, off, p, v, ti => if p = off + 1 then aex i v ti else selI l (off + 1) p v ti

private theorem wm__gh_jkivilin_ad93b6b6_62 : True := trivial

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
    rfl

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_63
  rcases Nat.le_total (n ^ k) C with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h1 : C ≤ C * n := Nat.le_mul_of_pos_right C h0
      have h2 : C * n ≤ n ^ k * n := Nat.mul_le_mul_right n h
      rw [Nat.min_eq_right h1, Nat.min_eq_right (h1.trans h2)]

private theorem wm__gh_jkivilin_ad93b6b6_63 : True := trivial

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
  | succ n ih =>
    exact wEq (propIf (nEq hak (nK n)) (wSetW n (wNewE hk ha (wItem (nK n) ht)) ht) ih)
      (fun _ => rfl)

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_64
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

private theorem wm__gh_jkivilin_ad93b6b6_64 : True := trivial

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
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, un_length,
      List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega)]
    rfl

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_65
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

private theorem wm__gh_jkivilin_ad93b6b6_65 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_66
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

private theorem wm__gh_jkivilin_ad93b6b6_66 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_67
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

/-- The step check with the top indices given from outside. -/
def chkStepGB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (ti : ℕ → ℕ) (t j : List Bool) : Bool :=
  decide (num (succW t) = 0) ||
    (decide (sv β Bc 0 (succW t) 0 [] = encPc (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) ti).1) &&
      decide (sv β Bc 1 (succW t) 0 [] = (astep c.prog (decPc (sv β Bc 0 t 0 []))
        (sv β Bc 1 t 0 []) ti).2.1) &&
      (List.range c.nstk).all (fun k => stackB β W2 Bc t (succW t) j
        (actKind (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 []) ti).2.2)
        (actK (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 []) ti).2.2)
        (actS (astep c.prog (decPc (sv β Bc 0 t 0 [])) (sv β Bc 1 t 0 []) ti).2.2) k))

private theorem wm__gh_jkivilin_ad93b6b6_67 : True := trivial

theorem chkStepB_eq (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) :
    chkStepB c β W2 Bc t j = chkStepGB c β W2 Bc (tiW β W2 Bc c.nstk t) t j := rfl

/-- The top-index field (field 4) of the oracle. -/
def tauF (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc nstk : ℕ) (t : List Bool)
    (k : ℕ) : ℕ :=
  if k < nstk then sv β Bc 4 t k [] else 0

/-- The top-index field agrees with the stack entries, at the position word `j`. -/
def consB (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool) : Bool :=
  (List.range c.nstk).all (fun k =>
    if num (wv β W2 2 t k) = 0 then decide (sv β Bc 4 t k [] = 0)
    else decide (j = pred0 (wv β W2 2 t k) → sv β Bc 3 t k j + 1 = sv β Bc 4 t k []))

theorem cons_tau (c : Code) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t : List Bool) (h : ∀ j : List Bool, j.length = W2 → consB c β W2 Bc t j = true) :
    tauF β Bc c.nstk t = tiW β W2 Bc c.nstk t := by
  funext k
  unfold tauF tiW
  by_cases hk : k < c.nstk
  · rw [ifp _ _ hk, ifp _ _ hk]
    have hj : (pred0 (wv β W2 2 t k)).length = W2 := by rw [pred0_length, wv_length]
    have := List.all_eq_true.mp (h _ hj) k (List.mem_range.mpr hk)
    by_cases hz : num (wv β W2 2 t k) = 0
    · rw [ifp _ _ hz] at this ⊢
      exact of_decide_eq_true this
    · rw [ifn _ _ hz] at this ⊢
      exact ((of_decide_eq_true this) rfl).symm
  · rw [ifn _ _ hk, ifn _ _ hk]

/-- The check with the top-index field. -/
def nchkB (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (t j : List Bool) (u : ℕ) : Bool :=
  chkInitB c input β Wt W2 Bc u && consB c β W2 Bc t j &&
    chkStepGB c β W2 Bc (tauF β Bc c.nstk t) t j && chkFinalB c β Wt W2 Bc

/-- If the new checks pass everywhere, so do the old ones. -/
theorem nchk_old (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ)
    (h : ∀ (t j : List Bool) (u : ℕ), t.length = Wt → j.length = W2 →
      nchkB c input β Wt W2 Bc t j u = true)
    (t j : List Bool) (u : ℕ) (ht : t.length = Wt) (hj : j.length = W2) :
    ChkInit c input β Wt W2 Bc u ∧ ChkStep c β W2 Bc t j ∧ ChkFinal c β Wt W2 Bc := by
  have hall := h t j u ht hj
  unfold nchkB at hall
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hall
  obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := hall
  have hτ : tauF β Bc c.nstk t = tiW β W2 Bc c.nstk t :=
    cons_tau c β W2 Bc t (fun j' hj' => by
      have := h t j' u ht hj'
      unfold nchkB at this
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
      exact this.1.1.2)
  rw [hτ, ← chkStepB_eq] at h3
  exact ⟨(chkInitB_iff _ _ _ _ _ _ _).mp h1, (chkStepB_iff _ _ _ _ _ _).mp h3,
    (chkFinalB_iff _ _ _ _ _).mp h4⟩

theorem tiW_real (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ)
    (he2 : ∀ (t' : List Bool) (k' : ℕ), t'.length = Wt → k' < c.nstk →
      wv β W2 2 t' k' = binW W2 (stk c input k' (num t')).length)
    (he3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = Wt → k' < c.nstk →
      j'.length = W2 → sv β Bc 3 t' k' j' = el (stk c input k' (num t')) (num j'))
    (hh : ∀ t k, t < 2 ^ Wt → (stk c input k t).length + 1 < 2 ^ W2)
    (t : List Bool) (ht : t.length = Wt) :
    tiW β W2 Bc c.nstk t = fun k => topIndex (stk c input k (num t)) := by
  have hτlt : num t < 2 ^ Wt := by have := num_lt t; rw [ht] at this; exact this
  funext k
  unfold tiW
  by_cases hk : k < c.nstk
  · rw [ifp _ _ hk, he2 _ _ ht hk, he3 _ _ _ ht hk (by rw [pred0_length, binW_length]),
      topIndex_el]
    have hl := hh (num t) k hτlt
    rw [num_binW _ _ (by omega), pred0_binW _ _ (by omega), num_binW _ _ (by omega)]
  · rw [ifn _ _ hk, stk_out c input k _ hk]
    rfl

/-- Completeness of the new checks: an oracle that is right about the real run on the domain,
the top-index field included, passes. -/
theorem nchk_complete (c : Code) (input : List ℕ)
    (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ)
    (he0 : ∀ t' : List Bool, t'.length = Wt →
      sv β Bc 0 t' 0 [] = encPc (R c input (num t')).pc)
    (he1 : ∀ t' : List Bool, t'.length = Wt → sv β Bc 1 t' 0 [] = (R c input (num t')).state)
    (he2 : ∀ (t' : List Bool) (k' : ℕ), t'.length = Wt → k' < c.nstk →
      wv β W2 2 t' k' = binW W2 (stk c input k' (num t')).length)
    (he3 : ∀ (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = Wt → k' < c.nstk →
      j'.length = W2 → sv β Bc 3 t' k' j' = el (stk c input k' (num t')) (num j'))
    (he4 : ∀ (t' : List Bool) (k' : ℕ), t'.length = Wt → k' < c.nstk →
      sv β Bc 4 t' k' [] = topIndex (stk c input k' (num t')))
    (hh : ∀ t k, t < 2 ^ Wt → (stk c input k t).length + 1 < 2 ^ W2)
    (hout : c.outputsWithin input (2 ^ Wt - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = Wt) (hj : j.length = W2) :
    nchkB c input β Wt W2 Bc t j u = true := by
  obtain ⟨h1, h2, h3⟩ := chk_complete' c input β Wt W2 Bc he0 he1 he2 he3 hh hout t j u ht hj
  have hti := tiW_real c input β Wt W2 Bc he2 he3 hh t ht
  have hτ : tauF β Bc c.nstk t = tiW β W2 Bc c.nstk t := by
    rw [hti]
    funext k
    unfold tauF
    by_cases hk : k < c.nstk
    · rw [ifp _ _ hk, he4 _ _ ht hk]
    · rw [ifn _ _ hk, stk_out c input k _ hk]
      rfl
  have hτlt : num t < 2 ^ Wt := by have := num_lt t; rw [ht] at this; exact this
  unfold nchkB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, hτ, ← chkStepB_eq]
  refine ⟨⟨⟨(chkInitB_iff _ _ _ _ _ _ _).mpr h1, ?_⟩, (chkStepB_iff _ _ _ _ _ _).mpr h2⟩,
    (chkFinalB_iff _ _ _ _ _).mpr h3⟩
  unfold consB
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.mp hk
  have hl := hh (num t) k hτlt
  rw [he2 _ _ ht hk', he4 _ _ ht hk', num_binW _ _ (by omega)]
  by_cases hz : (stk c input k (num t)).length = 0
  · rw [ifp _ _ hz, List.length_eq_zero_iff.mp hz]
    exact decide_eq_true rfl
  · rw [ifn _ _ hz]
    apply decide_eq_true
    intro hjp
    rw [he3 _ _ _ ht hk' hj, hjp, pred0_binW _ _ (by omega), num_binW _ _ (by omega),
      topIndex_el, ifn _ _ hz]

/-! # P4b: each check depends on a fixed list of oracle bits -/

theorem all_congr' (l : List ℕ) (f g : ℕ → Bool) (h : ∀ k ∈ l, f k = g k) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

theorem stackB_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t t' j : List Bool) (kind ak as k : ℕ)
    (h1 : wv β W2 2 t' k = wv β' W2 2 t' k) (h2 : wv β W2 2 t k = wv β' W2 2 t k)
    (h3 : sv β Bc 3 t' k j = sv β' Bc 3 t' k j) (h4 : sv β Bc 3 t k j = sv β' Bc 3 t k j) :
    stackB β W2 Bc t t' j kind ak as k = stackB β' W2 Bc t t' j kind ak as k := by
  unfold stackB sameB pushB popB
  rw [h1, h2, h3, h4]

theorem chkStepGB_congr (c : Code) (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (W2 Bc : ℕ) (ti : ℕ → ℕ) (t j : List Bool)
    (a0 : sv β Bc 0 t 0 [] = sv β' Bc 0 t 0 []) (a1 : sv β Bc 1 t 0 [] = sv β' Bc 1 t 0 [])
    (b0 : sv β Bc 0 (succW t) 0 [] = sv β' Bc 0 (succW t) 0 [])
    (b1 : sv β Bc 1 (succW t) 0 [] = sv β' Bc 1 (succW t) 0 [])
    (hk : ∀ k, k < c.nstk →
      wv β W2 2 (succW t) k = wv β' W2 2 (succW t) k ∧ wv β W2 2 t k = wv β' W2 2 t k ∧
      sv β Bc 3 (succW t) k j = sv β' Bc 3 (succW t) k j ∧ sv β Bc 3 t k j = sv β' Bc 3 t k j) :
    chkStepGB c β W2 Bc ti t j = chkStepGB c β' W2 Bc ti t j := by
  unfold chkStepGB
  rw [a0, a1, b0, b1]
  congr 1
  congr 1
  apply all_congr'
  intro k hk'
  obtain ⟨h1, h2, h3, h4⟩ := hk k (List.mem_range.mp hk')
  exact stackB_congr β β' W2 Bc t (succW t) j _ _ _ k h1 h2 h3 h4

theorem consB_congr (c : Code) (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (W2 Bc : ℕ)
    (t j : List Bool)
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_68
    (hk : ∀ k, k < c.nstk → wv β W2 2 t k = wv β' W2 2 t k ∧
      sv β Bc 4 t k [] = sv β' Bc 4 t k [] ∧ sv β Bc 3 t k j = sv β' Bc 3 t k j) :
    consB c β W2 Bc t j = consB c β' W2 Bc t j := by
  unfold consB
  apply all_congr'
  intro k hk'
  obtain ⟨h1, h2, h3⟩ := hk k (List.mem_range.mp hk')
  rw [h1, h2, h3]

private theorem wm__gh_jkivilin_ad93b6b6_68 : True := trivial

theorem tauF_congr (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Bc nstk : ℕ)
    (t : List Bool) (hk : ∀ k, k < nstk → sv β Bc 4 t k [] = sv β' Bc 4 t k []) :
    tauF β Bc nstk t = tauF β' Bc nstk t := by
  funext k
  unfold tauF
  by_cases h : k < nstk
  · rw [ifp _ _ h, ifp _ _ h, hk k h]
  · rw [ifn _ _ h, ifn _ _ h]

theorem chkInitB_congr (c : Code) (input input' : List ℕ)
    (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc u : ℕ)
    (hl : input.length = input'.length) (he : el input u = el input' u)
    (a0 : sv β Bc 0 (binW Wt 0) 0 [] = sv β' Bc 0 (binW Wt 0) 0 [])
    (a1 : sv β Bc 1 (binW Wt 0) 0 [] = sv β' Bc 1 (binW Wt 0) 0 [])
    (hk : ∀ k, k < c.nstk → wv β W2 2 (binW Wt 0) k = wv β' W2 2 (binW Wt 0) k)
    (h3 : sv β Bc 3 (binW Wt 0) c.kin (binW W2 u) = sv β' Bc 3 (binW Wt 0) c.kin (binW W2 u)) :
    chkInitB c input β Wt W2 Bc u = chkInitB c input' β' Wt W2 Bc u := by
  unfold chkInitB
  rw [a0, a1, hl, he]
  congr 1
  apply all_congr'
  intro k hk'
  rw [hk k (List.mem_range.mp hk')]
  by_cases hkk : k = c.kin
  · rw [ifp _ _ hkk, ifp _ _ hkk, hkk, h3]
  · rw [ifn _ _ hkk, ifn _ _ hkk]

theorem chkFinalB_congr (c : Code) (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ)
    (a0 : sv β Bc 0 (binW Wt (2 ^ Wt - 1)) 0 [] = sv β' Bc 0 (binW Wt (2 ^ Wt - 1)) 0 [])
    (a2 : wv β W2 2 (binW Wt (2 ^ Wt - 1)) c.kout = wv β' W2 2 (binW Wt (2 ^ Wt - 1)) c.kout)
    (a3 : sv β Bc 3 (binW Wt (2 ^ Wt - 1)) c.kout (binW W2 0)
      = sv β' Bc 3 (binW Wt (2 ^ Wt - 1)) c.kout (binW W2 0)) :
    chkFinalB c β Wt W2 Bc = chkFinalB c β' Wt W2 Bc := by
  unfold chkFinalB
  rw [a0, a2, a3]

/-- The parameters of the variable numbering. -/
structure Par where
  s0 : ℕ
  Wt : ℕ
  W2 : ℕ
  nstk : ℕ
  I : ℕ

/-- The code of a position word: 0 for the empty word, the number plus one otherwise. -/
def jc (j : List Bool) : ℕ := if j = [] then 0 else num j + 1

/-- The variable of the oracle bit `(f, t, k, j, i)`. The first `s0` variables are free for
the universal block. -/
def idx (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) : ℕ :=
  P.s0 + ((((f * 2 ^ P.Wt + num t) * (P.nstk + 1) + min k P.nstk) * (2 ^ P.W2 + 1) + jc j) * P.I + i)

/-- The oracle an assignment stands for. -/
def bS (P : Par) (σ : ℕ → Bool) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i => σ (idx P f t k j i)

/-- The variables of `n` bits of one field. -/
def blk (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (n : ℕ) : List ℕ :=
  (List.range n).map (idx P f t k j)

theorem sv_dep (P : Par) (σ σ' : ℕ → Bool) (Bc f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool)
    (h : ∀ v ∈ blk P f t k j Bc, σ v = σ' v) :
    sv (bS P σ) Bc f t k j = sv (bS P σ') Bc f t k j :=
  sv_congr _ _ _ _ _ _ _ (fun i hi => h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem wv_dep (P : Par) (σ σ' : ℕ → Bool) (W2 f : ℕ) (t : List Bool) (k : ℕ)
    (h : ∀ v ∈ blk P f t k [] W2, σ v = σ' v) :
    wv (bS P σ) W2 f t k = wv (bS P σ') W2 f t k :=
  wv_congr _ _ _ _ _ _ (fun i hi => h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

/-- The variables one time row of one stack contributes: height, entry at `j`. -/
def rowS (P : Par) (Bc : ℕ) (t j : List Bool) (k : ℕ) : List ℕ :=
  blk P 2 t k [] P.W2 ++ blk P 3 t k j Bc

/-- The variables read by the check at `(t, j, u)`; `yv` lists the variables of the universal
block that the input symbol at `u` depends on. -/
def depS (P : Par) (c : Code) (Bc : ℕ) (yv : List ℕ) (t j : List Bool) (u : ℕ) : List ℕ :=
  yv ++
  (blk P 0 (binW P.Wt 0) 0 [] Bc ++ blk P 1 (binW P.Wt 0) 0 [] Bc ++
    (List.range c.nstk).flatMap (fun k => blk P 2 (binW P.Wt 0) k [] P.W2) ++
    blk P 3 (binW P.Wt 0) c.kin (binW P.W2 u) Bc) ++
  ((List.range c.nstk).flatMap (fun k => rowS P Bc t j k ++ blk P 4 t k [] Bc)) ++
  (blk P 0 t 0 [] Bc ++ blk P 1 t 0 [] Bc ++ blk P 0 (succW t) 0 [] Bc ++
    blk P 1 (succW t) 0 [] Bc ++ (List.range c.nstk).flatMap (fun k => rowS P Bc (succW t) j k)) ++
  (blk P 0 (binW P.Wt (2 ^ P.Wt - 1)) 0 [] Bc ++ blk P 2 (binW P.Wt (2 ^ P.Wt - 1)) c.kout [] P.W2 ++
    blk P 3 (binW P.Wt (2 ^ P.Wt - 1)) c.kout (binW P.W2 0) Bc)

/-- The check at `(t, j, u)` as a function of the assignment depends only on `depS`. -/
theorem nchk_dep (P : Par) (c : Code) (Bc : ℕ) (inp : (ℕ → Bool) → List ℕ)
    (yv : List ℕ) (t j : List Bool) (u : ℕ) (σ σ' : ℕ → Bool)
    (hl : (inp σ).length = (inp σ').length)
    (hel : (∀ v ∈ yv, σ v = σ' v) → el (inp σ) u = el (inp σ') u)
    (h : ∀ v ∈ depS P c Bc yv t j u, σ v = σ' v) :
    nchkB c (inp σ) (bS P σ) P.Wt P.W2 Bc t j u = nchkB c (inp σ') (bS P σ') P.Wt P.W2 Bc t j u := by
  have hm : ∀ {l : List ℕ}, (∀ v ∈ l, v ∈ depS P c Bc yv t j u) → ∀ v ∈ l, σ v = σ' v :=
    fun hsub v hv => h v (hsub v hv)
  have mrow : ∀ (T : List Bool) (k : ℕ), (∀ v ∈ rowS P Bc T j k, σ v = σ' v) →
      wv (bS P σ) P.W2 2 T k = wv (bS P σ') P.W2 2 T k ∧
        sv (bS P σ) Bc 3 T k j = sv (bS P σ') Bc 3 T k j := fun T k hr =>
    ⟨wv_dep P σ σ' P.W2 2 T k (fun v hv => hr v (List.mem_append_left _ hv)),
      sv_dep P σ σ' Bc 3 T k j (fun v hv => hr v (List.mem_append_right _ hv))⟩
  unfold nchkB
  -- the four parts read disjoint pieces of the list
  have e1 : chkInitB c (inp σ) (bS P σ) P.Wt P.W2 Bc u
      = chkInitB c (inp σ') (bS P σ') P.Wt P.W2 Bc u := by
    refine chkInitB_congr c _ _ _ _ _ _ _ _ hl (hel (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 1 _ 0 [] (hm (fun v hv => ?_)))
      (fun k hk => wv_dep P σ σ' P.W2 2 _ k (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 3 _ c.kin _ (hm (fun v hv => ?_)))
    all_goals unfold depS
    · simp only [List.mem_append]; tauto
    · simp only [List.mem_append]; tauto
    · simp only [List.mem_append]; tauto
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨k, hk, hv⟩)))))
    · simp only [List.mem_append]; tauto
  have hrow : ∀ k, k < c.nstk → ∀ v ∈ rowS P Bc t j k ++ blk P 4 t k [] Bc,
      v ∈ depS P c Bc yv t j u := by
    intro k hk v hv
    unfold depS
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_append.mp hv⟩))
  have hrow' : ∀ k, k < c.nstk → ∀ v ∈ rowS P Bc (succW t) j k, v ∈ depS P c Bc yv t j u := by
    intro k hk v hv
    unfold depS
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr (Or.inr ⟨k, hk, hv⟩))
  have e4 : ∀ k, k < c.nstk → sv (bS P σ) Bc 4 t k [] = sv (bS P σ') Bc 4 t k [] := fun k hk =>
    sv_dep P σ σ' Bc 4 t k [] (hm (fun v hv => hrow k hk v (List.mem_append_right _ hv)))
  have e2 : consB c (bS P σ) P.W2 Bc t j = consB c (bS P σ') P.W2 Bc t j :=
    consB_congr c _ _ _ _ _ _ (fun k hk => by
      obtain ⟨h1, h2⟩ := mrow t k (hm (fun v hv => hrow k hk v (List.mem_append_left _ hv)))
      exact ⟨h1, e4 k hk, h2⟩)
  have eτ : tauF (bS P σ) Bc c.nstk t = tauF (bS P σ') Bc c.nstk t := tauF_congr _ _ _ _ _ e4
  have e3 : chkStepGB c (bS P σ) P.W2 Bc (tauF (bS P σ) Bc c.nstk t) t j
      = chkStepGB c (bS P σ') P.W2 Bc (tauF (bS P σ') Bc c.nstk t) t j := by
    rw [eτ]
    refine chkStepGB_congr c _ _ _ _ _ _ _
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 1 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 1 _ 0 [] (hm (fun v hv => ?_)))
      (fun k hk => ?_)
    · unfold depS; simp only [List.mem_append]; tauto
    · unfold depS; simp only [List.mem_append]; tauto
    · unfold depS; simp only [List.mem_append]; tauto
    · unfold depS; simp only [List.mem_append]; tauto
    · obtain ⟨h1, h3⟩ := mrow (succW t) k (hm (hrow' k hk))
      obtain ⟨h2, h4⟩ := mrow t k (hm (fun v hv => hrow k hk v (List.mem_append_left _ hv)))
      exact ⟨h1, h2, h3, h4⟩
  have e5 : chkFinalB c (bS P σ) P.Wt P.W2 Bc = chkFinalB c (bS P σ') P.Wt P.W2 Bc := by
    refine chkFinalB_congr c _ _ _ _ _
      (sv_dep P σ σ' Bc 0 _ 0 [] (hm (fun v hv => ?_)))
      (wv_dep P σ σ' P.W2 2 _ c.kout (hm (fun v hv => ?_)))
      (sv_dep P σ σ' Bc 3 _ c.kout _ (hm (fun v hv => ?_)))
    all_goals (unfold depS; simp only [List.mem_append]; tauto)
  rw [e1, e2, e3, e5]

/-! ## The numbering is one-to-one on the domain -/

theorem radix (a a' b b' M : ℕ) (hb : b < M) (hb' : b' < M) (h : a * M + b = a' * M + b') :
    a = a' ∧ b = b' := by
  have hM : 0 < M := by omega
  have h1 : (a * M + b) / M = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (a' * M + b') / M = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← h1, ← h2, h]
  subst ha
  exact ⟨rfl, by omega⟩

/-- The domain of the numbering. -/
def Dom (P : Par) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) : Prop :=
  t.length = P.Wt ∧ k ≤ P.nstk ∧ (j = [] ∨ j.length = P.W2) ∧ i < P.I

theorem jc_le (P : Par) (j : List Bool) (h : j = [] ∨ j.length = P.W2) : jc j < 2 ^ P.W2 + 1 := by
  unfold jc
  rcases h with h | h
  · rw [ifp _ _ h]; exact Nat.succ_pos _
  · have := num_lt j
    rw [h] at this
    split <;> omega

theorem jc_inj (P : Par) (j j' : List Bool) (h : j = [] ∨ j.length = P.W2)
    (h' : j' = [] ∨ j'.length = P.W2) (he : jc j = jc j') : j = j' := by
  unfold jc at he
  by_cases hj : j = []
  · by_cases hj' : j' = []
    · rw [hj, hj']
    · rw [ifp _ _ hj, ifn _ _ hj'] at he; omega
  · by_cases hj' : j' = []
    · rw [ifn _ _ hj, ifp _ _ hj'] at he; omega
    · rw [ifn _ _ hj, ifn _ _ hj'] at he
      have l1 : j.length = P.W2 := by rcases h with h | h; exact absurd h hj; exact h
      have l2 : j'.length = P.W2 := by rcases h' with h | h; exact absurd h hj'; exact h
      exact num_inj j j' (l1.trans l2.symm) (by omega)

theorem idx_inj (P : Par) (f f' : ℕ) (t t' : List Bool) (k k' : ℕ) (j j' : List Bool) (i i' : ℕ)
    (hd : Dom P t k j i) (hd' : Dom P t' k' j' i') (he : idx P f t k j i = idx P f' t' k' j' i') :
    f = f' ∧ t = t' ∧ k = k' ∧ j = j' ∧ i = i' := by
  obtain ⟨ht, hk, hj, hi⟩ := hd
  obtain ⟨ht', hk', hj', hi'⟩ := hd'
  unfold idx at he
  obtain ⟨e1, ei⟩ := radix _ _ _ _ _ hi hi' (Nat.add_left_cancel he)
  obtain ⟨e2, ej⟩ := radix _ _ _ _ _ (jc_le P j hj) (jc_le P j' hj') e1
  obtain ⟨e3, ek⟩ := radix _ _ _ _ _ (Nat.lt_succ_of_le (Nat.min_le_right k P.nstk))
    (Nat.lt_succ_of_le (Nat.min_le_right k' P.nstk)) e2
  rw [Nat.min_eq_left hk, Nat.min_eq_left hk'] at ek
  have n1 : num t < 2 ^ P.Wt := by have := num_lt t; rw [ht] at this; exact this
  have n2 : num t' < 2 ^ P.Wt := by have := num_lt t'; rw [ht'] at this; exact this
  obtain ⟨ef, et⟩ := radix _ _ _ _ _ n1 n2 e3
  exact ⟨ef, num_inj t t' (ht.trans ht'.symm) et, ek, jc_inj P j j' hj hj' ej, ei⟩

/-- The oracle of the real run with the top-index field. -/
def βx (c : Code) (input : List ℕ) (W2 : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i =>
    if f = 4 then decide (i < topIndex (stk c input k (num t)))
    else βof (realC2 c input) W2 f t k j i

open Classical in
/-- The assignment of an accepting run: `σ0` on the free variables, the oracle of the run on
the numbered ones. -/
noncomputable def sigR (P : Par) (c : Code) (input : List ℕ) (σ0 : ℕ → Bool) : ℕ → Bool :=
  fun v => if v < P.s0 then σ0 v
    else decide (∃ f t k j i, Dom P t k j i ∧ idx P f t k j i = v ∧ βx c input P.W2 f t k j i = true)

theorem sigR_free (P : Par) (c : Code) (input : List ℕ) (σ0 : ℕ → Bool) (v : ℕ) (hv : v < P.s0) :
    sigR P c input σ0 v = σ0 v := by
  unfold sigR
  rw [ifp _ _ hv]

theorem sigR_dom (P : Par) (c : Code) (input : List ℕ) (σ0 : ℕ → Bool) (f : ℕ) (t : List Bool)
    (k : ℕ) (j : List Bool) (i : ℕ) (hd : Dom P t k j i) :
    bS P (sigR P c input σ0) f t k j i = βx c input P.W2 f t k j i := by
  classical
  unfold bS sigR
  rw [ifn _ _ (by unfold idx; omega)]
  cases hb : βx c input P.W2 f t k j i with
  | true => exact decide_eq_true ⟨f, t, k, j, i, hd, rfl, hb⟩
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_69
  | false =>
    apply decide_eq_false
    rintro ⟨f', t', k', j', i', hd', he, hb'⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := idx_inj P f' f t' t k' k j' j i' i hd' hd he
    rw [hb] at hb'
    exact absurd hb' (by decide)

/-! ## Assignments that pass all checks, and accepting runs -/

theorem nchkB_mono (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (t j : List Bool) (u0 u : ℕ)
    (h : nchkB c input β Wt W2 Bc t j u0 = true) (hu : input.length ≤ u) :
    nchkB c input β Wt W2 Bc t j u = true := by
  unfold nchkB at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨(chkInitB_iff _ _ _ _ _ _ _).mpr
    (chkInit_mono c input β Wt W2 Bc u0 u ((chkInitB_iff _ _ _ _ _ _ _).mp h1) hu), h2⟩, h3⟩, h4⟩

/-- Soundness on assignments: if the checks pass at all time numbers, position numbers and
input positions, the code accepts. -/
theorem good_sound (c : Code) (input : List ℕ) (β : ℕ → List Bool → ℕ → List Bool → ℕ → Bool)
    (Wt W2 Bc : ℕ) (hW2 : 1 ≤ W2) (hin : input.length < 2 ^ W2)
    (h : ∀ t, t < 2 ^ Wt → ∀ j, j < 2 ^ W2 → ∀ u, u ≤ input.length →
      nchkB c input β Wt W2 Bc (binW Wt t) (binW W2 j) u = true) :
    c.outputsWithin input (2 ^ Wt - 1) [1] := by
  have hall : ∀ (t j : List Bool) (u : ℕ), t.length = Wt → j.length = W2 →
      nchkB c input β Wt W2 Bc t j u = true := by
    intro t j u ht hj
    have et : binW Wt (num t) = t := by rw [← ht]; exact binW_num t
    have ej : binW W2 (num j) = j := by rw [← hj]; exact binW_num j
    have nt : num t < 2 ^ Wt := by have := num_lt t; rw [ht] at this; exact this
    have nj : num j < 2 ^ W2 := by have := num_lt j; rw [hj] at this; exact this
    rcases Nat.le_total u input.length with hu | hu
    · have := h (num t) nt (num j) nj u hu
      rw [et, ej] at this
      exact this
    · have := h (num t) nt (num j) nj input.length (Nat.le_refl _)
      rw [et, ej] at this
      exact nchkB_mono c input β Wt W2 Bc t j _ u this hu
  have hV := chk_sound c input β Wt W2 Bc hW2 hin (nchk_old c input β Wt W2 Bc hall)
  exact (meyer_core2 c input (2 ^ Wt - 1)).mp ⟨_, hV⟩

private theorem wm__gh_jkivilin_ad93b6b6_69 : True := trivial

theorem topIndex_le (S : List ℕ) (Bd : ℕ) (h : ∀ a ∈ S, a ≤ Bd) : topIndex S ≤ Bd + 1 := by
  cases S with
  | nil => exact Nat.zero_le _
  | cons a S => exact Nat.succ_le_succ (h a List.mem_cons_self)

/-- Completeness on assignments: the assignment of an accepting run passes every check,
whatever its values on the free variables. -/
theorem good_complete (P : Par) (c : Code) (Bc : ℕ) (input : List ℕ) (σ0 : ℕ → Bool)
    (hn : P.nstk = c.nstk) (hB : bnd c + 1 ≤ Bc) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I)
    (hin : ∀ a ∈ input, a ≤ 1)
    (hh : ∀ t k, t < 2 ^ P.Wt → (stk c input k t).length + 1 < 2 ^ P.W2)
    (hout : c.outputsWithin input (2 ^ P.Wt - 1) [1])
    (t j : List Bool) (u : ℕ) (ht : t.length = P.Wt) (hj : j.length = P.W2) :
    nchkB c input (bS P (sigR P c input σ0)) P.Wt P.W2 Bc t j u = true := by
  have hrb := run_bound c input hin
  have es : ∀ (f : ℕ) (t' : List Bool) (k' : ℕ) (j' : List Bool), t'.length = P.Wt →
      k' ≤ P.nstk → (j' = [] ∨ j'.length = P.W2) →
      sv (bS P (sigR P c input σ0)) Bc f t' k' j' = sv (βx c input P.W2) Bc f t' k' j' :=
    fun f t' k' j' h1 h2 h3 => sv_congr _ _ _ _ _ _ _
      (fun i hi => sigR_dom P c input σ0 f t' k' j' i ⟨h1, h2, h3, by omega⟩)
  have ew : ∀ (t' : List Bool) (k' : ℕ), t'.length = P.Wt → k' ≤ P.nstk →
      wv (bS P (sigR P c input σ0)) P.W2 2 t' k' = wv (βx c input P.W2) P.W2 2 t' k' :=
    fun t' k' h1 h2 => wv_congr _ _ _ _ _ _
      (fun i hi => sigR_dom P c input σ0 2 t' k' [] i ⟨h1, h2, Or.inl rfl, by omega⟩)
  refine nchk_complete c input _ P.Wt P.W2 Bc ?_ ?_ ?_ ?_ ?_ hh hout t j u ht hj
  · intro t' ht'
    rw [es 0 t' 0 [] ht' (Nat.zero_le _) (Or.inl rfl)]
    show sv (βof (realC2 c input) P.W2) Bc 0 t' 0 [] = _
    rw [sv_pc]
    refine Nat.min_eq_left (le_trans ?_ hB)
    show encPc (R c input (num t')).pc ≤ bnd c + 1
    cases hp : (R c input (num t')).pc with
    | none => exact Nat.zero_le _
    | some m => exact Nat.succ_le_succ ((hrb (num t')).1 m hp)
  · intro t' ht'
    rw [es 1 t' 0 [] ht' (Nat.zero_le _) (Or.inl rfl)]
    show sv (βof (realC2 c input) P.W2) Bc 1 t' 0 [] = _
    rw [sv_st]
    exact Nat.min_eq_left (((hrb (num t')).2.1).trans (by omega))
  · intro t' k' ht' hk'
    rw [ew t' k' ht' (by omega)]
    show wv (βof (realC2 c input) P.W2) P.W2 2 t' k' = _
    rw [wv_h]
    rfl
  · intro t' k' j' ht' hk' hj'
    rw [es 3 t' k' j' ht' (by omega) (Or.inr hj')]
    show sv (βof (realC2 c input) P.W2) Bc 3 t' k' j' = _
    rw [sv_sym]
    exact Nat.min_eq_left ((el_le _ _ _ ((hrb (num t')).2.2 k')).trans (by omega))
  · intro t' k' ht' hk'
    rw [es 4 t' k' [] ht' (by omega) (Or.inl rfl)]
    show ((List.range Bc).filter
      (fun i => decide (i < topIndex (stk c input k' (num t'))))).length = _
    rw [count_lt]
    exact Nat.min_eq_left ((topIndex_le _ _ ((hrb (num t')).2.2 k')).trans hB)

/-! # The algebra for cut 3 (from `PolyCount.lean`) -/

section sumcheck

open Polynomial

variable {F : Type} [Field F]

/-- The verifier's run against the prover `P` from the prefix `pre` with claim `c`. -/
def acc (S : List F → F) (Φ : List F → F[X] → F) (d : ℕ → ℕ) (P : List F → F[X]) :
    List F → F → List F → Prop
  | pre, c, [] => c = S pre
  | pre, c, t :: rest =>
    (P pre).natDegree ≤ d pre.length ∧ Φ pre (P pre) = c ∧
      acc S Φ d P (pre ++ [t]) ((P pre).eval t) rest

/-- Two distinct polynomials of degree at most `D` agree at no more than `D` points. -/
theorem agree_card [Fintype F] [DecidableEq F] (p q : F[X]) (D : ℕ) (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (hne : p ≠ q) : (Finset.univ.filter (fun t : F => p.eval t = q.eval t)).card ≤ D := by
  have h0 : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Finset.univ.filter (fun t : F => p.eval t = q.eval t) ⊆ (p - q).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp ht).2
  calc (Finset.univ.filter (fun t : F => p.eval t = q.eval t)).card
      ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ D := (natDegree_sub_le p q).trans (max_le hp hq)

open scoped Classical in
/-- Soundness: a false claim is accepted for at most `(∑ d) |F|^(k-1)` challenge vectors. -/
theorem sound [Fintype F] [DecidableEq F] (S : List F → F) (Φ : List F → F[X] → F) (d : ℕ → ℕ) (P h : List F → F[X])
    (hd : ∀ pre, (h pre).natDegree ≤ d pre.length) (hΦ : ∀ pre, Φ pre (h pre) = S pre)
    (hev : ∀ pre t, (h pre).eval t = S (pre ++ [t])) :
    ∀ (k : ℕ) (pre : List F) (c : F), c ≠ S pre →
      (Finset.univ.filter (fun r : Fin k → F => acc S Φ d P pre c (List.ofFn r))).card
        ≤ (∑ i ∈ Finset.range k, d (pre.length + i)) * Fintype.card F ^ (k - 1) := by
  intro k
  induction k with
  | zero =>
    intro pre c hc
    have : Finset.univ.filter (fun r : Fin 0 → F => acc S Φ d P pre c (List.ofFn r)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro r _ hr
      rw [List.ofFn_zero] at hr
      exact hc hr
    rw [this]
    exact Nat.zero_le _
  | succ k ih =>
    intro pre c hc
    by_cases hok : (P pre).natDegree ≤ d pre.length ∧ Φ pre (P pre) = c
    swap
    · have : Finset.univ.filter
          (fun r : Fin (k + 1) → F => acc S Φ d P pre c (List.ofFn r)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro r _ hr
        rw [List.ofFn_succ] at hr
        exact hok ⟨hr.1, hr.2.1⟩
      rw [this]
      exact Nat.zero_le _
    have hne : P pre ≠ h pre := by
      intro he
      apply hc
      rw [← hok.2, he, hΦ]
    set Rt := Finset.univ.filter (fun t : F => (P pre).eval t = (h pre).eval t) with hRt
    have hR : Rt.card ≤ d pre.length := agree_card _ _ _ hok.1 (hd pre) hne
    set B := (∑ i ∈ Finset.range k, d (pre.length + 1 + i)) * Fintype.card F ^ (k - 1) with hB
    have htail : ∀ t : F, t ∉ Rt →
        (Finset.univ.filter (fun r' : Fin k → F =>
          acc S Φ d P (pre ++ [t]) ((P pre).eval t) (List.ofFn r'))).card ≤ B := by
      intro t ht
      have hcl : (P pre).eval t ≠ S (pre ++ [t]) := by
        rw [← hev]
        intro he
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      have := ih (pre ++ [t]) _ hcl
      rw [List.length_append, List.length_cons, List.length_nil] at this
      exact this
    set A := Finset.univ.filter
      (fun r : Fin (k + 1) → F => acc S Φ d P pre c (List.ofFn r)) with hA
    have hinj : ∀ a b : Fin (k + 1) → F, a 0 = b 0 → Fin.tail a = Fin.tail b → a = b := by
      intro a b h0 ht
      rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h0, ht]
    -- the part with a lucky first challenge
    have h1 : (A.filter (fun r => r 0 ∈ Rt)).card ≤ Rt.card * Fintype.card F ^ k := by
      have := Finset.card_le_card_of_injOn (s := A.filter (fun r => r 0 ∈ Rt))
        (t := Rt ×ˢ (Finset.univ : Finset (Fin k → F)))
        (fun r => (r 0, Fin.tail r))
        (fun r hr => Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2, Finset.mem_univ _⟩)
        (fun a _ b _ hab => hinj a b (congrArg Prod.fst hab) (congrArg Prod.snd hab))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
      exact this
    -- the part where the claim stays false
    have h2 : (A.filter (fun r => r 0 ∉ Rt)).card ≤ Fintype.card F * B := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin (k + 1) → F => r 0)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine (Finset.sum_le_card_nsmul _ _ B (fun t _ => ?_)).trans (by
        rw [Finset.card_univ, smul_eq_mul])
      by_cases ht : t ∈ Rt
      · have : (A.filter (fun r => r 0 ∉ Rt)).filter (fun r => r 0 = t) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro r hr h0
          exact (Finset.mem_filter.mp hr).2 (h0 ▸ ht)
        rw [this]
        exact Nat.zero_le _
      · refine (Finset.card_le_card_of_injOn (fun r => Fin.tail r) (fun r hr => ?_)
          (fun a ha b hb hab => ?_)).trans (htail t ht)
        · have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
          have hrA := (Finset.mem_filter.mp (Finset.mem_filter.mp hr'.1).1).2
          rw [List.ofFn_succ] at hrA
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [← hr'.2]
          exact hrA.2.2
        · have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          exact hinj a b (ha'.trans hb'.symm) hab
    have hsplit : A.card = (A.filter (fun r => r 0 ∈ Rt)).card
        + (A.filter (fun r => r 0 ∉ Rt)).card :=
      (Finset.card_filter_add_card_filter_not (s := A) (fun r => r 0 ∈ Rt)).symm
    have hsum : ∑ i ∈ Finset.range (k + 1), d (pre.length + i)
        = d pre.length + ∑ i ∈ Finset.range k, d (pre.length + 1 + i) := by
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i])
    have hq : Fintype.card F * B
        ≤ (∑ i ∈ Finset.range k, d (pre.length + 1 + i)) * Fintype.card F ^ k := by
      rw [hB]
      cases k with
      | zero => simp
      | succ j =>
        rw [Nat.add_sub_cancel, pow_succ]
        exact le_of_eq (by ring)
    rw [hsplit, hsum, Nat.add_sub_cancel, Nat.add_mul]
    exact Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ hR)) (h2.trans hq)

/-! ## The sum-check for a polynomial of individual degree at most `d` -/

/-- A point from a list of coordinates (zero beyond the list). -/
def ptF (l : List F) : ℕ → F := fun j => l.getD j 0

/-- The sum over `k` further Boolean coordinates. -/
def sumB : ℕ → (List F → F) → List F → F
  | 0, f, pre => f pre
  | k + 1, f, pre => sumB k f (pre ++ [0]) + sumB k f (pre ++ [1])

/-- The value of `g` at the first `m` coordinates of a list. -/
noncomputable def gval (g : MvPolynomial ℕ F) (m : ℕ) (l : List F) : F :=
  MvPolynomial.eval (ptF (l.take m)) g

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_70
/-- The true partial sum after the challenges `pre`. -/
noncomputable def Sg (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) : F :=
  sumB (m - pre.length) (gval g m) pre

private theorem wm__gh_jkivilin_ad93b6b6_70 : True := trivial

noncomputable def ptP (l : List F[X]) : ℕ → F[X] := fun j => l.getD j 0

noncomputable def gvalP (g : MvPolynomial ℕ F) (m : ℕ) (l : List F[X]) : F[X] :=
  MvPolynomial.eval₂ C (ptP (l.take m)) g

noncomputable def sumBP : ℕ → (List F[X] → F[X]) → List F[X] → F[X]
  | 0, f, pre => f pre
  | k + 1, f, pre => sumBP k f (pre ++ [C 0]) + sumBP k f (pre ++ [C 1])

/-- The honest prover's polynomial. -/
noncomputable def hg (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) : F[X] :=
  if pre.length < m then sumBP (m - pre.length - 1) (gvalP g m) (pre.map C ++ [X])
  else C (Sg g m pre)

/-- The round check of the sum-check: `p(0) + p(1)`. -/
def Φg (m : ℕ) (pre : List F) (p : F[X]) : F :=
  if pre.length < m then p.eval 0 + p.eval 1 else p.eval 0

theorem getD_map_eval (t : F) (l : List F[X]) (j : ℕ) :
    (l.map (eval t)).getD j 0 = eval t (l.getD j 0) := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem gvalP_eval (g : MvPolynomial ℕ F) (m : ℕ) (t : F) (l : List F[X]) :
    (gvalP g m l).eval t = gval g m (l.map (eval t)) := by
  unfold gvalP gval
  show evalRingHom t (MvPolynomial.eval₂ C (ptP (l.take m)) g) = _
  rw [MvPolynomial.eval₂_comp_left]
  have h1 : (evalRingHom t).comp C = RingHom.id F := by
    ext a; simp
  have h2 : (evalRingHom t) ∘ ptP (l.take m) = ptF ((l.map (eval t)).take m) := by
    funext j
    show eval t ((l.take m).getD j 0) = ((l.map (eval t)).take m).getD j 0
    rw [← List.map_take, getD_map_eval]
  rw [h1, h2]
  rfl

theorem sumBP_eval (G : List F[X] → F[X]) (Gv : List F → F) (t : F)
    (hG : ∀ l, (G l).eval t = Gv (l.map (eval t))) :
    ∀ (k : ℕ) (l : List F[X]), (sumBP k G l).eval t = sumB k Gv (l.map (eval t)) := by
  intro k
  induction k with
  | zero => intro l; exact hG l
  | succ k ih =>
    intro l
    rw [sumBP, sumB, eval_add, ih, ih, List.map_append, List.map_append]
    simp

theorem hg_eval (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) (t : F) :
    (hg g m pre).eval t = Sg g m (pre ++ [t]) := by
  unfold hg
  split
  · rename_i hlt
    rw [sumBP_eval _ _ t (gvalP_eval g m t)]
    unfold Sg
    have e1 : (pre.map C ++ [X]).map (eval t) = pre ++ [t] := by
      have hid : (eval t ∘ C : F → F) = id := by funext a; simp
      rw [List.map_append, List.map_map, hid, List.map_id]
      simp
    have e2 : m - (pre ++ [t]).length = m - pre.length - 1 := by
      rw [List.length_append, List.length_cons, List.length_nil]; omega
    rw [e1, e2]
  · rename_i hge
    rw [eval_C]
    unfold Sg
    have e1 : m - pre.length = 0 := by omega
    have e2 : m - (pre ++ [t]).length = 0 := by
      rw [List.length_append]; omega
    rw [e1, e2]
    show gval g m pre = gval g m (pre ++ [t])
    unfold gval
    rw [List.take_append_of_le_length (by omega)]

theorem hg_check (g : MvPolynomial ℕ F) (m : ℕ) (pre : List F) :
    Φg m pre (hg g m pre) = Sg g m pre := by
  unfold Φg
  split
  · rename_i hlt
    rw [hg_eval, hg_eval]
    unfold Sg
    obtain ⟨k, hk⟩ : ∃ k, m - pre.length = k + 1 := ⟨m - pre.length - 1, by omega⟩
    have e0 : m - (pre ++ [(0 : F)]).length = k := by
      rw [List.length_append, List.length_cons, List.length_nil]; omega
    have e1 : m - (pre ++ [(1 : F)]).length = k := by
      rw [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hk, e0, e1]
    rfl
  · rw [hg_eval]
    unfold Sg
    rename_i hge
    have e1 : m - pre.length = 0 := by omega
    have e2 : m - (pre ++ [(0 : F)]).length = 0 := by
      rw [List.length_append]; omega
    rw [e1, e2]
    show gval g m (pre ++ [0]) = gval g m pre
    unfold gval
    rw [List.take_append_of_le_length (by omega)]

/-- With constants in every variable but `i`, where the degree is at most one, the result has
degree at most the degree of `g` in the variable `i`. -/
theorem deg_eval₂ (g : MvPolynomial ℕ F) (v : ℕ → F[X]) (i : ℕ)
    (hc : ∀ j, j ≠ i → ∃ a : F, v j = C a) (hi : (v i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ C v g).natDegree ≤ g.degreeOf i := by
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  calc _ ≤ (∏ j ∈ s.support, v j ^ s j).natDegree := natDegree_C_mul_le _ _
    _ ≤ ∑ j ∈ s.support, (v j ^ s j).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ j ∈ s.support, (if j = i then s i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · rw [ifp _ _ hj, hj]
          exact natDegree_pow_le.trans (by
            calc s i * (v i).natDegree ≤ s i * 1 := Nat.mul_le_mul_left _ hi
              _ = s i := Nat.mul_one _)
        · rw [ifn _ _ hj]
          obtain ⟨a, ha⟩ := hc j hj
          rw [ha, ← C_pow, natDegree_C]
    _ ≤ s i := by
        rw [Finset.sum_ite_eq']
        split <;> simp
    _ ≤ g.degreeOf i := MvPolynomial.monomial_le_degreeOf i hs

theorem entry (A B : List F) (m j : ℕ) :
    (j ≠ A.length → ∃ a : F, ((A.map C ++ X :: B.map C).take m).getD j 0 = C a) ∧
      (((A.map C ++ X :: B.map C).take m).getD j 0).natDegree ≤ 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases hm : j < m
  swap
  · rw [ifn _ _ hm]
    exact ⟨fun _ => ⟨0, by simp⟩, by simp⟩
  rw [ifp _ _ hm]
  rcases Nat.lt_trichotomy j A.length with h | h | h
  · rw [List.getElem?_append_left (by rw [List.length_map]; exact h), List.getElem?_map,
      List.getElem?_eq_getElem h]
    exact ⟨fun _ => ⟨A[j], rfl⟩, by simp⟩
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, h,
      Nat.sub_self]
    exact ⟨fun hne => absurd rfl hne, by simp⟩
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map]
    obtain ⟨u, hu⟩ : ∃ u, j - A.length = u + 1 := ⟨j - A.length - 1, by omega⟩
    rw [hu, List.getElem?_cons_succ, List.getElem?_map]
    cases B[u]? with
    | none => exact ⟨fun _ => ⟨0, by simp⟩, by simp⟩
    | some b => exact ⟨fun _ => ⟨b, rfl⟩, by simp⟩

theorem sumBP_deg (g : MvPolynomial ℕ F) (m : ℕ) (A : List F) :
    ∀ (k : ℕ) (B : List F),
      (sumBP k (gvalP g m) (A.map C ++ X :: B.map C)).natDegree ≤ g.degreeOf A.length := by
  intro k
  induction k with
  | zero =>
    intro B
    exact deg_eval₂ g _ A.length (fun j hj => (entry A B m j).1 hj) (entry A B m A.length).2
  | succ k ih =>
    intro B
    have e (c : F) : (A.map C ++ X :: B.map C) ++ [C c] = A.map C ++ X :: (B ++ [c]).map C := by
      simp
    rw [sumBP, e, e]
    exact (natDegree_add_le _ _).trans (max_le (ih _) (ih _))

theorem hg_deg (g : MvPolynomial ℕ F) (m d : ℕ) (hdeg : ∀ i, i < m → g.degreeOf i ≤ d)
    (pre : List F) : (hg g m pre).natDegree ≤ d := by
  unfold hg
  split
  · rename_i hlt
    have := sumBP_deg g m pre (m - pre.length - 1) []
    exact this.trans (hdeg _ hlt)
  · rw [natDegree_C]
    exact Nat.zero_le _

/-- At the end the verifier's comparison value is `g` at the challenges. -/
theorem Sg_full (g : MvPolynomial ℕ F) (m : ℕ) (r : List F) (hr : r.length = m) :
    Sg g m r = MvPolynomial.eval (ptF r) g := by
  unfold Sg
  rw [hr, Nat.sub_self]
  show gval g m r = _
  unfold gval
  rw [List.take_of_length_le hr.le]

open scoped Classical in
/-- Sum-check soundness. `g` has degree at most `d` in each of its first `m` variables;
`Sg g m []` is the sum of `g` over `{0,1}^m` (`sumB`). If the claim `c` is not that sum, then
against any prover `P` the verifier (round check `p(0) + p(1) = claim`, degree at most `d`,
final check against `g` at the challenges, `Sg_full`) accepts for at most `m d |F|^(m-1)` of
the `|F|^m` challenge vectors. -/
theorem sumcheck_sound [Fintype F] [DecidableEq F] (g : MvPolynomial ℕ F) (m d : ℕ) (hdeg : ∀ i, i < m → g.degreeOf i ≤ d)
    (P : List F → F[X]) (c : F) (hc : c ≠ Sg g m []) :
    (Finset.univ.filter (fun r : Fin m → F =>
        acc (Sg g m) (Φg m) (fun _ => d) P [] c (List.ofFn r))).card
      ≤ m * d * Fintype.card F ^ (m - 1) := by
  have h := sound (Sg g m) (Φg m) (fun _ => d) P (hg g m) (hg_deg g m d hdeg) (hg_check g m)
    (hg_eval g m) m [] c hc
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact h

end sumcheck

section arith

open MvPolynomial

variable {F : Type} [Field F]

/-- A truth value as a field element. -/
def b2f (b : Bool) : F := if b then 1 else 0

/-- A Boolean assignment as a point. -/
def bpt {ι : Type} (σ : ι → Bool) : ι → F := fun i => b2f (σ i)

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

theorem codeA_lt : ∀ (S : List ℕ) (σ : ℕ → Bool), codeA S σ < 2 ^ S.length
  | [], _ => by simp [codeA]
  | v :: S, σ => by
    have := codeA_lt S σ
    rw [codeA, List.length_cons, pow_succ]
    split <;> omega

theorem testBit_codeA : ∀ (S : List ℕ) (σ : ℕ → Bool) (i : ℕ), i < S.length →
    (codeA S σ).testBit i = σ (S.getD i 0)
  | [], _, i, h => by simp at h
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_71
  | v :: S, σ, 0, _ => by
    rw [codeA, Nat.testBit_zero]
    show decide (((if σ v = true then 1 else 0) + 2 * codeA S σ) % 2 = 1) = σ v
    by_cases hσ : σ v = true
    · rw [ifp _ _ hσ, hσ]
      exact decide_eq_true (by omega)
    · have hf : σ v = false := by simpa using hσ
      rw [ifn _ _ hσ, hf]
      exact decide_eq_false (by omega)
  | v :: S, σ, i + 1, h => by
    rw [codeA, Nat.testBit_succ]
    have e : ((if σ v = true then 1 else 0) + 2 * codeA S σ) / 2 = codeA S σ := by
      split <;> omega
    rw [e, testBit_codeA S σ i (by simpa using h)]
    rfl

/-- The assignment given by the bits of `a` on the variables of `S` (false elsewhere): a
variable is true when some position of `S` holding it has a true bit. -/
def asg (S : List ℕ) (a : ℕ) : ℕ → Bool :=
  fun v => (List.range S.length).any (fun pos => decide (S.getD pos 0 = v) && a.testBit pos)

private theorem wm__gh_jkivilin_ad93b6b6_71 : True := trivial

theorem asg_codeA (S : List ℕ) (σ : ℕ → Bool) (v : ℕ) (hv : v ∈ S) :
    asg S (codeA S σ) v = σ v := by
  have h := List.idxOf_lt_length_of_mem hv
  unfold asg
  cases hσ : σ v with
  | true =>
    rw [List.any_eq_true]
    refine ⟨S.idxOf v, List.mem_range.mpr h, ?_⟩
    rw [testBit_codeA S σ _ h, List.getD_eq_getElem _ _ h, List.getElem_idxOf, hσ]
    simp
  | false =>
    rw [List.any_eq_false]
    intro pos hpos
    have hp := List.mem_range.mp hpos
    rw [testBit_codeA S σ pos hp]
    by_cases he : S.getD pos 0 = v
    · rw [he, hσ]; simp
    · rw [decide_eq_false he]; simp

/-- The multilinear extension of a Boolean function of the variables in `S`, as a sum over the
`2^|S|` assignments. -/
noncomputable def mleL (S : List ℕ) (f : (ℕ → Bool) → Bool) : MvPolynomial ℕ F :=
  ∑ a ∈ Finset.range (2 ^ S.length), C (b2f (f (asg S a))) *
    ∏ i ∈ Finset.range S.length, (if a.testBit i then X (S.getD i 0) else 1 - X (S.getD i 0))

theorem mleL_eval (S : List ℕ) (f : (ℕ → Bool) → Bool)
    (hdep : ∀ σ σ' : ℕ → Bool, (∀ v ∈ S, σ v = σ' v) → f σ = f σ') (σ : ℕ → Bool) :
    eval (bpt σ) (mleL S f : MvPolynomial ℕ F) = b2f (f σ) := by
  unfold mleL
  rw [map_sum, Finset.sum_eq_single (codeA S σ)]
  · rw [map_mul, eval_C, map_prod]
    have h1 : ∀ i ∈ Finset.range S.length, eval (bpt σ)
        (if (codeA S σ).testBit i then (X (S.getD i 0) : MvPolynomial ℕ F)
          else 1 - X (S.getD i 0)) = 1 := by
      intro i hi
      rw [testBit_codeA S σ i (Finset.mem_range.mp hi)]
      generalize S.getD i 0 = w
      unfold bpt
      cases h : σ w <;> simp [b2f, h]
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one,
      hdep (asg S (codeA S σ)) σ (fun v hv => asg_codeA S σ v hv)]
  · intro a ha hne
    rw [map_mul, map_prod]
    have hex : ∃ i, i < S.length ∧ a.testBit i ≠ σ (S.getD i 0) := by
      by_contra hc
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < S.length
      · rw [testBit_codeA S σ i hi]
        by_contra hd
        exact hc ⟨i, hi, hd⟩
      · have hp : 2 ^ S.length ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Finset.mem_range.mp ha) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (codeA_lt S σ) hp)]
    obtain ⟨i, hi, hd⟩ := hex
    have h0 : eval (bpt σ) (if a.testBit i then (X (S.getD i 0) : MvPolynomial ℕ F)
        else 1 - X (S.getD i 0)) = 0 := by
      generalize S.getD i 0 = w at hd ⊢
      unfold bpt
      cases h : σ w <;> cases h' : a.testBit i <;> simp_all [b2f]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi) h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (codeA_lt S σ)) h

theorem mleL_deg (S : List ℕ) (f : (ℕ → Bool) → Bool) (v : ℕ) :
    (mleL S f : MvPolynomial ℕ F).degreeOf v ≤ S.length := by
  unfold mleL
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le (fun a _ => ?_))
  refine (degreeOf_C_mul_le _ v _).trans ((degreeOf_prod_le v _ _).trans ?_)
  have h1 : ∀ i ∈ Finset.range S.length,
      (if a.testBit i then (X (S.getD i 0) : MvPolynomial ℕ F) else 1 - X (S.getD i 0)).degreeOf v
        ≤ 1 := by
    intro i _
    have hX : (X (S.getD i 0) : MvPolynomial ℕ F).degreeOf v ≤ 1 := by
      rw [degreeOf_X]; split <;> omega
    split
    · exact hX
    · refine (degreeOf_sub_le v _ _).trans (max_le ?_ hX)
      rw [degreeOf_one]; exact Nat.zero_le _
  refine (Finset.sum_le_sum h1).trans ?_
  simp

/-- The product over a list of checks. -/
noncomputable def gprod {ι : Type} (L : List ι) (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool) :
    MvPolynomial ℕ F :=
  (L.map (fun c => mleL (S c) (f c))).prod

theorem gprod_eval {ι : Type} (L : List ι) (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool)
    (hdep : ∀ c ∈ L, ∀ σ σ' : ℕ → Bool, (∀ v ∈ S c, σ v = σ' v) → f c σ = f c σ')
    (σ : ℕ → Bool) :
    eval (bpt σ) (gprod L S f : MvPolynomial ℕ F) = b2f (L.all (fun c => f c σ)) := by
  unfold gprod
  induction L with
  | nil => simp [b2f]
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, map_mul,
      ih (fun c' hc' => hdep c' (List.mem_cons_of_mem _ hc')),
      mleL_eval (S c) (f c) (hdep c List.mem_cons_self), List.all_cons]
    cases f c σ <;> cases L.all (fun c => f c σ) <;> simp [b2f]

theorem gprod_deg {ι : Type} (L : List ι) (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool) (v : ℕ) :
    (gprod L S f : MvPolynomial ℕ F).degreeOf v ≤ (L.map (fun c => (S c).length)).sum := by
  unfold gprod
  induction L with
  | nil => simp [degreeOf_one]
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add (mleL_deg (S c) (f c) v) ih)

/-- The number of Boolean extensions of `pre` by `k` bits that satisfy `G`. -/
def cnt : ℕ → (List Bool → Bool) → List Bool → ℕ
  | 0, G, pre => if G pre then 1 else 0
  | k + 1, G, pre => cnt k G (pre ++ [false]) + cnt k G (pre ++ [true])

theorem cnt_le (G : List Bool → Bool) : ∀ (k : ℕ) (pre : List Bool), cnt k G pre ≤ 2 ^ k
  | 0, pre => by rw [cnt]; split <;> simp
  | k + 1, pre => by
    have h1 := cnt_le G k (pre ++ [false])
    have h2 := cnt_le G k (pre ++ [true])
    rw [cnt, pow_succ]
    omega

theorem cnt_pos (G : List Bool → Bool) : ∀ (k : ℕ) (pre : List Bool),
    cnt k G pre ≠ 0 ↔ ∃ l : List Bool, l.length = k ∧ G (pre ++ l) = true
  | 0, pre => by
    rw [cnt]
    constructor
    · intro h
      refine ⟨[], rfl, ?_⟩
      rw [List.append_nil]
      by_contra hc
      rw [ifn _ _ hc] at h
      exact h rfl
    · rintro ⟨l, hl, hG⟩
      rw [List.length_eq_zero_iff.mp hl, List.append_nil] at hG
      rw [ifp _ _ hG]
      exact Nat.one_ne_zero
  | k + 1, pre => by
    have h1 := cnt_pos G k (pre ++ [false])
    have h2 := cnt_pos G k (pre ++ [true])
    rw [cnt]
    constructor
    · intro h
      have : cnt k G (pre ++ [false]) ≠ 0 ∨ cnt k G (pre ++ [true]) ≠ 0 := by omega
      rcases this with h | h
      · obtain ⟨l, hl, hG⟩ := h1.mp h
        exact ⟨false :: l, by rw [List.length_cons, hl], by
          rw [List.append_assoc] at hG; exact hG⟩
      · obtain ⟨l, hl, hG⟩ := h2.mp h
        exact ⟨true :: l, by rw [List.length_cons, hl], by
          rw [List.append_assoc] at hG; exact hG⟩
    · rintro ⟨l, hl, hG⟩
      cases l with
      | nil => simp at hl
      | cons b l =>
        have hl' : l.length = k := by simpa using hl
        have hG' : G ((pre ++ [b]) ++ l) = true := by rw [List.append_assoc]; exact hG
        cases b with
        | false =>
          have := h1.mpr ⟨l, hl', hG'⟩
          omega
        | true =>
          have := h2.mpr ⟨l, hl', hG'⟩
          omega

/-- The assignment read off a list of bits. -/
def sigOf (l : List Bool) : ℕ → Bool := fun v => l.getD v false

theorem pt_bool (l : List Bool) : ptF (l.map (b2f : Bool → F)) = bpt (sigOf l) := by
  funext v
  unfold ptF bpt sigOf
  induction l generalizing v with
  | nil => simp [b2f]
  | cons a l ih =>
    cases v with
    | zero => simp
    | succ v => simpa using ih v

/-- The sum of a polynomial over the Boolean cube is the count of the points where it is 1,
when its values on the cube are 0 or 1 as `G` says. -/
theorem sum_cnt (g : MvPolynomial ℕ F) (m : ℕ) (G : List Bool → Bool)
    (h : ∀ l : List Bool, l.length = m → eval (bpt (sigOf l)) g = b2f (G l)) :
    ∀ (k : ℕ) (pre : List Bool), pre.length + k = m →
      sumB k (gval g m) (pre.map b2f) = ((cnt k G pre : ℕ) : F) := by
  intro k
  induction k with
  | zero =>
    intro pre hp
    show gval g m (pre.map b2f) = _
    unfold gval
    rw [List.take_of_length_le (by rw [List.length_map]; omega), pt_bool, h pre (by omega), cnt]
    cases G pre <;> simp [b2f]
  | succ k ih =>
    intro pre hp
    have e0 : pre.map (b2f : Bool → F) ++ [0] = (pre ++ [false]).map b2f := by simp [b2f]
    have e1 : pre.map (b2f : Bool → F) ++ [1] = (pre ++ [true]).map b2f := by simp [b2f]
    rw [sumB, e0, e1, ih _ (by rw [List.length_append]; simp; omega),
      ih _ (by rw [List.length_append]; simp; omega), cnt, Nat.cast_add]

end product

/-! # The count of passing assignments and the universal block -/

section count

/-- The machine's input for the assignment `σ`: the pair of `x` and `y1` followed by the bits
`σ 0, …, σ (s0 - 1)`. -/
noncomputable def inpS (P : Par) (x y1 : Word) (σ : ℕ → Bool) : List ℕ :=
  xsOf (pairB x (y1 ++ (List.range P.s0).map σ))

theorem pairB_app (x a b : Word) : pairB x (a ++ b) = pairB x a ++ b := by
  simp [pairBits]

theorem inpS_split (P : Par) (x y1 : Word) (σ : ℕ → Bool) :
    inpS P x y1 σ = xsOf (pairB x y1) ++ xsOf ((List.range P.s0).map σ) := by
  unfold inpS xsOf
  rw [pairB_app, List.map_append]

theorem inpS_len (P : Par) (x y1 : Word) (σ : ℕ → Bool) :
    (inpS P x y1 σ).length = 2 * x.length + y1.length + P.s0 + 1 := by
  rw [inpS_split]
  unfold xsOf
  simp [pairB_length]
  omega

theorem el_append (A Bl : List ℕ) (u : ℕ) :
    el (A ++ Bl) u = if u < Bl.length then el Bl u else el A (u - Bl.length) := by
  unfold el
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_72
  rw [List.reverse_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD]
  by_cases h : u < Bl.length
  · rw [ifp _ _ h, List.getElem?_append_left (by rw [List.length_reverse]; exact h)]
  · rw [ifn _ _ h, List.getElem?_append_right (by rw [List.length_reverse]; omega),
      List.length_reverse]

/-- The variable of the universal block that the input symbol at `u` depends on. -/
def yv (P : Par) (u : ℕ) : List ℕ := [P.s0 - 1 - u]

private theorem wm__gh_jkivilin_ad93b6b6_72 : True := trivial

theorem el_inpS (P : Par) (x y1 : Word) (σ σ' : ℕ → Bool) (u : ℕ)
    (h : ∀ v ∈ yv P u, σ v = σ' v) : el (inpS P x y1 σ) u = el (inpS P x y1 σ') u := by
  have hl : ∀ τ : ℕ → Bool, (xsOf ((List.range P.s0).map τ)).length = P.s0 := fun τ => by
    unfold xsOf; simp
  rw [inpS_split, inpS_split, el_append, el_append, hl, hl]
  by_cases hu : u < P.s0
  · rw [ifp _ _ hu, ifp _ _ hu]
    unfold xsOf
    rw [el_map, el_map]
    simp only [List.length_map, List.length_range, hu, ite_true]
    have hv : σ (P.s0 - 1 - u) = σ' (P.s0 - 1 - u) := h _ (by unfold yv; simp)
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, hv]
  · rw [ifn _ _ hu, ifn _ _ hu]

theorem radix_lt (a b M A : ℕ) (ha : a < A) (hb : b < M) : a * M + b < A * M := by
  have : (a + 1) * M ≤ A * M := Nat.mul_le_mul_right M ha
  rw [Nat.add_mul] at this
  omega

/-- The check instance number `n`: time number, position number, input position. -/
def decI (P : Par) (len n : ℕ) : ℕ × ℕ × ℕ :=
  (n / (len + 1) / 2 ^ P.W2, n / (len + 1) % 2 ^ P.W2, n % (len + 1))

/-- The check instances. -/
def instL (P : Par) (len : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 ^ P.Wt * 2 ^ P.W2 * (len + 1))).map (decI P len)

theorem mem_instL (P : Par) (len t j u : ℕ) :
    (t, j, u) ∈ instL P len ↔ t < 2 ^ P.Wt ∧ j < 2 ^ P.W2 ∧ u ≤ len := by
  have h2 : 0 < 2 ^ P.W2 := Nat.pow_pos (by norm_num)
  unfold instL decI
  rw [List.mem_map]
  constructor
  · rintro ⟨n, hn, he⟩
    have hn' := List.mem_range.mp hn
    injection he with e1 e23
    injection e23 with e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [← e1, Nat.div_lt_iff_lt_mul h2, Nat.div_lt_iff_lt_mul (Nat.succ_pos len)]
      exact hn'
    · rw [← e2]; exact Nat.mod_lt _ h2
    · rw [← e3]; exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos len))
  · rintro ⟨ht, hj, hu⟩
    refine ⟨(t * 2 ^ P.W2 + j) * (len + 1) + u, List.mem_range.mpr ?_, ?_⟩
    · have h1 : t * 2 ^ P.W2 + j < 2 ^ P.Wt * 2 ^ P.W2 := radix_lt _ _ _ _ ht hj
      exact radix_lt _ _ _ _ h1 (by omega)
    · have e1 : ((t * 2 ^ P.W2 + j) * (len + 1) + u) / (len + 1) = t * 2 ^ P.W2 + j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos len),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have e2 : (t * 2 ^ P.W2 + j) / 2 ^ P.W2 = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hj, Nat.zero_add]
      have e3 : (t * 2 ^ P.W2 + j) % 2 ^ P.W2 = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have e4 : ((t * 2 ^ P.W2 + j) * (len + 1) + u) % (len + 1) = u := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2, e3, e4]

/-- One check as a function of the assignment. -/
noncomputable def fchk (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (q : ℕ × ℕ × ℕ) (σ : ℕ → Bool) : Bool :=
  nchkB c (inpS P x y1 σ) (bS P σ) P.Wt P.W2 Bc (binW P.Wt q.1) (binW P.W2 q.2.1) q.2.2

/-- The variables of one check. -/
def Schk (P : Par) (c : Code) (Bc : ℕ) (q : ℕ × ℕ × ℕ) : List ℕ :=
  depS P c Bc (yv P q.2.2) (binW P.Wt q.1) (binW P.W2 q.2.1) q.2.2

theorem fchk_dep (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (q : ℕ × ℕ × ℕ) (σ σ' : ℕ → Bool)
    (h : ∀ v ∈ Schk P c Bc q, σ v = σ' v) : fchk P c Bc x y1 q σ = fchk P c Bc x y1 q σ' :=
  nchk_dep P c Bc (inpS P x y1) (yv P q.2.2) _ _ _ σ σ'
    (by rw [inpS_len, inpS_len]) (el_inpS P x y1 σ σ' q.2.2) h

/-- All checks pass. -/
noncomputable def Good (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ : ℕ → Bool) : Bool :=
  (instL P (2 * x.length + y1.length + P.s0 + 1)).all (fun q => fchk P c Bc x y1 q σ)

/-- If all checks pass, the code accepts the input of the assignment. -/
theorem Good_sound (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ : ℕ → Bool) (hW2 : 1 ≤ P.W2)
    (hin : 2 * x.length + y1.length + P.s0 + 1 < 2 ^ P.W2) (h : Good P c Bc x y1 σ = true) :
    c.outputsWithin (inpS P x y1 σ) (2 ^ P.Wt - 1) [1] := by
  have hl := inpS_len P x y1 σ
  refine good_sound c _ (bS P σ) P.Wt P.W2 Bc hW2 (by rw [hl]; exact hin) (fun t ht j hj u hu => ?_)
  unfold Good at h
  rw [List.all_eq_true] at h
  exact h (t, j, u) ((mem_instL P _ t j u).mpr ⟨ht, hj, by rw [hl] at hu; exact hu⟩)

/-- The assignment of an accepting run passes all checks. -/
theorem Good_complete (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ0 : ℕ → Bool)
    (hn : P.nstk = c.nstk) (hB : bnd c + 1 ≤ Bc) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I)
    (hh : ∀ t k, t < 2 ^ P.Wt → (stk c (inpS P x y1 σ0) k t).length + 1 < 2 ^ P.W2)
    (hout : c.outputsWithin (inpS P x y1 σ0) (2 ^ P.Wt - 1) [1]) :
    Good P c Bc x y1 (sigR P c (inpS P x y1 σ0) σ0) = true := by
  have hinp : inpS P x y1 (sigR P c (inpS P x y1 σ0) σ0) = inpS P x y1 σ0 := by
    unfold inpS
    congr 3
    apply List.map_congr_left
    intro v hv
    exact sigR_free P c _ σ0 v (List.mem_range.mp hv)
  unfold Good
  rw [List.all_eq_true]
  rintro ⟨t, j, u⟩ _
  unfold fchk
  rw [hinp]
  exact good_complete P c Bc _ σ0 hn hB hI1 hI2 (xsOf_le _) hh hout _ _ u
    (binW_length _ _) (binW_length _ _)

/-- A bound on the variables. -/
def mTot (P : Par) : ℕ := P.s0 + 5 * 2 ^ P.Wt * (P.nstk + 1) * (2 ^ P.W2 + 1) * P.I

theorem idx_lt (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) (hf : f ≤ 4)
    (ht : t.length = P.Wt) (hj : j = [] ∨ j.length = P.W2) (hi : i < P.I) :
    idx P f t k j i < mTot P := by
  have n1 : num t < 2 ^ P.Wt := by have := num_lt t; rw [ht] at this; exact this
  have h1 : f * 2 ^ P.Wt + num t < 5 * 2 ^ P.Wt := radix_lt _ _ _ _ (by omega) n1
  have h2 := radix_lt _ (min k P.nstk) (P.nstk + 1) _ h1
    (Nat.lt_succ_of_le (Nat.min_le_right k P.nstk))
  have h3 := radix_lt _ (jc j) (2 ^ P.W2 + 1) _ h2 (jc_le P j hj)
  have h4 := radix_lt _ i P.I _ h3 hi
  unfold idx mTot
  omega

theorem blk_lt (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (n : ℕ) (hf : f ≤ 4)
    (ht : t.length = P.Wt) (hj : j = [] ∨ j.length = P.W2) (hn : n ≤ P.I) :
    ∀ v ∈ blk P f t k j n, v < mTot P := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact idx_lt P f t k j i hf ht hj (by have := List.mem_range.mp hi; omega)

theorem fa_app {p : ℕ → Prop} {l1 l2 : List ℕ} (h1 : ∀ v ∈ l1, p v) (h2 : ∀ v ∈ l2, p v) :
    ∀ v ∈ l1 ++ l2, p v := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact h1 v h
  · exact h2 v h

theorem fa_flat {p : ℕ → Prop} {n : ℕ} {g : ℕ → List ℕ} (h : ∀ k, ∀ v ∈ g k, p v) :
    ∀ v ∈ (List.range n).flatMap g, p v := by
  intro v hv
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hv
  exact h k v hk

theorem Schk_lt (P : Par) (c : Code) (Bc : ℕ) (q : ℕ × ℕ × ℕ) (hI0 : 0 < P.I)
    (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I) : ∀ v ∈ Schk P c Bc q, v < mTot P := by
  have hs : P.s0 ≤ mTot P := Nat.le_add_right _ _
  have z0 := binW_length P.Wt 0
  have zt := binW_length P.Wt q.1
  have zs : (succW (binW P.Wt q.1)).length = P.Wt := by rw [succW_length, binW_length]
  have zA := binW_length P.Wt (2 ^ P.Wt - 1)
  have zj := binW_length P.W2 q.2.1
  have zu := binW_length P.W2 q.2.2
  have zz := binW_length P.W2 0
  have row : ∀ (T : List Bool), T.length = P.Wt → ∀ k, ∀ v ∈ rowS P Bc T (binW P.W2 q.2.1) k,
      v < mTot P := fun T hT k =>
    fa_app (blk_lt P 2 T k [] P.W2 (by omega) hT (Or.inl rfl) hI2)
      (blk_lt P 3 T k _ Bc (by omega) hT (Or.inr zj) hI1)
  unfold Schk depS
  refine fa_app (fa_app (fa_app (fa_app ?_ ?_) ?_) ?_) ?_
  · intro v hv
    unfold yv at hv
    have : v = P.s0 - 1 - q.2.2 := by simpa using hv
    have hm : 0 < mTot P := by
      unfold mTot
      have h1 : 0 < 5 * 2 ^ P.Wt * (P.nstk + 1) * (2 ^ P.W2 + 1) * P.I :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
          (Nat.pow_pos (by norm_num))) (Nat.succ_pos _)) (Nat.succ_pos _)) hI0
      omega
    omega
  · exact fa_app (fa_app (fa_app (blk_lt P 0 _ 0 [] Bc (by omega) z0 (Or.inl rfl) hI1)
      (blk_lt P 1 _ 0 [] Bc (by omega) z0 (Or.inl rfl) hI1))
      (fa_flat (fun k => blk_lt P 2 _ k [] P.W2 (by omega) z0 (Or.inl rfl) hI2)))
      (blk_lt P 3 _ c.kin _ Bc (by omega) z0 (Or.inr zu) hI1)
  · exact fa_flat (fun k => fa_app (row _ zt k)
      (blk_lt P 4 _ k [] Bc (by omega) zt (Or.inl rfl) hI1))
  · exact fa_app (fa_app (fa_app (fa_app (blk_lt P 0 _ 0 [] Bc (by omega) zt (Or.inl rfl) hI1)
      (blk_lt P 1 _ 0 [] Bc (by omega) zt (Or.inl rfl) hI1))
      (blk_lt P 0 _ 0 [] Bc (by omega) zs (Or.inl rfl) hI1))
      (blk_lt P 1 _ 0 [] Bc (by omega) zs (Or.inl rfl) hI1))
      (fa_flat (fun k => row _ zs k))
  · exact fa_app (fa_app (blk_lt P 0 _ 0 [] Bc (by omega) zA (Or.inl rfl) hI1)
      (blk_lt P 2 _ c.kout [] P.W2 (by omega) zA (Or.inl rfl) hI2))
      (blk_lt P 3 _ c.kout _ Bc (by omega) zA (Or.inr zz) hI1)

/-- Passing all checks depends only on the first `mTot` variables. -/
theorem Good_dep (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (σ σ' : ℕ → Bool)
    (hI0 : 0 < P.I) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I) (h : ∀ v, v < mTot P → σ v = σ' v) :
    Good P c Bc x y1 σ = Good P c Bc x y1 σ' := by
  unfold Good
  congr 1
  funext q
  exact fchk_dep P c Bc x y1 q σ σ' (fun v hv => h v (Schk_lt P c Bc q hI0 hI1 hI2 v hv))

/-- The count of passing assignments is not zero exactly when some universal block makes the
code accept. -/
theorem count_iff (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word)
    (hn : P.nstk = c.nstk) (hB : bnd c + 1 ≤ Bc) (hI1 : Bc ≤ P.I) (hI2 : P.W2 ≤ P.I)
    (hW2 : 1 ≤ P.W2) (hin : 2 * x.length + y1.length + P.s0 + 1 + 2 ^ P.Wt + 1 < 2 ^ P.W2) :
    cnt (mTot P) (fun l => Good P c Bc x y1 (sigOf l)) [] ≠ 0 ↔
      ∃ y2 : Word, y2.length = P.s0 ∧
        c.outputsWithin (xsOf (pairB x (y1 ++ y2))) (2 ^ P.Wt - 1) [1] := by
  rw [cnt_pos]
  constructor
  · rintro ⟨l, _, hG⟩
    rw [List.nil_append] at hG
    refine ⟨(List.range P.s0).map (sigOf l), by simp, ?_⟩
    exact Good_sound P c Bc x y1 (sigOf l) hW2
      (lt_trans (Nat.lt_succ_of_le (Nat.le_add_right _ _)) hin) hG
  · rintro ⟨y2, hy2, hout⟩
    have hinp : inpS P x y1 (sigOf y2) = xsOf (pairB x (y1 ++ y2)) := by
      unfold inpS
      congr 3
      apply List.ext_getElem
      · simp [hy2]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        unfold sigOf
        exact List.getD_eq_getElem _ _ h2
    rw [← hinp] at hout
    have hG := Good_complete P c Bc x y1 (sigOf y2) hn hB hI1 hI2 (fun t k ht => by
      have h1 := height_bound c (inpS P x y1 (sigOf y2)) k t
      rw [inpS_len] at h1
      omega) hout
    refine ⟨(List.range (mTot P)).map (sigR P c (inpS P x y1 (sigOf y2)) (sigOf y2)),
      by simp, ?_⟩
    rw [List.nil_append, ← hG]
    apply Good_dep P c Bc x y1 _ _ (by omega) hI1 hI2
    intro v hv
    unfold sigOf
    rw [List.getD_eq_getElem _ _ (by simp; exact hv)]
    simp

/-- The polynomial of cut 3: the product over all check instances of the multilinear extension
of the check. -/
noncomputable def gPoly (F : Type) [Field F] (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) :
    MvPolynomial ℕ F :=
  gprod (instL P (2 * x.length + y1.length + P.s0 + 1)) (Schk P c Bc) (fchk P c Bc x y1)

/-- Its sum over the cube of the first `mTot` variables is the count of passing assignments. -/
theorem gPoly_sum (F : Type) [Field F] (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) :
    Sg (gPoly F P c Bc x y1) (mTot P) []
      = ((cnt (mTot P) (fun l => Good P c Bc x y1 (sigOf l)) [] : ℕ) : F) := by
  have h := sum_cnt (gPoly F P c Bc x y1) (mTot P) (fun l => Good P c Bc x y1 (sigOf l))
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_73
    (fun l _ => gprod_eval _ _ _ (fun q _ σ σ' hd => fchk_dep P c Bc x y1 q σ σ' hd) (sigOf l))
    (mTot P) [] (by simp)
  exact h

/-- Its degree in every variable is at most the total length of the variable lists. -/
theorem gPoly_deg (F : Type) [Field F] (P : Par) (c : Code) (Bc : ℕ) (x y1 : Word) (v : ℕ) :
    (gPoly F P c Bc x y1).degreeOf v
      ≤ ((instL P (2 * x.length + y1.length + P.s0 + 1)).map
        (fun q => (Schk P c Bc q).length)).sum :=
  gprod_deg _ _ _ v

end count

/-! # The checks for an arbitrary oracle term -/

/-- An oracle family whose bits are polynomial-time in a context extended by one index. -/
def OrcOK (e : α → Word) (β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool) : Prop :=
  ∀ (f k : ℕ) {t j : ℕ × α → Word} {i : ℕ × α → ℕ}, W (extended e) t → W (extended e) j →
    N (extended e) i → B (extended e) (fun z => β z.2 f (t z) k (j z) (i z))

private theorem wm__gh_jkivilin_ad93b6b6_73 : True := trivial

theorem nSvG {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} (hβ : OrcOK e β)
    (f k Bc : ℕ) {t j : α → Word} (ht : W e t) (hj : W e j) :
    N e (fun y => sv (β y) Bc f (t y) k (j y)) := by
  have hb := hβ f k (wLift ht) (wLift hj) (wIndex (e := e))
  have h := wLen (wRange (n := fun _ => Bc)
    (f := fun i y => if β y f (t y) k (j y) i = true then [true] else [])
    (nK Bc) (propIf (bTrue hb) (wK [true]) (wK [])))
  refine wEq h (fun y => ?_)
  dsimp only
  rw [filter_len]
  rfl

theorem wWvG {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} (hβ : OrcOK e β)
    (k : ℕ) {w2 : α → ℕ} {t : α → Word} (hW2 : N e w2) (ht : W e t) :
    W e (fun y => wv (β y) (w2 y) 2 (t y) k) :=
  bMap (n := w2) (f := fun i y => β y 2 (t y) k [] i) hW2
    (hβ 2 k (wLift ht) (wK []) (wIndex (e := e)))

/-- The step check is a polynomial-time Boolean function of its parts. -/
theorem chkStepG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} {t j : α → Word} {w2 : α → ℕ}
    {tiK : ℕ → α → ℕ} (hβ : OrcOK e β) (hW2 : N e w2) (ht : W e t) (hj : W e j)
    (hti : ∀ k, N e (tiK k)) :
    B e (fun y => chkStepGB c (β y) (w2 y) Bc (fun k => tiK k y) (t y) (j y)) := by
  have S : ∀ (f k : ℕ) {tt jj : α → Word}, W e tt → W e jj →
      N e (fun y => sv (β y) Bc f (tt y) k (jj y)) :=
    fun f k _ _ h1 h2 => nSvG hβ f k Bc h1 h2
  have Wv : ∀ (k : ℕ) {tt : α → Word}, W e tt →
      W e (fun y => wv (β y) (w2 y) 2 (tt y) k) :=
    fun k _ h => wWvG hβ k hW2 h
  have ht' : W e (fun y => succW (t y)) := wSucc ht
  have hE := wAstep c.prog (S 0 0 ht (wK [])) (S 1 0 ht (wK [])) hti
  have hA1 : N e (fun y => encPc (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).1) :=
    wEq (wFst hE) (fun y => enc5_1 _)
  have hA2 : N e (fun y => (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.1) :=
    wEq (wFst (wSnd hE)) (fun y => enc5_2 _)
  have hKind : N e (fun y => actKind (astep c.prog
      (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.2) :=
    wEq (wFst (wSnd (wSnd hE))) (fun y => enc5_3 _)
  have hAk : N e (fun y => actK (astep c.prog
      (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.2) :=
    wEq (wFst (wSnd (wSnd (wSnd hE)))) (fun y => enc5_4 _)
  have hAs : N e (fun y => actS (astep c.prog
      (decPc (sv (β y) Bc 0 (t y) 0 []))
      (sv (β y) Bc 1 (t y) 0 [])
      (fun k => tiK k y)).2.2) :=
    wEq (wSnd (wSnd (wSnd (wSnd hE)))) (fun y => enc5_5 _)
  have bSame : ∀ k, B e (fun y => sameB (β y) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (Wv k ht)) (nEq (S 3 k ht' hj) (S 3 k ht hj))
  have bPush : ∀ k, B e (fun y => pushB (β y) (w2 y) Bc (t y) (succW (t y))
      k (j y) (actS (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2)) :=
    fun k => bAnd (bAnd (bAnd (wSame (Wv k ht') (wSucc (Wv k ht))) (bNot (tZero (Wv k ht'))))
      (dImp (wSame hj (Wv k ht)) (nEq (S 3 k ht' hj) hAs)))
      (dImp (tNot (wSame hj (Wv k ht))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bPop : ∀ k, B e (fun y => popB (β y) (w2 y) Bc (t y) (succW (t y))
      k (j y)) :=
    fun k => bAnd (wSame (Wv k ht') (wPred0 (Wv k ht)))
      (dImp (tNot (wSame hj (wPred0 (Wv k ht)))) (nEq (S 3 k ht' hj) (S 3 k ht hj)))
  have bStack : ∀ k, B e (fun y => stackB (β y) (w2 y) Bc (t y)
      (succW (t y)) (j y)
      (actKind (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2)
      (actK (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2)
      (actS (astep c.prog (decPc (sv (β y) Bc 0 (t y) 0 []))
        (sv (β y) Bc 1 (t y) 0 [])
        (fun k => tiK k y)).2.2) k) :=
    fun k => bIf (nEq hKind (nK 0)) (bSame k)
      (bIf (nEq hKind (nK 1)) (bIf (nEq hAk (nK k)) (bPush k) (bSame k))
        (bIf (nEq hAk (nK k)) (bPop k) (bSame k)))
  exact bOr (tZero ht')
    (bAnd (bAnd (nEq (S 0 0 ht' (wK [])) hA1) (nEq (S 1 0 ht' (wK [])) hA2))
      (bAllFin c.nstk bStack))

/-- The final check is a polynomial-time Boolean function of its parts. -/
theorem chkFinalG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} {wt w2 : α → ℕ}
    (hβ : OrcOK e β) (hWt : N e wt) (hW2 : N e w2) :
    B e (fun y => chkFinalB c (β y) (wt y) (w2 y) Bc) := by
  have hT : W e (fun y => binW (wt y) (2 ^ wt y - 1)) :=
    wEq (wRepeat hWt true) (fun y => (binW_ones _).symm)
  exact bAnd (bAnd (bAnd (nEq (nSvG hβ 0 0 Bc hT (wK [])) (nK 0)) (bK (decide (c.kout < c.nstk))))
    (wSame (wWvG hβ c.kout hW2 hT) (wBin hW2 (nK 1))))
    (nEq (nSvG hβ 3 c.kout Bc hT (wBin hW2 (nK 0))) (nK 1))

/-- The initial check, with the input read off the input word. -/
theorem chkInitG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool} {xi : α → Word} {wt w2 u : α → ℕ}
    (hβ : OrcOK e β) (hx : W e xi) (hWt : N e wt) (hW2 : N e w2) (hu : N e u) :
    B e (fun y => chkInitB c ((xi y).map (fun b => cond b 1 0)) (β y)
      (wt y) (w2 y) Bc (u y)) := by
  have hz : W e (fun y => binW (wt y) 0) := wBin hWt (nK 0)
  have hn : N e (fun y => (xi y).length) := wLen hx
  have hel : N e (fun y => if u y < (xi y).length then
      (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0) :=
    nIf (nLt hu hn) (nIf (bTrue (bGet hx (nSub (nSub hn (nK 1)) hu))) (nK 1) (nK 0)) (nK 0)
  have hk : ∀ k, B e (fun y =>
      if k = c.kin then decide (wv (β y) (w2 y) 2 (binW (wt y) 0) k
          = binW (w2 y) (xi y).length) &&
        decide (u y < (xi y).length → sv (β y) Bc 3 (binW (wt y) 0) k
          (binW (w2 y) (u y)) = (if u y < (xi y).length then
            (if (xi y).getD ((xi y).length - 1 - u y) false = true then 1 else 0) else 0))
      else decide (wv (β y) (w2 y) 2 (binW (wt y) 0) k = binW (w2 y) 0)) := by
    intro k
    by_cases hkk : k = c.kin
    · refine wEq (bAnd (wSame (wWvG hβ k hW2 hz) (wBin hW2 hn))
        (dImp (nLt hu hn) (nEq (nSvG hβ 3 k Bc hz (wBin hW2 hu)) hel))) (fun y => ?_)
      dsimp only
      rw [ifp _ _ hkk]
    · refine wEq (wSame (wWvG hβ k hW2 hz) (wBin hW2 (nK 0))) (fun y => ?_)
      dsimp only
      rw [ifn _ _ hkk]
  refine wEq (bAnd (bAnd (nEq (nSvG hβ 0 0 Bc hz (wK [])) (nK (c.pc₀ + 1)))
    (nEq (nSvG hβ 1 0 Bc hz (wK [])) (nK c.state₀))) (bAllFin c.nstk hk)) (fun y => ?_)
  dsimp only
  unfold chkInitB
  simp only [List.length_map, el_map]

/-- The check with the top-index field is a polynomial-time Boolean function of its parts. -/
theorem nchkG_B (c : Code) (Bc : ℕ) {β : α → ℕ → List Bool → ℕ → List Bool → ℕ → Bool}
    {xi t j : α → Word} {wt w2 u : α → ℕ} (hβ : OrcOK e β) (hx : W e xi) (hWt : N e wt)
    (hW2 : N e w2) (ht : W e t) (hj : W e j) (hu : N e u) :
    B e (fun y => nchkB c ((xi y).map (fun b => cond b 1 0)) (β y) (wt y) (w2 y) Bc
      (t y) (j y) (u y)) := by
  have hτ : ∀ k, N e (fun y => tauF (β y) Bc c.nstk (t y) k) := by
    intro k
    by_cases hk : k < c.nstk
    · refine wEq (nSvG hβ 4 k Bc ht (wK [])) (fun y => ?_)
      dsimp only
      unfold tauF
      rw [ifp _ _ hk]
    · refine wEq (nK 0) (fun y => ?_)
      dsimp only
      unfold tauF
      rw [ifn _ _ hk]
  have hcons : B e (fun y => consB c (β y) (w2 y) Bc (t y) (j y)) :=
    bAllFin c.nstk (fun k => bIf (tZero (wWvG hβ k hW2 ht))
      (nEq (nSvG hβ 4 k Bc ht (wK [])) (nK 0))
      (dImp (wSame hj (wPred0 (wWvG hβ k hW2 ht)))
        (nEq (nAdd (nSvG hβ 3 k Bc ht hj) (nK 1)) (nSvG hβ 4 k Bc ht (wK [])))))
  exact bAnd (bAnd (bAnd (chkInitG_B c Bc hβ hx hWt hW2 hu) hcons)
    (chkStepG_B c Bc hβ hW2 ht hj hτ)) (chkFinalG_B c Bc hβ hWt hW2)

/-! # Arithmetic modulo `p` in the calculus: products -/

/-- The product of a list modulo `p`, as the calculus computes it. -/
def prodMod (p : ℕ) (l : List ℕ) : ℕ := l.foldl (fun acc v => min (acc * v % p) p) 1

theorem prodMod_snoc (p : ℕ) (l : List ℕ) (v : ℕ) :
    prodMod p (l ++ [v]) = min (prodMod p l * v % p) p := by
  unfold prodMod
  rw [List.foldl_append]
  rfl

/-- The product modulo `p` of `f 0, …, f (n - 1)`, all computed. -/
theorem nProd {n p : α → ℕ} {f : ℕ → α → ℕ} (hn : N e n) (hp : N e p)
    (hf : N (extended e) (fun y => f y.1 y.2)) :
    N e (fun x => prodMod (p x) ((List.range (n x)).map (fun i => f i x))) := by
  obtain ⟨gf, hgf, egf⟩ := hf
  let stepP : Word → Word := fun y =>
    pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1
      (pairB ((unpairB (unpairB (unpairB y).2).2).1 ++ [true])
        (un (min (((unpairB (unpairB (unpairB y).2).2).2.length *
            (gf (pairB (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB y).2).1)).length)
          % (unpairB y).1.length) (unpairB y).1.length))))
  have hstep : WordTime stepP := by
    have A : W (id : Word → Word) (fun y => (unpairB y).1) := wFst wId
    have C : W (id : Word → Word) (fun y => (unpairB (unpairB y).2).1) := wFst (wSnd wId)
    have IW : W (id : Word → Word) (fun y => (unpairB (unpairB (unpairB y).2).2).1) :=
      wFst (wSnd (wSnd wId))
    have ACC : W (id : Word → Word) (fun y => (unpairB (unpairB (unpairB y).2).2).2) :=
      wSnd (wSnd (wSnd wId))
    have val := wOne (wPair IW C) hgf
    exact realize (wEq (wPair A (wPair C (wPair (wApp IW (wK [true]))
      (nMin (nMod (nMul (wLen ACC) (wLen val)) (wLen A)) (wLen A))))) (fun _ => rfl))
  have hi : WordTime (fun s => stepP^[((unpairB s).1).length] ((unpairB s).2)) := by
    refine cpt_iterMeasure hstep (fun y => (unpairB y).1.length + 5) 5 ?_ ?_ ?_
      cpt_unpairB1 cpt_unpairB2
    · intro y
      show (unpairB (stepP y)).1.length + 5 ≤ _
      show (unpairB (pairB _ _)).1.length + 5 ≤ _
      rw [unpairB_pairB]
    · intro y
      have h1 := unpairB_length y
      have h2 := unpairB_length (unpairB y).2
      have h3 := unpairB_length (unpairB (unpairB y).2).2
      show (pairB _ (pairB _ (pairB _ _))).length ≤ _
      rw [pairB_length, pairB_length, pairB_length, un_length, List.length_append,
        List.length_cons, List.length_nil]
      omega
    · intro y
      have h1 := unpairB_length y
      show (unpairB y).1.length + 5 ≤ _
      omega
  have key : ∀ (x : α) (i : ℕ),
      stepP^[i] (pairB (un (p x)) (pairB (e x) (pairB [] (un 1))))
        = pairB (un (p x)) (pairB (e x) (pairB (un i)
          (un (prodMod (p x) ((List.range i).map (fun i => f i x)))))) := by
    intro x i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      show pairB _ (pairB _ (pairB _ _)) = _
      rw [unpairB_pairB, unpairB_pairB, unpairB_pairB]
      have eg : gf (pairB (un i) (e x)) = un (f i x) := egf (i, x)
      rw [eg, un_length, un_length, un_length, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, prodMod_snoc]
      have e1 : un i ++ [true] = un (i + 1) := (List.replicate_succ' ..).symm
      rw [e1]
  refine wEq (wSnd (wSnd (wSnd (wOne (wPair hn (wPair hp (wPair wId
    (wPair (wK []) (nK 1))))) hi)))) (fun x => ?_)
  show (unpairB (unpairB (unpairB (stepP^[((unpairB (pairB (un (n x))
      (pairB (un (p x)) (pairB (e x) (pairB [] (un 1)))))).1).length]
    ((unpairB (pairB (un (n x)) (pairB (un (p x)) (pairB (e x) (pairB [] (un 1)))))).2))).2).2).2
    = _
  rw [unpairB_pairB]
  simp only [un_length]
  rw [key, unpairB_pairB, unpairB_pairB, unpairB_pairB]

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_74
/-! # The polynomial evaluated in natural numbers modulo `p` -/

section natEval

open MvPolynomial

/-- One factor: the value at a variable, or one minus it, modulo `p`. -/
def facN (p : ℕ) (r : ℕ → ℕ) (S : List ℕ) (a i : ℕ) : ℕ :=
  if a.testBit i then r (S.getD i 0) else (p + 1 - r (S.getD i 0)) % p

/-- The multilinear extension at the point `r`, modulo `p`. -/
def mleN (p : ℕ) (r : ℕ → ℕ) (S : List ℕ) (f : (ℕ → Bool) → Bool) : ℕ :=
  ((List.range (2 ^ S.length)).map (fun a =>
    (if f (asg S a) then 1 else 0) * prodMod p ((List.range S.length).map (facN p r S a)))).sum % p

/-- The product over the checks at the point `r`, modulo `p`. -/
def gN {ι : Type} (p : ℕ) (r : ℕ → ℕ) (L : List ι) (S : ι → List ℕ)
    (f : ι → (ℕ → Bool) → Bool) : ℕ :=
  prodMod p (L.map (fun q => mleN p r (S q) (f q)))

private theorem wm__gh_jkivilin_ad93b6b6_74 : True := trivial

theorem prodMod_cast (p : ℕ) (hp : 0 < p) (l : List ℕ) :
    ((prodMod p l : ℕ) : ZMod p) = (l.map (Nat.cast : ℕ → ZMod p)).prod := by
  induction l using List.reverseRecOn with
  | nil => simp [prodMod]
  | append_singleton l v ih =>
    rw [prodMod_snoc, Nat.min_eq_left (Nat.mod_lt _ hp).le, ZMod.natCast_mod, Nat.cast_mul, ih,
      List.map_append, List.prod_append]
    simp

theorem sum_range_list {R : Type} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem prod_range_list {R : Type} [CommMonoid R] (g : ℕ → R) (n : ℕ) :
    ((List.range n).map g).prod = ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

theorem mleL_eval_any {F : Type} [Field F] (S : List ℕ) (f : (ℕ → Bool) → Bool) (x : ℕ → F) :
    eval x (mleL S f : MvPolynomial ℕ F) = ∑ a ∈ Finset.range (2 ^ S.length),
      b2f (f (asg S a)) * ∏ i ∈ Finset.range S.length,
        (if a.testBit i then x (S.getD i 0) else 1 - x (S.getD i 0)) := by
  unfold mleL
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, eval_C, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp

theorem mleN_cast (p : ℕ) [Fact p.Prime] (r : ℕ → ℕ) (hr : ∀ v, r v ≤ p) (S : List ℕ)
    (f : (ℕ → Bool) → Bool) :
    ((mleN p r S f : ℕ) : ZMod p)
      = eval (fun v => (r v : ZMod p)) (mleL S f : MvPolynomial ℕ (ZMod p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [mleL_eval_any]
  unfold mleN
  rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map, sum_range_list]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Function.comp]
  rw [Nat.cast_mul, prodMod_cast p hp, List.map_map, prod_range_list]
  congr 1
  · unfold b2f
    split <;> simp
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp]
    unfold facN
    split
    · rfl
    · rw [ZMod.natCast_mod, Nat.cast_sub (by have := hr (S.getD i 0); omega), Nat.cast_add,
        ZMod.natCast_self]
      simp

theorem gN_cast {ι : Type} (p : ℕ) [Fact p.Prime] (r : ℕ → ℕ) (hr : ∀ v, r v ≤ p) (L : List ι)
    (S : ι → List ℕ) (f : ι → (ℕ → Bool) → Bool) :
    ((gN p r L S f : ℕ) : ZMod p)
      = eval (fun v => (r v : ZMod p)) (gprod L S f : MvPolynomial ℕ (ZMod p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold gN gprod
  rw [prodMod_cast p hp, List.map_map, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  exact mleN_cast p r hr (S q) (f q)

end natEval

/-! # Numbers of the words the checks use, a capped oracle, and congruence on the domain -/

theorem num_binW_mod : ∀ (Wd n : ℕ), num (binW Wd n) = n % 2 ^ Wd
  | 0, n => by simp [binW, num, Nat.mod_one]
  | Wd + 1, n => by
    rw [binW, num, num_binW_mod Wd (n / 2), pow_succ', Nat.mod_mul]
    by_cases h : n % 2 = 1
    · simp [h]
    · have : n % 2 = 0 := by omega
      simp [this]

theorem num_succ_zero : ∀ w : List Bool, num w + 1 = 2 ^ w.length → num (succW w) = 0
  | [], _ => rfl
  | false :: w, h => by
    have := num_lt w
    simp only [num, Bool.false_eq_true, ite_false, List.length_cons, pow_succ] at h
    omega
  | true :: w, h => by
    have h' : num w + 1 = 2 ^ w.length := by
      simp only [num, ite_true, List.length_cons, pow_succ] at h
      omega
    have := num_succ_zero w h'
    simp [succW, num, this]

theorem num_succW_mod (w : List Bool) : num (succW w) = (num w + 1) % 2 ^ w.length := by
  have hlt := num_lt w
  rcases Nat.lt_or_ge (num w + 1) (2 ^ w.length) with h | h
  · rw [num_succW' w h, Nat.mod_eq_of_lt h]
  · have he : num w + 1 = 2 ^ w.length := by omega
    rw [num_succ_zero w he, he, Nat.mod_self]

/-- The variable number from numbers. -/
def idxN (s0 A nstk B2 I f tn k jcode i : ℕ) : ℕ :=
  s0 + ((((f * A + tn) * (nstk + 1) + min k nstk) * B2 + jcode) * I + i)

theorem idx_eq (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (i : ℕ) :
    idx P f t k j i = idxN P.s0 (2 ^ P.Wt) P.nstk (2 ^ P.W2 + 1) P.I f (num t) k (jc j) i := rfl

/-- The oracle of an assignment, with the numbers of the words computed under a cap. -/
noncomputable def bC (s0 A nstk B2 I cap : ℕ) (σ : ℕ → Bool) :
    ℕ → List Bool → ℕ → List Bool → ℕ → Bool :=
  fun f t k j i =>
    σ (idxN s0 A nstk B2 I f (numU cap t) k (if j = [] then 0 else numU cap j + 1) i)

theorem bC_eq (P : Par) (cap : ℕ) (σ : ℕ → Bool) (f : ℕ) (t : List Bool) (k : ℕ)
    (j : List Bool) (i : ℕ) (ht : 2 ^ t.length ≤ cap) (hj : 2 ^ j.length ≤ cap) :
    bC P.s0 (2 ^ P.Wt) P.nstk (2 ^ P.W2 + 1) P.I cap σ f t k j i = bS P σ f t k j i := by
  unfold bC bS
  rw [idx_eq, numU_eq cap t ht, numU_eq cap j hj]
  rfl

/-- The check reads the oracle only at time words of length `Wt` and position words that are
empty or of length `W2`. -/
theorem nchkB_congr_dom (c : Code) (input : List ℕ)
    (β β' : ℕ → List Bool → ℕ → List Bool → ℕ → Bool) (Wt W2 Bc : ℕ)
    (h : ∀ (f : ℕ) (t' : List Bool) (k : ℕ) (j' : List Bool) (i : ℕ), t'.length = Wt →
      (j' = [] ∨ j'.length = W2) → β f t' k j' i = β' f t' k j' i)
    (t j : List Bool) (u : ℕ) (ht : t.length = Wt) (hj : j.length = W2) :
    nchkB c input β Wt W2 Bc t j u = nchkB c input β' Wt W2 Bc t j u := by
  have hs : ∀ (f : ℕ) (t' : List Bool) (k : ℕ) (j' : List Bool), t'.length = Wt →
      (j' = [] ∨ j'.length = W2) → sv β Bc f t' k j' = sv β' Bc f t' k j' :=
    fun f t' k j' h1 h2 => sv_congr _ _ _ _ _ _ _ (fun i _ => h f t' k j' i h1 h2)
  have hw : ∀ (t' : List Bool) (k : ℕ), t'.length = Wt → wv β W2 2 t' k = wv β' W2 2 t' k :=
    fun t' k h1 => wv_congr _ _ _ _ _ _ (fun i _ => h 2 t' k [] i h1 (Or.inl rfl))
  have z0 := binW_length Wt 0
  have zs : (succW t).length = Wt := by rw [succW_length]; exact ht
  have zA := binW_length Wt (2 ^ Wt - 1)
  unfold nchkB
  have e1 : chkInitB c input β Wt W2 Bc u = chkInitB c input β' Wt W2 Bc u :=
    chkInitB_congr c input input β β' Wt W2 Bc u rfl rfl (hs 0 _ 0 [] z0 (Or.inl rfl))
      (hs 1 _ 0 [] z0 (Or.inl rfl)) (fun k _ => hw _ k z0)
      (hs 3 _ c.kin _ z0 (Or.inr (binW_length _ _)))
  have e4 : ∀ k, k < c.nstk → sv β Bc 4 t k [] = sv β' Bc 4 t k [] :=
    fun k _ => hs 4 t k [] ht (Or.inl rfl)
  have e2 : consB c β W2 Bc t j = consB c β' W2 Bc t j :=
    consB_congr c β β' W2 Bc t j (fun k hk => ⟨hw t k ht, e4 k hk, hs 3 t k j ht (Or.inr hj)⟩)
  have eτ : tauF β Bc c.nstk t = tauF β' Bc c.nstk t := tauF_congr _ _ _ _ _ e4
  have e3 : chkStepGB c β W2 Bc (tauF β Bc c.nstk t) t j
      = chkStepGB c β' W2 Bc (tauF β' Bc c.nstk t) t j := by
    rw [eτ]
    exact chkStepGB_congr c β β' W2 Bc _ t j (hs 0 t 0 [] ht (Or.inl rfl))
      (hs 1 t 0 [] ht (Or.inl rfl)) (hs 0 _ 0 [] zs (Or.inl rfl)) (hs 1 _ 0 [] zs (Or.inl rfl))
      (fun k _ => ⟨hw _ k zs, hw t k ht, hs 3 _ k j zs (Or.inr hj), hs 3 t k j ht (Or.inr hj)⟩)
  have e5 : chkFinalB c β Wt W2 Bc = chkFinalB c β' Wt W2 Bc :=
    chkFinalB_congr c β β' Wt W2 Bc (hs 0 _ 0 [] zA (Or.inl rfl)) (hw _ c.kout zA)
      (hs 3 _ c.kout _ zA (Or.inr (binW_length _ _)))
  rw [e1, e2, e3, e5]

theorem sum_as_len (b : ℕ → Bool) (g : ℕ → ℕ) (l : List ℕ) :
    (l.map (fun a => (if b a = true then 1 else 0) * g a)).sum
      = (l.flatMap (fun a => if b a = true then un (g a) else [])).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.length_append]
    cases b a <;> simp

/-! # The assignment oracle in the calculus -/

theorem bAsg {S : α → List ℕ} {a v : α → ℕ} (hS : L e un S) (ha : N e a) (hv : N e v) :
    B e (fun y => asg (S y) (a y) (v y)) := by
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have hv' : N (extended e) (fun z : ℕ × α => v z.2) := wLift hv
  have hS' : L (extended e) un (fun z : ℕ × α => S z.2) := wLift hS
  have htb : B (extended e) (fun z : ℕ × α => (a z.2).testBit z.1) := by
    refine wEq (nEq (nMod (nDivPow ha' (nK 2) (wIndex (e := e))) (nK 2)) (nK 1)) (fun z => ?_)
    dsimp only
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have hg : N (extended e) (fun z : ℕ × α => (S z.2).getD z.1 0) :=
    lGet (v := un) hS' (wIndex (e := e)) 0
  exact wExists (n := fun y => (S y).length)
    (f := fun pos y => decide ((S y).getD pos 0 = v y) && (a y).testBit pos) (lLen hS)
    (bAnd (nEq hg hv') htb)

/-- The capped oracle of an assignment given by a list and a number is a polynomial-time
oracle family. -/
theorem bC_ok {s0 A B2 I cap a : α → ℕ} {S : α → List ℕ} (nstk : ℕ) (hs0 : N e s0) (hA : N e A)
    (hB2 : N e B2) (hI : N e I) (hcap : N e cap) (ha : N e a) (hS : L e un S) :
    OrcOK e (fun y => bC (s0 y) (A y) nstk (B2 y) (I y) (cap y) (asg (S y) (a y))) := by
  intro f k t j i ht hj hi
  have hs0' : N (extended e) (fun z : ℕ × α => s0 z.2) := wLift hs0
  have hA' : N (extended e) (fun z : ℕ × α => A z.2) := wLift hA
  have hB2' : N (extended e) (fun z : ℕ × α => B2 z.2) := wLift hB2
  have hI' : N (extended e) (fun z : ℕ × α => I z.2) := wLift hI
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have hS' : L (extended e) un (fun z : ℕ × α => S z.2) := wLift hS
  have hjc : N (extended e) (fun z : ℕ × α => if j z = [] then 0 else numU (cap z.2) (j z) + 1) :=
    nIf (wSame hj (wK [])) (nK 0) (nAdd (nNumU hcap' hj) (nK 1))
  have hv : N (extended e) (fun z : ℕ × α => idxN (s0 z.2) (A z.2) nstk (B2 z.2) (I z.2) f
      (numU (cap z.2) (t z)) k (if j z = [] then 0 else numU (cap z.2) (j z) + 1) (i z)) :=
    nAdd hs0' (nAdd (nMul (nAdd (nMul (nAdd (nMul (nAdd (nMul (nK f) hA') (nNumU hcap' ht))
      (nK (nstk + 1))) (nK (min k nstk))) hB2') hjc) hI') hi)
  exact bAsg hS' ha' hv

/-! # The variable list of a check from numbers -/

/-- A block of variables from numbers. -/
def blkN (s0 A nstk B2 I f tn k jcode n : ℕ) : List ℕ :=
  (List.range n).map (idxN s0 A nstk B2 I f tn k jcode)

theorem blk_eq (P : Par) (f : ℕ) (t : List Bool) (k : ℕ) (j : List Bool) (n : ℕ) :
    blk P f t k j n = blkN P.s0 (2 ^ P.Wt) P.nstk (2 ^ P.W2 + 1) P.I f (num t) k (jc j) n := rfl

theorem jc_binW (Wd n : ℕ) (h : 1 ≤ Wd) : jc (binW Wd n) = n % 2 ^ Wd + 1 := by
  unfold jc
  have hne : binW Wd n ≠ [] := by
    intro he
    have := binW_length Wd n
    rw [he] at this
    simp at this
    omega
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_75
  rw [ifn _ _ hne, num_binW_mod]

/-- The variable list of the check `(tn, jn, u)` from numbers: `A = 2^Wt`, `E2 = 2^W2`. -/
def SchkN (c : Code) (Bc s0 A E2 I W2 nstk tn jn u : ℕ) : List ℕ :=
  [s0 - 1 - u] ++
  (blkN s0 A nstk (E2 + 1) I 0 0 0 0 Bc ++ blkN s0 A nstk (E2 + 1) I 1 0 0 0 Bc ++
    (List.range c.nstk).flatMap (fun k => blkN s0 A nstk (E2 + 1) I 2 0 k 0 W2) ++
    blkN s0 A nstk (E2 + 1) I 3 0 c.kin (u % E2 + 1) Bc) ++
  ((List.range c.nstk).flatMap (fun k =>
    (blkN s0 A nstk (E2 + 1) I 2 (tn % A) k 0 W2 ++
      blkN s0 A nstk (E2 + 1) I 3 (tn % A) k (jn % E2 + 1) Bc) ++
    blkN s0 A nstk (E2 + 1) I 4 (tn % A) k 0 Bc)) ++
  (blkN s0 A nstk (E2 + 1) I 0 (tn % A) 0 0 Bc ++ blkN s0 A nstk (E2 + 1) I 1 (tn % A) 0 0 Bc ++
    blkN s0 A nstk (E2 + 1) I 0 ((tn % A + 1) % A) 0 0 Bc ++
    blkN s0 A nstk (E2 + 1) I 1 ((tn % A + 1) % A) 0 0 Bc ++
    (List.range c.nstk).flatMap (fun k =>
      blkN s0 A nstk (E2 + 1) I 2 ((tn % A + 1) % A) k 0 W2 ++
        blkN s0 A nstk (E2 + 1) I 3 ((tn % A + 1) % A) k (jn % E2 + 1) Bc)) ++
  (blkN s0 A nstk (E2 + 1) I 0 ((A - 1) % A) 0 0 Bc ++
    blkN s0 A nstk (E2 + 1) I 2 ((A - 1) % A) c.kout 0 W2 ++
    blkN s0 A nstk (E2 + 1) I 3 ((A - 1) % A) c.kout (0 % E2 + 1) Bc)

private theorem wm__gh_jkivilin_ad93b6b6_75 : True := trivial

theorem Schk_eq (P : Par) (c : Code) (Bc : ℕ) (hW2 : 1 ≤ P.W2) (tn jn u : ℕ) :
    Schk P c Bc (tn, jn, u)
      = SchkN c Bc P.s0 (2 ^ P.Wt) (2 ^ P.W2) P.I P.W2 P.nstk tn jn u := by
  have j0 : jc ([] : List Bool) = 0 := rfl
  have hs : num (succW (binW P.Wt tn)) = (tn % 2 ^ P.Wt + 1) % 2 ^ P.Wt := by
    rw [num_succW_mod, num_binW_mod, binW_length]
  unfold Schk depS SchkN rowS yv
  simp only [blk_eq, num_binW_mod, hs, jc_binW _ _ hW2, j0, Nat.zero_mod]

theorem len_flat (n c : ℕ) (g : ℕ → List ℕ) (h : ∀ k, (g k).length = c) :
    ((List.range n).flatMap g).length = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [h]
    ring

theorem blkN_len (s0 A nstk B2 I f tn k jcode n : ℕ) :
    (blkN s0 A nstk B2 I f tn k jcode n).length = n := by
  unfold blkN; simp

theorem SchkN_len (c : Code) (Bc s0 A E2 I W2 nstk tn jn u : ℕ) :
    (SchkN c Bc s0 A E2 I W2 nstk tn jn u).length
      = 1 + 9 * Bc + 3 * c.nstk * Bc + (3 * c.nstk + 1) * W2 := by
  unfold SchkN
  simp only [List.length_append, List.length_cons, List.length_nil, blkN_len]
  rw [len_flat c.nstk W2 _ (fun k => blkN_len _ _ _ _ _ _ _ _ _ _),
    len_flat c.nstk (W2 + Bc + Bc) _ (fun k => by
      simp only [List.length_append, blkN_len]),
    len_flat c.nstk (W2 + Bc) _ (fun k => by
      simp only [List.length_append, blkN_len])]
  ring

theorem lFlatK (n : ℕ) {g : ℕ → α → List ℕ} (h : ∀ k, L e un (g k)) :
    L e un (fun y => (List.range n).flatMap (fun k => g k y)) := by
  induction n with
  | zero => exact wK []
  | succ n ih =>
    refine wEq (lApp ih (h n)) (fun y => ?_)
    show encList un ((List.range n).flatMap (fun k => g k y) ++ g n y)
      = encList un ((List.range (n + 1)).flatMap (fun k => g k y))
    rw [List.range_succ, List.flatMap_append]
    simp

theorem lBlkN {s0 A B2 I tn jcd n : α → ℕ} (nstk f k : ℕ) (hs0 : N e s0) (hA : N e A)
    (hB2 : N e B2) (hI : N e I) (htn : N e tn) (hjc : N e jcd) (hn : N e n) :
    L e un (fun y => blkN (s0 y) (A y) nstk (B2 y) (I y) f (tn y) k (jcd y) (n y)) := by
  have hs0' : N (extended e) (fun z : ℕ × α => s0 z.2) := wLift hs0
  have hA' : N (extended e) (fun z : ℕ × α => A z.2) := wLift hA
  have hB2' : N (extended e) (fun z : ℕ × α => B2 z.2) := wLift hB2
  have hI' : N (extended e) (fun z : ℕ × α => I z.2) := wLift hI
  have htn' : N (extended e) (fun z : ℕ × α => tn z.2) := wLift htn
  have hjc' : N (extended e) (fun z : ℕ × α => jcd z.2) := wLift hjc
  have hv : N (extended e) (fun z : ℕ × α => idxN (s0 z.2) (A z.2) nstk (B2 z.2) (I z.2) f
      (tn z.2) k (jcd z.2) z.1) :=
    nAdd hs0' (nAdd (nMul (nAdd (nMul (nAdd (nMul (nAdd (nMul (nK f) hA') htn')
      (nK (nstk + 1))) (nK (min k nstk))) hB2') hjc') hI') (wIndex (e := e)))
  exact lRange (v := un) (n := n)
    (f := fun i y => idxN (s0 y) (A y) nstk (B2 y) (I y) f (tn y) k (jcd y) i) hn hv

/-- The variable list of a check is a list of the calculus. -/
theorem lSchkN (c : Code) (Bc nstk : ℕ) {s0 A E2 I W2 tn jn u : α → ℕ} (hs0 : N e s0)
    (hA : N e A) (hE2 : N e E2) (hI : N e I) (hW2 : N e W2) (htn : N e tn) (hjn : N e jn)
    (hu : N e u) :
    L e un (fun y => SchkN c Bc (s0 y) (A y) (E2 y) (I y) (W2 y) nstk (tn y) (jn y) (u y)) := by
  have hB2 := nAdd hE2 (nK 1)
  have bk : ∀ (f k : ℕ) {t' jc' n' : α → ℕ}, N e t' → N e jc' → N e n' →
      L e un (fun y => blkN (s0 y) (A y) nstk (E2 y + 1) (I y) f (t' y) k (jc' y) (n' y)) :=
    fun f k _ _ _ h1 h2 h3 => lBlkN nstk f k hs0 hA hB2 hI h1 h2 h3
  have z : N e (fun _ : α => 0) := nK 0
  have hBc : N e (fun _ : α => Bc) := nK Bc
  have ht := nMod htn hA
  have hsu := nMod (nAdd ht (nK 1)) hA
  have hon := nMod (nSub hA (nK 1)) hA
  have hjj := nAdd (nMod hjn hE2) (nK 1)
  have huu := nAdd (nMod hu hE2) (nK 1)
  have h00 := nAdd (nMod z hE2) (nK 1)
  exact lApp (lApp (lApp (lApp
    (lCons (v := un) (a := fun y => s0 y - 1 - u y) (l := fun _ => [])
      (nSub (nSub hs0 (nK 1)) hu) (wK []))
    (lApp (lApp (lApp (bk 0 0 z z hBc) (bk 1 0 z z hBc))
      (lFlatK c.nstk (fun k => bk 2 k z z hW2))) (bk 3 c.kin z huu hBc)))
    (lFlatK c.nstk (fun k => lApp (lApp (bk 2 k ht z hW2) (bk 3 k ht hjj hBc))
      (bk 4 k ht z hBc))))
    (lApp (lApp (lApp (lApp (bk 0 0 ht z hBc) (bk 1 0 ht z hBc)) (bk 0 0 hsu z hBc))
      (bk 1 0 hsu z hBc)) (lFlatK c.nstk (fun k => lApp (bk 2 k hsu z hW2) (bk 3 k hsu hjj hBc)))))
    (lApp (lApp (bk 0 0 hon z hBc) (bk 2 c.kout hon z hW2)) (bk 3 c.kout hon h00 hBc))

/-! # The multilinear extension of one check, modulo `p`, as a number of the calculus -/

/-- The value at a point of the multilinear extension of the check `(tn, jn, u)`, modulo `p`,
is a number of the calculus. `A` and `E2` are `2^wt` and `2^w2` as given numbers; `cap` is a
number above both. -/
theorem nMleN (c : Code) (Bc : ℕ) {x y1 : α → Word} {r : α → List ℕ}
    {p s0 wt A w2 E2 I cap tn jn u : α → ℕ}
    (hx : W e x) (hy1 : W e y1) (hr : L e un r) (hp : N e p) (hs0 : N e s0) (hWt : N e wt)
    (hA : N e A) (hW2 : N e w2) (hE2 : N e E2) (hI : N e I) (hcap : N e cap) (htn : N e tn)
    (hjn : N e jn) (hu : N e u)
    (hAe : ∀ y, A y = 2 ^ wt y) (hE2e : ∀ y, E2 y = 2 ^ w2 y) (hw2 : ∀ y, 1 ≤ w2 y)
    (hc1 : ∀ y, 2 ^ wt y ≤ cap y) (hc2 : ∀ y, 2 ^ w2 y ≤ cap y) :
    N e (fun y => mleN (p y) (fun v => (r y).getD v 0)
      (Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (tn y, jn y, u y))
      (fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y) (tn y, jn y, u y))) := by
  have key : ∀ y, Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (tn y, jn y, u y)
      = SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y) (jn y) (u y) := by
    intro y
    rw [Schk_eq _ c Bc (hw2 y), hAe, hE2e]
  have hS : L e un (fun y => SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y) (jn y)
      (u y)) := lSchkN c Bc c.nstk hs0 hA hE2 hI hW2 htn hjn hu
  have hpow : N e (fun y => 2 ^ (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y)
      (jn y) (u y)).length) := by
    refine wEq (nMul (nK (2 ^ (1 + 9 * Bc + 3 * c.nstk * Bc))) (nPow hE2 (3 * c.nstk + 1)))
      (fun y => congrArg un ?_)
    dsimp only
    rw [SchkN_len, hE2e, ← pow_mul, ← pow_add]
    congr 1
    ring
  -- one more index: the assignment number
  have hS1 : L (extended e) un (fun z : ℕ × α => SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2)
      (w2 z.2) c.nstk (tn z.2) (jn z.2) (u z.2)) := wLift hS
  have hp1 : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hs01 : N (extended e) (fun z : ℕ × α => s0 z.2) := wLift hs0
  have hA1 : N (extended e) (fun z : ℕ × α => A z.2) := wLift hA
  have hE21 : N (extended e) (fun z : ℕ × α => E2 z.2) := wLift hE2
  have hI1 : N (extended e) (fun z : ℕ × α => I z.2) := wLift hI
  have hcap1 : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have hWt1 : N (extended e) (fun z : ℕ × α => wt z.2) := wLift hWt
  have hW21 : N (extended e) (fun z : ℕ × α => w2 z.2) := wLift hW2
  have htn1 : N (extended e) (fun z : ℕ × α => tn z.2) := wLift htn
  have hjn1 : N (extended e) (fun z : ℕ × α => jn z.2) := wLift hjn
  have hu1 : N (extended e) (fun z : ℕ × α => u z.2) := wLift hu
  have hx1 : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hy11 : W (extended e) (fun z : ℕ × α => y1 z.2) := wLift hy1
  have a1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  -- two more indices: the position in the variable list
  have hS2 : L (extended (extended e)) un (fun w : ℕ × ℕ × α => SchkN c Bc (s0 w.2.2) (A w.2.2)
      (E2 w.2.2) (I w.2.2) (w2 w.2.2) c.nstk (tn w.2.2) (jn w.2.2) (u w.2.2)) := wLift hS1
  have hr2 : L (extended (extended e)) un (fun w : ℕ × ℕ × α => r w.2.2) := wLift (wLift hr)
  have hp2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => p w.2.2) := wLift hp1
  have a2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.2.1) := wLift a1
  have i2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  have tb : B (extended (extended e)) (fun w : ℕ × ℕ × α => (w.2.1).testBit w.1) := by
    refine wEq (nEq (nMod (nDivPow a2 (nK 2) i2) (nK 2)) (nK 1)) (fun w => ?_)
    dsimp only
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have val : N (extended (extended e)) (fun w : ℕ × ℕ × α =>
      (r w.2.2).getD ((SchkN c Bc (s0 w.2.2) (A w.2.2) (E2 w.2.2) (I w.2.2) (w2 w.2.2) c.nstk
        (tn w.2.2) (jn w.2.2) (u w.2.2)).getD w.1 0) 0) :=
    lGet (v := un) hr2 (lGet (v := un) hS2 i2 0) 0
  have hfac : N (extended (extended e)) (fun w : ℕ × ℕ × α => facN (p w.2.2)
      (fun v => (r w.2.2).getD v 0) (SchkN c Bc (s0 w.2.2) (A w.2.2) (E2 w.2.2) (I w.2.2)
        (w2 w.2.2) c.nstk (tn w.2.2) (jn w.2.2) (u w.2.2)) w.2.1 w.1) :=
    wEq (nIf (bTrue tb) val (nMod (nSub (nAdd hp2 (nK 1)) val) hp2)) (fun _ => rfl)
  have hprod : N (extended e) (fun z : ℕ × α => prodMod (p z.2)
      ((List.range (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2)
        (jn z.2) (u z.2)).length).map
        (facN (p z.2) (fun v => (r z.2).getD v 0) (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2)
          (w2 z.2) c.nstk (tn z.2) (jn z.2) (u z.2)) z.1))) :=
    nProd (lLen hS1) hp1 hfac
  -- the check at the assignment
  have hβ := bC_ok (e := extended e) c.nstk hs01 hA1 (nAdd hE21 (nK 1)) hI1 hcap1 a1 hS1
  have hsig : W (extended e) (fun z : ℕ × α => (List.range (s0 z.2)).map
      (asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2) (jn z.2)
        (u z.2)) z.1)) :=
    bMap (n := fun z : ℕ × α => s0 z.2)
      (f := fun v z => asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk
        (tn z.2) (jn z.2) (u z.2)) z.1 v) hs01 (bAsg hS2 a2 i2)
  have hG := nchkG_B c Bc hβ (wPair hx1 (wApp hy11 hsig)) hWt1 hW21 (wBin hWt1 htn1)
    (wBin hW21 hjn1) hu1
  have hchk : B (extended e) (fun z : ℕ × α =>
      fchk ⟨s0 z.2, wt z.2, w2 z.2, c.nstk, I z.2⟩ c Bc (x z.2) (y1 z.2) (tn z.2, jn z.2, u z.2)
        (asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2) (jn z.2)
          (u z.2)) z.1)) := by
    refine wEq hG (fun z => congrArg (fun b => [b]) ?_)
    unfold fchk
    have hone : 1 ≤ cap z.2 := (Nat.one_le_two_pow).trans (hc1 z.2)
    refine nchkB_congr_dom c _ _ _ _ _ _ (fun f t' k j' i ht' hj' => ?_) _ _ _
      (binW_length _ _) (binW_length _ _)
    have hb := bC_eq ⟨s0 z.2, wt z.2, w2 z.2, c.nstk, I z.2⟩ (cap z.2)
      (asg (SchkN c Bc (s0 z.2) (A z.2) (E2 z.2) (I z.2) (w2 z.2) c.nstk (tn z.2) (jn z.2)
        (u z.2)) z.1) f t' k j' i
      (by rw [ht']; exact hc1 z.2)
      (by
        rcases hj' with h | h
        · rw [h]; exact hone
        · rw [h]; exact hc2 z.2)
    rw [← hb]
    show bC (s0 z.2) (A z.2) c.nstk (E2 z.2 + 1) (I z.2) (cap z.2) _ f t' k j' i = _
    rw [hAe, hE2e]
  have hsum := nMod (wLen (wRange (n := fun y => 2 ^ (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y)
      c.nstk (tn y) (jn y) (u y)).length)
    (f := fun a y => if fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y)
        (tn y, jn y, u y) (asg (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk (tn y) (jn y)
          (u y)) a) = true
      then un (prodMod (p y) ((List.range (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y) c.nstk
        (tn y) (jn y) (u y)).length).map
        (facN (p y) (fun v => (r y).getD v 0) (SchkN c Bc (s0 y) (A y) (E2 y) (I y) (w2 y)
          c.nstk (tn y) (jn y) (u y)) a))) else [])
    hpow (propIf (bTrue hchk) hprod (wK [])))) hp
  refine wEq hsum (fun y => congrArg un ?_)
  dsimp only
  rw [key y]
  unfold mleN
  rw [sum_as_len]

theorem gN_range (p : ℕ) (r : ℕ → ℕ) (P : Par) (len : ℕ) (S : ℕ × ℕ × ℕ → List ℕ)
    (f : ℕ × ℕ × ℕ → (ℕ → Bool) → Bool) :
    gN p r (instL P len) S f = prodMod p ((List.range (2 ^ P.Wt * 2 ^ P.W2 * (len + 1))).map
      (fun n => mleN p r (S (decI P len n)) (f (decI P len n)))) := by
  unfold gN instL
  rw [List.map_map]
  rfl

/-- The value of the product polynomial at a point, modulo `p`, is a number of the calculus. -/
theorem nGN (c : Code) (Bc : ℕ) {x y1 : α → Word} {r : α → List ℕ}
    {p s0 wt A w2 E2 I cap : α → ℕ}
    (hx : W e x) (hy1 : W e y1) (hr : L e un r) (hp : N e p) (hs0 : N e s0) (hWt : N e wt)
    (hA : N e A) (hW2 : N e w2) (hE2 : N e E2) (hI : N e I) (hcap : N e cap)
    (hAe : ∀ y, A y = 2 ^ wt y) (hE2e : ∀ y, E2 y = 2 ^ w2 y) (hw2 : ∀ y, 1 ≤ w2 y)
    (hc1 : ∀ y, 2 ^ wt y ≤ cap y) (hc2 : ∀ y, 2 ^ w2 y ≤ cap y) :
    N e (fun y => gN (p y) (fun v => (r y).getD v 0)
      (instL ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ (2 * (x y).length + (y1 y).length + s0 y + 1))
      (Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc)
      (fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y))) := by
  have hlen : N e (fun y => 2 * (x y).length + (y1 y).length + s0 y + 1) :=
    nAdd (nAdd (nAdd (nMul (nK 2) (wLen hx)) (wLen hy1)) hs0) (nK 1)
  have hl1 : N (extended e) (fun z : ℕ × α =>
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_76
      2 * (x z.2).length + (y1 z.2).length + s0 z.2 + 1 + 1) := nAdd (wLift hlen) (nK 1)
  have hE21 : N (extended e) (fun z : ℕ × α => E2 z.2) := wLift hE2
  have n1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hq := nDiv n1 hl1
  have hf := nMleN (e := extended e) c Bc (x := fun z : ℕ × α => x z.2) (y1 := fun z => y1 z.2)
    (r := fun z => r z.2) (p := fun z => p z.2) (s0 := fun z => s0 z.2) (wt := fun z => wt z.2)
    (A := fun z => A z.2) (w2 := fun z => w2 z.2) (E2 := fun z => E2 z.2) (I := fun z => I z.2)
    (cap := fun z => cap z.2) (wLift hx) (wLift hy1) (wLift hr) (wLift hp) (wLift hs0)
    (wLift hWt) (wLift hA) (wLift hW2) hE21 (wLift hI) (wLift hcap)
    (nDiv hq hE21) (nMod hq hE21) (nMod n1 hl1)
    (fun z => hAe z.2) (fun z => hE2e z.2) (fun z => hw2 z.2) (fun z => hc1 z.2)
    (fun z => hc2 z.2)
  have hprod := nProd (n := fun y => A y * E2 y * (2 * (x y).length + (y1 y).length + s0 y + 1 + 1))
    (f := fun n y => mleN (p y) (fun v => (r y).getD v 0)
      (Schk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc
        (n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) / E2 y,
          n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) % E2 y,
          n % (2 * (x y).length + (y1 y).length + s0 y + 1 + 1)))
      (fchk ⟨s0 y, wt y, w2 y, c.nstk, I y⟩ c Bc (x y) (y1 y)
        (n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) / E2 y,
          n / (2 * (x y).length + (y1 y).length + s0 y + 1 + 1) % E2 y,
          n % (2 * (x y).length + (y1 y).length + s0 y + 1 + 1))))
    (nMul (nMul hA hE2) (nAdd hlen (nK 1))) hp hf
  refine wEq hprod (fun y => congrArg un ?_)
  dsimp only
  rw [gN_range, hAe, hE2e]
  rfl

/-! # Interpolation modulo `p` in natural numbers -/

section interp

open Polynomial

/-- The inverse of `a` modulo `p`, found by search. -/
def invN (p a : ℕ) : ℕ :=
  ((List.range p).map (fun b => if a * b % p = 1 then b else 0)).sum % p

/-- The value at `t` of the polynomial of degree at most `d` with the values `vals j` at
`j = 0, …, d`, modulo `p`. -/
def lagN (p d : ℕ) (vals : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((List.range (d + 1)).map (fun j => vals j *
    (prodMod p ((List.range (d + 1)).map (fun l => if l = j then 1 else (t + p - l % p) % p)) *
      invN p (prodMod p ((List.range (d + 1)).map
        (fun l => if l = j then 1 else (j + p - l % p) % p)))))).sum % p

private theorem wm__gh_jkivilin_ad93b6b6_76 : True := trivial

theorem invN_cast (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    ((invN p a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold invN
  rw [ZMod.natCast_mod, sum_range_list,
    Finset.sum_eq_single ((a : ZMod p)⁻¹).val]
  · have h1 : a * ((a : ZMod p)⁻¹).val % p = 1 := by
      have : ((a * ((a : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
      have h2 := congrArg ZMod.val this
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      exact h2
    rw [ifp _ _ h1, ZMod.natCast_zmod_val]
  · intro b hb hne
    by_cases hc : a * b % p = 1
    · exfalso
      apply hne
      have hbl : b < p := Finset.mem_range.mp hb
      have : ((a * b : ℕ) : ZMod p) = 1 := by
        rw [← ZMod.natCast_mod, hc, Nat.cast_one]
      rw [Nat.cast_mul] at this
      have hb' : (b : ZMod p) = (a : ZMod p)⁻¹ := by
        rw [← mul_one (a : ZMod p)⁻¹, ← this, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [← hb', ZMod.val_natCast, Nat.mod_eq_of_lt hbl]
    · rw [ifn _ _ hc]
  · intro h
    exact absurd (Finset.mem_range.mpr (ZMod.val_lt _)) h

theorem sub_cast (p : ℕ) [Fact p.Prime] (t l : ℕ) :
    (((t + p - l % p) % p : ℕ) : ZMod p) = (t : ZMod p) - (l : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hl : l % p ≤ t + p := (Nat.mod_lt l hp).le.trans (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod, Nat.cast_sub hl, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod]

theorem prod_skip {R : Type} [CommMonoid R] (n j : ℕ) (g : ℕ → R) :
    ∏ l ∈ Finset.range n, (if l = j then 1 else g l) = ∏ l ∈ (Finset.range n).erase j, g l := by
  rw [← Finset.prod_erase (Finset.range n) (a := j) (by simp)]
  apply Finset.prod_congr rfl
  intro l hl
  rw [ifn _ _ (Finset.ne_of_mem_erase hl)]

/-- The natural-number interpolation computes the value of Mathlib's interpolation polynomial
over `ZMod p`. -/
theorem lagN_cast (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d < p) (vals : ℕ → ℕ) (t : ℕ) :
    ((lagN p d vals t : ℕ) : ZMod p) =
      (Lagrange.interpolate (Finset.range (d + 1)) (fun l : ℕ => (l : ZMod p))
        (fun j => (vals j : ZMod p))).eval (t : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hne : ∀ j l : ℕ, j ∈ Finset.range (d + 1) → l ∈ (Finset.range (d + 1)).erase j →
      (j : ZMod p) - (l : ZMod p) ≠ 0 := by
    intro j l hj hl
    have h1 := Finset.mem_range.mp hj
    have h2 := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
    have h3 := Finset.ne_of_mem_erase hl
    intro h0
    have := sub_eq_zero.mp h0
    have hv := congrArg ZMod.val this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    exact h3 hv.symm
  unfold lagN
  rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map, sum_range_list,
    Lagrange.interpolate_apply, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Function.comp]
  rw [Nat.cast_mul, Nat.cast_mul, prodMod_cast p hp, List.map_map, prod_range_list, eval_mul,
    eval_C, Lagrange.basis, eval_prod]
  congr 1
  have hD : ((prodMod p ((List.range (d + 1)).map
      (fun l => if l = j then 1 else (j + p - l % p) % p)) : ℕ) : ZMod p)
      = ∏ l ∈ (Finset.range (d + 1)).erase j, ((j : ZMod p) - (l : ZMod p)) := by
    rw [prodMod_cast p hp, List.map_map, prod_range_list, ← prod_skip]
    apply Finset.prod_congr rfl
    intro l _
    simp only [Function.comp]
    split
    · simp
    · exact sub_cast p j l
  have hD0 : ((prodMod p ((List.range (d + 1)).map
      (fun l => if l = j then 1 else (j + p - l % p) % p)) : ℕ) : ZMod p) ≠ 0 := by
    rw [hD]
    exact Finset.prod_ne_zero_iff.mpr (fun l hl => hne j l hj hl)
  rw [invN_cast p _ hD0, hD]
  have hT : ∏ l ∈ Finset.range (d + 1),
      ((Nat.cast ∘ fun l => if l = j then 1 else (t + p - l % p) % p) l : ZMod p)
      = ∏ l ∈ (Finset.range (d + 1)).erase j, ((t : ZMod p) - (l : ZMod p)) := by
    rw [← prod_skip]
    apply Finset.prod_congr rfl
    intro l _
    simp only [Function.comp]
    split
    · simp
    · exact sub_cast p t l
  rw [hT, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  unfold Lagrange.basisDivisor
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, mul_comm]

end interp

/-! # Sums, inverses, interpolation and primality in the calculus -/

theorem flat_un_len (g : ℕ → ℕ) (l : List ℕ) :
    (l.flatMap (fun i => un (g i))).length = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, un_length]; rfl

theorem nSum {n : α → ℕ} {f : ℕ → α → ℕ} (hn : N e n)
    (hf : N (extended e) (fun y => f y.1 y.2)) :
    N e (fun x => ((List.range (n x)).map (fun i => f i x)).sum) := by
  refine wEq (wLen (wRange (f := fun i x => un (f i x)) hn hf)) (fun x => congrArg un ?_)
  exact flat_un_len _ _

theorem nInvN {p a : α → ℕ} (hp : N e p) (ha : N e a) : N e (fun y => invN (p y) (a y)) := by
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact nMod (nSum (f := fun b y => if a y * b % p y = 1 then b else 0) hp
    (nIf (nEq (nMod (nMul ha' i1) hp') (nK 1)) i1 (nK 0))) hp

/-- The interpolated value, with the values read from a list. -/
theorem nLagN {p d t : α → ℕ} {vals : α → List ℕ} (hp : N e p) (hd : N e d) (hvals : L e un vals)
    (ht : N e t) : N e (fun y => lagN (p y) (d y) (fun j => (vals y).getD j 0) (t y)) := by
  have hd1 := nAdd hd (nK 1)
  have hp1 : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hd11 : N (extended e) (fun z : ℕ × α => d z.2 + 1) := wLift hd1
  have ht1 : N (extended e) (fun z : ℕ × α => t z.2) := wLift ht
  have hv1 : L (extended e) un (fun z : ℕ × α => vals z.2) := wLift hvals
  have j1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hp2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => p w.2.2) := wLift hp1
  have ht2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => t w.2.2) := wLift ht1
  have j2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.2.1) := wLift j1
  have l2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  have fac : ∀ {b : ℕ × ℕ × α → ℕ}, N (extended (extended e)) b →
      N (extended (extended e)) (fun w : ℕ × ℕ × α =>
        if w.1 = w.2.1 then 1 else (b w + p w.2.2 - w.1 % p w.2.2) % p w.2.2) :=
    fun hb => nIf (nEq l2 j2) (nK 1) (nMod (nSub (nAdd hb hp2) (nMod l2 hp2)) hp2)
  have num1 := nProd (e := extended e) (n := fun z => d z.2 + 1) (p := fun z => p z.2)
    (f := fun l z => if l = z.1 then 1 else (t z.2 + p z.2 - l % p z.2) % p z.2) hd11 hp1
    (fac ht2)
  have den1 := nProd (e := extended e) (n := fun z => d z.2 + 1) (p := fun z => p z.2)
    (f := fun l z => if l = z.1 then 1 else (z.1 + p z.2 - l % p z.2) % p z.2) hd11 hp1
    (fac j2)
  have term := nMul (lGet (v := un) hv1 j1 0) (nMul num1 (nInvN hp1 den1))
  exact nMod (nSum (n := fun y => d y + 1)
    (f := fun j y => (vals y).getD j 0 *
      (prodMod (p y) ((List.range (d y + 1)).map
        (fun l => if l = j then 1 else (t y + p y - l % p y) % p y)) *
        invN (p y) (prodMod (p y) ((List.range (d y + 1)).map
          (fun l => if l = j then 1 else (j + p y - l % p y) % p y))))) hd1 term) hp

/-- Primality by trial division. -/
def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun m => !decide (p % m = 0) || decide (m = 1))

theorem primeB_iff (p : ℕ) : primeB p = true ↔ p.Prime := by
  unfold primeB
  rw [Nat.prime_def_lt, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h m hm hd => ?_, fun h m hm => ?_⟩
  · have := h m (List.mem_range.mpr hm)
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff] at this
    rcases this with h1 | h1
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) h1
    · exact h1
  · rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]
    by_cases hd : p % m = 0
    · exact Or.inr (h m (List.mem_range.mp hm) (Nat.dvd_of_mod_eq_zero hd))
    · exact Or.inl hd

theorem bPrime {p : α → ℕ} (hp : N e p) : B e (fun y => primeB (p y)) := by
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact bAnd (nLe (nK 2) hp) (wForall (f := fun m y => !decide (p y % m = 0) || decide (m = 1)) hp
    (bOr (bNot (nEq (nMod hp' i1) (nK 0))) (nEq i1 (nK 1))))

/-! # Primes missing a nonzero count; sampling counts -/

theorem prime_misses (n m : ℕ) (hn : n ≠ 0) (hle : n ≤ 2 ^ m) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcard : m < P.card) : ∃ p ∈ P, ¬ p ∣ n := by
  by_contra hno
  have hall : ∀ p ∈ P, p ∣ n := fun p hp => by
    by_contra h
    exact hno ⟨p, hp, h⟩
  have hdvd : ∏ p ∈ P, p ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hall
  have hprod : 2 ^ P.card ≤ ∏ p ∈ P, p := by
    have := Finset.prod_le_prod (s := P) (f := fun _ => 2) (g := fun p => p)
      (fun p hp => (hP p hp).two_le)
    rw [Finset.prod_const] at this
    exact this
  have h1 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have h2 : 2 ^ (m + 1) ≤ 2 ^ P.card := Nat.pow_le_pow_right (by norm_num) hcard
  have h3 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have h4 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-! ## Enough primes below a polynomial bound -/

theorem sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_77
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

/-- The central binomial coefficient is at most `(2n)` to the number of primes up to `2n`. -/
theorem centralBinom_le (n : ℕ) (hn : 0 < n) :
    (2 * n).choose n ≤ (2 * n) ^ ((Finset.range (2 * n + 1)).filter Nat.Prime).card := by
  have h := Nat.prod_pow_factorization_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  rw [← h, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_le_prod
  intro p _
  by_cases hp : p.Prime
  · simp only [hp, ite_true]
    exact Nat.pow_factorization_choose_le (by omega)
  · simp only [hp, ite_false, Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    exact Nat.le_refl _

/-- There are more than `M` primes up to `2 (M + 2)^2`. -/
theorem many_primes (M : ℕ) :
    M < ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card := by
  by_contra hno
  have hπ : ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card ≤ M := by omega
  have hn : 0 < (M + 2) ^ 2 := by positivity
  have h1 : 4 ^ ((M + 2) ^ 2) ≤ (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2).choose ((M + 2) ^ 2) :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom ((M + 2) ^ 2)
  have h2 := centralBinom_le ((M + 2) ^ 2) hn
  have h3 : (2 * (M + 2) ^ 2) ^ ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card
      ≤ (2 * (M + 2) ^ 2) ^ M := Nat.pow_le_pow_right (by omega) hπ
  -- with s = 2M + 4: 4n = s^2 ≤ 2^s
  have hs : (2 * M + 4) ^ 2 ≤ 2 ^ (2 * M + 4) := sq_le_two_pow _ (by omega)
  have e4n : 4 * (M + 2) ^ 2 = (2 * M + 4) ^ 2 := by ring
  have hA : (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2) ^ M ≤ (4 * (M + 2) ^ 2) ^ (M + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) M) (by nlinarith [hn])
  have hB : (4 * (M + 2) ^ 2) ^ (M + 1) ≤ 2 ^ ((2 * M + 4) * (M + 1)) := by
    rw [e4n, pow_mul]
    exact Nat.pow_le_pow_left hs (M + 1)
  have hC : 4 ^ ((M + 2) ^ 2) = 2 ^ ((2 * M + 4) * (M + 2)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hD : 2 ^ ((2 * M + 4) * (M + 1)) < 2 ^ ((2 * M + 4) * (M + 2)) :=
    Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have hE : 4 ^ ((M + 2) ^ 2) ≤ (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2) ^ M :=
    h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have := hE.trans (hA.trans hB)
  rw [hC] at this
  omega

/-- More than `m` primes in the range from `B0` to `2 (m + B0 + 2)^2`. -/
theorem primes_in_range (m B0 : ℕ) :
    m < ((Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter
      (fun p => p.Prime ∧ B0 ≤ p)).card := by
  have h := many_primes (m + B0)
  have hsub : (Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter Nat.Prime ⊆
      (Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter (fun p => p.Prime ∧ B0 ≤ p)
        ∪ Finset.range B0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    by_cases hb : B0 ≤ p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  omega

/-- Tuples whose coordinatewise images lie in `Acc` are at most `|Acc| F^m`, when every fiber
of `f` has at most `F` elements. -/
theorem pre_card {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (f : A → B) (F m : ℕ)
    (hF : ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ F) (Acc : Finset (Fin m → B)) :
    (Finset.univ.filter (fun a : Fin m → A => (fun i => f (a i)) ∈ Acc)).card
      ≤ Acc.card * F ^ m := by
  have hsub : Finset.univ.filter (fun a : Fin m → A => (fun i => f (a i)) ∈ Acc) ⊆
      Acc.biUnion (fun v => Fintype.piFinset (fun i => Finset.univ.filter (fun a => f a = v i))) := by
    intro a ha
    have hmem := (Finset.mem_filter.mp ha).2
    refine Finset.mem_biUnion.mpr ⟨_, hmem, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (F ^ m) (fun v _ => ?_)).trans (by rw [smul_eq_mul])
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin m, (Finset.univ.filter (fun a => f a = v i)).card
      ≤ ∏ _i : Fin m, F := Finset.prod_le_prod (fun i _ => hF (v i))
    _ = F ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A residue class modulo `p` has at most `N / p + 1` members below `N`. -/
theorem mod_fiber (N p c : ℕ) :
    ((Finset.range N).filter (fun b => b % p = c)).card ≤ N / p + 1 := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.range N).filter (fun b => b % p = c))
    (t := Finset.range (N / p + 1)) (fun b => b / p)
    (fun b hb => by
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hb'.le))))
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have e1 := Nat.div_add_mod a p
      have e2 := Nat.div_add_mod b p
      simp only [] at hab
      rw [hab, ha'] at e1
      rw [hb'] at e2
      omega)
  rw [Finset.card_range] at h
  exact h

/-- Bernoulli's inequality in the form used here. -/
theorem bernoulli_nat (q : ℕ) : ∀ m, m ≤ q + 1 → (q + 1) ^ m * (q + 1 - m) ≤ q ^ m * (q + 1) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    obtain ⟨r, hr⟩ : ∃ r, q + 1 - (m + 1) = r := ⟨_, rfl⟩
    have hr' : q + 1 - m = r + 1 := by omega
    have hq : q = r + m := by omega
    rw [hr] 
    rw [hr'] at h
    have h2 : (q + 1) * r ≤ q * (r + 1) := by
      rw [hq]; nlinarith
    calc (q + 1) ^ (m + 1) * r = (q + 1) ^ m * ((q + 1) * r) := by ring
      _ ≤ (q + 1) ^ m * (q * (r + 1)) := Nat.mul_le_mul_left _ h2
      _ = (q + 1) ^ m * (r + 1) * q := by ring
      _ ≤ q ^ m * (q + 1) * q := Nat.mul_le_mul_right _ h
      _ = q ^ (m + 1) * (q + 1) := by ring

/-- For `q ≥ 2m`: `(q+1)^m ≤ 2 q^m`. -/
theorem succ_pow_le (q m : ℕ) (h : 2 * m ≤ q) : (q + 1) ^ m ≤ 2 * q ^ m := by
  have hb := bernoulli_nat q m (by omega)
  have h1 : q + 1 ≤ 2 * (q + 1 - m) := by omega
  have h2 : (q + 1) ^ m * (q + 1) ≤ 2 * q ^ m * (q + 1) := by
    calc (q + 1) ^ m * (q + 1) ≤ (q + 1) ^ m * (2 * (q + 1 - m)) := Nat.mul_le_mul_left _ h1
      _ = 2 * ((q + 1) ^ m * (q + 1 - m)) := by ring
      _ ≤ 2 * (q ^ m * (q + 1)) := Nat.mul_le_mul_left _ hb
      _ = 2 * q ^ m * (q + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-! # The cuts -/

section cuts

open PEqualNP.CircuitLowerBounds

/-- Second level in the verifier form of `Defs/TimeAlt`. -/
def Sigma2Form (L : Language Bool) : Prop :=
  ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ), DecidableInPolyTime encodePair R ∧
    ∀ x : List Bool, x ∈ L ↔ Alt 2 (p.eval x.length) (fun w => (x, w) ∈ R)

/-- Merlin-Arthur, in the form of the hub's statement 19f700f5b349. -/
def InMA (L : Language Bool) : Prop :=
  ∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)

open Classical in
/-- The prover's answers to the `m` queries the verifier asks on input `x` with random string
`r`: query number `i` is `Qf (x, 1^i 0 r)`, answered by membership in `O`. -/
noncomputable def answers (O : Language Bool) (Qf : List Bool × List Bool → List Bool)
    (x r : List Bool) (m : ℕ) : List Bool :=
  (List.range m).map (fun i => decide (Qf (x, List.replicate i true ++ false :: r) ∈ O))

/-- A public-coin proof system with the prover given as a language: polynomial-time queries
`Qf` and decision `V0`, an honest prover `O` in EXP, completeness 2/3 with `O`, soundness 1/3
against every prover `A`. The queries do not depend on earlier answers; a query carries what
the prover may see (the input and a prefix of the random string). -/
def HasProtocol (L : Language Bool) : Prop :=
  ∃ (Qf : List Bool × List Bool → List Bool) (V0 : Set (List Bool × List Bool))
    (q : Polynomial ℕ) (O : Language Bool),
    ComputableInPolyTime encodePair (fun x : List Bool => x) Qf ∧
    DecidableInPolyTime encodePair V0 ∧ O ∈ EXP ∧
    ∀ x : List Bool,
      (x ∈ L → ∃ S : Finset (Fin (q.eval x.length) → Bool),
        (∀ r ∈ S, (x, List.ofFn r ++ answers O Qf x (List.ofFn r) (q.eval x.length)) ∈ V0) ∧
          2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧
      (x ∉ L → ∀ (A : Language Bool) (S : Finset (Fin (q.eval x.length) → Bool)),
        (∀ r ∈ S, (x, List.ofFn r ++ answers A Qf x (List.ofFn r) (q.eval x.length)) ∈ V0) →
          3 * S.card ≤ 2 ^ q.eval x.length)

/-- Cut 1: deterministic exponential time is inside nondeterministic exponential time. -/
theorem cut1 : EXP ⊆ NEXP := exp_sub_nexp

/-- Cut 2 (Meyer): with polynomial-size circuits, exponential time is in the second level. -/
theorem cut2 : EXP ⊆ PPoly → ∀ L : Language Bool, L ∈ EXP → Sigma2Form L :=
  fun h L hL => meyer h L hL

/-! ## Towards cut 4 -/

theorem dropN_len (s : Word) : (dropN s).length ≤ s.length := by
  unfold dropN
  rw [List.length_tail]
  have : (s.dropWhile id).length ≤ s.length := (List.dropWhile_sublist id).length_le
  omega

/-- EXP is closed under stripping a padding in front. -/
theorem exp_dropN (O : Language Bool) (hO : O ∈ EXP) :
    ({z | dropN z ∈ O} : Language Bool) ∈ EXP := by
  obtain ⟨k, f, hf, hcomp⟩ := hO
  obtain ⟨p, hp⟩ := PEqualNP.Library.Machines.time_of_polyTime cpt_dropN
  obtain ⟨j, hj⟩ := PEqualNP.Library.Helpers.polynomial_le_pow_add p
  obtain ⟨K, hK⟩ := final_bound (j + k + 6) (j + k + 1)
  have h := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    Computability.encodeBool dropN f (fun n => p.eval n) (fun n => 2 ^ (n ^ k) + k) (fun n => n)
    hp hcomp (fun a b hab => by
      show 2 ^ (a ^ k) + k ≤ 2 ^ (b ^ k) + k
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.pow_le_pow_left hab k)
      omega) dropN_len
  refine ⟨K, fun z => f (dropN z), fun z => hf (dropN z),
    PEqualNP.Library.Machines.time_mono h (fun n => le_trans ?_ (hK n))⟩
  have hP1 : n + 1 ≤ (n + 1) ^ (j + k + 1) := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ (j + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : n ^ j ≤ (n + 1) ^ (j + k + 1) :=
    (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 2 ^ (n ^ k) ≤ 2 ^ ((n + 1) ^ (j + k + 1)) :=
    Nat.pow_le_pow_right (by norm_num)
      ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hPE : (n + 1) ^ (j + k + 1) ≤ 2 ^ ((n + 1) ^ (j + k + 1)) := (Nat.lt_two_pow_self).le
  have hpn := hj n
  generalize (n + 1) ^ (j + k + 1) = P at hP1 h1 h2 hPE ⊢
  have hE1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  have hs : p.eval n + (2 * n + 2) + (2 ^ (n ^ k) + k) ≤ (j + k + 4) * 2 ^ P := by
    have e : (j + k + 4) * 2 ^ P = j * 2 ^ P + k * 2 ^ P + 4 * 2 ^ P := by ring
    have a1 : j ≤ j * 2 ^ P := Nat.le_mul_of_pos_right _ hE1
    have a2 : k ≤ k * 2 ^ P := Nat.le_mul_of_pos_right _ hE1
    rw [e]
    generalize 2 ^ P = E at *
    generalize j * E = jE at *
    generalize k * E = kE at *
    omega
  show p.eval n + (2 * n + 2) + (2 ^ (n ^ k) + k) ≤ 2 ^ ((j + k + 6) * P)
  calc p.eval n + (2 * n + 2) + (2 ^ (n ^ k) + k) ≤ (j + k + 4) * 2 ^ P := hs
    _ ≤ 2 ^ (j + k + 4) * 2 ^ P := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (j + k + 4 + P) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((j + k + 6) * P) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have e : (j + k + 6) * P = (j + k + 5) * P + P := by ring
        have : j + k + 5 ≤ (j + k + 5) * P := Nat.le_mul_of_pos_right _ (by omega)
        rw [e]
        omega

/-- The first `a` coordinates of a longer random string. -/
def preF {a b : ℕ} (h : a ≤ b) (r : Fin b → Bool) : Fin a → Bool :=
  fun i => r ⟨i.1, lt_of_lt_of_le i.2 h⟩

private theorem wm__gh_jkivilin_ad93b6b6_77 : True := trivial

theorem ofFn_pre {a b : ℕ} (h : a ≤ b) (r : Fin b → Bool) :
    (List.ofFn r).take a = List.ofFn (preF h r) := by
  apply List.ext_getElem
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_78
  · simp [h]
  · intro i h1 h2
    simp [preF]

/-- A set of long strings is at most `2^(b-a)` times the set of its prefixes. -/
theorem card_pre_le {a b : ℕ} (h : a ≤ b) (S' : Finset (Fin b → Bool)) :
    S'.card ≤ (S'.image (preF h)).card * 2 ^ (b - a) := by
  have hinj := Finset.card_le_card_of_injOn (s := S')
    (t := (S'.image (preF h)) ×ˢ (Finset.univ : Finset (Fin (b - a) → Bool)))
    (fun r => (preF h r, fun i : Fin (b - a) => r ⟨a + i.1, by omega⟩))
    (fun r hr => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hr), Finset.mem_univ _⟩)
    (fun r1 _ r2 _ he => by
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      funext i
      by_cases hi : i.1 < a
      · have := congrFun he1 ⟨i.1, hi⟩
        exact this
      · have := congrFun he2 ⟨i.1 - a, by omega⟩
        simp only [] at this
        have e : (⟨a + (i.1 - a), by omega⟩ : Fin b) = i := Fin.ext (by simp; omega)
        rw [e] at this
        exact this)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hinj
  exact hinj

/-- Extend a short string by a tail. -/
def extF {a b : ℕ} (p : (Fin a → Bool) × (Fin (b - a) → Bool)) : Fin b → Bool :=
  fun i => if hi : i.1 < a then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - a, by omega⟩

private theorem wm__gh_jkivilin_ad93b6b6_78 : True := trivial

theorem pre_ext {a b : ℕ} (h : a ≤ b) (p : (Fin a → Bool) × (Fin (b - a) → Bool)) :
    preF h (extF p) = p.1 := by
  funext i
  unfold preF extF
  simp [i.2]

theorem ext_inj {a b : ℕ} (h : a ≤ b) :
    Function.Injective (extF : (Fin a → Bool) × (Fin (b - a) → Bool) → Fin b → Bool) := by
  intro p1 p2 he
  apply Prod.ext
  · rw [← pre_ext h p1, ← pre_ext h p2, he]
  · funext i
    have := congrFun he ⟨a + i.1, by omega⟩
    unfold extF at this
    simp only [Nat.not_lt.mpr (Nat.le_add_right a i.1), dite_false, Nat.add_sub_cancel_left] at this
    exact this

theorem ofFn_getD (l : List Bool) (b : ℕ) (hl : l.length = b) :
    List.ofFn (fun i : Fin b => l.getD i.1 false) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2

theorem wPadq {n : α → ℕ} {w : α → Word} (hn : N e n) (hw : W e w) :
    W e (fun y => padq (n y) (w y)) :=
  wEq (wApp (nSub (nSub hn (nK 1)) (wLen hw)) (wApp (wK [false]) hw)) (fun _ => rfl)

theorem wQf {Qf : List Bool × List Bool → List Bool}
    (hQ : ComputableInPolyTime encodePair (fun x : List Bool => x) Qf) {f g : α → Word}
    (hf : W e f) (hg : W e g) : W e (fun y => Qf (f y, g y)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun s => Qf (u s, v s), cpt_comp (cpt_pair hu hv) hQ, fun x => by
    show Qf (u (e x), v (e x)) = Qf (f x, g x)
    rw [eu, ev]⟩

end cuts

section proto

open PEqualNP.CircuitLowerBounds

/-! # Pass 9: small tools for the proof system -/

theorem ind_sum (s : ℕ) : ∀ M : ℕ,
    ((List.range M).map (fun i => if i < s then 1 else 0)).sum = min s M
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ind_sum s M]
    by_cases h : M < s
    · simp [h]; omega
    · simp [h]; omega

theorem pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hs : 0 < Nat.size n := Nat.size_pos.mpr h
    have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

theorem nSize {n : α → ℕ} (hn : N e n) : N e (fun y => Nat.size (n y)) := by
  have hn' : N (extended e) (fun z : ℕ × α => n z.2) := wLift hn
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have h := nSum (n := fun y => n y + 1)
    (f := fun i y => if min (2 ^ i) (n y + 1) ≤ n y then 1 else 0) (nAdd hn (nK 1))
    (nIf (nLe (nCapPow (nK 2) i1 (nAdd hn' (nK 1))) hn') (nK 1) (nK 0))
  refine wEq h (fun y => congrArg un ?_)
  dsimp only
  have e1 : (fun i => if min (2 ^ i) (n y + 1) ≤ n y then 1 else 0)
      = (fun i => if i < Nat.size (n y) then 1 else 0) := by
    funext i
    have : min (2 ^ i) (n y + 1) ≤ n y ↔ i < Nat.size (n y) := by
      rw [Nat.lt_size]
      omega
    simp only [this]
  rw [e1, ind_sum]
  have : Nat.size (n y) ≤ n y + 1 := Nat.size_le.mpr (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
  omega

theorem nPowSize {n : α → ℕ} (hn : N e n) : N e (fun y => 2 ^ Nat.size (n y)) := by
  refine wEq (nCapPow (nK 2) (nSize hn) (nAdd (nMul (nK 2) hn) (nK 1))) (fun y => congrArg un ?_)
  exact min_eq_left (pow_size_le _)

theorem hd_rep (i : ℕ) (r : Word) : hd (List.replicate i true ++ false :: r) = un i := by
  unfold hd
  induction i with
  | zero => simp [un]
  | succ m ih => simp [List.replicate_succ, ih, un]

theorem dropN_rep (i : ℕ) (r : Word) : dropN (List.replicate i true ++ false :: r) = r := by
  unfold dropN
  induction i with
  | zero => simp
  | succ m ih => simp [List.replicate_succ]

theorem block_map {β : Type} (f : ℕ → β) (n off k : ℕ) (h : off + k ≤ n) :
    (((List.range n).map f).drop off).take k = (List.range k).map (fun b => f (off + b)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp

theorem block_flat (kb : ℕ) : ∀ (l : List ℕ) (v : ℕ), v < l.length →
    ((l.flatMap (binW kb)).drop (v * kb)).take kb = binW kb (l.getD v 0)
  | [], v, h => by simp at h
  | a :: l, 0, _ => by
    rw [List.flatMap_cons, Nat.zero_mul, List.drop_zero,
      List.take_left' (binW_length kb a)]
    rfl
  | a :: l, v + 1, h => by
    have h' : v < l.length := by simpa using h
    rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm (v * kb) kb]
    have : List.drop (kb + v * kb) (binW kb a ++ l.flatMap (binW kb))
        = List.drop (v * kb) (l.flatMap (binW kb)) := by
      rw [← List.drop_drop, List.drop_left' (binW_length kb a)]
    rw [this, block_flat kb l v h']
    simp

/-- The low bits of a number, lowest first, as numbers. -/
def rbits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, a => a % 2 :: rbits k (a / 2)

theorem rbits_length : ∀ k a, (rbits k a).length = k
  | 0, _ => rfl
  | k + 1, a => by rw [rbits, List.length_cons, rbits_length k]

theorem rbits_getD : ∀ (k a v : ℕ), v < k → (rbits k a).getD v 0 = a / 2 ^ v % 2
  | 0, _, _, h => by omega
  | k + 1, a, 0, _ => by simp [rbits]
  | k + 1, a, v + 1, h => by
    rw [rbits, List.getD_cons_succ, rbits_getD k (a / 2) v (by omega), Nat.div_div_eq_div_mul,
      pow_succ']

theorem sum_double {R : Type} [AddCommMonoid R] (G : ℕ → R) : ∀ n : ℕ,
    ∑ a ∈ Finset.range (2 * n), G a = ∑ a ∈ Finset.range n, (G (2 * a) + G (2 * a + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_double G n, Finset.sum_range_succ, add_assoc]

theorem sumB_range {F : Type} [Field F] (f : List F → F) : ∀ (k : ℕ) (pre : List F),
    sumB k f pre = ∑ a ∈ Finset.range (2 ^ k), f (pre ++ (rbits k a).map (fun b : ℕ => (b : F)))
  | 0, pre => by simp [sumB, rbits]
  | k + 1, pre => by
    rw [sumB, sumB_range f k, sumB_range f k, pow_succ', sum_double, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have e0 : rbits (k + 1) (2 * a) = 0 :: rbits k a := by
      rw [rbits, show 2 * a % 2 = 0 by omega, show 2 * a / 2 = a by omega]
    have e1 : rbits (k + 1) (2 * a + 1) = 1 :: rbits k a := by
      rw [rbits, show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]
    rw [e0, e1]
    simp [List.append_assoc]

open Polynomial in
theorem acc_of_local {F : Type} [Field F] (S : List F → F) (Φ : List F → F[X] → F) (d : ℕ → ℕ)
    (P : List F → F[X]) (ts : List F) (cl : ℕ → F)
    (hloc : ∀ i (hi : i < ts.length), (P (ts.take i)).natDegree ≤ d i ∧
      Φ (ts.take i) (P (ts.take i)) = cl i ∧ cl (i + 1) = (P (ts.take i)).eval ts[i])
    (hfin : cl ts.length = S ts) : acc S Φ d P [] (cl 0) ts := by
  have key : ∀ (rest pre : List F), pre ++ rest = ts → acc S Φ d P pre (cl pre.length) rest := by
    intro rest
    induction rest with
    | nil =>
      intro pre h
      rw [List.append_nil] at h
      subst h
      exact hfin
    | cons t rest ih =>
      intro pre h
      have hi : pre.length < ts.length := by rw [← h]; simp
      have ht : ts.take pre.length = pre := by rw [← h]; simp
      have hg : ts[pre.length] = t := by subst h; simp
      obtain ⟨h1, h2, h3⟩ := hloc pre.length hi
      rw [ht] at h1 h2 h3
      refine ⟨h1, h2, ?_⟩
      have := ih (pre ++ [t]) (by rw [List.append_assoc]; exact h)
      rw [List.length_append, List.length_singleton, h3, hg] at this
      exact this
  exact key ts [] rfl

/-! # Random bits to field elements: the count -/

theorem blk_fiber (kb p : ℕ) [NeZero p] (b : ZMod p) :
    (Finset.univ.filter (fun a : Fin kb → Bool => ((num (List.ofFn a) : ℕ) : ZMod p) = b)).card
      ≤ 2 ^ kb / p + 1 := by
  refine (Finset.card_le_card_of_injOn
    (t := (Finset.range (2 ^ kb)).filter (fun n => n % p = b.val))
    (fun a => num (List.ofFn a)) ?_ ?_).trans (mod_fiber _ _ _)
  · intro a ha
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
    · have := num_lt (List.ofFn a)
      rwa [List.length_ofFn] at this
    · rw [← ha', ZMod.val_natCast]
  · intro a _ a' _ h
    exact List.ofFn_injective (num_inj (List.ofFn a) (List.ofFn a') (by simp) h)

/-- Strings of `q` random bits whose first `m` blocks of `kb` bits, read as numbers modulo
`p`, land in `Acc`. -/
theorem sample_bound (q m kb p : ℕ) [NeZero p] (hfit : m * kb ≤ q)
    (Acc : Finset (Fin m → ZMod p)) (S : Finset (Fin q → Bool))
    (hS : ∀ r ∈ S, (fun i : Fin m =>
      ((num (((List.ofFn r).drop (i.1 * kb)).take kb) : ℕ) : ZMod p)) ∈ Acc) :
    S.card ≤ Acc.card * (2 ^ kb / p + 1) ^ m * 2 ^ (q - m * kb) := by
  classical
  have hidx : ∀ (i : Fin m) (b : Fin kb), i.1 * kb + b.1 < m * kb := by
    intro i b
    calc i.1 * kb + b.1 < i.1 * kb + kb := by omega
      _ = (i.1 + 1) * kb := by ring
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_79
      _ ≤ m * kb := Nat.mul_le_mul_right _ i.2
  let blk : (Fin (m * kb) → Bool) → (Fin m → Fin kb → Bool) :=
    fun r i b => r ⟨i.1 * kb + b.1, hidx i b⟩
  let f : (Fin kb → Bool) → ZMod p := fun a => ((num (List.ofFn a) : ℕ) : ZMod p)
  have hb : ∀ (r : Fin q → Bool) (i : Fin m),
      List.ofFn (blk (preF hfit r) i) = ((List.ofFn r).drop (i.1 * kb)).take kb := by
    intro r i
    have hle : i.1 * kb + kb ≤ q := by
      calc i.1 * kb + kb = (i.1 + 1) * kb := by ring
        _ ≤ m * kb := Nat.mul_le_mul_right _ i.2
        _ ≤ q := hfit
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      simp [blk, preF]
  have h1 := card_pre_le hfit S
  have h2 : (S.image (preF hfit)).card ≤ (Finset.univ.filter
      (fun t : Fin m → Fin kb → Bool => (fun i => f (t i)) ∈ Acc)).card := by
    refine Finset.card_le_card_of_injOn blk ?_ ?_
    · intro r' hr'
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr')
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have e : (fun i => f (blk (preF hfit r) i)) = (fun i : Fin m =>
          ((num (((List.ofFn r).drop (i.1 * kb)).take kb) : ℕ) : ZMod p)) :=
        funext (fun i => by
          show ((num (List.ofFn (blk (preF hfit r) i)) : ℕ) : ZMod p) = _
          rw [hb r i])
      rw [e]
      exact hS r hr
    · intro r1 _ r2 _ he
      funext l
      have hkb : 0 < kb := by
        rcases Nat.eq_zero_or_pos kb with h | h
        · exfalso
          have h0 : m * kb = 0 := by rw [h, Nat.mul_zero]
          have := lt_of_lt_of_eq l.2 h0
          omega
        · exact h
      have hdiv : l.1 / kb < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq l.2 (Nat.mul_comm m kb))
      have h3 := congrFun (congrFun he ⟨l.1 / kb, hdiv⟩) ⟨l.1 % kb, Nat.mod_lt _ hkb⟩
      have el : (⟨l.1 / kb * kb + l.1 % kb, hidx ⟨_, hdiv⟩ ⟨_, Nat.mod_lt _ hkb⟩⟩ :
          Fin (m * kb)) = l := Fin.ext (Nat.div_add_mod' l.1 kb)
      simp only [blk] at h3
      rw [el] at h3
      exact h3
  have h3 := pre_card f (2 ^ kb / p + 1) m (fun b => blk_fiber kb p b) Acc
  calc S.card ≤ (S.image (preF hfit)).card * 2 ^ (q - m * kb) := h1
    _ ≤ (Acc.card * (2 ^ kb / p + 1) ^ m) * 2 ^ (q - m * kb) :=
      Nat.mul_le_mul_right _ (h2.trans h3)

/-! # The parameters of the proof system -/

/-- The data of a second-level language: the length polynomial, a time polynomial, and the
code of a machine for the complement of the relation. -/
structure Sys where
  pR : Polynomial ℕ
  tT : Polynomial ℕ
  c : Code

/-- The length of each of the two quantified blocks. -/
def s1 (Y : Sys) (x : Word) : ℕ := Y.pR.eval x.length
/-- The width of the clock. -/
def wtP (Y : Sys) (x : Word) : ℕ := Nat.size (Y.tT.eval x.length + 1)
/-- The width of a stack position. -/
def w2P (Y : Sys) (x : Word) : ℕ :=
  Nat.size (2 * x.length + 2 * s1 Y x + 2 ^ wtP Y x + 3)
def parP (Y : Sys) (x : Word) : Par :=
  ⟨s1 Y x, wtP Y x, w2P Y x, Y.c.nstk, bnd Y.c + 1 + w2P Y x⟩
/-- The number of variables, which is the number of rounds. -/
def mP (Y : Sys) (x : Word) : ℕ :=
  s1 Y x + 5 * 2 ^ wtP Y x * (Y.c.nstk + 1) * (2 ^ w2P Y x + 1) * (bnd Y.c + 1 + w2P Y x)
/-- The degree bound. -/
def dP (Y : Sys) (x : Word) : ℕ :=
  2 ^ wtP Y x * 2 ^ w2P Y x * (2 * x.length + 2 * s1 Y x + 2) *
    (1 + 9 * (bnd Y.c + 1) + 3 * Y.c.nstk * (bnd Y.c + 1) + (3 * Y.c.nstk + 1) * w2P Y x)
/-- The least prime used. -/
def b0P (Y : Sys) (x : Word) : ℕ := 6 * mP Y x * dP Y x + 1
/-- The primes used are below this. -/
def uP (Y : Sys) (x : Word) : ℕ := 2 * (mP Y x + b0P Y x + 2) ^ 2 + 1
/-- The number of bits of a challenge and of a value. -/
def kbP (Y : Sys) (x : Word) : ℕ := Nat.size (2 * mP Y x * uP Y x)

private theorem wm__gh_jkivilin_ad93b6b6_79 : True := trivial

theorem qS1 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => s1 Y (x y)) := nPoly Y.pR hx
theorem qWt (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => wtP Y (x y)) :=
  nSize (nAdd (nPoly Y.tT hx) (nK 1))
theorem qA (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => 2 ^ wtP Y (x y)) :=
  nPowSize (nAdd (nPoly Y.tT hx) (nK 1))
theorem qW2a (Y : Sys) {x : α → Word} (hx : W e x) :
    N e (fun y => 2 * (x y).length + 2 * s1 Y (x y) + 2 ^ wtP Y (x y) + 3) :=
  nAdd (nAdd (nAdd (nMul (nK 2) (wLen hx)) (nMul (nK 2) (qS1 Y hx))) (qA Y hx)) (nK 3)
theorem qW2 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => w2P Y (x y)) :=
  nSize (qW2a Y hx)
theorem qE2 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => 2 ^ w2P Y (x y)) :=
  nPowSize (qW2a Y hx)
theorem qI (Y : Sys) {x : α → Word} (hx : W e x) :
    N e (fun y => bnd Y.c + 1 + w2P Y (x y)) := nAdd (nK (bnd Y.c + 1)) (qW2 Y hx)
theorem qM (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => mP Y (x y)) :=
  nAdd (qS1 Y hx) (nMul (nMul (nMul (nMul (nK 5) (qA Y hx)) (nK (Y.c.nstk + 1)))
    (nAdd (qE2 Y hx) (nK 1))) (qI Y hx))
theorem qD (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => dP Y (x y)) :=
  nMul (nMul (nMul (qA Y hx) (qE2 Y hx))
    (nAdd (nAdd (nMul (nK 2) (wLen hx)) (nMul (nK 2) (qS1 Y hx))) (nK 2)))
    (nAdd (nK (1 + 9 * (bnd Y.c + 1) + 3 * Y.c.nstk * (bnd Y.c + 1)))
      (nMul (nK (3 * Y.c.nstk + 1)) (qW2 Y hx)))
theorem qB0 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => b0P Y (x y)) :=
  nAdd (nMul (nMul (nK 6) (qM Y hx)) (qD Y hx)) (nK 1)
theorem qU (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => uP Y (x y)) :=
  nAdd (nMul (nK 2) (nPow (nAdd (nAdd (qM Y hx) (qB0 Y hx)) (nK 2)) 2)) (nK 1)
theorem qKb (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => kbP Y (x y)) :=
  nSize (nMul (nMul (nK 2) (qM Y hx)) (qU Y hx))
theorem qK2 (Y : Sys) {x : α → Word} (hx : W e x) : N e (fun y => 2 ^ kbP Y (x y)) :=
  nPowSize (nMul (nMul (nK 2) (qM Y hx)) (qU Y hx))

/-! # The verifier -/

/-- Challenge number `i`: block `i` of the random string, as a number. -/
def rhoN (kb : ℕ) (r : Word) (i : ℕ) : ℕ := num ((r.drop (i * kb)).take kb)

theorem nNumK {kb : α → ℕ} {w : α → Word} (hkb : N e kb) (hK2 : N e (fun y => 2 ^ kb y))
    (hw : W e w) : N e (fun y => num ((w y).take (kb y))) := by
  refine wEq (nNumU hK2 (wTake hkb hw)) (fun y => congrArg un ?_)
  exact numU_eq _ _ (Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _))

theorem nRho {kb i : α → ℕ} {r : α → Word} (hkb : N e kb) (hK2 : N e (fun y => 2 ^ kb y))
    (hr : W e r) (hi : N e i) : N e (fun y => rhoN (kb y) (r y) (i y)) :=
  nNumK hkb hK2 (wDrop (nMul hi hkb) hr)

/-- Where the answers for prime `p` and round `rd` begin. -/
def offP (Y : Sys) (x : Word) (p rd : ℕ) : ℕ :=
  s1 Y x + (p * mP Y x + rd) * (dP Y x + 1) * kbP Y x

/-- The prover's values at `0, …, d` for prime `p` and round `rd`. -/
def valsP (Y : Sys) (x ans : Word) (p rd : ℕ) : List ℕ :=
  (List.range (dP Y x + 1)).map
    (fun j => num ((ans.drop (offP Y x p rd + j * kbP Y x)).take (kbP Y x)))

/-- The claim entering round `rd`. -/
def claimP (Y : Sys) (x r ans : Word) (p rd : ℕ) : ℕ :=
  if rd = 0 then 0
  else lagN p (dP Y x) (fun j => (valsP Y x ans p (rd - 1)).getD j 0)
    (rhoN (kbP Y x) r (rd - 1) % p)

def roundP (Y : Sys) (x r ans : Word) (p rd : ℕ) : Bool :=
  decide ((lagN p (dP Y x) (fun j => (valsP Y x ans p rd).getD j 0) 0
    + lagN p (dP Y x) (fun j => (valsP Y x ans p rd).getD j 0) 1) % p
      = claimP Y x r ans p rd % p)

/-- The challenge point modulo `p`. -/
def ptQ (Y : Sys) (x r : Word) (p : ℕ) : List ℕ :=
  (List.range (mP Y x)).map (fun v => rhoN (kbP Y x) r v % p)

/-- The value of the product polynomial for `x` and `y1`, modulo `p`, at a point. -/
noncomputable def gNP (Y : Sys) (x y1 : Word) (p : ℕ) (pt : List ℕ) : ℕ :=
  gN p (fun v => pt.getD v 0) (instL (parP Y x) (2 * x.length + y1.length + s1 Y x + 1))
    (Schk (parP Y x) Y.c (bnd Y.c + 1)) (fchk (parP Y x) Y.c (bnd Y.c + 1) x y1)

noncomputable def finalP (Y : Sys) (x r ans : Word) (p : ℕ) : Bool :=
  decide (claimP Y x r ans p (mP Y x) % p
    = gNP Y x (ans.take (s1 Y x)) p (ptQ Y x r p) % p)

/-- The verifier: for every prime in the range, the sum check for the claim that the count is
zero modulo that prime. -/
noncomputable def Vf (Y : Sys) (x r ans : Word) : Bool :=
  (List.range (uP Y x)).all (fun p => !(primeB p && decide (b0P Y x ≤ p)) ||
    ((List.range (mP Y x)).all (fun rd => roundP Y x r ans p rd) && finalP Y x r ans p))

theorem w2P_pos (Y : Sys) (x : Word) : 1 ≤ w2P Y x :=
  Nat.size_pos.mpr (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 3 _))

theorem nGNP (Y : Sys) {x y1 : α → Word} {p : α → ℕ} {pt : α → List ℕ} (hx : W e x)
    (hy1 : W e y1) (hp : N e p) (hpt : L e un pt) :
    N e (fun y => gNP Y (x y) (y1 y) (p y) (pt y)) :=
  nGN Y.c (bnd Y.c + 1) hx hy1 hpt hp (qS1 Y hx) (qWt Y hx) (qA Y hx) (qW2 Y hx) (qE2 Y hx)
    (qI Y hx) (nAdd (qA Y hx) (qE2 Y hx)) (fun _ => rfl) (fun _ => rfl)
    (fun y => w2P_pos Y (x y)) (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_left _ _)

theorem qOff (Y : Sys) {x : α → Word} {p rd : α → ℕ} (hx : W e x) (hp : N e p) (hrd : N e rd) :
    N e (fun y => offP Y (x y) (p y) (rd y)) :=
  nAdd (qS1 Y hx) (nMul (nMul (nAdd (nMul hp (qM Y hx)) hrd) (nAdd (qD Y hx) (nK 1))) (qKb Y hx))

theorem lValsP (Y : Sys) {x ans : α → Word} {p rd : α → ℕ} (hx : W e x) (hans : W e ans)
    (hp : N e p) (hrd : N e rd) : L e un (fun y => valsP Y (x y) (ans y) (p y) (rd y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hans' : W (extended e) (fun z : ℕ × α => ans z.2) := wLift hans
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hrd' : N (extended e) (fun z : ℕ × α => rd z.2) := wLift hrd
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact lRange (v := un) (n := fun y => dP Y (x y) + 1)
    (f := fun j y => num (((ans y).drop (offP Y (x y) (p y) (rd y) + j * kbP Y (x y))).take
      (kbP Y (x y)))) (nAdd (qD Y hx) (nK 1))
    (nNumK (qKb Y hx') (qK2 Y hx')
      (wDrop (nAdd (qOff Y hx' hp' hrd') (nMul i1 (qKb Y hx'))) hans'))

theorem nClaim (Y : Sys) {x r ans : α → Word} {p rd : α → ℕ} (hx : W e x) (hr : W e r)
    (hans : W e ans) (hp : N e p) (hrd : N e rd) :
    N e (fun y => claimP Y (x y) (r y) (ans y) (p y) (rd y)) :=
  nIf (nEq hrd (nK 0)) (nK 0)
    (nLagN hp (qD Y hx) (lValsP Y hx hans hp (nSub hrd (nK 1)))
      (nMod (nRho (qKb Y hx) (qK2 Y hx) hr (nSub hrd (nK 1))) hp))

theorem bRound (Y : Sys) {x r ans : α → Word} {p rd : α → ℕ} (hx : W e x) (hr : W e r)
    (hans : W e ans) (hp : N e p) (hrd : N e rd) :
    B e (fun y => roundP Y (x y) (r y) (ans y) (p y) (rd y)) :=
  nEq (nMod (nAdd (nLagN hp (qD Y hx) (lValsP Y hx hans hp hrd) (nK 0))
    (nLagN hp (qD Y hx) (lValsP Y hx hans hp hrd) (nK 1))) hp)
    (nMod (nClaim Y hx hr hans hp hrd) hp)

theorem lPtP (Y : Sys) {x r : α → Word} {p : α → ℕ} (hx : W e x) (hr : W e r) (hp : N e p) :
    L e un (fun y => ptQ Y (x y) (r y) (p y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hr' : W (extended e) (fun z : ℕ × α => r z.2) := wLift hr
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact lRange (v := un) (n := fun y => mP Y (x y))
    (f := fun v y => rhoN (kbP Y (x y)) (r y) v % p y) (qM Y hx)
    (nMod (nRho (qKb Y hx') (qK2 Y hx') hr' i1) hp')

theorem bFinal (Y : Sys) {x r ans : α → Word} {p : α → ℕ} (hx : W e x) (hr : W e r)
    (hans : W e ans) (hp : N e p) : B e (fun y => finalP Y (x y) (r y) (ans y) (p y)) :=
  nEq (nMod (nClaim Y hx hr hans hp (qM Y hx)) hp)
    (nMod (nGNP Y hx (wTake (qS1 Y hx) hans) hp (lPtP Y hx hr hp)) hp)

theorem bVf (Y : Sys) {x r ans : α → Word} (hx : W e x) (hr : W e r) (hans : W e ans) :
    B e (fun y => Vf Y (x y) (r y) (ans y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hr' : W (extended e) (fun z : ℕ × α => r z.2) := wLift hr
  have hans' : W (extended e) (fun z : ℕ × α => ans z.2) := wLift hans
  have p1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hx2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => x w.2.2) := wLift hx'
  have hr2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => r w.2.2) := wLift hr'
  have hans2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => ans w.2.2) := wLift hans'
  have p2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.2.1) := wLift p1
  have rd2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  exact wForall (n := fun y => uP Y (x y))
    (f := fun p y => !(primeB p && decide (b0P Y (x y) ≤ p)) ||
      ((List.range (mP Y (x y))).all (fun rd => roundP Y (x y) (r y) (ans y) p rd) &&
        finalP Y (x y) (r y) (ans y) p)) (qU Y hx)
    (bOr (bNot (bAnd (bPrime p1) (nLe (qB0 Y hx') p1)))
      (bAnd (wForall (n := fun z : ℕ × α => mP Y (x z.2))
        (f := fun rd z => roundP Y (x z.2) (r z.2) (ans z.2) z.1 rd) (qM Y hx')
        (bRound Y hx2 hr2 hans2 p2 rd2)) (bFinal Y hx' hr' hans' p1)))

/-! # The queries -/

def qBP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) % kbP Y x
def qJP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) / kbP Y x % (dP Y x + 1)
def qRdP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) / kbP Y x / (dP Y x + 1) % mP Y x
def qPrP (Y : Sys) (x : Word) (i : ℕ) : ℕ := (i - s1 Y x) / kbP Y x / (dP Y x + 1) / mP Y x

/-- What a query shows of the random string: the challenges before its round, modulo its
prime, each in `kb` bits. -/
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_80
def preQ (Y : Sys) (x r : Word) (i : ℕ) : Word :=
  if i < s1 Y x then []
  else (List.range (qRdP Y x i)).flatMap
    (fun l => binW (kbP Y x) (rhoN (kbP Y x) r l % qPrP Y x i))

/-- A query: the input, the index, a padding, the challenges. -/
noncomputable def encQ (Y : Sys) (x : Word) (i : ℕ) (pre : Word) : Word :=
  pairB x (pairB (un i) (pairB (un (mP Y x + kbP Y x)) pre))

private theorem wm__gh_jkivilin_ad93b6b6_80 : True := trivial

noncomputable def Qfun (Y : Sys) (q : Word × Word) : Word :=
  encQ Y q.1 (hd q.2).length (preQ Y q.1 (dropN q.2) (hd q.2).length)

theorem nQB (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qBP Y (x y) (i y)) := nMod (nSub hi (qS1 Y hx)) (qKb Y hx)
theorem nQJ (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qJP Y (x y) (i y)) :=
  nMod (nDiv (nSub hi (qS1 Y hx)) (qKb Y hx)) (nAdd (qD Y hx) (nK 1))
theorem nQRd (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qRdP Y (x y) (i y)) :=
  nMod (nDiv (nDiv (nSub hi (qS1 Y hx)) (qKb Y hx)) (nAdd (qD Y hx) (nK 1))) (qM Y hx)
theorem nQPr (Y : Sys) {x : α → Word} {i : α → ℕ} (hx : W e x) (hi : N e i) :
    N e (fun y => qPrP Y (x y) (i y)) :=
  nDiv (nDiv (nDiv (nSub hi (qS1 Y hx)) (qKb Y hx)) (nAdd (qD Y hx) (nK 1))) (qM Y hx)

theorem wPreQ (Y : Sys) {x r : α → Word} {i : α → ℕ} (hx : W e x) (hr : W e r) (hi : N e i) :
    W e (fun y => preQ Y (x y) (r y) (i y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hr' : W (extended e) (fun z : ℕ × α => r z.2) := wLift hr
  have hi' : N (extended e) (fun z : ℕ × α => i z.2) := wLift hi
  have l1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact propIf (nLt hi (qS1 Y hx)) (wK [])
    (wRange (n := fun y => qRdP Y (x y) (i y))
      (f := fun l y => binW (kbP Y (x y)) (rhoN (kbP Y (x y)) (r y) l % qPrP Y (x y) (i y)))
      (nQRd Y hx hi)
      (wBin (qKb Y hx') (nMod (nRho (qKb Y hx') (qK2 Y hx') hr' l1) (nQPr Y hx' hi'))))

theorem wQfun (Y : Sys) {x w : α → Word} (hx : W e x) (hw : W e w) :
    W e (fun y => Qfun Y (x y, w y)) := by
  have hi : N e (fun y => (hd (w y)).length) := wLen (wOne hw cpt_hd)
  have hr : W e (fun y => dropN (w y)) := wOne hw cpt_dropN
  exact wPair hx (wPair hi (wPair (nAdd (qM Y hx) (qKb Y hx)) (wPreQ Y hx hr hi)))

/-! # The honest prover -/

/-- The block number `a` is good: with it, every second block is accepted. -/
def goodH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (a : ℕ) : Bool :=
  (List.range (min (2 ^ s1 Y x) cap)).all
    (fun b => rf (x, binW (s1 Y x) a ++ binW (s1 Y x) b))

/-- Bit `i` of the first good block. -/
def y1bitH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (i : ℕ) : Bool :=
  (List.range (min (2 ^ s1 Y x) cap)).any (fun a => (goodH Y rf cap x a &&
    (List.range a).all (fun a' => !goodH Y rf cap x a')) && (binW (s1 Y x) a).getD i false)

def y1H (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) : Word :=
  (List.range (s1 Y x)).map (fun i => y1bitH Y rf cap x i)

/-- The point of a partial sum: the challenges so far, the value index, then bits. -/
def ptH (Y : Sys) (x pre : Word) (rd j a : ℕ) : List ℕ :=
  (List.range (mP Y x)).map (fun v =>
    if v < rd then num ((pre.drop (v * kbP Y x)).take (kbP Y x))
    else if v = rd then j else a / 2 ^ (v - rd - 1) % 2)

/-- The honest value: the partial sum by brute force. -/
noncomputable def valH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x pre : Word)
    (p rd j : ℕ) : ℕ :=
  ((List.range (min (2 ^ (mP Y x - rd - 1)) cap)).map
    (fun a => gNP Y x (y1H Y rf cap x) p (ptH Y x pre rd j a))).sum % p

noncomputable def honH (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x pre : Word) (i : ℕ) :
    Bool :=
  if i < s1 Y x then y1bitH Y rf cap x i
  else (binW (kbP Y x) (valH Y rf cap x pre (qPrP Y x i) (qRdP Y x i) (qJP Y x i))).getD
    (qBP Y x i) false

/-- The honest prover on a query word. -/
noncomputable def HonQ (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (q : Word) : Bool :=
  honH Y rf cap (unpairB q).1 (unpairB (unpairB (unpairB q).2).2).2
    (unpairB (unpairB q).2).1.length

section honest

variable (Y : Sys) {rf : Word × Word → Bool}
  (hR : ComputableInPolyTime encodePair Computability.encodeBool rf)

include hR

theorem bGoodH {x : α → Word} {cap a : α → ℕ} (hx : W e x) (hcap : N e cap) (ha : N e a) :
    B e (fun y => goodH Y rf (cap y) (x y) (a y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have b1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact wForall (n := fun y => min (2 ^ s1 Y (x y)) (cap y))
    (f := fun b y => rf (x y, binW (s1 Y (x y)) (a y) ++ binW (s1 Y (x y)) b))
    (nCapPow (nK 2) (qS1 Y hx) hcap)
    (bRel hR hx' (wApp (wBin (qS1 Y hx') ha') (wBin (qS1 Y hx') b1)))

theorem bY1bit {x : α → Word} {cap i : α → ℕ} (hx : W e x) (hcap : N e cap) (hi : N e i) :
    B e (fun y => y1bitH Y rf (cap y) (x y) (i y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have hi' : N (extended e) (fun z : ℕ × α => i z.2) := wLift hi
  have a1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  have hx2 : W (extended (extended e)) (fun w : ℕ × ℕ × α => x w.2.2) := wLift hx'
  have hcap2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => cap w.2.2) := wLift hcap'
  have a2 : N (extended (extended e)) (fun w : ℕ × ℕ × α => w.1) := wIndex
  exact wExists (n := fun y => min (2 ^ s1 Y (x y)) (cap y))
    (f := fun a y => (goodH Y rf (cap y) (x y) a &&
      (List.range a).all (fun a' => !goodH Y rf (cap y) (x y) a')) &&
      (binW (s1 Y (x y)) a).getD (i y) false)
    (nCapPow (nK 2) (qS1 Y hx) hcap)
    (bAnd (bAnd (bGoodH Y hR hx' hcap' a1)
      (wForall (n := fun z : ℕ × α => z.1)
        (f := fun a' z => !goodH Y rf (cap z.2) (x z.2) a') a1
        (bNot (bGoodH Y hR hx2 hcap2 a2))))
      (bGet (wBin (qS1 Y hx') a1) hi'))

theorem wY1H {x : α → Word} {cap : α → ℕ} (hx : W e x) (hcap : N e cap) :
    W e (fun y => y1H Y rf (cap y) (x y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have i1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact bMap (n := fun y => s1 Y (x y)) (f := fun i y => y1bitH Y rf (cap y) (x y) i)
    (qS1 Y hx) (bY1bit Y hR hx' hcap' i1)

omit hR in
theorem lPtH {x pre : α → Word} {rd j a : α → ℕ} (hx : W e x) (hpre : W e pre)
    (hrd : N e rd) (hj : N e j) (ha : N e a) :
    L e un (fun y => ptH Y (x y) (pre y) (rd y) (j y) (a y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hpre' : W (extended e) (fun z : ℕ × α => pre z.2) := wLift hpre
  have hrd' : N (extended e) (fun z : ℕ × α => rd z.2) := wLift hrd
  have hj' : N (extended e) (fun z : ℕ × α => j z.2) := wLift hj
  have ha' : N (extended e) (fun z : ℕ × α => a z.2) := wLift ha
  have v1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact lRange (v := un) (n := fun y => mP Y (x y))
    (f := fun v y => if v < rd y then num (((pre y).drop (v * kbP Y (x y))).take (kbP Y (x y)))
      else if v = rd y then j y else a y / 2 ^ (v - rd y - 1) % 2) (qM Y hx)
    (nIf (nLt v1 hrd') (nNumK (qKb Y hx') (qK2 Y hx') (wDrop (nMul v1 (qKb Y hx')) hpre'))
      (nIf (nEq v1 hrd') hj' (nMod (nDivPow ha' (nK 2) (nSub (nSub v1 hrd') (nK 1))) (nK 2))))

theorem nValH {x pre : α → Word} {cap p rd j : α → ℕ} (hx : W e x) (hpre : W e pre)
    (hcap : N e cap) (hp : N e p) (hrd : N e rd) (hj : N e j) :
    N e (fun y => valH Y rf (cap y) (x y) (pre y) (p y) (rd y) (j y)) := by
  have hx' : W (extended e) (fun z : ℕ × α => x z.2) := wLift hx
  have hpre' : W (extended e) (fun z : ℕ × α => pre z.2) := wLift hpre
  have hcap' : N (extended e) (fun z : ℕ × α => cap z.2) := wLift hcap
  have hp' : N (extended e) (fun z : ℕ × α => p z.2) := wLift hp
  have hrd' : N (extended e) (fun z : ℕ × α => rd z.2) := wLift hrd
  have hj' : N (extended e) (fun z : ℕ × α => j z.2) := wLift hj
  have a1 : N (extended e) (fun z : ℕ × α => z.1) := wIndex
  exact nMod (nSum (n := fun y => min (2 ^ (mP Y (x y) - rd y - 1)) (cap y))
    (f := fun a y => gNP Y (x y) (y1H Y rf (cap y) (x y)) (p y)
      (ptH Y (x y) (pre y) (rd y) (j y) a))
    (nCapPow (nK 2) (nSub (nSub (qM Y hx) hrd) (nK 1)) hcap)
    (nGNP Y hx' (wY1H Y hR hx' hcap') hp' (lPtH Y hx' hpre' hrd' hj' a1))) hp

theorem bHonH {x pre : α → Word} {cap i : α → ℕ} (hx : W e x) (hpre : W e pre)
    (hcap : N e cap) (hi : N e i) :
    B e (fun y => honH Y rf (cap y) (x y) (pre y) (i y)) :=
  bIf (nLt hi (qS1 Y hx)) (bY1bit Y hR hx hcap hi)
    (bGet (wBin (qKb Y hx) (nValH Y hR hx hpre hcap (nQPr Y hx hi) (nQRd Y hx hi)
      (nQJ Y hx hi))) (nQB Y hx hi))

theorem bHonQ {q : α → Word} {cap : α → ℕ} (hq : W e q) (hcap : N e cap) :
    B e (fun y => HonQ Y rf (cap y) (q y)) :=
  bHonH Y hR (wFst hq) (wSnd (wSnd (wSnd hq))) hcap (wLen (wFst (wSnd hq)))

/-- The honest prover's language is in EXP. -/
theorem hon_exp : ({q | HonQ Y rf (2 ^ q.length) q = true} : Language Bool) ∈ EXP := by
  have hB : B (id : Word → Word) (fun z => HonQ Y rf (hd z).length (dropN z)) :=
    bHonQ Y hR (wOne wId cpt_dropN) (wLen (wOne wId cpt_hd))
  have hpoly : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun z : Word => HonQ Y rf (hd z).length (dropN z)) := by
    obtain ⟨g, ⟨m⟩, hm⟩ := hB
    have e (x : Word) : g x = [HonQ Y rf (hd x).length (dropN x)] := hm x
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have := m.outputsFun x
    rw [e x] at this
    exact this
  obtain ⟨p, hp⟩ := PEqualNP.Library.Machines.time_of_polyTime hpoly
  obtain ⟨k, hk⟩ := PEqualNP.Library.Universal.expTime_bound p
  have h := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    Computability.encodeBool PEqualNP.Library.Machines.ExpPad.expPad
    (fun z : Word => HonQ Y rf (hd z).length (dropN z))
    (fun n : ℕ => 8 * 2 ^ n + 8 * n + 8) (fun n => p.eval n) (fun n => 2 ^ n + n + 1)
    PEqualNP.Library.Machines.ExpPad.expPad_time hp (fun _ _ hxy => eval_mono p hxy)
    (fun a => by
      show (PEqualNP.Library.Machines.ExpPad.expPad a).length ≤ _
      unfold PEqualNP.Library.Machines.ExpPad.expPad
      simp
      omega)
  refine ⟨k, fun q => HonQ Y rf (hd (PEqualNP.Library.Machines.ExpPad.expPad q)).length
    (dropN (PEqualNP.Library.Machines.ExpPad.expPad q)), fun q => ?_,
    PEqualNP.Library.Machines.time_mono h hk⟩
  dsimp only
  rw [hd_expPad', dropN_expPad', un_length]
  exact Iff.rfl

end honest

/-! # The polynomial of an input and a first block; the count -/

theorem sum_const_map {ι : Type} (l : List ι) (f : ι → ℕ) (k : ℕ) (h : ∀ a ∈ l, f a = k) :
    (l.map f).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      h a List.mem_cons_self, List.length_cons]
    ring

noncomputable def gY (Y : Sys) (x y1 : Word) (p : ℕ) [Fact p.Prime] : MvPolynomial ℕ (ZMod p) :=
  gPoly (ZMod p) (parP Y x) Y.c (bnd Y.c + 1) x y1

theorem gY_deg (Y : Sys) (x y1 : Word) (p : ℕ) [Fact p.Prime] (hy : y1.length = s1 Y x)
    (v : ℕ) : (gY Y x y1 p).degreeOf v ≤ dP Y x := by
  refine (gPoly_deg _ _ _ _ _ _ v).trans (le_of_eq ?_)
  rw [sum_const_map _ _
    (1 + 9 * (bnd Y.c + 1) + 3 * Y.c.nstk * (bnd Y.c + 1) + (3 * Y.c.nstk + 1) * w2P Y x)]
  · simp only [instL, List.length_map, List.length_range, hy, parP, dP]
    ring
  · rintro ⟨tn, jn, u⟩ _
    rw [Schk_eq _ _ _ (w2P_pos Y x), SchkN_len]
    rfl

/-- The number of assignments that pass every check: zero exactly when no second block is
rejected. -/
noncomputable def NcP (Y : Sys) (x y1 : Word) : ℕ :=
  cnt (mP Y x) (fun l => Good (parP Y x) Y.c (bnd Y.c + 1) x y1 (sigOf l)) []

theorem NcP_iff (Y : Sys) (x y1 : Word) (hy : y1.length = s1 Y x) :
    NcP Y x y1 ≠ 0 ↔ ∃ y2 : Word, y2.length = s1 Y x ∧
      Y.c.outputsWithin (xsOf (pairB x (y1 ++ y2))) (2 ^ wtP Y x - 1) [1] := by
  refine count_iff (parP Y x) Y.c (bnd Y.c + 1) x y1 rfl (le_refl _) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) (w2P_pos Y x) ?_
  have h := Nat.lt_size_self (2 * x.length + 2 * s1 Y x + 2 ^ wtP Y x + 3)
  show 2 * x.length + y1.length + s1 Y x + 1 + 2 ^ wtP Y x + 1
    < 2 ^ Nat.size (2 * x.length + 2 * s1 Y x + 2 ^ wtP Y x + 3)
  refine lt_of_le_of_lt ?_ h
  rw [hy]
  generalize 2 ^ wtP Y x = A
  omega

theorem NcP_sum (Y : Sys) (x y1 : Word) (p : ℕ) [Fact p.Prime] :
    Sg (gY Y x y1 p) (mP Y x) [] = ((NcP Y x y1 : ℕ) : ZMod p) := gPoly_sum _ _ _ _ _ _

theorem NcP_le (Y : Sys) (x y1 : Word) : NcP Y x y1 ≤ 2 ^ mP Y x := cnt_le _ _ _

theorem cast_of_mod {p a b : ℕ} (h : a % p = b % p) : ((a : ℕ) : ZMod p) = (b : ZMod p) := by
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_81
  rw [← ZMod.natCast_mod a, h, ZMod.natCast_mod]

private theorem wm__gh_jkivilin_ad93b6b6_81 : True := trivial

theorem mod_of_cast {p a b : ℕ} (h : ((a : ℕ) : ZMod p) = (b : ZMod p)) : a % p = b % p := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast] at this

/-- The challenges in the field. -/
def rhoC (Y : Sys) (x r : Word) (p : ℕ) : Fin (mP Y x) → ZMod p :=
  fun i => ((rhoN (kbP Y x) r i.1 : ℕ) : ZMod p)

theorem ptQ_cast (Y : Sys) (x r : Word) (p : ℕ) [Fact p.Prime] :
    (fun v => (((ptQ Y x r p).getD v 0 : ℕ) : ZMod p)) = ptF (List.ofFn (rhoC Y x r p)) := by
  funext v
  unfold ptQ ptF
  by_cases hv : v < mP Y x
  · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getD_eq_getElem _ _ (by simp [hv])]
    simp [rhoC]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

theorem ptQ_le (Y : Sys) (x r : Word) (p : ℕ) (hp : 0 < p) (v : ℕ) :
    (ptQ Y x r p).getD v 0 ≤ p := by
  unfold ptQ
  by_cases hv : v < mP Y x
  · rw [List.getD_eq_getElem _ _ (by simp [hv])]
    simp only [List.getElem_map, List.getElem_range]
    exact (Nat.mod_lt _ hp).le
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact Nat.zero_le _

theorem final_cast (Y : Sys) (x y1 r : Word) (p : ℕ) [Fact p.Prime] :
    ((gNP Y x y1 p (ptQ Y x r p) : ℕ) : ZMod p)
      = Sg (gY Y x y1 p) (mP Y x) (List.ofFn (rhoC Y x r p)) := by
  rw [Sg_full _ _ _ (List.length_ofFn), ← ptQ_cast]
  exact gN_cast p _ (ptQ_le Y x r p (Fact.out : p.Prime).pos) _ _ _

theorem final_count (m d p kb C : ℕ) (hm : 1 ≤ m) (h6 : 6 * m * d ≤ p)
    (hQ : 2 * m ≤ 2 ^ kb / p) (hC : C ≤ m * d * p ^ (m - 1)) :
    3 * (C * (2 ^ kb / p + 1) ^ m) ≤ 2 ^ (m * kb) := by
  have h1 := succ_pow_le (2 ^ kb / p) m hQ
  have h2 : p * (2 ^ kb / p) ≤ 2 ^ kb := Nat.mul_div_le _ _
  have h3 : p ^ m = p ^ (m - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  calc 3 * (C * (2 ^ kb / p + 1) ^ m)
      ≤ 3 * ((m * d * p ^ (m - 1)) * (2 * (2 ^ kb / p) ^ m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hC h1)
    _ = (6 * m * d) * (p ^ (m - 1) * (2 ^ kb / p) ^ m) := by ring
    _ ≤ p * (p ^ (m - 1) * (2 ^ kb / p) ^ m) := Nat.mul_le_mul_right _ h6
    _ = (p * (2 ^ kb / p)) ^ m := by rw [mul_pow, h3]; ring
    _ ≤ (2 ^ kb) ^ m := Nat.pow_le_pow_left h2 m
    _ = 2 ^ (m * kb) := by rw [← pow_mul, Nat.mul_comm]

/-! # Reading the index of a query, and the queries on a random string -/

theorem div_mod_radix (a b M : ℕ) (hb : b < M) : (a * M + b) / M = a ∧ (a * M + b) % M = b := by
  have hM : 0 < M := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem dec_idx (Y : Sys) (x : Word) (p rd j b i : ℕ) (hrd : rd < mP Y x)
    (hj : j < dP Y x + 1) (hb : b < kbP Y x) (hi : i = offP Y x p rd + j * kbP Y x + b) :
    qBP Y x i = b ∧ qJP Y x i = j ∧ qRdP Y x i = rd ∧ qPrP Y x i = p ∧ ¬ i < s1 Y x := by
  have e : i - s1 Y x = ((p * mP Y x + rd) * (dP Y x + 1) + j) * kbP Y x + b := by
    have : offP Y x p rd + j * kbP Y x + b
        = s1 Y x + (((p * mP Y x + rd) * (dP Y x + 1) + j) * kbP Y x + b) := by
      unfold offP; ring
    rw [hi, this, Nat.add_sub_cancel_left]
  have r1 := div_mod_radix ((p * mP Y x + rd) * (dP Y x + 1) + j) b (kbP Y x) hb
  have r2 := div_mod_radix (p * mP Y x + rd) j (dP Y x + 1) hj
  have r3 := div_mod_radix p rd (mP Y x) hrd
  unfold qBP qJP qRdP qPrP
  rw [e, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [hi]
  unfold offP
  omega

theorem Qfun_rep (Y : Sys) (x r : Word) (i : ℕ) :
    Qfun Y (x, List.replicate i true ++ false :: r) = encQ Y x i (preQ Y x r i) := by
  unfold Qfun
  simp only [hd_rep, dropN_rep, un_length]

theorem preQ_big (Y : Sys) (x r : Word) (p rd j b i : ℕ) (hrd : rd < mP Y x)
    (hj : j < dP Y x + 1) (hb : b < kbP Y x) (hi : i = offP Y x p rd + j * kbP Y x + b) :
    preQ Y x r i
      = ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).flatMap (binW (kbP Y x)) := by
  obtain ⟨_, _, h3, h4, h5⟩ := dec_idx Y x p rd j b i hrd hj hb hi
  unfold preQ
  rw [ifn _ _ h5, h3, h4, List.flatMap_map]

/-! # Soundness -/

theorem mP_pos (Y : Sys) (x : Word) : 0 < mP Y x := by
  unfold mP
  positivity

theorem off_le (Y : Sys) (x : Word) (p rd j : ℕ) (hrd : rd < mP Y x) (hj : j < dP Y x + 1)
    (hp : p < uP Y x) :
    offP Y x p rd + j * kbP Y x + kbP Y x
      ≤ s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x := by
  have h : (p * mP Y x + rd) * (dP Y x + 1) + (j + 1) ≤ uP Y x * mP Y x * (dP Y x + 1) :=
    calc (p * mP Y x + rd) * (dP Y x + 1) + (j + 1)
        ≤ (p * mP Y x + rd) * (dP Y x + 1) + (dP Y x + 1) := Nat.add_le_add_left hj _
      _ = (p * mP Y x + (rd + 1)) * (dP Y x + 1) := by ring
      _ ≤ (p * mP Y x + mP Y x) * (dP Y x + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left hrd _)
      _ = ((p + 1) * mP Y x) * (dP Y x + 1) := by ring
      _ ≤ (uP Y x * mP Y x) * (dP Y x + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  calc offP Y x p rd + j * kbP Y x + kbP Y x
      = s1 Y x + ((p * mP Y x + rd) * (dP Y x + 1) + (j + 1)) * kbP Y x := by
        unfold offP; ring
    _ ≤ s1 Y x + (uP Y x * mP Y x * (dP Y x + 1)) * kbP Y x :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

open Classical in
/-- The value a prover gives at index `j` of round `rd` for the prime `p`, as a function of
the challenges it is shown. -/
noncomputable def valA (Y : Sys) (A : Language Bool) (x : Word) (p rd : ℕ) (prl : List ℕ)
    (j : ℕ) : ℕ :=
  num ((List.range (kbP Y x)).map (fun b => decide
    (encQ Y x (offP Y x p rd + j * kbP Y x + b) (prl.flatMap (binW (kbP Y x))) ∈ A)))

open Classical in
/-- The first block a prover gives. -/
noncomputable def y1A (Y : Sys) (A : Language Bool) (x : Word) : Word :=
  (List.range (s1 Y x)).map (fun i => decide (encQ Y x i [] ∈ A))

theorem y1A_len (Y : Sys) (A : Language Bool) (x : Word) : (y1A Y A x).length = s1 Y x := by
  unfold y1A; simp

theorem vals_ans (Y : Sys) (A : Language Bool) (x r : Word) (qq p rd j : ℕ)
    (hrd : rd < mP Y x) (hj : j < dP Y x + 1) (hp : p < uP Y x)
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq) :
    (valsP Y x (answers A (Qfun Y) x r qq) p rd).getD j 0
      = valA Y A x p rd ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)) j := by
  unfold valsP
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  unfold answers valA
  rw [block_map _ qq _ _ ((off_le Y x p rd j hrd hj hp).trans hqq)]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [Qfun_rep, preQ_big Y x r p rd j b _ hrd hj (List.mem_range.mp hb) rfl]

open Classical in
theorem take_ans (Y : Sys) (A : Language Bool) (x r : Word) (qq : ℕ) (hqq : s1 Y x ≤ qq) :
    (answers A (Qfun Y) x r qq).take (s1 Y x) = y1A Y A x := by
  unfold answers y1A
  have h := block_map (fun i => decide
    (Qfun Y (x, List.replicate i true ++ false :: r) ∈ A)) qq 0 (s1 Y x) (by omega)
  rw [List.drop_zero] at h
  rw [h]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [Nat.zero_add, Qfun_rep]
  unfold preQ
  rw [ifp _ _ hi']

theorem cast_injOn (p d : ℕ) (hd : d < p) :
    Set.InjOn (fun l : ℕ => (l : ZMod p)) (Finset.range (d + 1) : Finset ℕ) := by
  intro a ha b hb h
  have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  have := mod_of_cast h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

open Polynomial in
theorem interp_deg (p d : ℕ) [Fact p.Prime] (hd : d < p) (vals : ℕ → ZMod p) :
    (Lagrange.interpolate (Finset.range (d + 1)) (fun l : ℕ => (l : ZMod p)) vals).natDegree
      ≤ d := by
  have h := Lagrange.degree_interpolate_lt (r := vals) (cast_injOn p d hd)
  rw [Finset.card_range] at h
  by_cases h0 : Lagrange.interpolate (Finset.range (d + 1)) (fun l : ℕ => (l : ZMod p)) vals = 0
  · rw [h0]; simp
  · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr h)

/-- The strategy of a prover for the prime `p`. -/
noncomputable def stratA (Y : Sys) (A : Language Bool) (x : Word) (p : ℕ) [Fact p.Prime]
    (pre : List (ZMod p)) : Polynomial (ZMod p) :=
  Lagrange.interpolate (Finset.range (dP Y x + 1)) (fun l : ℕ => (l : ZMod p))
    (fun j => ((valA Y A x p pre.length (pre.map ZMod.val) j : ℕ) : ZMod p))

theorem take_rho (Y : Sys) (x r : Word) (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≤ mP Y x) :
    ((List.ofFn (rhoC Y x r p)).take i).map ZMod.val
      = (List.range i).map (fun l => rhoN (kbP Y x) r l % p) := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp [rhoC, ZMod.val_natCast]

/-- From an accepting run of the verifier: the transcript for the prime `p` is accepted in
the sense of the sum-check soundness theorem. -/
theorem acc_of_Vf (Y : Sys) (A : Language Bool) (x r : Word) (qq p : ℕ) [Fact p.Prime]
    (hpU : p < uP Y x) (hb0 : b0P Y x ≤ p)
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq)
    (hV : Vf Y x r (answers A (Qfun Y) x r qq) = true) :
    acc (Sg (gY Y x (y1A Y A x) p) (mP Y x)) (Φg (mP Y x)) (fun _ => dP Y x)
      (stratA Y A x p) [] 0 (List.ofFn (rhoC Y x r p)) := by
  have hpr : p.Prime := Fact.out
  have hdp : dP Y x < p := by
    have h1 : dP Y x ≤ mP Y x * dP Y x := Nat.le_mul_of_pos_left _ (mP_pos Y x)
    unfold b0P at hb0
    have h2 : 6 * mP Y x * dP Y x = 6 * (mP Y x * dP Y x) := by ring
    omega
  unfold Vf at hV
  have hp1 := (List.all_eq_true.mp hV) p (List.mem_range.mpr hpU)
  rw [(primeB_iff p).mpr hpr, decide_eq_true hb0] at hp1
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hp1
  obtain ⟨hrounds, hfinal⟩ := hp1
  have hs1 : s1 Y x ≤ qq := (Nat.le_add_right _ _).trans hqq
  have hlen : (List.ofFn (rhoC Y x r p)).length = mP Y x := List.length_ofFn
  -- the interpolation the verifier computes is the strategy
  have lag : ∀ (i : ℕ), i < mP Y x → ∀ t : ℕ,
      ((lagN p (dP Y x) (fun j => (valsP Y x (answers A (Qfun Y) x r qq) p i).getD j 0) t : ℕ)
        : ZMod p) = (stratA Y A x p ((List.ofFn (rhoC Y x r p)).take i)).eval (t : ZMod p) := by
    intro i hi t
    have hint : Lagrange.interpolate (Finset.range (dP Y x + 1)) (fun l : ℕ => (l : ZMod p))
        (fun j => (((valsP Y x (answers A (Qfun Y) x r qq) p i).getD j 0 : ℕ) : ZMod p))
        = stratA Y A x p ((List.ofFn (rhoC Y x r p)).take i) := by
      unfold stratA
      apply Lagrange.interpolate_eq_of_values_eq_on
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [vals_ans Y A x r qq p i j hi hj' hpU hqq, take_rho Y x r p i hi.le, List.length_take,
        hlen, min_eq_left hi.le]
    rw [lagN_cast p (dP Y x) hdp, hint]
  have key := acc_of_local (Sg (gY Y x (y1A Y A x) p) (mP Y x)) (Φg (mP Y x)) (fun _ => dP Y x)
    (stratA Y A x p) (List.ofFn (rhoC Y x r p))
    (fun i => ((claimP Y x r (answers A (Qfun Y) x r qq) p i : ℕ) : ZMod p))
    (fun i hi => by
      rw [hlen] at hi
      refine ⟨interp_deg p (dP Y x) hdp _, ?_, ?_⟩
      · have hr := of_decide_eq_true (List.all_eq_true.mp hrounds i (List.mem_range.mpr hi))
        have hc := cast_of_mod hr
        rw [Nat.cast_add, lag i hi 0, lag i hi 1, Nat.cast_zero, Nat.cast_one] at hc
        unfold Φg
        rw [ifp _ _ (by rw [List.length_take, hlen]; omega)]
        exact hc
      · unfold claimP
        rw [ifn _ _ (Nat.succ_ne_zero i), Nat.add_sub_cancel, lag i hi, ZMod.natCast_mod,
          List.getElem_ofFn]
        rfl)
    (by
      rw [hlen]
      have hf := cast_of_mod (of_decide_eq_true hfinal)
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_82
      rw [hf, take_ans Y A x r qq hs1]
      exact final_cast Y x _ r p)
  have h0 : ((claimP Y x r (answers A (Qfun Y) x r qq) p 0 : ℕ) : ZMod p) = 0 := by
    unfold claimP
    simp
  rw [h0] at key
  exact key

open Classical in
/-- Soundness as a count: if the prover's first block leaves a rejected second block, at
most a third of the random strings are accepted. -/
theorem sound_count (Y : Sys) (A : Language Bool) (x : Word) (qq : ℕ)
    (hfit : mP Y x * kbP Y x ≤ qq)
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq)
    (hbad : NcP Y x (y1A Y A x) ≠ 0) (S : Finset (Fin qq → Bool))
    (hS : ∀ r ∈ S, Vf Y x (List.ofFn r) (answers A (Qfun Y) x (List.ofFn r) qq) = true) :
    3 * S.card ≤ 2 ^ qq := by
  obtain ⟨p, hpP, hmiss⟩ := prime_misses (NcP Y x (y1A Y A x)) (mP Y x) hbad (NcP_le _ _ _)
    ((Finset.range (2 * (mP Y x + b0P Y x + 2) ^ 2 + 1)).filter
      (fun p => p.Prime ∧ b0P Y x ≤ p))
    (fun p hp => (Finset.mem_filter.mp hp).2.1) (primes_in_range (mP Y x) (b0P Y x))
  obtain ⟨hpU, hpr, hb0⟩ := Finset.mem_filter.mp hpP
  have hpU' : p < uP Y x := Finset.mem_range.mp hpU
  have : Fact p.Prime := ⟨hpr⟩
  have : NeZero p := ⟨hpr.ne_zero⟩
  have hc : (0 : ZMod p) ≠ Sg (gY Y x (y1A Y A x) p) (mP Y x) [] := by
    rw [NcP_sum]
    intro h
    apply hmiss
    have := mod_of_cast (p := p) (a := NcP Y x (y1A Y A x)) (b := 0)
      (by rw [Nat.cast_zero]; exact h.symm)
    rw [Nat.zero_mod] at this
    exact Nat.dvd_of_mod_eq_zero this
  have hcard := sumcheck_sound (gY Y x (y1A Y A x) p) (mP Y x) (dP Y x)
    (fun i _ => gY_deg Y x _ p (y1A_len Y A x) i) (stratA Y A x p) 0 hc
  rw [ZMod.card] at hcard
  have hsamp := sample_bound qq (mP Y x) (kbP Y x) p hfit
    (Finset.univ.filter (fun ρ : Fin (mP Y x) → ZMod p =>
      acc (Sg (gY Y x (y1A Y A x) p) (mP Y x)) (Φg (mP Y x)) (fun _ => dP Y x)
        (stratA Y A x p) [] 0 (List.ofFn ρ))) S
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      acc_of_Vf Y A x (List.ofFn r) qq p hpU' hb0 hqq (hS r hr)⟩)
  have h6 : 6 * mP Y x * dP Y x ≤ p := by unfold b0P at hb0; omega
  have hQ : 2 * mP Y x ≤ 2 ^ kbP Y x / p := by
    rw [Nat.le_div_iff_mul_le hpr.pos]
    have h1 : 2 * mP Y x * uP Y x < 2 ^ kbP Y x := Nat.lt_size_self _
    have h2 : 2 * mP Y x * p ≤ 2 * mP Y x * uP Y x := Nat.mul_le_mul_left _ hpU'.le
    omega
  have hfin := final_count (mP Y x) (dP Y x) p (kbP Y x) _ (mP_pos Y x) h6 hQ hcard
  calc 3 * S.card ≤ 3 * (_ * (2 ^ kbP Y x / p + 1) ^ mP Y x * 2 ^ (qq - mP Y x * kbP Y x)) :=
        Nat.mul_le_mul_left _ hsamp
    _ = 3 * (_ * (2 ^ kbP Y x / p + 1) ^ mP Y x) * 2 ^ (qq - mP Y x * kbP Y x) := by ring
    _ ≤ 2 ^ (mP Y x * kbP Y x) * 2 ^ (qq - mP Y x * kbP Y x) := Nat.mul_le_mul_right _ hfin
    _ = 2 ^ qq := by rw [← pow_add]; congr 1; omega

/-! # Completeness -/

theorem goodH_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (a : ℕ)
    (h : 2 ^ s1 Y x ≤ cap) : goodH Y rf cap x a = goodH Y rf (2 ^ s1 Y x) x a := by
  unfold goodH
  rw [min_eq_left h, min_self]

private theorem wm__gh_jkivilin_ad93b6b6_82 : True := trivial

theorem y1bitH_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (i : ℕ)
    (h : 2 ^ s1 Y x ≤ cap) : y1bitH Y rf cap x i = y1bitH Y rf (2 ^ s1 Y x) x i := by
  unfold y1bitH
  rw [min_eq_left h, min_self]
  simp only [goodH_cap Y rf cap x _ h]

theorem y1H_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word)
    (h : 2 ^ s1 Y x ≤ cap) : y1H Y rf cap x = y1H Y rf (2 ^ s1 Y x) x := by
  unfold y1H
  simp only [y1bitH_cap Y rf cap x _ h]

/-- The honest first block is a good one, when there is one. -/
theorem y1c_spec (Y : Sys) (rf : Word × Word → Bool) (x : Word)
    (hgood : ∃ y1 : Word, y1.length = s1 Y x ∧
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, y1 ++ y2) = true) :
    (y1H Y rf (2 ^ s1 Y x) x).length = s1 Y x ∧
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, y1H Y rf (2 ^ s1 Y x) x ++ y2) = true := by
  classical
  have hG : ∀ a, goodH Y rf (2 ^ s1 Y x) x a = true ↔
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, binW (s1 Y x) a ++ y2) = true := by
    intro a
    unfold goodH
    rw [min_self, List.all_eq_true]
    constructor
    · intro h y2 hy2
      have h1 := h (num y2) (List.mem_range.mpr (by rw [← hy2]; exact num_lt y2))
      have e : binW (s1 Y x) (num y2) = y2 := by rw [← hy2]; exact binW_num y2
      rw [e] at h1
      exact h1
    · intro h b _
      exact h _ (binW_length _ _)
  obtain ⟨y1, hy1, hall⟩ := hgood
  have hex : ∃ a, a < 2 ^ s1 Y x ∧ goodH Y rf (2 ^ s1 Y x) x a = true :=
    ⟨num y1, by rw [← hy1]; exact num_lt y1, (hG _).mpr (by
      have e : binW (s1 Y x) (num y1) = y1 := by rw [← hy1]; exact binW_num y1
      rw [e]
      exact hall)⟩
  obtain ⟨a0, ha0, hmin⟩ : ∃ a0, (a0 < 2 ^ s1 Y x ∧ goodH Y rf (2 ^ s1 Y x) x a0 = true) ∧
      ∀ a, a < 2 ^ s1 Y x → goodH Y rf (2 ^ s1 Y x) x a = true → a0 ≤ a :=
    ⟨Nat.find hex, Nat.find_spec hex, fun a h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  have hbit : ∀ i, y1bitH Y rf (2 ^ s1 Y x) x i = (binW (s1 Y x) a0).getD i false := by
    intro i
    unfold y1bitH
    rw [min_self, Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨a, ha, hP⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hP
      obtain ⟨⟨hg, hsm⟩, hb⟩ := hP
      have hle := hmin a (List.mem_range.mp ha) hg
      have hae : a = a0 := by
        by_contra hne
        have hlt : a0 < a := lt_of_le_of_ne hle (Ne.symm hne)
        have h2 := hsm a0 (List.mem_range.mpr hlt)
        rw [ha0.2] at h2
        simp at h2
      rw [← hae]
      exact hb
    · intro hb
      refine ⟨a0, List.mem_range.mpr ha0.1, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨ha0.2, fun a' ha' => ?_⟩, hb⟩
      have hlt := List.mem_range.mp ha'
      cases hc : goodH Y rf (2 ^ s1 Y x) x a' with
      | false => rfl
      | true => exact absurd (hmin a' (hlt.trans ha0.1) hc) (by omega)
  have hy : y1H Y rf (2 ^ s1 Y x) x = binW (s1 Y x) a0 := by
    unfold y1H
    apply List.ext_getElem
    · simp [binW_length]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, hbit, List.getD_eq_getElem _ _ h2]
  rw [hy]
  exact ⟨binW_length _ _, (hG a0).mp ha0.2⟩

theorem HonQ_enc (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x : Word) (i : ℕ) (pre : Word) :
    HonQ Y rf cap (encQ Y x i pre) = honH Y rf cap x pre i := by
  unfold HonQ encQ
  simp only [unpairB_pairB, un_length]

theorem encQ_len (Y : Sys) (x : Word) (i : ℕ) (pre : Word) :
    mP Y x + kbP Y x ≤ (encQ Y x i pre).length := by
  unfold encQ
  simp only [pairB_length, un_length]
  omega

/-- The honest prover as a language. -/
def honO (Y : Sys) (rf : Word × Word → Bool) : Language Bool :=
  {q | HonQ Y rf (2 ^ q.length) q = true}

open Classical in
theorem honO_dec (Y : Sys) (rf : Word × Word → Bool) (x : Word) (i : ℕ) (pre : Word) :
    decide (encQ Y x i pre ∈ honO Y rf)
      = honH Y rf (2 ^ (encQ Y x i pre).length) x pre i := by
  rw [← HonQ_enc]
  cases hb : HonQ Y rf (2 ^ (encQ Y x i pre).length) (encQ Y x i pre) with
  | true => exact decide_eq_true (show encQ Y x i pre ∈ honO Y rf from hb)
  | false =>
    exact decide_eq_false (show ¬ (encQ Y x i pre ∈ honO Y rf) from fun h => by
      have h' : HonQ Y rf (2 ^ (encQ Y x i pre).length) (encQ Y x i pre) = true := h
      rw [hb] at h'
      cases h')

theorem s1_le_m (Y : Sys) (x : Word) : s1 Y x ≤ mP Y x := Nat.le_add_right _ _

theorem cap_ok (Y : Sys) (x : Word) (i : ℕ) (pre : Word) :
    2 ^ mP Y x ≤ 2 ^ (encQ Y x i pre).length :=
  Nat.pow_le_pow_right (by norm_num) ((Nat.le_add_right _ _).trans (encQ_len Y x i pre))

theorem y1A_hon (Y : Sys) (rf : Word × Word → Bool) (x : Word) :
    y1A Y (honO Y rf) x = y1H Y rf (2 ^ s1 Y x) x := by
  unfold y1A y1H
  apply List.map_congr_left
  intro i hi
  rw [honO_dec]
  unfold honH
  rw [ifp _ _ (List.mem_range.mp hi), y1bitH_cap _ _ _ _ _
    ((Nat.pow_le_pow_right (by norm_num) (s1_le_m Y x)).trans (cap_ok Y x i []))]

/-- The honest value without the cap. -/
noncomputable def vHon (Y : Sys) (rf : Word × Word → Bool) (x pre : Word) (p rd j : ℕ) : ℕ :=
  ((List.range (2 ^ (mP Y x - rd - 1))).map
    (fun a => gNP Y x (y1H Y rf (2 ^ s1 Y x) x) p (ptH Y x pre rd j a))).sum % p

theorem valH_cap (Y : Sys) (rf : Word × Word → Bool) (cap : ℕ) (x pre : Word) (p rd j : ℕ)
    (h : 2 ^ mP Y x ≤ cap) : valH Y rf cap x pre p rd j = vHon Y rf x pre p rd j := by
  unfold valH vHon
  rw [min_eq_left ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans h),
    y1H_cap Y rf cap x ((Nat.pow_le_pow_right (by norm_num) (s1_le_m Y x)).trans h)]

open Classical in
theorem valA_hon (Y : Sys) (rf : Word × Word → Bool) (x : Word) (p rd j : ℕ) (prl : List ℕ)
    (hrd : rd < mP Y x) (hj : j < dP Y x + 1) (hp : 0 < p) (hpk : p ≤ 2 ^ kbP Y x) :
    valA Y (honO Y rf) x p rd prl j
      = vHon Y rf x (prl.flatMap (binW (kbP Y x))) p rd j := by
  unfold valA
  have hb : (List.range (kbP Y x)).map (fun b => decide
      (encQ Y x (offP Y x p rd + j * kbP Y x + b) (prl.flatMap (binW (kbP Y x))) ∈ honO Y rf))
      = binW (kbP Y x) (vHon Y rf x (prl.flatMap (binW (kbP Y x))) p rd j) := by
    apply List.ext_getElem
    · simp [binW_length]
    · intro b h1 h2
      have hb' : b < kbP Y x := by simpa using h1
      obtain ⟨e1, e2, e3, e4, e5⟩ := dec_idx Y x p rd j b _ hrd hj hb' rfl
      rw [List.getElem_map, List.getElem_range, honO_dec]
      unfold honH
      rw [ifn _ _ e5, e1, e2, e3, e4, valH_cap _ _ _ _ _ _ _ _ (cap_ok _ _ _ _),
        List.getD_eq_getElem _ _ h2]
  have hlt : vHon Y rf x (prl.flatMap (binW (kbP Y x))) p rd j < 2 ^ kbP Y x := by
    unfold vHon
    exact lt_of_lt_of_le (Nat.mod_lt _ hp) hpk
  rw [hb, num_binW _ _ hlt]

theorem ptH_hon (Y : Sys) (x : Word) (prl : List ℕ) (rd j a v : ℕ) (hlen : prl.length = rd)
    (hrd : rd < mP Y x) (hlt : ∀ u ∈ prl, u < 2 ^ kbP Y x) :
    (ptH Y x (prl.flatMap (binW (kbP Y x))) rd j a).getD v 0
      = if v < rd then prl.getD v 0 else if v = rd then j
        else if v < mP Y x then a / 2 ^ (v - rd - 1) % 2 else 0 := by
  unfold ptH
  by_cases hv : v < mP Y x
  · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
    by_cases h1 : v < rd
    · have hm : prl.getD v 0 ∈ prl := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      rw [ifp _ _ h1, ifp _ _ h1, block_flat _ _ _ (by omega), num_binW _ _ (hlt _ hm)]
    · rw [ifn _ _ h1, ifn _ _ h1]
      by_cases h2 : v = rd
      · rw [ifp _ _ h2, ifp _ _ h2]
      · rw [ifn _ _ h2, ifn _ _ h2, ifp _ _ hv]
  · rw [List.getD_eq_default _ _ (by simp; omega), ifn _ _ (by omega), ifn _ _ (by omega),
      ifn _ _ hv]

/-- The honest value is the partial sum. -/
theorem vHon_cast (Y : Sys) (rf : Word × Word → Bool) (x r : Word) (p rd j : ℕ) [Fact p.Prime]
    (hrd : rd < mP Y x) (hj : j ≤ p) (hpk : p ≤ 2 ^ kbP Y x) :
    ((vHon Y rf x (((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).flatMap
        (binW (kbP Y x))) p rd j : ℕ) : ZMod p)
      = Sg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
        ((List.ofFn (rhoC Y x r p)).take rd ++ [(j : ZMod p)]) := by
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hlen : (List.ofFn (rhoC Y x r p)).length = mP Y x := List.length_ofFn
  have htl : ((List.ofFn (rhoC Y x r p)).take rd).length = rd := by
    rw [List.length_take, hlen, min_eq_left hrd.le]
  have hprl : ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).length = rd := by simp
  have hprv : ∀ v, v < rd →
      ((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).getD v 0
        = rhoN (kbP Y x) r v % p := by
    intro v hv
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_83
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  have hpl : ∀ u ∈ (List.range rd).map (fun l => rhoN (kbP Y x) r l % p), u < 2 ^ kbP Y x := by
    intro u hu
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hu
    exact lt_of_lt_of_le (Nat.mod_lt _ hpp) hpk
  unfold vHon Sg
  rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map, sum_range_list]
  have hk : mP Y x - ((List.ofFn (rhoC Y x r p)).take rd ++ [(j : ZMod p)]).length
      = mP Y x - rd - 1 := by
    rw [List.length_append, htl, List.length_singleton, Nat.sub_sub]
  rw [hk, sumB_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.comp_apply]
  unfold gval
  have hpt := fun v => ptH_hon Y x _ rd j a v hprl hrd hpl
  have hle : ∀ v, (ptH Y x (((List.range rd).map (fun l => rhoN (kbP Y x) r l % p)).flatMap
      (binW (kbP Y x))) rd j a).getD v 0 ≤ p := by
    intro v
    rw [hpt v]
    by_cases h1 : v < rd
    · rw [ifp _ _ h1, hprv v h1]
      exact (Nat.mod_lt _ hpp).le
    · rw [ifn _ _ h1]
      by_cases h2 : v = rd
      · rw [ifp _ _ h2]; exact hj
      · rw [ifn _ _ h2]
        by_cases h3 : v < mP Y x
        · rw [ifp _ _ h3]
          have := Nat.mod_lt (a / 2 ^ (v - rd - 1)) (by norm_num : 0 < 2)
          omega
        · rw [ifn _ _ h3]; exact Nat.zero_le _
  have hfun : (fun v => (((ptH Y x (((List.range rd).map
        (fun l => rhoN (kbP Y x) r l % p)).flatMap (binW (kbP Y x))) rd j a).getD v 0 : ℕ)
        : ZMod p))
      = ptF (((List.ofFn (rhoC Y x r p)).take rd ++ [(j : ZMod p)]
        ++ (rbits (mP Y x - rd - 1) a).map (fun b : ℕ => (b : ZMod p))).take (mP Y x)) := by
    funext v
    rw [hpt v, List.take_of_length_le (by
      rw [List.length_append, List.length_append, htl, List.length_singleton, List.length_map,
        rbits_length]
      omega)]
    unfold ptF
    rw [List.append_assoc]
    by_cases h1 : v < rd
    · rw [ifp _ _ h1, hprv v h1, List.getD_append _ _ _ _ (by rw [htl]; exact h1),
        List.getD_eq_getElem _ _ (by rw [htl]; exact h1), List.getElem_take, List.getElem_ofFn,
        ZMod.natCast_mod]
      rfl
    · rw [ifn _ _ h1, List.getD_append_right _ _ _ _ (by rw [htl]; omega), htl]
      by_cases h2 : v = rd
      · rw [ifp _ _ h2, h2, Nat.sub_self]
        rfl
      · rw [ifn _ _ h2]
        obtain ⟨w, hw⟩ : ∃ w, v - rd = w + 1 := ⟨v - rd - 1, by omega⟩
        rw [hw]
        show _ = ((rbits (mP Y x - rd - 1) a).map (fun b : ℕ => (b : ZMod p))).getD w 0
        have hw' : w = v - rd - 1 := by omega
        by_cases h3 : v < mP Y x
        · rw [ifp _ _ h3, List.getD_eq_getElem _ _ (by
            rw [List.length_map, rbits_length]; omega), List.getElem_map,
            ← List.getD_eq_getElem _ 0, rbits_getD _ _ _ (by omega), hw', Nat.add_sub_cancel]
        · rw [ifn _ _ h3, List.getD_eq_default _ _ (by
            rw [List.length_map, rbits_length]; omega), Nat.cast_zero]
  rw [← hfun]
  exact gN_cast p _ hle _ _ _

open Polynomial in
/-- Completeness: against the honest prover, the verifier accepts on every random string. -/
theorem complete_Vf (Y : Sys) (rf : Word × Word → Bool) (x r : Word) (qq : ℕ)
    (hqq : s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x ≤ qq)
    (hlen1 : (y1H Y rf (2 ^ s1 Y x) x).length = s1 Y x)
    (hN : NcP Y x (y1H Y rf (2 ^ s1 Y x) x) = 0) :
    Vf Y x r (answers (honO Y rf) (Qfun Y) x r qq) = true := by
  unfold Vf
  rw [List.all_eq_true]
  intro p hp
  have hpU := List.mem_range.mp hp
  by_cases hpb : (primeB p && decide (b0P Y x ≤ p)) = true
  swap
  · rw [Bool.not_eq_true] at hpb
    rw [hpb]
    rfl
  rw [hpb]
  simp only [Bool.not_true, Bool.false_or]
  rw [Bool.and_eq_true] at hpb
  have hpr : p.Prime := (primeB_iff p).mp hpb.1
  have hb0 : b0P Y x ≤ p := of_decide_eq_true hpb.2
  have : Fact p.Prime := ⟨hpr⟩
  have hdp : dP Y x < p := by
    have h1 : dP Y x ≤ mP Y x * dP Y x := Nat.le_mul_of_pos_left _ (mP_pos Y x)
    unfold b0P at hb0
    have h2 : 6 * mP Y x * dP Y x = 6 * (mP Y x * dP Y x) := by ring
    omega
  have hpk : p ≤ 2 ^ kbP Y x := by
    have h1 : 2 * mP Y x * uP Y x < 2 ^ kbP Y x := Nat.lt_size_self _
    have h2 : uP Y x ≤ 2 * mP Y x * uP Y x :=
      Nat.le_mul_of_pos_left _ (by have := mP_pos Y x; omega)
    omega
  have hs1 : s1 Y x ≤ qq := (Nat.le_add_right _ _).trans hqq
  have hlen : (List.ofFn (rhoC Y x r p)).length = mP Y x := List.length_ofFn
  have hy : (answers (honO Y rf) (Qfun Y) x r qq).take (s1 Y x) = y1H Y rf (2 ^ s1 Y x) x := by
    rw [take_ans Y _ x r qq hs1, y1A_hon]
  have hdeg : ∀ i, i < mP Y x → (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p).degreeOf i ≤ dP Y x :=
    fun i _ => gY_deg Y x _ p hlen1 i
  have hval : ∀ rd, rd < mP Y x → ∀ j, j < dP Y x + 1 →
      (((valsP Y x (answers (honO Y rf) (Qfun Y) x r qq) p rd).getD j 0 : ℕ) : ZMod p)
        = (hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd)).eval (j : ZMod p) := by
    intro rd hrd j hj
    rw [vals_ans Y _ x r qq p rd j hrd hj hpU hqq, valA_hon Y rf x p rd j _ hrd hj hpr.pos hpk,
      vHon_cast Y rf x r p rd j hrd (by omega) hpk, hg_eval]
  have lag : ∀ rd, rd < mP Y x → ∀ t : ℕ,
      ((lagN p (dP Y x) (fun j => (valsP Y x (answers (honO Y rf) (Qfun Y) x r qq) p rd).getD
        j 0) t : ℕ) : ZMod p)
        = (hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd)).eval (t : ZMod p) := by
    intro rd hrd t
    have hdl : (hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
        ((List.ofFn (rhoC Y x r p)).take rd)).degree
        < ((Finset.range (dP Y x + 1)).card : WithBot ℕ) := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (hg_deg _ _ _ hdeg _))
        (by exact_mod_cast Nat.lt_succ_self _)
    have hint : Lagrange.interpolate (Finset.range (dP Y x + 1)) (fun l : ℕ => (l : ZMod p))
        (fun j => (((valsP Y x (answers (honO Y rf) (Qfun Y) x r qq) p rd).getD j 0 : ℕ)
          : ZMod p))
        = hg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd) := by
      rw [Lagrange.interpolate_eq_of_values_eq_on _ _
        (fun j hj => hval rd hrd j (Finset.mem_range.mp hj))]
      exact (Lagrange.eq_interpolate (cast_injOn p (dP Y x) hdp) hdl).symm
    rw [lagN_cast p (dP Y x) hdp, hint]
  have hcl : ∀ rd, rd ≤ mP Y x →
      ((claimP Y x r (answers (honO Y rf) (Qfun Y) x r qq) p rd : ℕ) : ZMod p)
        = Sg (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
          ((List.ofFn (rhoC Y x r p)).take rd) := by
    intro rd hrd
    rcases rd with _ | k
    · unfold claimP
      rw [ifp _ _ rfl, Nat.cast_zero, List.take_zero, NcP_sum, hN, Nat.cast_zero]
    · unfold claimP
      rw [ifn _ _ (Nat.succ_ne_zero k), Nat.add_sub_cancel, lag k (by omega), ZMod.natCast_mod,
        hg_eval, List.take_succ_eq_append_getElem (by rw [hlen]; omega), List.getElem_ofFn]
      rfl
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun rd hrd' => ?_, ?_⟩
  · have hrd := List.mem_range.mp hrd'
    unfold roundP
    apply decide_eq_true
    apply mod_of_cast
    rw [Nat.cast_add, lag rd hrd 0, lag rd hrd 1, Nat.cast_zero, Nat.cast_one, hcl rd hrd.le,
      ← hg_check (gY Y x (y1H Y rf (2 ^ s1 Y x) x) p) (mP Y x)
        ((List.ofFn (rhoC Y x r p)).take rd)]
    unfold Φg
    rw [ifp _ _ (by rw [List.length_take, hlen]; omega)]
  · unfold finalP
    apply decide_eq_true
    apply mod_of_cast
    rw [hcl _ le_rfl, hy, final_cast, List.take_of_length_le (by rw [hlen])]

/-! # Cut 3 -/

/-- Cut 3 (Shamir; Lund, Fortnow, Karloff, Nisan): a second-level language has a public-coin
proof system whose honest prover is in EXP. -/
theorem cut3 : ∀ L : Language Bool, Sigma2Form L → HasProtocol L := by
  rintro L ⟨R, pR, ⟨rf, hrf, hRc⟩, hL⟩
  -- a machine for the complement of the relation, on the words of pairs
  have hBc : B (id : Word → Word) (fun z => !rf ((unpairB z).1, (unpairB z).2)) :=
    bNot (bRel hRc (wFst wId) (wSnd wId))
  have hpoly : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun z : Word => !rf ((unpairB z).1, (unpairB z).2)) := by
    obtain ⟨g, ⟨m⟩, hm⟩ := hBc
    have e (x : Word) : g x = [!rf ((unpairB x).1, (unpairB x).2)] := hm x
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have := m.outputsFun x
    rw [e x] at this
    exact this
  obtain ⟨cM⟩ := hpoly
  obtain ⟨c, d, hc⟩ :=
    PEqualNP.Library.Universal.compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time.eval z.length ∧
      c.outputsWithin (xsOf z) (d * n + d)
        [PEqualNP.Library.Universal.bitCode (!rf ((unpairB z).1, (unpairB z).2))] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time.eval z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm
          [cM.outputAlphabet.invFun (!rf ((unpairB z).1, (unpairB z).2))]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z _ n hev⟩
  let tT : Polynomial ℕ := Polynomial.C d * cM.time.comp
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * pR + Polynomial.C 1) + Polynomial.C d
  have htT (n : ℕ) : tT.eval n = d * cM.time.eval (2 * n + 2 * pR.eval n + 1) + d := by
    simp only [tT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X]
  let Y : Sys := ⟨pR, tT, c⟩
  -- the machine decides the complement within the clock
  have hcm : ∀ (x y1 y2 : Word), y1.length = s1 Y x → y2.length = s1 Y x →
      (c.outputsWithin (xsOf (pairB x (y1 ++ y2))) (2 ^ wtP Y x - 1) [1]
        ↔ rf (x, y1 ++ y2) = false) := by
    intro x y1 y2 h1 h2
    obtain ⟨n0, hn0, ho⟩ := hrun (pairB x (y1 ++ y2))
    rw [unpairB_pairB] at ho
    have hle : d * n0 + d ≤ 2 ^ wtP Y x - 1 := by
      have hlen : (pairB x (y1 ++ y2)).length = 2 * x.length + 2 * pR.eval x.length + 1 := by
        rw [pairB_length, List.length_append, h1, h2]
        show 2 * x.length + (pR.eval x.length + pR.eval x.length) + 1 = _
        omega
      rw [hlen] at hn0
      have h3 : d * n0 + d ≤ tT.eval x.length := by
        rw [htT]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left d hn0) d
      have h4 : tT.eval x.length + 1 < 2 ^ wtP Y x := Nat.lt_size_self _
      omega
    constructor
    · intro hw
      have h3 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_left (2 ^ wtP Y x - 1) (d * n0 + d)) _ hw
      have h4 := PEqualNP.Library.Universal.Code.outputsWithin_mono c _
        (le_max_right (2 ^ wtP Y x - 1) (d * n0 + d)) _ ho
      have heq : [1] = [PEqualNP.Library.Universal.bitCode (!rf (x, y1 ++ y2))] :=
        h3.2.symm.trans h4.2
      cases hb : rf (x, y1 ++ y2) with
      | false => rfl
      | true => rw [hb] at heq; simp [PEqualNP.Library.Universal.bitCode] at heq
    · intro hf
      rw [hf] at ho
      have := PEqualNP.Library.Universal.Code.outputsWithin_mono c _ hle _ ho
      simpa [PEqualNP.Library.Universal.bitCode] using this
  -- the number of random bits and of queries
  have hNQ : N (id : Word → Word) (fun x => s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x
      + mP Y x * kbP Y x) :=
    nAdd (nAdd (qS1 Y wId) (nMul (nMul (nMul (qU Y wId) (qM Y wId)) (nAdd (qD Y wId) (nK 1)))
      (qKb Y wId))) (nMul (qM Y wId) (qKb Y wId))
  obtain ⟨gq, hgq, egq⟩ := hNQ
  obtain ⟨qp, hqp⟩ := output_length_poly gq hgq
  have hq : ∀ x : Word, s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x
      + mP Y x * kbP Y x ≤ qp.eval x.length := by
    intro x
    have h1 := hqp x
    have h2 : gq x = un (s1 Y x + uP Y x * mP Y x * (dP Y x + 1) * kbP Y x
      + mP Y x * kbP Y x) := egq x
    rw [h2, un_length] at h1
    exact h1
  have hQ : ComputableInPolyTime encodePair (fun x : List Bool => x) (Qfun Y) := by
    obtain ⟨g, hg, hcg⟩ := wQfun Y pFst pSnd
    have h := cpt_comp pairTime hg
    have e : (fun q : Word × Word => g (pairB q.1 q.2)) = Qfun Y := funext hcg
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_84
    rw [← e]
    exact h
  let χ : Word × Word → Bool := fun q =>
    Vf Y q.1 (q.2.take (qp.eval q.1.length)) (q.2.drop (qp.eval q.1.length))
  have hχ : B ePair χ :=
    bVf Y pFst (wTake (nPoly qp pFst) pSnd) (wDrop (nPoly qp pFst) pSnd)
  have hV0 : ∀ (x : Word) (A : Language Bool) (r : Fin (qp.eval x.length) → Bool),
      ((x, List.ofFn r ++ answers A (Qfun Y) x (List.ofFn r) (qp.eval x.length))
        ∈ ({q | χ q = true} : Set (Word × Word)))
      ↔ Vf Y x (List.ofFn r) (answers A (Qfun Y) x (List.ofFn r) (qp.eval x.length)) = true := by
    intro x A r
    show Vf Y x (List.take (qp.eval x.length) (List.ofFn r ++ _))
      (List.drop (qp.eval x.length) (List.ofFn r ++ _)) = true ↔ _
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
  have hLx : ∀ x : Word, x ∈ L ↔ ∃ y1 : Word, y1.length = s1 Y x ∧
      ∀ y2 : Word, y2.length = s1 Y x → rf (x, y1 ++ y2) = true := by
    intro x
    rw [hL x, alt2]
    constructor
    · rintro ⟨y1, h1, h2⟩
      exact ⟨y1, h1, fun y2 hy2 => (hrf _).mp (h2 y2 hy2)⟩
    · rintro ⟨y1, h1, h2⟩
      exact ⟨y1, h1, fun y2 hy2 => (hrf _).mpr (h2 y2 hy2)⟩
  refine ⟨Qfun Y, {q | χ q = true}, qp, honO Y rf, hQ,
    relOfB _ χ (fun _ => Iff.rfl) hχ, hon_exp Y hRc, fun x => ⟨fun hx => ?_, fun hx A S hS => ?_⟩⟩
  · -- completeness
    obtain ⟨hlen1, hall⟩ := y1c_spec Y rf x ((hLx x).mp hx)
    have hN : NcP Y x (y1H Y rf (2 ^ s1 Y x) x) = 0 := by
      by_contra hne
      obtain ⟨y2, hy2, hout⟩ := (NcP_iff Y x _ hlen1).mp hne
      have h1 := (hcm x _ y2 hlen1 hy2).mp hout
      rw [hall y2 hy2] at h1
      cases h1
    refine ⟨Finset.univ, fun r _ => (hV0 x _ r).mpr
      (complete_Vf Y rf x (List.ofFn r) _ ((Nat.le_add_right _ _).trans (hq x)) hlen1 hN), ?_⟩
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  · -- soundness
    have hbad : NcP Y x (y1A Y A x) ≠ 0 := by
      rw [NcP_iff Y x _ (y1A_len Y A x)]
      by_contra hno
      apply hx
      rw [hLx x]
      refine ⟨y1A Y A x, y1A_len Y A x, fun y2 hy2 => ?_⟩
      cases hb : rf (x, y1A Y A x ++ y2) with
      | true => rfl
      | false =>
        exact absurd ⟨y2, hy2, (hcm x _ y2 (y1A_len Y A x) hy2).mpr hb⟩ hno
    exact sound_count Y A x _ ((Nat.le_add_left _ _).trans (hq x))
      ((Nat.le_add_right _ _).trans (hq x)) hbad S (fun r hr => (hV0 x A r).mp (hS r hr))

end proto

section cuts4

open PEqualNP.CircuitLowerBounds

/-- Cut 4 (the Merlin guess): with polynomial-size circuits for EXP, Merlin sends a circuit
code for the honest prover (padded to one query length) and Arthur runs the proof system
against it. -/
theorem cut4 : EXP ⊆ PPoly → ∀ L : Language Bool, HasProtocol L → InMA L := by
  rintro hE L ⟨Qf, V0, q, O, hQ, ⟨v0, hv0, hcv0⟩, hO, hprot⟩
  obtain ⟨sp, hsp⟩ := hE (exp_dropN O hO)
  have hQw : WordTime (fun s => Qf ((unpairB s).1, (unpairB s).2)) :=
    cpt_comp (cpt_pair cpt_unpairB1 cpt_unpairB2) hQ
  obtain ⟨qo, hqo⟩ := output_length_poly _ hQw
  have hql : ∀ u v : Word, (Qf (u, v)).length ≤ qo.eval (2 * u.length + v.length + 1) := by
    intro u v
    have := hqo (pairB u v)
    rw [unpairB_pairB, pairB_length] at this
    exact this
  let pNq : Polynomial ℕ := qo.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * q
    + Polynomial.C 2) + Polynomial.C 1
  let sp1 : Polynomial ℕ := sp.comp pNq
  let cp : Polynomial ℕ := sp1 * (Polynomial.C 4 * (pNq + sp1) + Polynomial.C 8)
    + Polynomial.C 2 * (pNq + sp1) + Polynomial.C 3
  let q' : Polynomial ℕ := Polynomial.C 2 * cp + Polynomial.C 1 + q
  have hpNq (n : ℕ) : pNq.eval n = qo.eval (2 * n + 2 * q.eval n + 2) + 1 := by
    simp only [pNq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
  have hcp (n : ℕ) : cp.eval n = cb (pNq.eval n) (sp.eval (pNq.eval n)) := by
    simp only [cp, sp1, cb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp]
  have hq' (n : ℕ) : q'.eval n = 2 * cp.eval n + 1 + q.eval n := by
    simp only [q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  let chi : Word × Word → Bool := fun p =>
    v0 (p.1, (p.2.drop (q'.eval p.1.length)).take (q.eval p.1.length) ++
      (List.range (q.eval p.1.length)).map (fun i =>
        evq ((unpairB (p.2.take (q'.eval p.1.length))).1, padq (pNq.eval p.1.length)
          (Qf (p.1, un i ++ false :: (p.2.drop (q'.eval p.1.length)).take (q.eval p.1.length))))))
  have hchi : B ePair chi := by
    have hx : W ePair (fun p : Word × Word => p.1) := pFst
    have hb := nPoly q' hx
    have ha := nPoly q hx
    have hN := nPoly pNq hx
    have hcode := wFst (wTake hb pSnd)
    have hr := wTake ha (wDrop hb pSnd)
    have hq1 := wQf hQ (wLift hx) (wApp (wIndex (e := ePair))
      (wApp (wK (e := extended ePair) [false]) (wLift hr)))
    have hN' : N (extended ePair) (fun z : ℕ × (Word × Word) => pNq.eval z.2.1.length) :=
      wLift hN
    have hpad := wPadq hN' hq1
    have hans := bMap (n := fun p : Word × Word => q.eval p.1.length)
      (f := fun i p => evq ((unpairB (p.2.take (q'.eval p.1.length))).1, padq (pNq.eval p.1.length)
        (Qf (p.1, un i ++ false :: (p.2.drop (q'.eval p.1.length)).take (q.eval p.1.length)))))
      ha (wEq (bRel cpt_evq (wLift hcode) hpad) (fun _ => rfl))
    exact bRel hcv0 hx (wApp hr hans)
  refine ⟨{p | chi p = true}, q', relOfB _ chi (fun _ => Iff.rfl) hchi, fun x => ?_⟩
  have hab : q.eval x.length ≤ q'.eval x.length := by rw [hq']; omega
  -- what the verifier computes on a pair of blocks
  have key : ∀ (w r' : Fin (q'.eval x.length) → Bool),
      chi (x, List.ofFn w ++ List.ofFn r') = v0 (x, List.ofFn (preF hab r') ++
        answers ({z | evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length) z) = true} :
          Language Bool) Qf x (List.ofFn (preF hab r')) (q.eval x.length)) := by
    intro w r'
    classical
    show v0 (x, ((List.ofFn w ++ List.ofFn r').drop (q'.eval x.length)).take (q.eval x.length) ++
      (List.range (q.eval x.length)).map (fun i =>
        evq ((unpairB ((List.ofFn w ++ List.ofFn r').take (q'.eval x.length))).1,
          padq (pNq.eval x.length) (Qf (x, un i ++ false ::
            ((List.ofFn w ++ List.ofFn r').drop (q'.eval x.length)).take (q.eval x.length)))))) = _
    rw [List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn), ofFn_pre hab]
    unfold answers
    refine congrArg (fun l => v0 (x, List.ofFn (preF hab r') ++ l)) ?_
    apply List.map_congr_left
    intro i _
    cases hb : evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length)
      (Qf (x, un i ++ false :: List.ofFn (preF hab r')))) with
    | false =>
      symm
      rw [decide_eq_false_iff_not]
      intro hm
      have hm' : evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length)
          (Qf (x, List.replicate i true ++ false :: List.ofFn (preF hab r')))) = true := hm
      rw [hb] at hm'
      exact absurd hm' (by decide)
    | true =>
      symm
      rw [decide_eq_true_eq]
      exact hb
  obtain ⟨hcomp, hsound⟩ := hprot x
  constructor
  · intro hx
    obtain ⟨S, hS, hcard⟩ := hcomp hx
    obtain ⟨C, hfan, hsize, hdec⟩ := hsp (pNq.eval x.length)
    obtain ⟨c0, hc0, hev⟩ := code_exists C hfan (pNq.eval x.length) (sp.eval (pNq.eval x.length)) hsize
    have hc2 : 2 * c0.length + 1 ≤ q'.eval x.length := by rw [hq', hcp]; omega
    have hwl : (pairB c0 (List.replicate (q'.eval x.length - (2 * c0.length + 1)) false)).length
        = q'.eval x.length := by rw [pairB_length, List.length_replicate]; omega
    have how := ofFn_getD _ _ hwl
    refine ⟨fun i => (pairB c0 (List.replicate (q'.eval x.length - (2 * c0.length + 1)) false)).getD
      i.1 false, (S ×ˢ (Finset.univ : Finset (Fin (q'.eval x.length - q.eval x.length) → Bool))).image
        extF, ?_, ?_⟩
    · intro r' hr'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr'
      show chi (x, _ ++ List.ofFn (extF p)) = true
      rw [key, pre_ext, how, unpairB_pairB]
      have hacc := (hv0 _).mp (hS p.1 (Finset.mem_product.mp hp).1)
      have hans : answers ({z | evq (c0, padq (pNq.eval x.length) z) = true} : Language Bool) Qf x
          (List.ofFn p.1) (q.eval x.length)
          = answers O Qf x (List.ofFn p.1) (q.eval x.length) := by
        unfold answers
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        apply decide_eq_decide.mpr
        have hzl : (Qf (x, List.replicate i true ++ false :: List.ofFn p.1)).length + 1
            ≤ pNq.eval x.length := by
          have := hql x (List.replicate i true ++ false :: List.ofFn p.1)
          rw [List.length_append, List.length_replicate, List.length_cons, List.length_ofFn] at this
          have h2 := eval_mono qo (show 2 * x.length + (i + (q.eval x.length + 1)) + 1
            ≤ 2 * x.length + 2 * q.eval x.length + 2 by omega)
          rw [hpNq]
          omega
        have hlen := padq_length (pNq.eval x.length) _ hzl
        show evq (c0, padq (pNq.eval x.length) _) = true ↔ _
        rw [hev _ hlen, hdec _ hlen]
        show dropN (padq (pNq.eval x.length) _) ∈ O ↔ _
        rw [dropN_padq]
      rw [hans]
      exact hacc
    · rw [Finset.card_image_of_injective _ (ext_inj hab), Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have e : 2 ^ q'.eval x.length
          = 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      calc 2 * (2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length))
          = 2 * 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) := by ring
        _ ≤ 3 * S.card * 2 ^ (q'.eval x.length - q.eval x.length) := Nat.mul_le_mul_right _ hcard
        _ = 3 * (S.card * 2 ^ (q'.eval x.length - q.eval x.length)) := by ring
  · intro hx w S' hS'
    have h1 := hsound hx
      ({z | evq ((unpairB (List.ofFn w)).1, padq (pNq.eval x.length) z) = true} : Language Bool)
      (S'.image (preF hab)) (by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
        have h2 : chi (x, List.ofFn w ++ List.ofFn r') = true := hS' r' hr'
        rw [key] at h2
        exact (hv0 _).mpr h2)
    have hc := card_pre_le hab S'
    have e : 2 ^ q'.eval x.length
        = 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    calc 3 * S'.card ≤ 3 * ((S'.image (preF hab)).card * 2 ^ (q'.eval x.length - q.eval x.length)) :=
          Nat.mul_le_mul_left 3 hc
      _ = 3 * (S'.image (preF hab)).card * 2 ^ (q'.eval x.length - q.eval x.length) := by ring
      _ ≤ 2 ^ q.eval x.length * 2 ^ (q'.eval x.length - q.eval x.length) :=
          Nat.mul_le_mul_right _ h1

/-- The hub's statement 19f700f5b349, from the four cuts. -/
theorem target : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∀ L : Language Bool, L ∈ PEqualNP.Library.EXP → (∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)) := by
  intro h _ _ _ L hL
  have hE : EXP ⊆ PPoly := cut1.trans h
  exact cut4 hE L (cut3 L (cut2 hE L hL))

end cuts4

end SP83

-- ===== P = NP puts MA in P =====
-- ===== POLYREL.lean =====
/-!
# Polynomial-time relations on the house machines, and PH ⊆ P from P = NP

On the Words calculus of the merged `PEqualNP.Outside.L_lib_25639`: an arbitrary
polynomial-time relation on pairs can be fed by two computed words (`bRel`), an arbitrary
language in P by one (`bApp`), and a Boolean function computed from a pair is a
polynomial-time relation (`relOfB`). With these the three closure facts of the collapse below are
proved (`close0`, `close1`, `close2`), and so `collapse`: if P = NP then every `SigmaP k` is
contained in P.
-/

namespace SP71

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library

/-- A Boolean function computable from its input word decides a language in P. -/
theorem inP {f : Word → Bool} (h : B id f) : ({x | f x = true} : Language Bool) ∈ P := by
  obtain ⟨g, ⟨c⟩, hc⟩ := h
  have e (x : Word) : g x = [f x] := hc x
  refine ⟨f, fun _ => Iff.rfl, ⟨⟨c.toTM2ComputableAux, c.time, fun x => ?_⟩⟩⟩
  have := c.outputsFun x
  rw [e x] at this
  exact this

private theorem wm__gh_jkivilin_ad93b6b6_84 : True := trivial

private noncomputable def tagD (_ : Unit) (s : Bool ⊕ Bool) : Unit × Option Bool × Option Bool :=
  ((), some s.isLeft, some (Sum.elim id id s))
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_85
private noncomputable def tag (l : List (Bool ⊕ Bool)) : Word := l.flatMap fun s => [s.isLeft, Sum.elim id id s]
private theorem tag_run (l : List (Bool ⊕ Bool)) : tag l = fstRun2 tagD (fun _ => none) () l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [tag, fstRun2, tagD] at ih ⊢; exact ih
private theorem tagTime : ComputableInPolyTime encodePair id (fun p => tag (encodePair p)) :=
  fst2_polyTime _ _ _ tagD (fun _ => none) () fun _ => tag_run _

private theorem wm__gh_jkivilin_ad93b6b6_85 : True := trivial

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

/-- A polynomial-time language, applied to a computed word. -/
theorem bApp {h : Word → Bool}
    (hh : ComputableInPolyTime (fun w : List Bool => w) Computability.encodeBool h)
    {f : α → Word} (hf : W e f) : B e (fun x => h (f x)) :=
  wOne hf (toWord hh)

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

/-- Keep the first `s` bits of each of `k` blocks of length `s'`. -/
def shrink : ℕ → ℕ → ℕ → List Bool → List Bool
  | 0, _, _, _ => []
  | k + 1, s, s', w => (w.take s').take s ++ shrink k s s' (w.drop s')

theorem shrink_append (k s s' : ℕ) (y w : List Bool) (hy : y.length = s') :
    shrink (k + 1) s s' (y ++ w) = y.take s ++ shrink k s s' w := by
  simp only [shrink]
  rw [List.take_left' hy, List.drop_left' hy]

/-- Blocks may be padded: `k` blocks of length `s` against `k` blocks of length `s' ≥ s` of which
only the first `s` bits are read. -/
theorem alt_pad (s s' : ℕ) (h : s ≤ s') : ∀ (k : ℕ) (P : List Bool → Prop),
    Alt k s' (fun w => P (shrink k s s' w)) ↔ Alt k s P := by
  intro k
  induction k with
  | zero => intro P; rfl
  | succ k ih =>
    intro P
    simp only [Alt]
    constructor
    · rintro ⟨y', hy', hn⟩
      refine ⟨y'.take s, by rw [List.length_take, hy']; omega, fun ha => hn ?_⟩
      have := (ih (fun w => ¬ P (y'.take s ++ w))).mpr ha
      refine (iff_of_eq ?_).mp this
      congr 1
      funext w
      rw [shrink_append k s s' y' w hy']
    · rintro ⟨y, hy, hn⟩
      refine ⟨y ++ List.replicate (s' - s) false, by simp [hy]; omega, fun ha => hn ?_⟩
      have e : ∀ w, shrink (k + 1) s s' ((y ++ List.replicate (s' - s) false) ++ w)
          = y ++ shrink k s s' w := by
        intro w
        rw [shrink_append k s s' _ w (by simp [hy]; omega), List.take_left' hy]
      have h2 : Alt k s' (fun w => ¬ P (y ++ shrink k s s' w)) := by
        refine (iff_of_eq ?_).mp ha
        congr 1
        funext w
        rw [e w]
      exact (ih (fun w => ¬ P (y ++ w))).mp h2

theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))

theorem wShrink (k : ℕ) : ∀ {w : α → Word} {s s' : α → ℕ}, W e w → N e s → N e s' →
    W e (fun x => shrink k (s x) (s' x) (w x)) := by
  induction k with
  | zero => intro w s s' _ _ _; exact wK []
  | succ k ih =>
    intro w s s' hw hs hs'
    exact wApp (wTake hs (wTake hs' hw)) (ih (wDrop hs' hw) hs hs')

theorem length_le_pair (x y : Word) : x.length ≤ (pairB x y).length := by
  rw [pairB_length]
  omega

/-- Closure fact 0: fixing the second component to the empty word. -/
theorem close0 (R : Set (List Bool × List Bool)) (hR : DecidableInPolyTime encodePair R) :
    ({x | (x, []) ∈ R} : Language Bool) ∈ P := by
  obtain ⟨r, hr, hc⟩ := hR
  have h := inP (f := fun x : Word => r (x, [])) (bRel hc wId (wK []))
  have e : ({x | (x, []) ∈ R} : Language Bool) = {x | r (x, []) = true} := by
    ext x
    exact hr (x, [])
  rw [e]
  exact h

/-- Closure fact 1: unpair the input, shorten the padded blocks, prepend, and complement. -/
theorem close1 (R : Set (List Bool × List Bool)) (p : Polynomial ℕ) (k : ℕ)
    (hR : DecidableInPolyTime encodePair R) :
    DecidableInPolyTime encodePair
      {q : List Bool × List Bool | ((unpairB q.1).1, (unpairB q.1).2
        ++ shrink k (p.eval (unpairB q.1).1.length) (p.eval q.1.length) q.2) ∉ R} := by
  obtain ⟨r, hr, hc⟩ := hR
  refine relOfB _ (fun q => !r ((unpairB q.1).1, (unpairB q.1).2
      ++ shrink k (p.eval (unpairB q.1).1.length) (p.eval q.1.length) q.2)) (fun q => ?_) ?_
  · show ¬ _ ∈ R ↔ _
    rw [hr]
    simp
  · exact bNot (bRel hc (wFst pFst)
      (wApp (wSnd pFst) (wShrink k pSnd (nPoly p (wFst pFst)) (nPoly p pFst))))

/-- Closure fact 2: a language in P as a verifier on pairs, with the witness length checked. -/
theorem close2 (L : Language Bool) (p : Polynomial ℕ) (hL : L ∈ P) :
    DecidableInPolyTime encodePair
      {q : List Bool × List Bool | q.2.length = p.eval q.1.length ∧ pairB q.1 q.2 ∉ L} := by
  obtain ⟨h, hh, hc⟩ := hL
  refine relOfB _ (fun q => decide (q.2.length = p.eval q.1.length) && !h (pairB q.1 q.2))
    (fun q => ?_) ?_
  · have := hh (pairB q.1 q.2)
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : h (pairB q.1 q.2) = false := by
        cases hv : h (pairB q.1 q.2) with
        | false => rfl
        | true => exact absurd (this.mpr hv) h2
      simp [h1, h3]
    · intro hχ
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hχ
      exact ⟨hχ.1, fun hm => by rw [this.mp hm] at hχ; exact absurd hχ.2 (by simp)⟩
  · exact bAnd (nEq (wLen pSnd) (nPoly p pFst)) (bNot (bApp hc (wPair pFst pSnd)))

/-- If P = NP, every level of the polynomial hierarchy is in P. -/
theorem collapse (hPNP : P = NP) :
    ∀ k, SigmaP k ⊆ P := by
  intro k
  induction k with
  | zero =>
    rintro L ⟨R, p, hR, hL⟩
    have := close0 R hR
    have e : L = {x | (x, []) ∈ R} := by
      ext x
      exact hL x
    rw [e]
    exact this
  | succ k ih =>
    rintro L ⟨R, p, hR, hL⟩
    set L' : Language Bool := {z | Alt k (p.eval z.length)
      (fun w => ((unpairB z).1, (unpairB z).2
        ++ shrink k (p.eval (unpairB z).1.length) (p.eval z.length) w) ∉ R)} with hL'
    have hL'P : L' ∈ P := ih ⟨_, p, close1 R p k hR, fun z => Iff.rfl⟩
    have hV := close2 L' p hL'P
    rw [hPNP]
    refine ⟨_, p, hV, fun x => ?_⟩
    rw [hL x]
    simp only [Alt]
    constructor
    · rintro ⟨y, hy, hn⟩
      refine ⟨y, by omega, hy, fun hz => hn ?_⟩
      have hz' : Alt k (p.eval (pairB x y).length)
          (fun w => (x, y ++ shrink k (p.eval x.length) (p.eval (pairB x y).length) w) ∉ R) := by
        have hz2 : Alt k (p.eval (pairB x y).length)
            (fun w => ((unpairB (pairB x y)).1, (unpairB (pairB x y)).2
              ++ shrink k (p.eval (unpairB (pairB x y)).1.length) (p.eval (pairB x y).length) w) ∉ R) := hz
        rw [unpairB_pairB] at hz2
        exact hz2
      exact (alt_pad (p.eval x.length) (p.eval (pairB x y).length)
        (eval_mono p (length_le_pair x y)) k (fun w => (x, y ++ w) ∉ R)).mp hz'
    · rintro ⟨y, _, hy, hn⟩
      refine ⟨y, hy, fun ha => hn ?_⟩
      have := (alt_pad (p.eval x.length) (p.eval (pairB x y).length)
        (eval_mono p (length_le_pair x y)) k (fun w => (x, y ++ w) ∉ R)).mpr ha
      show Alt k (p.eval (pairB x y).length)
        (fun w => ((unpairB (pairB x y)).1, (unpairB (pairB x y)).2
          ++ shrink k (p.eval (unpairB (pairB x y)).1.length) (p.eval (pairB x y).length) w) ∉ R)
      rw [unpairB_pairB]
      exact this

end SP71

-- ===== MATH.lean =====
/-!
# covering by shifts, and the numbers

Mathlib only. `cover_all` and `no_cover` are Lautemann's two counting facts for an operation
that is injective in each argument; `ma_core` applies them to the product set `A^t` under
bitwise XOR.
-/

-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_86
namespace SP87

open Finset

section cover

variable {G : Type} [Fintype G] [DecidableEq G] (op : G → G → G)

private theorem wm__gh_jkivilin_ad93b6b6_86 : True := trivial

theorem card_shiftL (hL : ∀ r, Function.Injective (fun s => op r s)) (A : Finset G) (r : G) :
    (univ.filter (fun s => op r s ∈ A)).card = A.card := by
  have hs : Function.Surjective (fun s => op r s) := Finite.injective_iff_surjective.mp (hL r)
  refine Finset.card_bij (fun s _ => op r s) (fun s hs' => (Finset.mem_filter.mp hs').2)
    (fun s _ s' _ h => hL r h) (fun a ha => ?_)
  obtain ⟨s, rfl⟩ := hs a
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

theorem card_shiftR (hR : ∀ s, Function.Injective (fun r => op r s)) (A : Finset G) (s : G) :
    (univ.filter (fun r => op r s ∈ A)).card = A.card := by
  have hs : Function.Surjective (fun r => op r s) := Finite.injective_iff_surjective.mp (hR s)
  refine Finset.card_bij (fun r _ => op r s) (fun r hr' => (Finset.mem_filter.mp hr').2)
    (fun r _ r' _ h => hR s h) (fun a ha => ?_)
  obtain ⟨r, rfl⟩ := hs a
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

/-- Some shift covers at least the average. -/
theorem exists_good_shift [Nonempty G] (hL : ∀ r, Function.Injective (fun s => op r s))
    (U A : Finset G) :
    ∃ s, U.card * A.card ≤ Fintype.card G * (U.filter (fun r => op r s ∈ A)).card := by
  have hsum : ∑ s : G, (U.filter (fun r => op r s ∈ A)).card = U.card * A.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ r ∈ U, (∑ s : G, if op r s ∈ A then 1 else 0) = A.card := by
      intro r _
      rw [← Finset.card_filter]
      exact card_shiftL op hL A r
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hle : ∑ _s : G, U.card * A.card
      ≤ ∑ s : G, Fintype.card G * (U.filter (fun r => op r s ∈ A)).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum, Finset.card_univ]
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨s, hs⟩

/-- Greedy choice of `k` shifts. -/
theorem cover_exists [Nonempty G] (hL : ∀ r, Function.Injective (fun s => op r s))
    (A : Finset G) : ∀ k : ℕ, ∃ sh : Fin k → G,
      (univ.filter (fun r => ∀ i, op r (sh i) ∉ A)).card * Fintype.card G ^ k
        ≤ Fintype.card G * (Fintype.card G - A.card) ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨sh, hsh⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset G, U = univ.filter (fun r => ∀ i, op r (sh i) ∉ A) := ⟨_, rfl⟩
    rw [← hU] at hsh
    obtain ⟨s, hs⟩ := exists_good_shift op hL U A
    refine ⟨Fin.cons s sh, ?_⟩
    have hset : univ.filter (fun r => ∀ i, op r ((Fin.cons s sh : Fin (k + 1) → G) i) ∉ A)
        = U.filter (fun r => ¬ op r s ∈ A) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun r => op r s ∈ A)
    have hA : A.card ≤ Fintype.card G := Finset.card_le_univ A
    generalize (U.filter (fun r => op r s ∈ A)).card = cov at hs hsplit
    generalize (U.filter (fun r => ¬ op r s ∈ A)).card = U' at hsplit ⊢
    generalize Fintype.card G = g at hs hsh hA ⊢
    generalize A.card = a at hs hsh hA ⊢
    generalize U.card = u at hs hsh hsplit
    have h1 : U' * g + cov * g = u * g := by rw [← Nat.add_mul, Nat.add_comm, hsplit]
    have h3 : u * (g - a) + u * a = u * g := by rw [← Nat.mul_add, Nat.sub_add_cancel hA]
    have h2 : u * a ≤ cov * g := by rw [Nat.mul_comm cov g]; exact hs
    have h4 : U' * g ≤ u * (g - a) := by omega
    calc U' * g ^ (k + 1) = (U' * g) * g ^ k := by rw [pow_succ]; ring
      _ ≤ (u * (g - a)) * g ^ k := Nat.mul_le_mul_right _ h4
      _ = (u * g ^ k) * (g - a) := by ring
      _ ≤ (g * (g - a) ^ k) * (g - a) := Nat.mul_le_mul_right _ hsh
      _ = g * (g - a) ^ (k + 1) := by rw [pow_succ]; ring

/-- Enough shifts cover everything. -/
theorem cover_all [Nonempty G] (hL : ∀ r, Function.Injective (fun s => op r s))
    (A : Finset G) (m : ℕ)
    (h : Fintype.card G * (Fintype.card G - A.card) ^ m < Fintype.card G ^ m) :
    ∃ sh : Fin m → G, ∀ r, ∃ i, op r (sh i) ∈ A := by
  obtain ⟨sh, hsh⟩ := cover_exists op hL A m
  refine ⟨sh, fun r => ?_⟩
  by_contra hr
  have hr' : ∀ i, op r (sh i) ∉ A := fun i hi => hr ⟨i, hi⟩
  have hmem : r ∈ univ.filter (fun r => ∀ i, op r (sh i) ∉ A) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
  have hpos : 1 ≤ (univ.filter (fun r => ∀ i, op r (sh i) ∉ A)).card :=
    Finset.card_pos.mpr ⟨r, hmem⟩
  have := Nat.mul_le_mul_right (Fintype.card G ^ m) hpos
  omega

/-- Too few shifts leave something uncovered. -/
theorem no_cover (hR : ∀ s, Function.Injective (fun r => op r s)) (A : Finset G) (m : ℕ)
    (sh : Fin m → G) (h : m * A.card < Fintype.card G) : ∃ r, ∀ i, op r (sh i) ∉ A := by
  by_contra hc
  have hall : ∀ r, ∃ i, op r (sh i) ∈ A := by
    intro r
    by_contra hr
    exact hc ⟨r, fun i hi => hr ⟨i, hi⟩⟩
  have hsub : (univ : Finset G) ⊆ univ.biUnion (fun i : Fin m => univ.filter (fun r => op r (sh i) ∈ A)) := by
    intro r _
    obtain ⟨i, hi⟩ := hall r
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (univ : Finset (Fin m)))
    (t := fun i => univ.filter (fun r => op r (sh i) ∈ A))
  have h3 : ∑ i : Fin m, (univ.filter (fun r => op r (sh i) ∈ A)).card = m * A.card := by
    rw [Finset.sum_congr rfl (fun i _ => card_shiftR op hR A (sh i)), Finset.sum_const,
      smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_univ] at h1
  omega

end cover

/-! ## The numbers -/

theorem bern (a b : ℕ) : ∀ k : ℕ, a ^ (k + 1) + (k + 1) * a ^ k * b ≤ (a + b) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := bern a b k
    calc a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b
        ≤ (a ^ (k + 1) + (k + 1) * a ^ k * b) * (a + b) := by
          have e : (a ^ (k + 1) + (k + 1) * a ^ k * b) * (a + b)
              = a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b + (k + 1) * a ^ k * b * b := by ring
          rw [e]
          exact Nat.le_add_right _ _
      _ ≤ (a + b) ^ (k + 1) * (a + b) := Nat.mul_le_mul_right _ ih
      _ = (a + b) ^ (k + 2) := by ring

theorem half_pow (x y : ℕ) (hy : 1 ≤ y) (hyx : y ≤ x) (h : x - y ≤ y * y) :
    2 * (x - y) ^ y ≤ x ^ y := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  have hb := bern (x - (k + 1)) (k + 1) k
  rw [Nat.sub_add_cancel hyx] at hb
  have h2 : (x - (k + 1)) ^ (k + 1) ≤ (k + 1) * (x - (k + 1)) ^ k * (k + 1) := by
    rw [pow_succ]
    calc (x - (k + 1)) ^ k * (x - (k + 1)) ≤ (x - (k + 1)) ^ k * ((k + 1) * (k + 1)) :=
          Nat.mul_le_mul_left _ h
      _ = (k + 1) * (x - (k + 1)) ^ k * (k + 1) := by ring
  omega

/-- The completeness numbers: `m = 2^t (t n + 1)` shifts suffice. -/
theorem comp_num (t n a : ℕ) (ha : 2 * 2 ^ n ≤ 3 * a) :
    (2 ^ n) ^ t * ((2 ^ n) ^ t - a ^ t) ^ (2 ^ t * (t * n + 1))
      < ((2 ^ n) ^ t) ^ (2 ^ t * (t * n + 1)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (2 ^ n) ^ t := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ t * (t * n + 1) := ⟨_, rfl⟩
  rw [← hT, ← hm]
  have h1 : 2 ^ t * T ≤ 3 ^ t * a ^ t := by
    rw [hT, ← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left ha t
  have hYX : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have h2 : 3 ^ t * (T - a ^ t) ≤ (3 ^ t - 2 ^ t) * T := by
    rw [Nat.mul_sub, Nat.sub_mul]
    exact Nat.sub_le_sub_left h1 _
  have h3 : 2 * (3 ^ t - 2 ^ t) ^ (2 ^ t) ≤ (3 ^ t) ^ (2 ^ t) := by
    apply half_pow _ _ (Nat.one_le_two_pow) hYX
    have : 3 ^ t ≤ 2 ^ t * 2 ^ t := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) t
    exact (Nat.sub_le _ _).trans this
  have h4 : 2 ^ (t * n + 1) * (3 ^ t - 2 ^ t) ^ m ≤ (3 ^ t) ^ m := by
    rw [hm, pow_mul, pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h3 _
  have hTn : T = 2 ^ (t * n) := by rw [hT, ← pow_mul, Nat.mul_comm]
  have h5 : (3 ^ t) ^ m * (T * (T - a ^ t) ^ m) ≤ T * (3 ^ t - 2 ^ t) ^ m * T ^ m := by
    calc (3 ^ t) ^ m * (T * (T - a ^ t) ^ m) = T * (3 ^ t * (T - a ^ t)) ^ m := by
          rw [Nat.mul_pow]; ring
      _ ≤ T * ((3 ^ t - 2 ^ t) * T) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 m)
      _ = T * (3 ^ t - 2 ^ t) ^ m * T ^ m := by rw [Nat.mul_pow]; ring
  have h6 : 2 * (T * (3 ^ t - 2 ^ t) ^ m * T ^ m) ≤ (3 ^ t) ^ m * T ^ m := by
    calc 2 * (T * (3 ^ t - 2 ^ t) ^ m * T ^ m)
        = (2 ^ (t * n + 1) * (3 ^ t - 2 ^ t) ^ m) * T ^ m := by rw [hTn, pow_succ]; ring
      _ ≤ (3 ^ t) ^ m * T ^ m := Nat.mul_le_mul_right _ h4
  have hpos : 0 < (3 ^ t) ^ m * T ^ m := by
    rw [hT]
    positivity
  have h7 : (3 ^ t) ^ m * (T * (T - a ^ t) ^ m) < (3 ^ t) ^ m * T ^ m := by omega
  exact Nat.lt_of_mul_lt_mul_left h7

/-- The soundness numbers. -/
theorem sound_num (t n a m : ℕ) (ha : 3 * a ≤ 2 ^ n) (hm : m < 3 ^ t) :
    m * a ^ t < (2 ^ n) ^ t := by
  have h1 : 3 ^ t * a ^ t ≤ (2 ^ n) ^ t := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left ha t
  have hpos : 0 < (2 ^ n) ^ t := by positivity
  have h2 : 3 ^ t * (m * a ^ t) < 3 ^ t * (2 ^ n) ^ t := by
    calc 3 ^ t * (m * a ^ t) = m * (3 ^ t * a ^ t) := by ring
      _ ≤ m * (2 ^ n) ^ t := Nat.mul_le_mul_left _ h1
      _ < 3 ^ t * (2 ^ n) ^ t := Nat.mul_lt_mul_of_pos_right hm hpos
  exact Nat.lt_of_mul_lt_mul_left h2

/-- The choice of the number of repetitions. -/
theorem param_num (n lam : ℕ) (h1 : n + 2 ≤ 2 ^ lam) (h2 : lam ≤ n + 2) :
    2 ^ (4 * lam + 6) * ((4 * lam + 6) * n + 1) < 3 ^ (4 * lam + 6) := by
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * lam + 3 := ⟨_, rfl⟩
  have et : 4 * lam + 6 = 2 * j := by omega
  have e2 : 2 ^ j = 8 * (2 ^ lam * 2 ^ lam) := by
    rw [hj, show 2 * lam + 3 = lam + lam + 3 by ring, pow_add, pow_add]
    ring
  have hsq : (n + 2) * (n + 2) ≤ 2 ^ lam * 2 ^ lam := Nat.mul_le_mul h1 h1
  have hb : (4 * lam + 6) * n + 1 < 8 * ((n + 2) * (n + 2)) := by
    have : (4 * lam + 6) * n ≤ (4 * (n + 2) + 6) * n := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h3 : (4 * lam + 6) * n + 1 < 2 ^ j := by omega
  have h4 : (4 : ℕ) ^ j * 2 ^ j ≤ 9 ^ j := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) j
  rw [et, pow_mul, pow_mul]
  calc (2 ^ 2) ^ j * (2 * j * n + 1) < (2 ^ 2) ^ j * 2 ^ j := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        rw [← et]
        exact h3
    _ ≤ (3 ^ 2) ^ j := h4

/-! ## The product set under XOR -/

section core

variable (n t : ℕ)

/-- Bitwise XOR of `t` blocks of `n` bits. -/
def xop (r s : Fin t → Fin n → Bool) : Fin t → Fin n → Bool := fun j k => xor (r j k) (s j k)

theorem xop_injL (r : Fin t → Fin n → Bool) : Function.Injective (fun s => xop n t r s) := by
  intro s s' h
  funext j k
  have := congrFun (congrFun h j) k
  simp only [xop] at this
  cases hr : r j k <;> rw [hr] at this <;> simpa using this

theorem xop_injR (s : Fin t → Fin n → Bool) : Function.Injective (fun r => xop n t r s) := by
  intro r r' h
  funext j k
  have := congrFun (congrFun h j) k
  simp only [xop] at this
  cases hs : s j k <;> rw [hs] at this <;> simpa using this

theorem card_G : Fintype.card (Fin t → Fin n → Bool) = (2 ^ n) ^ t := by
  simp [Fintype.card_pi]

/-- Lautemann's two facts for the product set `A^t`. -/
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_87
theorem ma_core (A : Finset (Fin n → Bool)) :
    (2 * 2 ^ n ≤ 3 * A.card →
      ∃ sh : Fin (2 ^ t * (t * n + 1)) → Fin t → Fin n → Bool,
        ∀ r : Fin t → Fin n → Bool, ∃ i, ∀ j, (fun k => xor (r j k) (sh i j k)) ∈ A) ∧
    (3 * A.card ≤ 2 ^ n → ∀ m : ℕ, m < 3 ^ t → ∀ sh : Fin m → Fin t → Fin n → Bool,
        ∃ r : Fin t → Fin n → Bool, ∀ i, ∃ j, (fun k => xor (r j k) (sh i j k)) ∉ A) := by
  have hcardA : (Fintype.piFinset (fun _ : Fin t => A)).card = A.card ^ t := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ r s : Fin t → Fin n → Bool, xop n t r s ∈ Fintype.piFinset (fun _ : Fin t => A)
      ↔ ∀ j, (fun k => xor (r j k) (s j k)) ∈ A := fun r s => Fintype.mem_piFinset
  constructor
  · intro ha
    have h := comp_num t n A.card ha
    rw [← card_G n t, ← hcardA] at h
    obtain ⟨sh, hsh⟩ := cover_all (xop n t) (xop_injL n t) _ _ h
    exact ⟨sh, fun r => (hsh r).imp (fun i hi => (hmem r (sh i)).mp hi)⟩
  · intro ha m hm sh
    have h := sound_num t n A.card m ha hm
    rw [← card_G n t, ← hcardA] at h
    obtain ⟨r, hr⟩ := no_cover (xop n t) (xop_injR n t) _ m sh h
    refine ⟨r, fun i => ?_⟩
    have := hr i
    rw [hmem] at this
    exact not_forall.mp this

end core

end SP87

-- ===== CORE.lean =====
/-!
# the ∃∀ form on bit lists

`core_iff`: for a set `V` of pairs with the completeness and soundness of the MA form at one
input `x`, membership is equivalent to: some `y` of length `s` such that for every `z` of
length `s`, some shift index `i` has all `t` shifted blocks accepted. The witness is the first
`n` bits of `y`, the shifts follow, the blocks of random bits are in `z`.
-/

namespace SP87

/-- The witness bits. -/
def Wp (n : ℕ) (v : List Bool) : List Bool := (List.range n).map (fun k => v.getD k false)

/-- Block `j` of the random bits, shifted by block `j` of shift `i`. -/
def Xb (n s t : ℕ) (v : List Bool) (i j : ℕ) : List Bool :=
  (List.range n).map (fun k =>
    xor (v.getD (s + j * n + k) false) (v.getD (n + (i * t + j) * n + k) false))

private theorem wm__gh_jkivilin_ad93b6b6_87 : True := trivial

theorem range_map_ofFn (n : ℕ) (f : ℕ → Bool) :
    (List.range n).map f = List.ofFn (fun k : Fin n => f k) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem ofFn_getD (s : ℕ) (g : ℕ → Bool) (idx : ℕ) (h : idx < s) :
    (List.ofFn (fun i : Fin s => g i)).getD idx false = g idx := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem getD_app_l (y z : List Bool) (k : ℕ) (h : k < y.length) :
    (y ++ z).getD k false = y.getD k false := List.getD_append _ _ _ _ h

theorem getD_app_r (y z : List Bool) (q : ℕ) :
    (y ++ z).getD (y.length + q) false = z.getD q false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem idx_lt (n t m i j k : ℕ) (hi : i < m) (hj : j < t) (hk : k < n) :
    (i * t + j) * n + k < m * t * n := by
  have h1 : i * t + j + 1 ≤ m * t := by
    have : (i + 1) * t ≤ m * t := Nat.mul_le_mul_right _ hi
    have e : (i + 1) * t = i * t + t := by ring
    omega
  have h2 : (i * t + j + 1) * n ≤ m * t * n := Nat.mul_le_mul_right _ h1
  have e : (i * t + j + 1) * n = (i * t + j) * n + n := by ring
  omega

theorem dec_div (a b n : ℕ) (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

open Classical in
theorem core_iff (V : Set (List Bool × List Bool)) (x : List Bool) (inL : Prop) (n s t : ℕ)
    (hs : n + 2 ^ t * (t * n + 1) * t * n ≤ s) (hm : 2 ^ t * (t * n + 1) < 3 ^ t)
    (hyes : inL → ∃ w : Fin n → Bool, ∃ S : Finset (Fin n → Bool),
      (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ n ≤ 3 * S.card)
    (hno : ¬ inL → ∀ w : Fin n → Bool, ∀ S : Finset (Fin n → Bool),
      (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ n) :
    inL ↔ ∃ y : List Bool, y.length = s ∧ ∀ z : List Bool, z.length = s →
      ∃ i, i < 2 ^ t * (t * n + 1) ∧ ∀ j, j < t →
        (x, Wp n (y ++ z) ++ Xb n s t (y ++ z) i j) ∈ V := by
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ t * (t * n + 1) := ⟨_, rfl⟩
  rw [← hM] at hs hm ⊢
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact Nat.mul_pos (Nat.two_pow_pos t) (Nat.succ_pos _)
  have hs2 : t * n ≤ s := by
    have : 1 * (t * n) ≤ M * (t * n) := Nat.mul_le_mul_right _ hM1
    have e : M * (t * n) = M * t * n := by ring
    omega
  constructor
  · intro hin
    obtain ⟨w, S, hS, hcard⟩ := hyes hin
    obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n → Bool),
        A = Finset.univ.filter (fun r => (x, List.ofFn w ++ List.ofFn r) ∈ V) := ⟨_, rfl⟩
    have hSA : S ⊆ A := fun r hr => by
      rw [hA]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS r hr⟩
    have hcA : 2 * 2 ^ n ≤ 3 * A.card := by
      have := Finset.card_le_card hSA
      omega
    have hmc := (ma_core n t A).1 hcA
    rw [← hM] at hmc
    obtain ⟨sh, hsh⟩ := hmc
    obtain ⟨w', hw'⟩ : ∃ w' : ℕ → Bool, ∀ k : Fin n, w' k = w k :=
      ⟨fun k => if h : k < n then w ⟨k, h⟩ else false, fun k => by simp⟩
    obtain ⟨sh', hsh'⟩ : ∃ sh' : ℕ → ℕ → ℕ → Bool,
        ∀ (i : Fin M) (j : Fin t) (k : Fin n), sh' i j k = sh i j k :=
      ⟨fun i j k => if h : i < M ∧ j < t ∧ k < n then sh ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2⟩
        else false, fun i j k => by simp⟩
    obtain ⟨fy, hfy⟩ : ∃ fy : ℕ → Bool, fy = fun idx => if idx < n then w' idx
        else sh' (((idx - n) / n) / t) (((idx - n) / n) % t) ((idx - n) % n) := ⟨_, rfl⟩
    refine ⟨List.ofFn (fun idx : Fin s => fy idx), by simp, fun z hz => ?_⟩
    obtain ⟨y, hy⟩ : ∃ y : List Bool, y = List.ofFn (fun idx : Fin s => fy idx) := ⟨_, rfl⟩
    rw [← hy]
    have hyl : y.length = s := by rw [hy]; simp
    have hyg : ∀ idx, idx < s → y.getD idx false = fy idx := fun idx h => by
      rw [hy]
      exact ofFn_getD s fy idx h
    obtain ⟨i, hi⟩ := hsh (fun j k => z.getD (j.1 * n + k.1) false)
    refine ⟨i.1, i.2, fun j hj => ?_⟩
    have hmem := hi ⟨j, hj⟩
    rw [hA] at hmem
    have hV := (Finset.mem_filter.mp hmem).2
    have e1 : Wp n (y ++ z) = List.ofFn w := by
      unfold Wp
      rw [range_map_ofFn]
      congr 1
      funext k
      rw [getD_app_l y z k (by have := k.2; omega), hyg k (by have := k.2; omega), hfy]
      simp only [k.2, ite_true]
      exact hw' k
    have e2 : Xb n s t (y ++ z) i.1 j = List.ofFn (fun k : Fin n =>
        xor (z.getD (j * n + k.1) false) (sh i ⟨j, hj⟩ k)) := by
      unfold Xb
      rw [range_map_ofFn]
      congr 1
      funext k
      have hk := k.2
      have hlt := idx_lt n t M i.1 j k.1 i.2 hj hk
      have a1 : (y ++ z).getD (s + j * n + k.1) false = z.getD (j * n + k.1) false := by
        rw [← hyl, Nat.add_assoc]
        exact getD_app_r y z _
      have a2 : (y ++ z).getD (n + (i.1 * t + j) * n + k.1) false = sh i ⟨j, hj⟩ k := by
        rw [getD_app_l y z _ (by omega), hyg _ (by omega), hfy]
        have hnl : ¬ n + (i.1 * t + j) * n + k.1 < n := by omega
        simp only [hnl, ite_false]
        have e : n + (i.1 * t + j) * n + k.1 - n = (i.1 * t + j) * n + k.1 := by omega
        rw [e, (dec_div _ _ n hk).1, (dec_div _ _ n hk).2, (dec_div _ _ t hj).1,
          (dec_div _ _ t hj).2]
        exact hsh' i ⟨j, hj⟩ k
      rw [a1, a2]
    rw [e1, e2]
    exact hV
  · rintro ⟨y, hyl, hall⟩
    by_contra hnin
    obtain ⟨w, hw⟩ : ∃ w : Fin n → Bool, w = fun k => y.getD k.1 false := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n → Bool),
        A = Finset.univ.filter (fun r => (x, List.ofFn w ++ List.ofFn r) ∈ V) := ⟨_, rfl⟩
    have hcA : 3 * A.card ≤ 2 ^ n := hno hnin w A (fun r hr => by
      rw [hA] at hr
      exact (Finset.mem_filter.mp hr).2)
    obtain ⟨r, hr⟩ := (ma_core n t A).2 hcA M hm
      (fun i j k => y.getD (n + (i.1 * t + j.1) * n + k.1) false)
    obtain ⟨r', hr'⟩ : ∃ r' : ℕ → ℕ → Bool, ∀ (j : Fin t) (k : Fin n), r' j k = r j k :=
      ⟨fun j k => if h : j < t ∧ k < n then r ⟨j, h.1⟩ ⟨k, h.2⟩ else false,
        fun j k => by simp⟩
    obtain ⟨z, hz⟩ : ∃ z : List Bool,
        z = List.ofFn (fun idx : Fin s => r' (idx.1 / n) (idx.1 % n)) := ⟨_, rfl⟩
    have hzl : z.length = s := by rw [hz]; simp
    have hzg : ∀ idx, idx < s → z.getD idx false = r' (idx / n) (idx % n) := fun idx h => by
      rw [hz]
      exact ofFn_getD s (fun idx => r' (idx / n) (idx % n)) idx h
    obtain ⟨i, hi, hacc⟩ := hall z hzl
    obtain ⟨j, hj⟩ := hr ⟨i, hi⟩
    apply hj
    rw [hA]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hV := hacc j.1 j.2
    have e1 : Wp n (y ++ z) = List.ofFn w := by
      unfold Wp
      rw [range_map_ofFn, hw]
      congr 1
      funext k
      exact getD_app_l y z k (by have := k.2; omega)
    have e2 : Xb n s t (y ++ z) i j.1 = List.ofFn (fun k : Fin n =>
        xor (r j k) (y.getD (n + (i * t + j.1) * n + k.1) false)) := by
      unfold Xb
      rw [range_map_ofFn]
      congr 1
      funext k
      have hk := k.2
      have hlt := idx_lt n t M i j.1 k.1 hi j.2 hk
      have hlt2 : j.1 * n + k.1 < t * n := by
        have := idx_lt n t 1 0 j.1 k.1 (by norm_num) j.2 hk
        simpa using this
      have a1 : (y ++ z).getD (s + j.1 * n + k.1) false = r j k := by
        rw [← hyl, Nat.add_assoc, getD_app_r y z _, hzg _ (by omega), (dec_div _ _ n hk).1,
          (dec_div _ _ n hk).2]
        exact hr' j k
      have a2 : (y ++ z).getD (n + (i * t + j.1) * n + k.1) false
          = y.getD (n + (i * t + j.1) * n + k.1) false := getD_app_l y z _ (by omega)
      rw [a1, a2]
    rw [e1, e2] at hV
    exact hV

end SP87

-- ===== FOLD.lean =====
/-!
# a fold over a range with a word state
-/

namespace SP87

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library

section fold

variable {α : Type} {e : α → Word}

/-- The encoding of a word next to an encoded value. -/
noncomputable def ext2 (e : α → Word) (y : Word × α) : Word := pairB y.1 (e y.2)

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
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_88
          (unpair (unpair (unpair y).2).2).2))).take (unpair (unpair y).2).1.length)
        (unpair (unpair (unpair y).2).2).2))

private theorem wm__gh_jkivilin_ad93b6b6_88 : True := trivial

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

end fold

end SP87

-- ===== FIN.lean =====
/-!
# the relation is polynomial time, and the theorem
-/

namespace SP87

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Outside.L_lib_25639.Table PEqualNP.Library
open SP71

theorem ifp {β : Type} (c : Prop) [Decidable c] (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {β : Type} (c : Prop) [Decidable c] (a b : β) (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-! ## The number of repetitions -/

/-- Doubling until at least `u`: the number of doublings and the power of two. -/
def ld (u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => if (ld u k).2 < u then ((ld u k).1 + 1, 2 * (ld u k).2) else ld u k

theorem ld_succ (u k : ℕ) : ld u (k + 1)
    = if (ld u k).2 < u then ((ld u k).1 + 1, 2 * (ld u k).2) else ld u k := rfl

theorem ld_inv (u : ℕ) (hu : 1 ≤ u) : ∀ k : ℕ, (ld u k).2 = 2 ^ (ld u k).1 ∧ (ld u k).1 ≤ k ∧
    (ld u k).2 < 2 * u ∧ (u ≤ (ld u k).2 ∨ (ld u k).1 = k)
  | 0 => ⟨rfl, le_refl _, by show 1 < 2 * u; omega, Or.inr rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := ld_inv u hu k
    by_cases h : (ld u k).2 < u
    · rw [ld_succ, ifp _ _ _ h]
      refine ⟨?_, by show (ld u k).1 + 1 ≤ k + 1; omega, by show 2 * (ld u k).2 < 2 * u; omega,
        Or.inr ?_⟩
      · show 2 * (ld u k).2 = 2 ^ ((ld u k).1 + 1)
        rw [h1, pow_succ, Nat.mul_comm]
      · show (ld u k).1 + 1 = k + 1
        rcases h4 with h4 | h4
        · omega
        · rw [h4]
    · rw [ld_succ, ifn _ _ _ h]
      exact ⟨h1, by omega, h3, Or.inl (by omega)⟩

def lamOf (n : ℕ) : ℕ := (ld (n + 2) (n + 2)).1

def tOf (n : ℕ) : ℕ := 4 * lamOf n + 6

def mOf (n : ℕ) : ℕ := 2 ^ tOf n * (tOf n * n + 1)

theorem lam_facts (n : ℕ) : n + 2 ≤ 2 ^ lamOf n ∧ lamOf n ≤ n + 2 ∧ 2 ^ lamOf n < 2 * (n + 2) ∧
    (ld (n + 2) (n + 2)).2 = 2 ^ lamOf n := by
  obtain ⟨h1, h2, h3, h4⟩ := ld_inv (n + 2) (by omega) (n + 2)
  unfold lamOf
  rw [← h1]
  refine ⟨?_, h2, h3, rfl⟩
  rcases h4 with h4 | h4
  · exact h4
  · rw [h1, h4]
    exact (Nat.lt_two_pow_self).le

theorem mOf_lt (n : ℕ) : mOf n < 3 ^ tOf n :=
  param_num n (lamOf n) (lam_facts n).1 (lam_facts n).2.1

theorem two_pow_t (n : ℕ) : 2 ^ tOf n = 64 * (2 ^ lamOf n) ^ 4 := by
  unfold tOf
  rw [pow_add, Nat.mul_comm 4, pow_mul]
  ring

theorem mOf_eq (n : ℕ) : mOf n = 64 * (ld (n + 2) (n + 2)).2 ^ 4 * (tOf n * n + 1) := by
  unfold mOf
  rw [two_pow_t, (lam_facts n).2.2.2]

/-- The block length, as a function of the witness length. -/
def bnd (n : ℕ) : ℕ := n + 1024 * (n + 2) ^ 4 * ((4 * n + 14) * n + 1) * (4 * n + 14) * n

theorem bnd_ok (n : ℕ) : n + mOf n * tOf n * n ≤ bnd n := by
  obtain ⟨_, h2, h3, _⟩ := lam_facts n
  have ht : tOf n ≤ 4 * n + 14 := by unfold tOf; omega
  have hp : 2 ^ tOf n ≤ 1024 * (n + 2) ^ 4 := by
    rw [two_pow_t]
    have : (2 ^ lamOf n) ^ 4 ≤ (2 * (n + 2)) ^ 4 := Nat.pow_le_pow_left h3.le 4
    have e : (2 * (n + 2)) ^ 4 = 16 * (n + 2) ^ 4 := by ring
    omega
  have hm : mOf n ≤ 1024 * (n + 2) ^ 4 * ((4 * n + 14) * n + 1) := by
    unfold mOf
    exact Nat.mul_le_mul hp (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) 1)
  unfold bnd
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm ht)) n

noncomputable def PB : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 1024 * (Polynomial.X + Polynomial.C 2) ^ 4
    * ((Polynomial.C 4 * Polynomial.X + Polynomial.C 14) * Polynomial.X + Polynomial.C 1)
    * (Polynomial.C 4 * Polynomial.X + Polynomial.C 14) * Polynomial.X

theorem PB_eval (n : ℕ) : PB.eval n = bnd n := by
  unfold PB bnd
  simp

/-! ## The doubling as a term -/

variable {α : Type} {e : α → Word}

noncomputable def stW (u k : ℕ) : Word := pairB (un (ld u k).1) (un (ld u k).2)

noncomputable def stepW (a : Word) (u : ℕ) : Word :=
  if (unpair a).2.length < u
  then pairB (un ((unpair a).1.length + 1)) (un (2 * (unpair a).2.length)) else a

theorem stepW_st (u k : ℕ) : stepW (stW u k) u = stW u (k + 1) := by
  unfold stepW stW
  simp only [unpairB_pairB, un_length]
  rw [ld_succ]
  by_cases h : (ld u k).2 < u
  · rw [ifp _ _ _ h, ifp _ _ _ h]
  · rw [ifn _ _ _ h, ifn _ _ _ h]

theorem nLD {u : α → ℕ} (hu : N e u) (hpos : ∀ x, 1 ≤ u x) :
    W e (fun x => stW (u x) (u x)) := by
  have hstep : W (extended (ext2 e)) (fun y => stepW y.2.1 (u y.2.2)) := by
    have A : W (extended (ext2 e)) (fun y => y.2.1) := wLift w2Fst
    have U : N (extended (ext2 e)) (fun y => u y.2.2) := wLift (w2Lift hu)
    exact propIf (nLt (wLen (wSnd A)) U)
      (wPair (nAdd (wLen (wFst A)) (nK 1)) (nMul (nK 2) (wLen (wSnd A)))) A
  have h := wFoldW (n := u) (b := fun x => 4 * u x + 1)
    (init := fun _ => pairB (un 0) (un 1)) (step := fun _ a x => stepW a (u x)) hu
    (nAdd (nMul (nK 4) hu) (nK 1)) (wK _) hstep
  refine wEq h (fun x => ?_)
  have key : ∀ k, k ≤ u x → (List.range k).foldl
      (fun a _ => (stepW a (u x)).take (4 * u x + 1)) (pairB (un 0) (un 1)) = stW (u x) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [stepW_st]
      apply List.take_of_length_le
      obtain ⟨_, h2, h3, _⟩ := ld_inv (u x) (hpos x) (k + 1)
      unfold stW
      rw [pairB_length, un_length, un_length]
      omega
  exact key (u x) (le_refl _)

theorem bXor {p q : α → Bool} (hp : B e p) (hq : B e q) : B e (fun x => xor (p x) (q x)) :=
  wEq (bOr (bAnd hp (bNot hq)) (bAnd (bNot hp) hq)) (fun x => by
    show [(p x && !q x) || (!p x && q x)] = [xor (p x) (q x)]
    cases p x <;> cases q x <;> rfl)

/-! ## The relation -/

/-- The verifier of the ∃∀ form. -/
noncomputable def chi (vf : Word × Word → Bool) (q pp : Polynomial ℕ) (p : Word × Word) : Bool :=
  (List.range (mOf (q.eval p.1.length))).any (fun i =>
    (List.range (tOf (q.eval p.1.length))).all (fun j =>
      vf (p.1, Wp (q.eval p.1.length) p.2
        ++ Xb (q.eval p.1.length) (pp.eval p.1.length) (tOf (q.eval p.1.length)) p.2 i j)))

theorem chi_B {vf : Word × Word → Bool} (q pp : Polynomial ℕ)
    (hc : ComputableInPolyTime encodePair Computability.encodeBool vf) :
-- github.com/jkivilin/pequalnp-related-findings · nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean · wm__gh_jkivilin_ad93b6b6_89
    B ePair (chi vf q pp) := by
  have hn : N ePair (fun p : Word × Word => q.eval p.1.length) := nPoly q pFst
  have hs : N ePair (fun p : Word × Word => pp.eval p.1.length) := nPoly pp pFst
  have hLD := nLD (nAdd hn (nK 2)) (fun _ => by omega)
  have hlam : N ePair (fun p : Word × Word => lamOf (q.eval p.1.length)) :=
    wEq (wLen (wFst hLD)) (fun p => by
      show un _ = un _
      unfold stW lamOf
      simp only [unpairB_pairB, un_length])
  have hD : N ePair (fun p : Word × Word =>
      (ld (q.eval p.1.length + 2) (q.eval p.1.length + 2)).2) :=
    wEq (wLen (wSnd hLD)) (fun p => by
      show un _ = un _
      unfold stW
      simp only [unpairB_pairB, un_length])
  have ht : N ePair (fun p : Word × Word => tOf (q.eval p.1.length)) :=
    wEq (nAdd (nMul (nK 4) hlam) (nK 6)) (fun _ => rfl)
  have hm : N ePair (fun p : Word × Word => mOf (q.eval p.1.length)) :=
    wEq (nMul (nMul (nK 64) (nPow hD 4)) (nAdd (nMul ht hn) (nK 1)))
      (fun p => congrArg un (mOf_eq _).symm)
  have X2 : W (extended (extended ePair)) (fun z : ℕ × ℕ × Word × Word => z.2.2.1) :=
    wLift (wLift pFst)
  have V2 : W (extended (extended ePair)) (fun z : ℕ × ℕ × Word × Word => z.2.2.2) :=
    wLift (wLift pSnd)
  have n2 : N (extended (extended ePair))
      (fun z : ℕ × ℕ × Word × Word => q.eval z.2.2.1.length) := wLift (wLift hn)
  have s2 : N (extended (extended ePair))
      (fun z : ℕ × ℕ × Word × Word => pp.eval z.2.2.1.length) := wLift (wLift hs)
  have t2 : N (extended (extended ePair))
      (fun z : ℕ × ℕ × Word × Word => tOf (q.eval z.2.2.1.length)) := wLift (wLift ht)
  have J2 : N (extended (extended ePair)) (fun z : ℕ × ℕ × Word × Word => z.1) := wIndex
  have I2 : N (extended (extended ePair)) (fun z : ℕ × ℕ × Word × Word => z.2.1) :=
    wLift wIndex
  have K3 : N (extended (extended (extended ePair)))
      (fun y : ℕ × ℕ × ℕ × Word × Word => y.1) := wIndex
  have WP : W (extended (extended ePair)) (fun z : ℕ × ℕ × Word × Word =>
      Wp (q.eval z.2.2.1.length) z.2.2.2) :=
    bMap (f := fun k (z : ℕ × ℕ × Word × Word) => z.2.2.2.getD k false) n2
      (bGet (wLift V2) K3)
  have XB : W (extended (extended ePair)) (fun z : ℕ × ℕ × Word × Word =>
      Xb (q.eval z.2.2.1.length) (pp.eval z.2.2.1.length) (tOf (q.eval z.2.2.1.length))
        z.2.2.2 z.2.1 z.1) :=
    bMap (f := fun k (z : ℕ × ℕ × Word × Word) =>
        xor (z.2.2.2.getD (pp.eval z.2.2.1.length + z.1 * q.eval z.2.2.1.length + k) false)
          (z.2.2.2.getD (q.eval z.2.2.1.length
            + (z.2.1 * tOf (q.eval z.2.2.1.length) + z.1) * q.eval z.2.2.1.length + k) false)) n2
      (bXor
        (bGet (wLift V2) (nAdd (nAdd (wLift s2) (nMul (wLift J2) (wLift n2))) K3))
        (bGet (wLift V2) (nAdd (nAdd (wLift n2)
          (nMul (nAdd (nMul (wLift I2) (wLift t2)) (wLift J2)) (wLift n2))) K3)))
  have body : B (extended (extended ePair)) (fun z : ℕ × ℕ × Word × Word =>
      vf (z.2.2.1, Wp (q.eval z.2.2.1.length) z.2.2.2
        ++ Xb (q.eval z.2.2.1.length) (pp.eval z.2.2.1.length) (tOf (q.eval z.2.2.1.length))
          z.2.2.2 z.2.1 z.1)) := bRel hc X2 (wApp WP XB)
  exact wExists (f := fun i (p : Word × Word) =>
      (List.range (tOf (q.eval p.1.length))).all (fun j =>
        vf (p.1, Wp (q.eval p.1.length) p.2
          ++ Xb (q.eval p.1.length) (pp.eval p.1.length) (tOf (q.eval p.1.length)) p.2 i j))) hm
    (wForall (f := fun j (y : ℕ × Word × Word) =>
        vf (y.2.1, Wp (q.eval y.2.1.length) y.2.2
          ++ Xb (q.eval y.2.1.length) (pp.eval y.2.1.length) (tOf (q.eval y.2.1.length))
            y.2.2 y.1 j)) (wLift ht) body)

private theorem wm__gh_jkivilin_ad93b6b6_89 : True := trivial

theorem chi_iff {V : Set (Word × Word)} {vf : Word × Word → Bool}
    (hV : ∀ a, a ∈ V ↔ vf a = true) (q pp : Polynomial ℕ) (x v : Word) :
    chi vf q pp (x, v) = true ↔ ∃ i, i < 2 ^ tOf (q.eval x.length)
        * (tOf (q.eval x.length) * q.eval x.length + 1) ∧
      ∀ j, j < tOf (q.eval x.length) →
        (x, Wp (q.eval x.length) v
          ++ Xb (q.eval x.length) (pp.eval x.length) (tOf (q.eval x.length)) v i j) ∈ V := by
  unfold chi
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, hV]
  rfl

theorem alt2 (s : ℕ) (P : List Bool → Prop) :
    Alt 2 s P ↔ ∃ y : List Bool, y.length = s ∧ ∀ z : List Bool, z.length = s → P (y ++ z) := by
  simp [Alt]

/-- If P = NP, every language with the MA form is in P. -/
theorem MA_in_P : PEqualNP.Library.P = PEqualNP.Library.NP → ∀ L : Language Bool, (∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)) → L ∈ PEqualNP.Library.P := by
  intro hPNP L ⟨V, q, ⟨vf, hV, hc⟩, hMA⟩
  obtain ⟨pp, hpp⟩ : ∃ pp : Polynomial ℕ, ∀ a, pp.eval a = bnd (q.eval a) :=
    ⟨PB.comp q, fun a => by rw [Polynomial.eval_comp, PB_eval]⟩
  have hR : DecidableInPolyTime encodePair {a : Word × Word | chi vf q pp a = true} :=
    relOfB _ (chi vf q pp) (fun _ => Iff.rfl) (chi_B q pp hc)
  refine collapse hPNP 2 ⟨_, pp, hR, fun x => ?_⟩
  rw [alt2]
  have key := core_iff V x (x ∈ L) (q.eval x.length) (pp.eval x.length) (tOf (q.eval x.length))
    (by rw [hpp]; exact bnd_ok _) (mOf_lt _) (hMA x).1 (hMA x).2
  rw [key]
  simp only [Set.mem_ofPred_eq, chi_iff hV]

end SP87

-- ===== the composition =====
/-!
# NEXP ⊆ P/poly implies P ≠ NP

The composition of three proved pieces on the house definitions:
* `SP83.target` (hub 19f700f5b349): if NEXP ⊆ P/poly, every language in EXP has the MA form;
* `SP87.MA_in_P`: if P = NP, every language with the MA form is in P;
* `PEqualNP.Library.Universal.expHierarchy`: a language in EXP outside P.
-/

namespace SP90

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Words PEqualNP.Library

/-- A polynomial-time relation to fill the unused binders of `SP83.target`. -/
theorem empty_rel : DecidableInPolyTime encodePair (∅ : Set (List Bool × List Bool)) :=
  SP71.relOfB ∅ (fun _ => false) (fun _ => by simp) (bK false)

/-- **If NEXP ⊆ P/poly then P ≠ NP.** -/
theorem nexp_ppoly_imp_p_ne_np :
    PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly →
      PEqualNP.Library.P ≠ PEqualNP.Library.NP := by
  intro h hPNP
  obtain ⟨L, ⟨k, hk⟩, hnot⟩ := PEqualNP.Library.Universal.expHierarchy
  have hE : L ∈ PEqualNP.Library.EXP := ⟨k, hk⟩
  exact hnot (SP87.MA_in_P hPNP L (SP83.target h ∅ 0 empty_rel L hE))

/-- The hub's bridge ceda31bf4e84, exact statement. Its middle hypothesis is not needed. -/
theorem bridge : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → (PEqualNP.Library.P = PEqualNP.Library.NP → ∀ L : Language Bool, (∃ (V : Set (List Bool × List Bool)) (q : Polynomial ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair V ∧ ∀ x : List Bool, (x ∈ L → ∃ w : Fin (q.eval x.length) → Bool, ∃ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) ∧ 2 * 2 ^ q.eval x.length ≤ 3 * S.card) ∧ (x ∉ L → ∀ w : Fin (q.eval x.length) → Bool, ∀ S : Finset (Fin (q.eval x.length) → Bool), (∀ r ∈ S, (x, List.ofFn w ++ List.ofFn r) ∈ V) → 3 * S.card ≤ 2 ^ q.eval x.length)) → L ∈ PEqualNP.Library.P) → PEqualNP.Library.P ≠ PEqualNP.Library.NP :=
  fun h _ => nexp_ppoly_imp_p_ne_np h

end SP90

theorem X : PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → PEqualNP.Library.P ≠ PEqualNP.Library.NP :=
  SP90.nexp_ppoly_imp_p_ne_np

-- End of nexp-ppoly-p-ne-np/NexpPpolyPneNP.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_ad93b6b6
