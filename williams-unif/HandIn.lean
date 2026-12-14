import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.CircuitLowerBounds

/-
  williams-unif/HandIn.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8c93b36e.
-/

-- ===== PEqualNP.Defs.Classes =====
section

/-!
# Further uniform classes: coNP, EXP, NEXP

On top of `Defs/Base.lean` (machines, time bounds, `DTIME`, `P`, `NP`), in the same namespace.
Nothing here is in the pinned Mathlib.

* `coNP`: the complements of the NP languages.
* `EXP`: the languages decided within `2 ^ (n ^ k) + k` steps for some `k`.
* `NEXP`, by verifiers, as `NP` is: a polynomial-time decidable relation with witnesses of
  length at most `2 ^ (n ^ k) + k` for some `k`. The verifier is polynomial in the length of
  the pair, so exponential in the length of the input.

Every bound `2 ^ p(n)` with `p` a polynomial is below `2 ^ (n ^ k) + k` for some `k`, so the
single family of bounds loses nothing.
-/

namespace PEqualNP.Library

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

/-- The value of a clause: true when some literal of it is true. -/
def Clause.eval (σ : Assignment) (c : Clause) : Bool :=
  c.any (Literal.eval σ)

/-- The value of a CNF formula: true when every clause of it is true. -/
def CNF.eval (σ : Assignment) (φ : CNF) : Bool :=
  φ.all (Clause.eval σ)

/-- A CNF formula is satisfiable when some assignment makes it true. -/
def Satisfiable (φ : CNF) : Prop :=
  ∃ σ : Assignment, CNF.eval σ φ = true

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_1

namespace PEqualNP.Library

end PEqualNP.Library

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

private theorem wm__gh_jkivilin_8c93b36e_1 : True := trivial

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

theorem Instr.elimCases {motive : Instr → Prop} (i : Instr)
    (push : ∀ (k : ℕ) (tbl : List ℕ) (next : ℕ), motive (Instr.push k tbl next))
    (pop : ∀ (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ), motive (Instr.pop k tbl w next))
    (peek : ∀ (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ), motive (Instr.peek k tbl w next))
    (load : ∀ (tbl : List ℕ) (next : ℕ), motive (Instr.load tbl next))
    (branch : ∀ (tbl : List ℕ) (n : ℕ) (m : ℕ), motive (Instr.branch tbl n m))
    (goto : ∀ (tbl : List ℕ), motive (Instr.goto tbl))
    (halt : motive (Instr.halt )) : motive i := by
  rcases i with ⟨k,tbl,next⟩ | ⟨k,tbl,w,next⟩ | ⟨k,tbl,w,next⟩ | ⟨tbl,next⟩ | ⟨tbl,n,m⟩ | tbl | ⟨⟩
  · exact push k tbl next
  · exact pop k tbl w next
  · exact peek k tbl w next
  · exact load tbl next
  · exact branch tbl n m
  · exact goto tbl
  · exact halt

noncomputable abbrev Cfg := Option ℕ × ℕ × List (List ℕ)
noncomputable abbrev Cfg.pc (x : Cfg) : Option ℕ := x.1
noncomputable abbrev Cfg.state (x : Cfg) : ℕ := x.2.1
noncomputable abbrev Cfg.stk (x : Cfg) : List (List ℕ) := x.2.2

@[simp] theorem Cfg.pc_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.pc (p,v,s) = p := rfl

@[simp] theorem Cfg.state_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.state (p,v,s) = v := rfl

@[simp] theorem Cfg.stk_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.stk (p,v,s) = s := rfl

noncomputable def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1

noncomputable def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | (Sum.inl ⟨k, tbl, next⟩) => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩)) =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | (Sum.inr (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩))) => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next⟩)))) => ⟨some next, tbl.getD v 0, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next₁, next₂⟩))))) => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl)))))) => ⟨some (tbl.getD v 0), v, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => ⟨none, v, S⟩

noncomputable def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk

noncomputable abbrev Code := List Instr × ℕ × ℕ × ℕ × ℕ × ℕ
noncomputable abbrev Code.prog (x : Code) : List Instr := x.1
noncomputable abbrev Code.nstk (x : Code) : ℕ := x.2.1
noncomputable abbrev Code.pc₀ (x : Code) : ℕ := x.2.2.1
noncomputable abbrev Code.state₀ (x : Code) : ℕ := x.2.2.2.1
noncomputable abbrev Code.kin (x : Code) : ℕ := x.2.2.2.2.1
noncomputable abbrev Code.kout (x : Code) : ℕ := x.2.2.2.2.2

noncomputable def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩

noncomputable def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)

noncomputable def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out

end Micro
namespace Micro

open Turing

noncomputable def symIn : Bool ⊕ Bool → ℕ
  | Sum.inl false => 0 | Sum.inl true => 1 | Sum.inr false => 2 | Sum.inr true => 3

noncomputable def bitCode (b : Bool) : ℕ := if b then 1 else 0

noncomputable def symOut : ℕ → Bool ⊕ Bool
  | 0 => Sum.inl false | 1 => Sum.inl true | 2 => Sum.inr false | _ => Sum.inr true

theorem symOut_symIn (x : Bool ⊕ Bool) : symOut (symIn x) = x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

theorem symIn_lt (x : Bool ⊕ Bool) : symIn x < 4 := by
  rcases x with (_ | _) | (_ | _) <;> simp [symIn]

theorem bitCode_le (b : Bool) : bitCode b ≤ 1 := by
  cases b <;> simp [bitCode]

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

theorem subs_head (q : TM2.Stmt Γ Λ σ) : ∃ t, subs q = q :: t := by
  cases q <;> (rw [subs]; exact ⟨_, rfl⟩)

noncomputable def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_2
  cases h with
  | cons h1 h3 => cases h3; exact ⟨_, rfl, h1⟩

private theorem wm__gh_jkivilin_8c93b36e_2 : True := trivial

theorem exists_placed (M : Λ → TM2.Stmt Γ Λ σ) (ls : List Λ) (l : Λ) (h : l ∈ ls) :
    ∃ p, Placed ((ls.map fun l => subs (M l)).flatten) p (M l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨((s.map fun l => subs (M l)).flatten).length, (s.map fun l => subs (M l)).flatten,
    (t.map fun l => subs (M l)).flatten, by simp, rfl⟩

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

noncomputable def W : ℕ := 4 + E.nσ * E.L.length + 1

theorem W_pos : 0 < E.W := by unfold W; omega

noncomputable def decS (s : ℕ) : Option (Σ k, Γ k) :=
  if s < 4 then some ⟨E.k₀, E.inSym s⟩
  else match E.L[(s - 4) / E.nσ]? with
    | some (.push k f _) => some ⟨k, f (E.σof ((s - 4) % E.nσ))⟩
    | _ => none

noncomputable def decode (k : K) (s : ℕ) : Option (Γ k) :=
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

noncomputable def arg (k : K) : ℕ → Option (Γ k)
  | 0 => none
  | s + 1 => E.decode k s

theorem top_spec {k : K} {ns : List ℕ} {ys : List (Γ k)}
    (h : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    topIndex ns < E.W ∧ E.arg k (topIndex ns) = ys.head? := by
  cases h with
  | nil => exact ⟨E.W_pos, rfl⟩
  | cons h1 _ => exact ⟨E.decode_lt h1, by simpa [topIndex, arg] using h1⟩

noncomputable def tbl1 (g : ℕ → ℕ) : List ℕ := (List.range E.nσ).map g

noncomputable def tbl2 (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (E.nσ * E.W)).map fun i => g (i / E.W) (i % E.W)

theorem tbl1_get (g : ℕ → ℕ) {a : ℕ} (ha : a < E.nσ) : (E.tbl1 g)[a]?.getD 0 = g a := by
  simp [tbl1, ha]

theorem tbl2_get (g : ℕ → ℕ → ℕ) {a c : ℕ} (ha : a < E.nσ) (hc : c < E.W) :
    (E.tbl2 g)[a * E.W + c]?.getD 0 = g a c := by
  have hlt : a * E.W + c < E.nσ * E.W :=
    calc a * E.W + c < a * E.W + E.W := by omega
      _ = (a + 1) * E.W := (Nat.succ_mul ..).symm
      _ ≤ E.nσ * E.W := Nat.mul_le_mul_right _ ha
  have h1 : (a * E.W + c) / E.W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ E.W_pos, Nat.div_eq_of_lt hc, zero_add]
  have h2 : (a * E.W + c) % E.W = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [tbl2, hlt, h1, h2]

noncomputable def pcOf : Option Λ → ℕ
  | some l => E.start l
  | none => E.L.length

noncomputable def instrOf (p : ℕ) : TM2.Stmt Γ Λ σ → Instr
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

noncomputable def finTbl : List ℕ :=
  E.tbl2 fun _ c => match E.arg E.k₁ c with
    | some y => E.outBit y
    | none => 0

noncomputable def P : List Instr :=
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
  have : E.P[E.L.length + i]? = some I := by
    unfold P
    rw [List.getElem?_append_right (by simp)]
    simpa using h
  simp [step, this]

noncomputable def StkRel (T : List (List ℕ)) (S : ∀ k, List (Γ k)) : Prop :=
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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_3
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

private theorem wm__gh_jkivilin_8c93b36e_3 : True := trivial

noncomputable def Rel (c : TM2.Cfg Γ Λ σ) (X : Cfg) : Prop :=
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
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    all_goals rfl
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

section Compile

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def σEquiv : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin) :=
  @Fintype.equivFin tm.σ tm.σFin

noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin

noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten

theorem flatList_placed (l : tm.Λ) : ∃ p, Placed (flatList tm) p (tm.m l) :=
  exists_placed tm.m _ l (by simp)

noncomputable def envOf : Env tm.K tm.Γ tm.Λ tm.σ :=
  ⟨tm.m,
    @Fintype.card tm.σ tm.σFin,
    @Fintype.card_pos tm.σ tm.σFin ⟨tm.initialState⟩,
    (fun v => (σEquiv tm v).val),
    (fun n => if h : n < @Fintype.card tm.σ tm.σFin then (σEquiv tm).symm ⟨n, h⟩ else tm.initialState),
    (fun v => by simp),
    (fun v => (σEquiv tm v).isLt),
    @Fintype.card tm.K tm.kFin,
    (fun k => (kEquiv tm k).val),
    (fun k => (kEquiv tm k).isLt),
    fun a b h => (kEquiv tm).injective (Fin.ext h),
    flatList tm,
    (fun l => Classical.choose (flatList_placed tm l)),
    (fun l => Classical.choose_spec (flatList_placed tm l)),
    tm.k₀,
    (fun n => eIn.symm (symOut n)),
    tm.k₁,
    (fun y => bitCode (eOut y))⟩

theorem compile :
    ∃ (c : Code) (d : ℕ), ∀ (l : List (Bool ⊕ Bool)) (b : Bool) (n : ℕ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (l.map eIn.invFun))) =
          some (Turing.haltList tm [eOut.invFun b]) →
      c.outputsWithin (l.map symIn) (d * n + d) [bitCode b] := by
  let E := envOf tm eIn eOut
  refine ⟨⟨E.P, E.nK, E.start tm.main, E.num tm.initialState, E.numK tm.k₀, E.numK tm.k₁⟩,
    E.L.length + 3, fun l b n hrun => ?_⟩

  have hin : List.Forall₂ (fun s y => E.decode tm.k₀ s = some y) (l.map symIn)
      (l.map eIn.invFun) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ => ?_
    have := E.decode_in (symIn_lt x)
    change E.decode tm.k₀ (symIn x) = some (eIn.symm (symOut (symIn x))) at this
    rw [symOut_symIn] at this
    exact this
  have hstk : (Turing.initList tm (l.map eIn.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (l.map eIn.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  have hrel : E.Rel (Turing.initList tm (l.map eIn.invFun))
      ⟨some (E.start tm.main), E.num tm.initialState,
        (List.replicate E.nK []).set (E.numK tm.k₀) (l.map symIn)⟩ := by
    refine ⟨rfl, rfl, ?_⟩
    rw [hstk]
    exact Env.StkRel.init tm.k₀ hin
  obtain ⟨t, ht, hpc, hst, hsr⟩ := E.sim_run n _ _ _ hrun hrel

  generalize hX : (step E.P)^[t] _ = X at hpc hst hsr
  obtain ⟨pc, a, T⟩ := X
  simp only [Cfg.pc,Cfg.state,Cfg.stk] at hpc hst hsr
  have hout : (Turing.haltList tm [eOut.invFun b]).stk tm.k₁ = [eOut.invFun b] := by
    simp [Turing.haltList]
  have h2 := hsr.2 tm.k₁
  rw [hout] at h2
  obtain ⟨s, hs, hy⟩ : ∃ s, T.getD (E.numK tm.k₁) [] = [s] ∧
      E.decode tm.k₁ s = some (eOut.invFun b) := by
    exact forall₂_singleton (R := fun s y => E.decode tm.k₁ s = some y) h2
  have hbit : E.outBit (eOut.invFun b) = bitCode b := by exact congrArg bitCode (eOut.right_inv b)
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
    dsimp only [Code.prog,Code.nstk,Code.pc₀,Code.state₀,Code.kin,Code.kout]
    rw [hfin]
    exact ⟨rfl, hT'⟩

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

noncomputable def imp (prem : List ℕ) (concl : ℕ) : Clause :=
  prem.map (fun x => (x, false)) ++ [(concl, true)]

noncomputable def pcCode : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

noncomputable def instrAt (P : List Instr) : ℕ → Instr
  | 0 => .halt
  | q + 1 => P.getD q .halt

noncomputable def nextCode (i : Instr) (v : ℕ) : ℕ :=
  match i with
  | (Sum.inl ⟨_, _, next⟩) => next + 1
  | (Sum.inr (Sum.inl ⟨_, _, _, next⟩)) => next + 1
  | (Sum.inr (Sum.inr (Sum.inl ⟨_, _, _, next⟩))) => next + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, next⟩)))) => next + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next₁, next₂⟩))))) => (if tbl.getD v 0 ≠ 0 then next₁ else next₂) + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl)))))) => tbl.getD v 0 + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => 0

noncomputable def rdStack (i : Instr) : Option ℕ :=
  match i with
  | (Sum.inr (Sum.inl ⟨k, _, _, _⟩)) => some k
  | (Sum.inr (Sum.inr (Sum.inl ⟨k, _, _, _⟩))) => some k
  | _ => none

noncomputable def newState (i : Instr) (v a : ℕ) : ℕ :=
  match i with
  | (Sum.inr (Sum.inl ⟨_, tbl, w, _⟩)) => tbl.getD (v * w + a) 0
  | (Sum.inr (Sum.inr (Sum.inl ⟨_, tbl, w, _⟩))) => tbl.getD (v * w + a) 0
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, _⟩)))) => tbl.getD v 0
  | _ => v

noncomputable abbrev Op := Unit ⊕ (List ℕ) ⊕ Unit

noncomputable abbrev Op.keep  : Op := (Sum.inl ())
noncomputable abbrev Op.push (tbl : List ℕ) : Op := (Sum.inr (Sum.inl tbl))
noncomputable abbrev Op.pop  : Op := (Sum.inr (Sum.inr ()))

theorem Op.elimCases {motive : Op → Prop} (i : Op)
    (keep : motive (Op.keep ))
    (push : ∀ (tbl : List ℕ), motive (Op.push tbl))
    (pop : motive (Op.pop )) : motive i := by
  rcases i with ⟨⟩ | tbl | ⟨⟩
  · exact keep
  · exact push tbl
  · exact pop

@[simp] theorem Op.keep_push (l : List ℕ) : Op.keep ≠ Op.push l := by simp [Op.keep,Op.push]

@[simp] theorem Op.keep_pop : Op.keep ≠ Op.pop := by simp [Op.keep,Op.pop]

@[simp] theorem Op.push_keep (l : List ℕ) : Op.push l ≠ Op.keep := by simp [Op.push,Op.keep]
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_4

@[simp] theorem Op.push_pop (l : List ℕ) : Op.push l ≠ Op.pop := by simp [Op.push,Op.pop]

@[simp] theorem Op.pop_keep : Op.pop ≠ Op.keep := by simp [Op.pop,Op.keep]

@[simp] theorem Op.pop_push (l : List ℕ) : Op.pop ≠ Op.push l := by simp [Op.pop,Op.push]

noncomputable def stackOp (i : Instr) (k : ℕ) : Op :=
  match i with
  | (Sum.inl ⟨k', tbl, _⟩) => if k' = k then .push tbl else .keep
  | (Sum.inr (Sum.inl ⟨k', _, _, _⟩)) => if k' = k then .pop else .keep
  | _ => .keep

private theorem wm__gh_jkivilin_8c93b36e_4 : True := trivial

noncomputable def reads (K B t : ℕ) (o : Option ℕ) : List (List ℕ × ℕ) :=
  match o with
  | none => [([], 0)]
  | some k =>
    if k < K then (List.range (B + 1)).map fun x => ([vC t k 0 x], x)
    else [([], 0)]

noncomputable def pcClauses (B t q : ℕ) (i : Instr) : CNF :=
  (List.range B).map fun v => imp [vP t q, vQ t v] (vP (t + 1) (nextCode i v))

noncomputable def stateClauses (K B t q : ℕ) (i : Instr) : CNF :=
  (List.range B).flatMap fun v =>
    (reads K B t (rdStack i)).map fun r =>
      imp (vP t q :: vQ t v :: r.1) (vQ (t + 1) (newState i v r.2))

noncomputable def cellClauses (H B t q k : ℕ) (op : Op) : CNF :=
  match op with
  | (Sum.inl ()) =>
    (List.range H).flatMap fun j =>
      (List.range (B + 1)).map fun x => imp [vP t q, vC t k j x] (vC (t + 1) k j x)
  | (Sum.inr (Sum.inl tbl)) =>
    ((List.range B).map fun v =>
      imp [vP t q, vQ t v] (vC (t + 1) k 0 (tbl.getD v 0 + 1)))
    ++ ((List.range (H - 1)).flatMap fun j =>
      (List.range (B + 1)).map fun x => imp [vP t q, vC t k j x] (vC (t + 1) k (j + 1) x))
  | (Sum.inr (Sum.inr ())) =>
    ((List.range (H - 1)).flatMap fun j =>
      (List.range (B + 1)).map fun x => imp [vP t q, vC t k (j + 1) x] (vC (t + 1) k j x))
    ++ [imp [vP t q] (vC (t + 1) k (H - 1) 0)]

noncomputable def stepClauses (K H B : ℕ) (P : List Instr) (t : ℕ) : CNF :=
  (List.range (B + 1)).flatMap fun q =>
    pcClauses B t q (instrAt P q) ++ stateClauses K B t q (instrAt P q) ++
      (List.range K).flatMap fun k => cellClauses H B t q k (stackOp (instrAt P q) k)

noncomputable def initClauses (c : Code) (zs : List ℕ) (m H : ℕ) : CNF :=
  [imp [] (vP 0 (c.pc₀ + 1)), imp [] (vQ 0 c.state₀)]
  ++ ((List.range c.nstk).flatMap fun k =>
    if k = c.kin then [] else (List.range H).map fun j => imp [] (vC 0 k j 0))
  ++ (if c.kin < c.nstk then
      ((List.range zs.length).map fun j => imp [] (vC 0 c.kin j (zs.getD j 0 + 1)))
      ++ ((List.range m).map fun j =>
        [(vC 0 c.kin (zs.length + j) 0, true), (vC 0 c.kin (zs.length + j) 3, true),
          (vC 0 c.kin (zs.length + j) 4, true)])
      ++ ((List.range (m - 1)).map fun j =>
        imp [vC 0 c.kin (zs.length + j) 0] (vC 0 c.kin (zs.length + (j + 1)) 0))
      ++ ((List.range H).map fun j => imp [] (vC 0 c.kin (zs.length + m + j) 0))
    else [])

noncomputable def finalClauses (c : Code) (B T : ℕ) : CNF :=
  ((List.range B).map fun p => [(vP T (p + 1), false)])
  ++ (if c.kout < c.nstk then
      [[(vC T c.kout 0 0, false)]]
      ++ ((List.range B).flatMap fun x =>
        if x = 1 then [] else [[(vC T c.kout 0 (x + 1), false)]])
      ++ ((List.range B).map fun x => [(vC T c.kout 1 (x + 1), false)])
    else [[]])

noncomputable def Instr.bd : Instr → ℕ
  | (Sum.inl ⟨_, tbl, next⟩) => tbl.sum + next
  | (Sum.inr (Sum.inl ⟨_, tbl, _, next⟩)) => tbl.sum + next
  | (Sum.inr (Sum.inr (Sum.inl ⟨_, tbl, _, next⟩))) => tbl.sum + next
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next⟩)))) => tbl.sum + next
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, next₁, next₂⟩))))) => next₁ + next₂
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl)))))) => tbl.sum
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => 0

noncomputable def bound (c : Code) : ℕ :=
  c.pc₀ + c.state₀ + (c.prog.map Instr.bd).sum + 4

noncomputable def cellsOf (n m T : ℕ) : ℕ := n + m + T + 2

noncomputable def tableau (c : Code) (zs : List ℕ) (m T : ℕ) : CNF :=
  initClauses c zs m (cellsOf zs.length m T)
  ++ ((List.range T).flatMap fun t =>
    stepClauses c.nstk (cellsOf zs.length m T) (bound c) c.prog t)
  ++ finalClauses c (bound c) T

end Cook
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

namespace Snd

noncomputable def cellVal (st : List ℕ) (j : ℕ) : ℕ :=
  match st[j]? with
  | none => 0
  | some s => s + 1

theorem cellVal_nil (j : ℕ) : cellVal [] j = 0 := by simp [cellVal]

theorem cellVal_cons_zero (a : ℕ) (st : List ℕ) : cellVal (a :: st) 0 = a + 1 := by
  simp [cellVal]

theorem cellVal_cons_succ (a : ℕ) (st : List ℕ) (j : ℕ) :
    cellVal (a :: st) (j + 1) = cellVal st j := by
  simp [cellVal]

theorem cellVal_tail (st : List ℕ) (j : ℕ) : cellVal st.tail j = cellVal st (j + 1) := by
  cases st <;> simp [cellVal]

theorem cellVal_of_le {st : List ℕ} {j : ℕ} (h : st.length ≤ j) : cellVal st j = 0 := by
  simp [cellVal, List.getElem?_eq_none h]

theorem cellVal_zero (st : List ℕ) : cellVal st 0 = topIndex st := by
  cases st <;> simp [cellVal, topIndex]

theorem cellVal_le {st : List ℕ} {B : ℕ} (h : ∀ s ∈ st, s < B) (j : ℕ) : cellVal st j ≤ B := by
  rcases hj : st[j]? with _ | s
  · simp [cellVal, hj]
  · simp only [cellVal, hj]
    exact Nat.succ_le_of_lt (h s (List.mem_of_getElem? hj))

theorem cellVal_append_left {zs r : List ℕ} {j : ℕ} (h : j < zs.length) :
    cellVal (zs ++ r) j = zs.getD j 0 + 1 := by
  simp [cellVal, List.getElem?_append_left h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]

theorem cellVal_append_right (zs r : List ℕ) (j : ℕ) :
    cellVal (zs ++ r) (zs.length + j) = cellVal r j := by
  simp [cellVal, List.getElem?_append_right]

theorem getD_le_sum (tbl : List ℕ) (v : ℕ) : tbl.getD v 0 ≤ tbl.sum := by
  induction tbl generalizing v with
  | nil => simp
  | cons a r ih =>
    cases v with
    | zero => simp
    | succ v =>
      simp only [List.getD_cons_succ, List.sum_cons]
      exact (ih v).trans (Nat.le_add_left _ _)

theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b r ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simp only [List.sum_cons]
      exact (ih h).trans (Nat.le_add_left _ _)

theorem eval_all {σ : Assignment} {φ : CNF} (h : CNF.eval σ φ = true) {cl : Clause}
    (hc : cl ∈ φ) : Clause.eval σ cl = true := by
  unfold CNF.eval at h
  exact List.all_eq_true.1 h cl hc

theorem imp_true {σ : Assignment} {prem : List ℕ} {concl : ℕ}
    (h : Clause.eval σ (imp prem concl) = true) (hp : ∀ x ∈ prem, σ x = true) :
    σ concl = true := by
  unfold Clause.eval imp at h
  rcases List.any_eq_true.1 h with ⟨l, hl, he⟩
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    have := hp x hx
    simp [Literal.eval, this] at he
  · rw [List.mem_singleton] at hl
    subst hl
    simpa [Literal.eval] using he

theorem imp0 {σ : Assignment} {a : ℕ} (h : Clause.eval σ (imp [] a) = true) : σ a = true :=
  imp_true h (by simp)

theorem imp1 {σ : Assignment} {x a : ℕ} (h : Clause.eval σ (imp [x] a) = true)
    (hx : σ x = true) : σ a = true :=
  imp_true h (by simpa using hx)

theorem imp2 {σ : Assignment} {x y a : ℕ} (h : Clause.eval σ (imp [x, y] a) = true)
    (hx : σ x = true) (hy : σ y = true) : σ a = true :=
  imp_true h (by simp [hx, hy])

theorem unit_false {σ : Assignment} {x : ℕ} (h : Clause.eval σ [(x, false)] = true) :
    σ x = false := by
  simpa [Clause.eval, Literal.eval] using h

theorem step_eq (P : List Instr) (cfg : Cfg) :
    step P cfg = exec (instrAt P (pcCode cfg.pc)) cfg.state cfg.stk := by
  rcases cfg with ⟨pc, v, S⟩
  cases pc with
  | none => rfl
  | some n =>
    simp only [step, pcCode, instrAt, List.getD_eq_getElem?_getD]
    cases P[n]? <;> rfl

theorem exec_pc (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    pcCode (exec i v S).pc = nextCode i v := by
  cases i using Instr.elimCases <;> rfl

theorem exec_state (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    (exec i v S).state =
      newState i v (match rdStack i with
        | none => 0
        | some k => topIndex (S.getD k [])) := by
  cases i using Instr.elimCases <;> rfl

theorem exec_len (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    (exec i v S).stk.length = S.length := by
  cases i using Instr.elimCases <;> simp [exec]

theorem exec_stk (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ) (hk : k < S.length) :
    (exec i v S).stk.getD k [] =
      match stackOp i k with
      | (Sum.inl ()) => S.getD k []
      | (Sum.inr (Sum.inl tbl)) => tbl.getD v 0 :: S.getD k []
      | (Sum.inr (Sum.inr ())) => (S.getD k []).tail := by
  cases i using Instr.elimCases with
  | push k' tbl nx =>
    by_cases h : k' = k
    · subst h
      simp [exec, stackOp, List.getD_eq_getElem?_getD, hk]
    · simp [exec, stackOp, List.getD_eq_getElem?_getD, h, List.getElem?_set_ne h]
  | pop k' tbl w nx =>
    by_cases h : k' = k
    · subst h
      simp [exec, stackOp, List.getD_eq_getElem?_getD, hk]
    · simp [exec, stackOp, List.getD_eq_getElem?_getD, h, List.getElem?_set_ne h]
  | _ => rfl

theorem stackOp_push_bd {i : Instr} {k : ℕ} {tbl : List ℕ} (h : stackOp i k = .push tbl) :
    tbl.sum ≤ Instr.bd i := by
  cases i using Instr.elimCases with
  | push k' tbl' nx =>
    simp only [stackOp] at h
    split_ifs at h
    cases h
    simp [Instr.bd]
  | pop k' tbl' w nx =>
    simp only [stackOp] at h
    split_ifs at h; cases h
  | _ => cases h

theorem nextCode_le {i : Instr} {B : ℕ} (h : Instr.bd i < B) (v : ℕ) : nextCode i v ≤ B := by
  cases i using Instr.elimCases with
  | branch tbl a b =>
    simp only [nextCode, Instr.bd] at *
    split_ifs <;> omega
  | goto tbl =>
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_5
    simp only [nextCode, Instr.bd] at *
    have := getD_le_sum tbl v
    omega
  | halt => exact Nat.zero_le _
  | _ =>
    simp only [nextCode, Instr.bd] at *
    omega

private theorem wm__gh_jkivilin_8c93b36e_5 : True := trivial

theorem exec_state_lt {i : Instr} {B v : ℕ} (h : Instr.bd i < B) (hv : v < B)
    (S : List (List ℕ)) : (exec i v S).state < B := by
  cases i using Instr.elimCases with
  | pop k tbl w nx =>
    simp only [exec, Instr.bd,Cfg.state_mk] at *
    have := getD_le_sum tbl (v * w + topIndex (S.getD k []))
    omega
  | peek k tbl w nx =>
    simp only [exec, Instr.bd,Cfg.state_mk] at *
    have := getD_le_sum tbl (v * w + topIndex (S.getD k []))
    omega
  | load tbl nx =>
    simp only [exec, Instr.bd,Cfg.state_mk] at *
    have := getD_le_sum tbl v
    omega
  | _ => exact hv

theorem instrAt_bd {P : List Instr} {B : ℕ} (hP : ∀ i ∈ P, Instr.bd i < B) (hB : 0 < B)
    (q : ℕ) : Instr.bd (instrAt P q) < B := by
  cases q with
  | zero => exact hB
  | succ n =>
    simp only [instrAt, List.getD_eq_getElem?_getD]
    rcases hn : P[n]? with _ | i
    · exact hB
    · exact hP i (List.mem_of_getElem? hn)

theorem mem_step {K H B t q : ℕ} {P : List Instr} {cl : Clause} (hq : q ≤ B)
    (h : cl ∈ pcClauses B t q (instrAt P q) ∨ cl ∈ stateClauses K B t q (instrAt P q) ∨
      ∃ k < K, cl ∈ cellClauses H B t q k (stackOp (instrAt P q) k)) :
    cl ∈ stepClauses K H B P t := by
  simp only [stepClauses, List.mem_flatMap, List.mem_range, List.mem_append]
  refine ⟨q, Nat.lt_succ_of_le hq, ?_⟩
  rcases h with h | h | ⟨k, hk, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨k, hk, h⟩

theorem keep_cl {σ : Assignment} {H B t q k : ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k .keep, Clause.eval σ cl = true) {j x : ℕ}
    (hj : j < H) (hx : x ≤ B) (hp : σ (vP t q) = true) (hc : σ (vC t k j x) = true) :
    σ (vC (t + 1) k j x) = true :=
  imp2 (hcl _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_map.2 ⟨x, List.mem_range.2 (Nat.lt_succ_of_le hx), rfl⟩⟩)) hp hc

theorem push_cl_top {σ : Assignment} {H B t q k : ℕ} {tbl : List ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k (.push tbl), Clause.eval σ cl = true) {v : ℕ}
    (hv : v < B) (hp : σ (vP t q) = true) (hq : σ (vQ t v) = true) :
    σ (vC (t + 1) k 0 (tbl.getD v 0 + 1)) = true :=
  imp2 (hcl _ (List.mem_append_left _ (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩))) hp hq

theorem push_cl_shift {σ : Assignment} {H B t q k : ℕ} {tbl : List ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k (.push tbl), Clause.eval σ cl = true) {j x : ℕ}
    (hj : j < H - 1) (hx : x ≤ B) (hp : σ (vP t q) = true) (hc : σ (vC t k j x) = true) :
    σ (vC (t + 1) k (j + 1) x) = true :=
  imp2 (hcl _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_map.2 ⟨x, List.mem_range.2 (Nat.lt_succ_of_le hx), rfl⟩⟩))) hp hc

theorem pop_cl_shift {σ : Assignment} {H B t q k : ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k .pop, Clause.eval σ cl = true) {j x : ℕ}
    (hj : j < H - 1) (hx : x ≤ B) (hp : σ (vP t q) = true)
    (hc : σ (vC t k (j + 1) x) = true) : σ (vC (t + 1) k j x) = true :=
  imp2 (hcl _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_map.2 ⟨x, List.mem_range.2 (Nat.lt_succ_of_le hx), rfl⟩⟩))) hp hc

theorem pop_cl_last {σ : Assignment} {H B t q k : ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k .pop, Clause.eval σ cl = true)
    (hp : σ (vP t q) = true) : σ (vC (t + 1) k (H - 1) 0) = true :=
  imp1 (hcl _ (List.mem_append_right _ (List.mem_singleton.2 rfl))) hp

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

theorem reads_ok {σ : Assignment} {K H B t : ℕ} {S : List (List ℕ)} (hlen : S.length = K)
    (hcell : ∀ k < K, ∀ j < H, σ (vC t k j (cellVal (S.getD k []) j)) = true) (hH : 0 < H)
    (hsym : ∀ k < K, ∀ s ∈ S.getD k [], s < B) (o : Option ℕ) :
    ∃ r ∈ reads K B t o, (∀ x ∈ r.1, σ x = true) ∧
      r.2 = (match o with
        | none => 0
        | some k => topIndex (S.getD k [])) := by
  cases o with
  | none => exact ⟨([], 0), by simp [reads], by simp, rfl⟩
  | some k =>
    by_cases hk : k < K
    · refine ⟨([vC t k 0 (cellVal (S.getD k []) 0)], cellVal (S.getD k []) 0), ?_, ?_,
        cellVal_zero _⟩
      · simp only [reads, hk, ↓reduceIte]
        exact List.mem_map.2 ⟨_, List.mem_range.2
          (Nat.lt_succ_of_le (cellVal_le (hsym k hk) 0)), rfl⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        exact hcell k hk 0 hH
    · refine ⟨([], 0), by simp [reads, hk], by simp, ?_⟩
      have : S.getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      show 0 = topIndex (S.getD k [])
      rw [this]
      rfl

theorem step_inv {σ : Assignment} {K H B h t : ℕ} {P : List Instr} {cfg : Cfg}
    (hI : Inv σ K H B h t cfg) (hH : h < H) (hP : ∀ i ∈ P, Instr.bd i < B)
    (hc : ∀ cl ∈ stepClauses K H B P t, Clause.eval σ cl = true) :
    Inv σ K H B (h + 1) (t + 1) (step P cfg) := by
  obtain ⟨hpc, hst, hcell, hlen, hpcB, hstB, hsymB, hht⟩ := hI
  rw [step_eq]
  have hbd : Instr.bd (instrAt P (pcCode cfg.pc)) < B :=
    instrAt_bd hP (Nat.lt_of_le_of_lt (Nat.zero_le _) hstB) _
  have hcl : ∀ k < K, ∀ cl ∈ cellClauses H B t (pcCode cfg.pc) k
      (stackOp (instrAt P (pcCode cfg.pc)) k), Clause.eval σ cl = true :=
    fun k hk cl hm => hc cl (mem_step hpcB (Or.inr (Or.inr ⟨k, hk, hm⟩)))
  have hstk := fun k (hk : k < K) =>
    exec_stk (instrAt P (pcCode cfg.pc)) cfg.state cfg.stk k (hlen ▸ hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exec_pc]
    exact imp2 (hc _ (mem_step hpcB (Or.inl
      (List.mem_map.2 ⟨cfg.state, List.mem_range.2 hstB, rfl⟩)))) hpc hst
  · rw [exec_state]
    obtain ⟨r, hr, hprem, hr2⟩ := reads_ok (σ := σ) (B := B) (t := t) hlen hcell
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hH) hsymB (rdStack (instrAt P (pcCode cfg.pc)))
    rw [← hr2]
    refine imp_true (hc _ (mem_step hpcB (Or.inr (Or.inl
      (List.mem_flatMap.2 ⟨cfg.state, List.mem_range.2 hstB,
        List.mem_map.2 ⟨r, hr, rfl⟩⟩))))) ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hpc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hst
    · exact hprem x hx
  · intro k hk j hj
    have hs := hstk k hk
    have hcl' := hcl k hk
    cases hop : stackOp (instrAt P (pcCode cfg.pc)) k using Op.elimCases with
    | keep =>
      rw [hop] at hs hcl'
      simp only at hs
      rw [hs]
      exact keep_cl hcl' hj (cellVal_le (hsymB k hk) j) hpc (hcell k hk j hj)
    | push tbl =>
      rw [hop] at hs hcl'
      simp only at hs
      rw [hs]
      cases j with
      | zero =>
        rw [cellVal_cons_zero]
        exact push_cl_top hcl' hstB hpc hst
      | succ j =>
        rw [cellVal_cons_succ]
        exact push_cl_shift hcl' (by omega) (cellVal_le (hsymB k hk) j) hpc
          (hcell k hk j (by omega))
    | pop =>
      rw [hop] at hs hcl'
      simp only at hs
      rw [hs, cellVal_tail]
      by_cases hj' : j < H - 1
      · exact pop_cl_shift hcl' hj' (cellVal_le (hsymB k hk) (j + 1)) hpc
          (hcell k hk (j + 1) (by omega))
      · have h0 : cellVal (cfg.stk.getD k []) (j + 1) = 0 :=
          cellVal_of_le (by have := hht k hk; omega)
        have hjH : j = H - 1 := by omega
        rw [h0, hjH]
        exact pop_cl_last hcl' hpc
  · exact (exec_len _ _ _).trans hlen
  · rw [exec_pc]
    exact nextCode_le hbd _
  · exact exec_state_lt hbd hstB _
  · intro k hk s hs'
    have hs := hstk k hk
    cases hop : stackOp (instrAt P (pcCode cfg.pc)) k using Op.elimCases with
    | keep =>
      rw [hop] at hs
      simp only at hs
      rw [hs] at hs'
      exact hsymB k hk s hs'
    | push tbl =>
      rw [hop] at hs
      simp only at hs
      rw [hs] at hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · have h1 := getD_le_sum tbl cfg.state
        have h2 := stackOp_push_bd hop
        omega
      · exact hsymB k hk s hs'
    | pop =>
      rw [hop] at hs
      simp only at hs
      rw [hs] at hs'
      exact hsymB k hk s (List.mem_of_mem_tail hs')
  · intro k hk
    have hs := hstk k hk
    have hl := hht k hk
    cases hop : stackOp (instrAt P (pcCode cfg.pc)) k using Op.elimCases with
    | keep =>
      rw [hop] at hs
      simp only at hs
      rw [hs]
      omega
    | push tbl =>
      rw [hop] at hs
      simp only at hs
      rw [hs, List.length_cons]
      omega
    | pop =>
      rw [hop] at hs
      simp only at hs
      rw [hs, List.length_tail]
      omega

theorem wit_exists (f : ℕ → ℕ → Bool) (m : ℕ)
    (h1 : ∀ j < m, f j 0 = true ∨ f j 3 = true ∨ f j 4 = true)
    (h2 : ∀ j, j + 1 < m → f j 0 = true → f (j + 1) 0 = true) :
    ∃ w : List Bool, w.length ≤ m ∧
      ∀ j < m, f j (cellVal (w.map (fun b => cond b 3 2)) j) = true := by
  induction m generalizing f with
  | zero => exact ⟨[], Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    by_cases h0 : f 0 0 = true
    · refine ⟨[], Nat.zero_le _, fun j hj => ?_⟩
      simp only [List.map_nil, cellVal_nil]
      induction j with
      | zero => exact h0
      | succ j ihj => exact h2 j hj (ihj (by omega))
    · obtain ⟨w, hw, hwj⟩ := ih (fun j => f (j + 1)) (fun j hj => h1 (j + 1) (by omega))
        (fun j hj => h2 (j + 1) (by omega))
      rcases h1 0 (Nat.succ_pos _) with h | h | h
      · exact absurd h h0
      · refine ⟨false :: w, by simpa using hw, fun j hj => ?_⟩
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_6
        cases j with
        | zero => simpa [cellVal_cons_zero] using h
        | succ j => simpa [cellVal_cons_succ] using hwj j (by omega)
      · refine ⟨true :: w, by simpa using hw, fun j hj => ?_⟩
        cases j with
        | zero => simpa [cellVal_cons_zero] using h
        | succ j => simpa [cellVal_cons_succ] using hwj j (by omega)

private theorem wm__gh_jkivilin_8c93b36e_6 : True := trivial

theorem wit {σ : Assignment} (c : Code) (zs : List ℕ) (m H : ℕ)
    (hinit : ∀ cl ∈ initClauses c zs m H, Clause.eval σ cl = true) :
    ∃ w : List Bool, w.length ≤ m ∧ (c.kin < c.nstk → ∀ j < m,
      σ (vC 0 c.kin (zs.length + j) (cellVal (w.map (fun b => cond b 3 2)) j)) = true) := by
  by_cases hk : c.kin < c.nstk
  · unfold initClauses at hinit
    simp only [hk, ↓reduceIte] at hinit
    have h1 : ∀ j < m, σ (vC 0 c.kin (zs.length + j) 0) = true ∨
        σ (vC 0 c.kin (zs.length + j) 3) = true ∨ σ (vC 0 c.kin (zs.length + j) 4) = true := by
      intro j hj
      have := hinit _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))))
      simpa [Clause.eval, Literal.eval] using this
    have h2 : ∀ j, j + 1 < m → σ (vC 0 c.kin (zs.length + j) 0) = true →
        σ (vC 0 c.kin (zs.length + (j + 1)) 0) = true := by
      intro j hj h0
      exact imp1 (hinit _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩))))) h0
    obtain ⟨w, hw, hj⟩ := wit_exists (fun j x => σ (vC 0 c.kin (zs.length + j) x)) m h1 h2
    exact ⟨w, hw, fun _ => hj⟩
  · exact ⟨[], Nat.zero_le _, fun h => absurd h hk⟩

theorem init_stk_kin (c : Code) (inp : List ℕ) (hk : c.kin < c.nstk) :
    (c.init inp).stk.getD c.kin [] = inp := by
  simp [Code.init, List.getD_eq_getElem?_getD, hk]

theorem init_stk_ne (c : Code) (inp : List ℕ) {k : ℕ} (hne : k ≠ c.kin) :
    (c.init inp).stk.getD k [] = [] := by
  simp only [Code.init]
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), List.getElem?_replicate]
  split_ifs <;> rfl

theorem init_inv {σ : Assignment} (c : Code) (zs : List ℕ) (m H : ℕ) (w : List Bool)
    (hz : ∀ z ∈ zs, z < 4) (hw : w.length ≤ m)
    (hinit : ∀ cl ∈ initClauses c zs m H, Clause.eval σ cl = true)
    (hwit : c.kin < c.nstk → ∀ j < m,
      σ (vC 0 c.kin (zs.length + j) (cellVal (w.map (fun b => cond b 3 2)) j)) = true) :
    Inv σ c.nstk H (bound c) (zs.length + m) 0
      (c.init (zs ++ w.map (fun b => cond b 3 2))) := by
  unfold initClauses at hinit
  have hB : 4 ≤ bound c := by unfold bound; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact imp0 (hinit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons.2 (Or.inl rfl)))))
  · exact imp0 (hinit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))))
  · intro k hk j hj
    by_cases hkin : k = c.kin
    · subst hkin
      simp only [hk, ↓reduceIte] at hinit
      rw [init_stk_kin c _ hk]
      rcases Nat.lt_or_ge j zs.length with h1 | h1
      · rw [cellVal_append_left h1]
        exact imp0 (hinit _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.2 ⟨j, List.mem_range.2 h1, rfl⟩))))))
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [cellVal_append_right]
        rcases Nat.lt_or_ge j' m with h2 | h2
        · exact hwit hk j' h2
        · obtain ⟨j'', rfl⟩ := Nat.exists_eq_add_of_le h2
          rw [cellVal_of_le (by rw [List.length_map]; omega)]
          have := imp0 (hinit _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.2 ⟨j'', List.mem_range.2 (by omega), rfl⟩))))
          rwa [Nat.add_assoc] at this
    · rw [init_stk_ne c _ hkin, cellVal_nil]
      exact imp0 (hinit _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by
          simp only [hkin, ↓reduceIte]
          exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩))))
  · simp [Code.init]
  · show c.pc₀ + 1 ≤ bound c
    unfold bound
    omega
  · show c.state₀ < bound c
    unfold bound
    omega
  · intro k hk s hs
    by_cases hkin : k = c.kin
    · subst hkin
      rw [init_stk_kin c _ hk] at hs
      rcases List.mem_append.1 hs with hs | hs
      · exact Nat.lt_of_lt_of_le (hz s hs) hB
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
        cases b <;> simp <;> omega
    · rw [init_stk_ne c _ hkin] at hs
      simp at hs
  · intro k hk
    by_cases hkin : k = c.kin
    · subst hkin
      rw [init_stk_kin c _ hk, List.length_append, List.length_map]
      omega
    · rw [init_stk_ne c _ hkin]
      exact Nat.zero_le _

theorem prog_bd (c : Code) : ∀ i ∈ c.prog, Instr.bd i < bound c := by
  intro i hi
  have := le_sum_of_mem (List.mem_map_of_mem (f := Instr.bd) hi)
  unfold bound
  omega

theorem final_out {σ : Assignment} {c : Code} {H B h T : ℕ} {cfg : Cfg}
    (hI : Inv σ c.nstk H B h T cfg) (hH : 2 ≤ H)
    (hf : ∀ cl ∈ finalClauses c B T, Clause.eval σ cl = true) :
    cfg.pc = none ∧ cfg.stk.getD c.kout [] = [1] := by
  unfold finalClauses at hf
  constructor
  · rcases hpc : cfg.pc with _ | n
    · rfl
    · have h1 := hI.pc
      have h2 := hI.pcB
      rw [hpc] at h1 h2
      have h3 := unit_false (hf _ (List.mem_append_left _
        (List.mem_map.2 ⟨n, List.mem_range.2 h2, rfl⟩)))
      rw [show pcCode (some n) = n + 1 from rfl, h3] at h1
      cases h1
  · by_cases hk : c.kout < c.nstk
    · simp only [hk, ↓reduceIte] at hf
      have h0 := hI.cell c.kout hk 0 (by omega)
      have h1 := hI.cell c.kout hk 1 (by omega)
      have hsym := hI.symB c.kout hk
      have hA : σ (vC T c.kout 0 0) = false :=
        unit_false (hf _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_singleton.2 rfl)))))
      have hBx : ∀ x < B, x ≠ 1 → σ (vC T c.kout 0 (x + 1)) = false := fun x hx hne =>
        unit_false (hf _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, by
            simp only [hne, ↓reduceIte]
            exact List.mem_singleton.2 rfl⟩)))))
      have hCx : ∀ x < B, σ (vC T c.kout 1 (x + 1)) = false := fun x hx =>
        unit_false (hf _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩))))
      rcases hO : cfg.stk.getD c.kout [] with _ | ⟨a, r⟩
      · rw [hO, cellVal_nil, hA] at h0
        cases h0
      · rw [hO] at h0 h1 hsym
        rw [cellVal_cons_zero] at h0
        have ha : a = 1 := by
          by_contra hne
          rw [hBx a (hsym a (by simp)) hne] at h0
          cases h0
        subst ha
        rcases r with _ | ⟨b, r'⟩
        · rfl
        · rw [cellVal_cons_succ, cellVal_cons_zero, hCx b (hsym b (by simp))] at h1
          cases h1
    · have := hf [] (List.mem_append_right _ (by
        simp only [hk, ↓reduceIte]
        exact List.mem_singleton.2 rfl))
      simp [Clause.eval] at this

end Snd

theorem accepts_of_sat (c : Code) (zs : List ℕ) (m T : ℕ) (hz : ∀ z ∈ zs, z < 4)
    (h : PEqualNP.Search.Satisfiable (tableau c zs m T)) :
    ∃ w : List Bool, w.length ≤ m ∧
      c.outputsWithin (zs ++ w.map (fun b => cond b 3 2)) T [1] := by
  obtain ⟨σ, hσ⟩ := h
  have hall : ∀ cl ∈ tableau c zs m T, Clause.eval σ cl = true :=
    fun cl hcl => Snd.eval_all hσ hcl
  have hinit : ∀ cl ∈ initClauses c zs m (cellsOf zs.length m T), Clause.eval σ cl = true :=
    fun cl hcl => hall cl (List.mem_append_left _ (List.mem_append_left _ hcl))
  have hstep : ∀ t < T, ∀ cl ∈ stepClauses c.nstk (cellsOf zs.length m T) (bound c) c.prog t,
      Clause.eval σ cl = true :=
    fun t ht cl hcl => hall cl (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hcl⟩)))
  have hfin : ∀ cl ∈ finalClauses c (bound c) T, Clause.eval σ cl = true :=
    fun cl hcl => hall cl (List.mem_append_right _ hcl)
  obtain ⟨w, hw, hwit⟩ := Snd.wit c zs m (cellsOf zs.length m T) hinit
  refine ⟨w, hw, ?_⟩
  have hrun : ∀ t ≤ T, Snd.Inv σ c.nstk (cellsOf zs.length m T) (bound c)
      (zs.length + m + t) t (c.run (zs ++ w.map (fun b => cond b 3 2)) t) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Snd.init_inv c zs m _ w hz hw hinit hwit
    | succ t ih =>
      intro ht
      have hlt : zs.length + m + t < cellsOf zs.length m T := by
        show zs.length + m + t < zs.length + m + T + 2
        omega
      have := Snd.step_inv (ih (by omega)) hlt (Snd.prog_bd c) (hstep t (by omega))
      rw [Code.run, Function.iterate_succ_apply']
      exact this
  exact Snd.final_out (hrun T (Nat.le_refl _))
    (by show 2 ≤ zs.length + m + T + 2; omega) hfin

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
      have e1 : 2 ^ (a + 1) * (2 * u + 1) = 2 * (2 ^ a * (2 * u + 1)) := by rw [pow_succ',Nat.mul_assoc]
      have e2 : 2 ^ (b + 1) * (2 * v + 1) = 2 * (2 ^ b * (2 * v + 1)) := by rw [pow_succ',Nat.mul_assoc]
      rw [e1, e2] at h
      have h' := ih b u v (Nat.eq_of_mul_eq_mul_left (by decide) h)
      exact ⟨by rw [h'.1], h'.2⟩

theorem uvar_inj : ∀ l l' : List ℕ, uvar l = uvar l' → l = l'
  | [], [], _ => rfl
  | [], b :: s, h => by
    exfalso
    have hpos : 0 < 2 ^ b * (2 * uvar s + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    simp only [uvar] at h
    exact absurd h hpos.ne
  | a :: r, [], h => by
    exfalso
    have hpos : 0 < 2 ^ a * (2 * uvar r + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    simp only [uvar] at h
    exact absurd h hpos.ne'
  | a :: r, b :: s, h => by
    simp only [uvar] at h
    obtain ⟨h1, h2⟩ := pow_odd_inj a b _ _ h
    rw [h1, uvar_inj r s h2]
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_7

private theorem wm__gh_jkivilin_8c93b36e_7 : True := trivial

noncomputable def cellOf (st : List ℕ) (j : ℕ) : ℕ := ((st[j]?).map (· + 1)).getD 0

theorem cellOf_zero (st : List ℕ) : cellOf st 0 = topIndex st := by
  cases st <;> simp [cellOf, topIndex]

theorem cellOf_cons_zero (a : ℕ) (st : List ℕ) : cellOf (a :: st) 0 = a + 1 := by
  simp [cellOf]

theorem cellOf_cons_succ (a : ℕ) (st : List ℕ) (j : ℕ) :
    cellOf (a :: st) (j + 1) = cellOf st j := by
  simp [cellOf]

theorem cellOf_tail (st : List ℕ) (j : ℕ) : cellOf st.tail j = cellOf st (j + 1) := by
  cases st <;> simp [cellOf]

theorem cellOf_eq_zero_iff (st : List ℕ) (j : ℕ) : cellOf st j = 0 ↔ st.length ≤ j := by
  by_cases hj : j < st.length
  · simp [cellOf, List.getElem?_eq_getElem hj]
    omega
  · have hj' : st.length ≤ j := by omega
    simp [cellOf, hj']

theorem cellOf_append_left (zs ws : List ℕ) (j : ℕ) (hj : j < zs.length) :
    cellOf (zs ++ ws) j = zs.getD j 0 + 1 := by
  simp [cellOf, List.getElem?_append_left hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]

theorem cellOf_append_right (zs ws : List ℕ) (j : ℕ) :
    cellOf (zs ++ ws) (zs.length + j) = cellOf ws j := by
  simp [cellOf, List.getElem?_append_right]

theorem cellOf_witness (w : List Bool) (j : ℕ) :
    cellOf (w.map fun b => cond b 3 2) j = 0 ∨ cellOf (w.map fun b => cond b 3 2) j = 3 ∨
      cellOf (w.map fun b => cond b 3 2) j = 4 := by
  unfold cellOf
  rw [List.getElem?_map]
  cases w[j]? with
  | none => simp
  | some b => cases b <;> simp

theorem getD_of_le (S : List (List ℕ)) (k : ℕ) (h : S.length ≤ k) : S.getD k [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_set (S : List (List ℕ)) (k k' : ℕ) (x : List ℕ) :
    (S.set k x).getD k' [] = if k = k' ∧ k < S.length then x else S.getD k' [] := by
  by_cases hk : k = k'
  · subst hk
    by_cases hl : k < S.length
    · simp [List.getD_eq_getElem?_getD, hl]
    · have hl' : S.length ≤ k := by omega
      rw [ite_eq_right (fun e => (hl e.2).elim), List.set_eq_of_length_le hl']
  · rw [ite_eq_right (fun e => (hk e.1).elim)]
    simp [List.getD_eq_getElem?_getD, hk]

theorem getD_replicate (n k : ℕ) : (List.replicate n ([] : List ℕ)).getD k [] = [] := by
  by_cases hk : k < n
  · simp [List.getD_eq_getElem?_getD, hk]
  · exact getD_of_le _ _ (by simp; omega)

theorem step_eq (P : List Instr) (cfg : Cfg) :
    step P cfg = exec (instrAt P (pcCode cfg.pc)) cfg.state cfg.stk := by
  obtain ⟨pc, v, S⟩ := cfg
  cases pc with
  | none => simp [step, pcCode, instrAt, exec]
  | some n =>
    simp only [step, pcCode, instrAt, List.getD_eq_getElem?_getD]
    cases P[n]? with
    | none => simp [exec]
    | some i => simp

theorem run_zero (c : Code) (input : List ℕ) : c.run input 0 = c.init input := rfl

theorem run_succ (c : Code) (input : List ℕ) (t : ℕ) :
    c.run input (t + 1) = exec (instrAt c.prog (pcCode (c.run input t).pc))
      (c.run input t).state (c.run input t).stk := by
  rw [← step_eq]
  exact Function.iterate_succ_apply' _ _ _

theorem pcCode_exec (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    pcCode (exec i v S).pc = nextCode i v := by
  cases i using Instr.elimCases <;> rfl

theorem state_exec (i : Instr) (v : ℕ) (S : List (List ℕ)) (a : ℕ)
    (h : ∀ k, rdStack i = some k → a = topIndex (S.getD k [])) :
    (exec i v S).state = newState i v a := by
  cases i using Instr.elimCases <;> simp_all [exec, newState, rdStack]

theorem exec_len (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    (exec i v S).stk.length = S.length := by
  cases i using Instr.elimCases <;> simp [exec]

theorem stk_exec_keep (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ)
    (h : stackOp i k = .keep) : (exec i v S).stk.getD k [] = S.getD k [] := by
  cases i using Instr.elimCases with
  | push k' tbl next =>
    have hk : k' ≠ k := by
      intro e
      simp [stackOp, e] at h
    simp [exec, hk]
  | pop k' tbl w next =>
    have hk : k' ≠ k := by
      intro e
      simp [stackOp, e] at h
    simp [exec, hk]
  | _ => rfl

theorem stk_exec_push (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ) (tbl : List ℕ)
    (hk : k < S.length) (h : stackOp i k = .push tbl) :
    (exec i v S).stk.getD k [] = tbl.getD v 0 :: S.getD k [] := by
  cases i using Instr.elimCases with
  | push k' tbl' next =>
    by_cases e : k' = k
    · subst e
      simp only [stackOp, ite_true, Op.push, Sum.inr.injEq,Sum.inl.injEq] at h
      subst h
      simp [exec, hk]
    · simp [stackOp, e] at h
  | pop k' tbl' w next =>
    by_cases e : k' = k <;> simp [stackOp, e] at h
  | _ => simp [stackOp] at h

theorem stk_exec_pop (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ)
    (hk : k < S.length) (h : stackOp i k = .pop) :
    (exec i v S).stk.getD k [] = (S.getD k []).tail := by
  cases i using Instr.elimCases with
  | push k' tbl' next =>
    by_cases e : k' = k <;> simp [stackOp, e] at h
  | pop k' tbl' w next =>
    by_cases e : k' = k
    · subst e
      simp [exec, hk]
    · simp [stackOp, e] at h
  | _ => simp [stackOp] at h

theorem exec_height (i : Instr) (v : ℕ) (S : List (List ℕ)) (n : ℕ)
    (h : ∀ k, (S.getD k []).length ≤ n) (k : ℕ) :
    ((exec i v S).stk.getD k []).length ≤ n + 1 := by
  have hk := h k
  cases i using Instr.elimCases with
  | push k' tbl next =>
    have hk' := h k'
    simp only [exec]
    rw [getD_set]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega
  | pop k' tbl w next =>
    have hk' := h k'
    simp only [exec]
    rw [getD_set]
    split_ifs <;> (try simp only [List.length_tail]) <;> omega
  | _ => exact Nat.le_succ_of_le hk

theorem len_run (c : Code) (input : List ℕ) (t : ℕ) : (c.run input t).stk.length = c.nstk := by
  induction t with
  | zero => simp [run_zero, Code.init]
  | succ t ih => rw [run_succ, exec_len, ih]

theorem stk_init (c : Code) (input : List ℕ) (k : ℕ) :
    (c.run input 0).stk.getD k [] = if c.kin = k ∧ c.kin < c.nstk then input else [] := by
  rw [run_zero]
  simp only [Code.init]
  rw [getD_set, getD_replicate, List.length_replicate]

theorem height (c : Code) (input : List ℕ) (t k : ℕ) :
    ((c.run input t).stk.getD k []).length ≤ input.length + t := by
  induction t generalizing k with
  | zero =>
    rw [stk_init]
    split_ifs <;> simp
  | succ t ih =>
    rw [run_succ]
    exact exec_height _ _ _ _ ih k

noncomputable def Holds (c : Code) (input : List ℕ) (x : ℕ) : Prop :=
  ∃ t, x = vP t (pcCode (c.run input t).pc) ∨ x = vQ t (c.run input t).state ∨
    ∃ k j, x = vC t k j (cellOf ((c.run input t).stk.getD k []) j)

noncomputable def asg (c : Code) (input : List ℕ) : Assignment :=
  fun x => @decide (Holds c input x) (Classical.propDecidable _)

theorem asg_iff (c : Code) (input : List ℕ) (x : ℕ) : asg c input x = true ↔ Holds c input x := by
  unfold asg
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem asg_vP (c : Code) (input : List ℕ) (t q : ℕ) :
    asg c input (vP t q) = true ↔ q = pcCode (c.run input t).pc := by
  rw [asg_iff]
  constructor
  · rintro ⟨t', h | h | ⟨k, j, h⟩⟩
    · simp only [vP] at h
      have h' := uvar_inj _ _ h
      simp only [List.cons.injEq, and_true, true_and] at h'
      obtain ⟨h1, rfl⟩ := h'
      exact h1
    · simp only [vP, vQ] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vP, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
  · rintro rfl
    exact ⟨t, Or.inl rfl⟩

theorem asg_vQ (c : Code) (input : List ℕ) (t v : ℕ) :
    asg c input (vQ t v) = true ↔ v = (c.run input t).state := by
  rw [asg_iff]
  constructor
  · rintro ⟨t', h | h | ⟨k, j, h⟩⟩
    · simp only [vP, vQ] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vQ] at h
      have h' := uvar_inj _ _ h
      simp only [List.cons.injEq, and_true, true_and] at h'
      obtain ⟨h1, rfl⟩ := h'
      exact h1
    · simp only [vQ, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
  · rintro rfl
    exact ⟨t, Or.inr (Or.inl rfl)⟩

theorem asg_vC (c : Code) (input : List ℕ) (t k j x : ℕ) :
    asg c input (vC t k j x) = true ↔ x = cellOf ((c.run input t).stk.getD k []) j := by
  rw [asg_iff]
  constructor
  · rintro ⟨t', h | h | ⟨k', j', h⟩⟩
    · simp only [vP, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vQ, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vC] at h
      have h' := uvar_inj _ _ h
      simp only [List.cons.injEq, and_true, true_and] at h'
      obtain ⟨rfl, h1, rfl, rfl⟩ := h'
      exact h1
  · rintro rfl
    exact ⟨t, Or.inr (Or.inr ⟨k, j, rfl⟩)⟩

theorem eval_imp (σ : Assignment) (prem : List ℕ) (concl : ℕ)
    (h : (∀ x ∈ prem, σ x = true) → σ concl = true) : Clause.eval σ (imp prem concl) = true := by
  unfold Clause.eval imp
  rw [List.any_append, Bool.or_eq_true]
  by_cases hp : ∀ x ∈ prem, σ x = true
  · right
    simp [Literal.eval, h hp]
  · left
    push Not at hp
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_8
    obtain ⟨x, hx, hx'⟩ := hp
    rw [List.any_eq_true]
    refine ⟨(x, false), List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    simpa [Literal.eval] using hx'

private theorem wm__gh_jkivilin_8c93b36e_8 : True := trivial

theorem eval_neg (σ : Assignment) (x : ℕ) (h : ¬ σ x = true) :
    Clause.eval σ [(x, false)] = true := by
  simpa [Clause.eval, Literal.eval] using h

theorem eval_pos (σ : Assignment) (cl : Clause) (x : ℕ) (hx : (x, true) ∈ cl)
    (h : σ x = true) : Clause.eval σ cl = true := by
  unfold Clause.eval
  rw [List.any_eq_true]
  exact ⟨(x, true), hx, by simp [Literal.eval, h]⟩

theorem reads_ok (c : Code) (input : List ℕ) (t B : ℕ) (o : Option ℕ) (r : List ℕ × ℕ)
    (hr : r ∈ reads c.nstk B t o) (h3 : ∀ x ∈ r.1, asg c input x = true) (k : ℕ)
    (hk : o = some k) : r.2 = topIndex ((c.run input t).stk.getD k []) := by
  subst hk
  simp only [reads] at hr
  split_ifs at hr with hlt
  · simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨x, -, rfl⟩ := hr
    have h := (asg_vC c input t k 0 x).1 (h3 _ (by simp))
    rw [cellOf_zero] at h
    exact h
  · rw [List.mem_singleton] at hr
    subst hr
    rw [getD_of_le _ _ (by rw [len_run]; omega)]
    rfl

theorem step_ok (c : Code) (input : List ℕ) (t H B : ℕ) (hH : input.length + t ≤ H) :
    ∀ cl ∈ stepClauses c.nstk H B c.prog t, Clause.eval (asg c input) cl = true := by
  intro cl hcl
  simp only [stepClauses, List.mem_flatMap, List.mem_append, List.mem_range] at hcl
  obtain ⟨q, -, (hcl | hcl) | ⟨k, hk, hcl⟩⟩ := hcl
  · simp only [pcClauses, List.mem_map, List.mem_range] at hcl
    obtain ⟨v, -, rfl⟩ := hcl
    apply eval_imp
    intro hp
    have h1 := (asg_vP c input t q).1 (hp _ (by simp))
    have h2 := (asg_vQ c input t v).1 (hp _ (by simp))
    rw [asg_vP, run_succ, pcCode_exec, ← h1, ← h2]
  · simp only [stateClauses, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
    obtain ⟨v, -, r, hr, rfl⟩ := hcl
    apply eval_imp
    intro hp
    have h1 := (asg_vP c input t q).1 (hp _ (by simp))
    have h2 := (asg_vQ c input t v).1 (hp _ (by simp))
    have h3 : ∀ x ∈ r.1, asg c input x = true := fun x hx => hp x (by simp [hx])
    rw [asg_vQ, run_succ, ← h1, ← h2]
    symm
    apply state_exec
    intro k hk
    exact reads_ok c input t B _ r hr h3 k hk
  · have hkS : k < (c.run input t).stk.length := by rw [len_run]; exact hk
    cases hop : stackOp (instrAt c.prog q) k using Op.elimCases with
    | keep =>
      rw [hop] at hcl
      simp only [cellClauses, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
      obtain ⟨j, -, x, -, rfl⟩ := hcl
      apply eval_imp
      intro hp
      have h1 := (asg_vP c input t q).1 (hp _ (by simp))
      have h2 := (asg_vC c input t k j x).1 (hp _ (by simp))
      rw [asg_vC, run_succ, ← h1, stk_exec_keep _ _ _ _ hop]
      exact h2
    | push tbl =>
      rw [hop] at hcl
      simp only [cellClauses, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range] at hcl
      rcases hcl with ⟨v, -, rfl⟩ | ⟨j, -, x, -, rfl⟩
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        have h2 := (asg_vQ c input t v).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, ← h2, stk_exec_push _ _ _ _ _ hkS hop, cellOf_cons_zero]
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        have h2 := (asg_vC c input t k j x).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, stk_exec_push _ _ _ _ _ hkS hop, cellOf_cons_succ]
        exact h2
    | pop =>
      rw [hop] at hcl
      simp only [cellClauses, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_singleton] at hcl
      rcases hcl with ⟨j, -, x, -, rfl⟩ | rfl
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        have h2 := (asg_vC c input t k (j + 1) x).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, stk_exec_pop _ _ _ _ hkS hop, cellOf_tail]
        exact h2
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, stk_exec_pop _ _ _ _ hkS hop, eq_comm, cellOf_eq_zero_iff,
          List.length_tail]
        have hh := height c input t k
        omega

theorem init_ok (c : Code) (zs : List ℕ) (w : List Bool) (m H : ℕ) (hw : w.length ≤ m) :
    ∀ cl ∈ initClauses c zs m H,
      Clause.eval (asg c (zs ++ w.map fun b => cond b 3 2)) cl = true := by
  intro cl hcl
  simp only [initClauses, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hcl
  rcases hcl with ((rfl | rfl) | ⟨k, hk, hcl⟩) | hcl
  · apply eval_imp
    intro _
    rw [asg_vP]
    rfl
  · apply eval_imp
    intro _
    rw [asg_vQ]
    rfl
  · split_ifs at hcl with hkin
    · simp at hcl
    · simp only [List.mem_map, List.mem_range] at hcl
      obtain ⟨j, -, rfl⟩ := hcl
      apply eval_imp
      intro _
      rw [asg_vC, stk_init, ite_eq_right (fun e => hkin e.1.symm)]
      simp [cellOf]
  · split_ifs at hcl with hkin
    · have hin : (c.run (zs ++ w.map fun b => cond b 3 2) 0).stk.getD c.kin [] =
          zs ++ w.map fun b => cond b 3 2 := by
        rw [stk_init, ite_eq_left ⟨rfl, hkin⟩]
      simp only [List.mem_append, List.mem_map, List.mem_range] at hcl
      rcases hcl with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · apply eval_imp
        intro _
        rw [asg_vC, hin, cellOf_append_left _ _ _ hj]
      · have hcell := cellOf_append_right zs (w.map fun b => cond b 3 2) j
        rcases cellOf_witness w j with h0 | h0 | h0
        · refine eval_pos _ _ (vC 0 c.kin (zs.length + j) 0) (by simp) ?_
          rw [asg_vC, hin, hcell, h0]
        · refine eval_pos _ _ (vC 0 c.kin (zs.length + j) 3) (by simp) ?_
          rw [asg_vC, hin, hcell, h0]
        · refine eval_pos _ _ (vC 0 c.kin (zs.length + j) 4) (by simp) ?_
          rw [asg_vC, hin, hcell, h0]
      · apply eval_imp
        intro hp
        have h1 := (asg_vC c _ 0 c.kin (zs.length + j) 0).1 (hp _ (by simp))
        rw [hin, eq_comm, cellOf_eq_zero_iff] at h1
        rw [asg_vC, hin, eq_comm, cellOf_eq_zero_iff]
        omega
      · apply eval_imp
        intro _
        rw [asg_vC, hin, eq_comm, cellOf_eq_zero_iff]
        simp only [List.length_append, List.length_map]
        omega
    · simp at hcl

theorem final_ok (c : Code) (input : List ℕ) (B T : ℕ) (h : c.outputsWithin input T [1]) :
    ∀ cl ∈ finalClauses c B T, Clause.eval (asg c input) cl = true := by
  obtain ⟨hpc, hout⟩ := h
  intro cl hcl
  simp only [finalClauses, List.mem_append, List.mem_map, List.mem_range] at hcl
  rcases hcl with ⟨p, -, rfl⟩ | hcl
  · apply eval_neg
    rw [asg_vP, hpc]
    simp [pcCode]
  · split_ifs at hcl with hk
    · simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map,
        List.mem_range] at hcl
      rcases hcl with (rfl | ⟨x, -, hx⟩) | ⟨x, -, rfl⟩
      · apply eval_neg
        rw [asg_vC, hout]
        simp [cellOf]
      · split_ifs at hx with hx1
        · simp at hx
        · rw [List.mem_singleton] at hx
          subst hx
          apply eval_neg
          rw [asg_vC, hout]
          simp [cellOf, hx1]
      · apply eval_neg
        rw [asg_vC, hout]
        simp [cellOf]
    · exfalso
      rw [getD_of_le _ _ (by rw [len_run]; omega)] at hout
      simp at hout

end Cpl

end Cook

namespace Cook

open Micro Search Library

theorem map_symIn_encodePair (x w : List Bool) :
    (encodePair (x, w)).map symIn =
      x.map (fun b => cond b 1 0) ++ w.map (fun b => cond b 3 2) := by
  simp only [encodePair, List.map_append, List.map_map]
  congr 1 <;> (apply List.map_congr_left; intro b _; cases b <;> rfl)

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

-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_9
private theorem wm__gh_jkivilin_8c93b36e_9 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_10

private theorem wm__gh_jkivilin_8c93b36e_10 : True := trivial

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
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]

theorem loopA (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (u : List (M2.Γ M2.k₀)) :
    ∀ (l : List (M1.Γ M1.k₁)) (t : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length + 1]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st l t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] ((l.map φ).reverse ++ t) u⟩ := by
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_11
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

private theorem wm__gh_jkivilin_8c93b36e_11 : True := trivial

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

noncomputable def trI : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (true,Ordering.lt))

variable (M)
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_12

private theorem wm__gh_jkivilin_8c93b36e_12 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_13
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]

private theorem wm__gh_jkivilin_8c93b36e_13 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_14
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega

private theorem wm__gh_jkivilin_8c93b36e_14 : True := trivial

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
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.gt u := by
  funext k; cases k <;> simp [trSt]

noncomputable abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)

theorem trWrite_stepAux (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁) (hd : ∀ _ : Γ₁, d ≠ none)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s : TrS Γ₀ Q) (l : List Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.stepAux (trWrite o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList ++ u)) := by
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_15
  cases ho : o s with
  | none => cases d <;> simp [trWrite, TM2.stepAux, ho]
  | some y =>
    cases d with
    | none => exact absurd rfl (hd y)
    | some dd => simp [trWrite, TM2.stepAux, ho, trSt, trSt_set_out]

variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
  (d : Option Γ₁)

private theorem wm__gh_jkivilin_8c93b36e_15 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_16
    m := firstProg M e₀ e₁ }

variable {M}

private theorem wm__gh_jkivilin_8c93b36e_16 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_17
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (true,true))), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]

private theorem wm__gh_jkivilin_8c93b36e_17 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_18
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

private theorem wm__gh_jkivilin_8c93b36e_18 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_19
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

private theorem wm__gh_jkivilin_8c93b36e_19 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_20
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

private theorem wm__gh_jkivilin_8c93b36e_20 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_21
    (hb : WordTime (fun x => List.replicate (b x) true)) :
    WordTime (fun x => List.replicate (a x*b x) true) := by
  simpa only [Words.mulU,List.length_replicate] using Words.cpt_mulU2 ha hb

private theorem wm__gh_jkivilin_8c93b36e_21 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_22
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

private theorem wm__gh_jkivilin_8c93b36e_22 : True := trivial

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

theorem vLit {v : α → ℕ} {p : α → Bool} (hv : V e v) (hp : B e p) :
    W e (fun x => litBits (v x,p x)) := wPair hv hp
theorem litV {l : α → Literal} (hl : W e (fun x => litBits (l x))) :
    V e (fun x => (l x).1) := wEq (wFst hl) (fun _ => congrArg Prod.fst (unpairB_pairB _ _))
theorem litB {l : α → Literal} (hl : W e (fun x => litBits (l x))) :
    B e (fun x => (l x).2) := wEq (wSnd hl) (fun _ => congrArg Prod.snd (unpairB_pairB _ _))
theorem bits_pow_mul (a m : ℕ) (hm : m ≠ 0) :
    (2 ^ a * m).bits = List.replicate a false ++ m.bits := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by rw [pow_succ',Nat.mul_assoc]
    rw [e, Nat.bit0_bits _ (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hm), ih]
    rfl

theorem bits_uvar (l : List ℕ) :
    (uvar l).bits = l.flatMap fun a => List.replicate a false ++ [true] := by
  induction l with
  | nil => simp [uvar]
  | cons a r ih =>
    simp only [uvar]
    rw [bits_pow_mul _ _ (by omega), Nat.bit1_bits, ih]
    simp

theorem vCons {a : α → ℕ} {l : α → List ℕ} (ha : N e a)
    (hl : V e (fun x => uvar (l x))) : V e (fun x => uvar (a x :: l x)) := by
  apply wEq (wApp (wRepeat ha false) (wApp (wK [true]) hl))
  intro x; dsimp only; simp [bits_uvar]
theorem varC_vP {t q : α → ℕ} (ht : N e t) (hq : N e q) :
    V e (fun x => vP (t x) (q x)) :=
  vCons (nK 0) (vCons hq (vCons ht (l := fun _ => []) (wK [])))
theorem varC_vQ {t q : α → ℕ} (ht : N e t) (hq : N e q) :
    V e (fun x => vQ (t x) (q x)) :=
  vCons (nK 1) (vCons hq (vCons ht (l := fun _ => []) (wK [])))
theorem varC_vC {t k j a : α → ℕ} (ht : N e t) (hk : N e k) (hj : N e j) (ha : N e a) :
    V e (fun x => vC (t x) (k x) (j x) (a x)) :=
  vCons (nK 2) (vCons hk (vCons ha (vCons hj (vCons ht (l := fun _ => []) (wK [])))))
theorem clC_imp_nil {v : α → ℕ} (h : V e v) : Cl e (fun x => imp [] (v x)) :=
  lCons (vLit h (bK true)) (wK [])
theorem clC_imp_cons {a v : α → ℕ} {p : α → List ℕ} (ha : V e a)
    (hp : Cl e (fun x => imp (p x) (v x))) : Cl e (fun x => imp (a x :: p x) (v x)) :=
  lCons (vLit ha (bK false)) hp
theorem cnfC_cons {c : α → Clause} {f : α → CNF} (hc : Cl e c) (hf : Cnf e f) :
    Cnf e (fun x => c x :: f x) := lCons hc hf
theorem cnfC_nil : Cnf e (fun _ => []) := wK []
theorem cnfC_append {f g : α → CNF} (hf : Cnf e f) (hg : Cnf e g) :
    Cnf e (fun x => f x ++ g x) := lApp hf hg
theorem cnfC_flatMap_const (l : List β) {f : β → α → CNF} (h : ∀ a, Cnf e (f a)) :
    Cnf e (fun x => l.flatMap (fun a => f a x)) := by
  induction l with
  | nil => exact cnfC_nil
  | cons a l ih => exact cnfC_append (h a) ih
theorem cnfC_map_const (l : List β) {c : β → α → Clause} (h : ∀ a, Cl e (c a)) :
    Cnf e (fun x => l.map (fun a => c a x)) := by
  induction l with
  | nil => exact cnfC_nil
  | cons a l ih => exact cnfC_cons (h a) ih
theorem cnfC_flatMap_range {n : α → ℕ} (hn : N e n) {φ : ℕ → α → CNF}
    (hf : Cnf (extended e) (fun y => φ y.1 y.2)) :
    Cnf e (fun x => (List.range (n x)).flatMap (fun i => φ i x)) := lJoinRange hn hf
theorem natC_succ {n : α → ℕ} (h : N e n) : N e (fun x => n x+1) := nAdd h (nK 1)
theorem natC_pred {n : α → ℕ} (h : N e n) : N e (fun x => n x-1) := nSub h (nK 1)
theorem natC_snd {n : α → ℕ} (h : N e n) : N (extended e) (fun y => n y.2) := wLift h
theorem pcC (B q : ℕ) (i : Instr) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun s => pcClauses B (t s) q i) := by
  refine cnfC_map_const (List.range B)
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_23
    (c := fun v s => imp [vP (t s) q, vQ (t s) v] (vP (t s + 1) (nextCode i v))) (fun v => ?_)
  exact clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons (varC_vQ ht (nK v))
    (clC_imp_nil (varC_vP (natC_succ ht) (nK _))))

private theorem wm__gh_jkivilin_8c93b36e_23 : True := trivial

theorem readsC (K B q v : ℕ) (o : Option ℕ) (g : ℕ → ℕ) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun s => (reads K B (t s) o).map fun r =>
      imp (vP (t s) q :: vQ (t s) v :: r.1) (vQ (t s + 1) (g r.2))) := by
  have hnone : Cnf e (fun s => [imp [vP (t s) q, vQ (t s) v] (vQ (t s + 1) (g 0))]) :=
    cnfC_cons (clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
      (varC_vQ ht (nK v)) (clC_imp_nil (varC_vQ (natC_succ ht) (nK _)))))
      cnfC_nil
  cases o with
  | none => exact hnone
  | some k =>
    by_cases hk : k < K
    · have h : Cnf e (fun s => (List.range (B + 1)).map fun x =>
          imp [vP (t s) q, vQ (t s) v, vC (t s) k 0 x] (vQ (t s + 1) (g x))) :=
        cnfC_map_const _ (fun x => clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
          (varC_vQ ht (nK v)) (clC_imp_cons
            (varC_vC ht (nK k) (nK 0) (nK x))
            (clC_imp_nil (varC_vQ (natC_succ ht) (nK _))))))
      refine wEq h (fun s => ?_)
      dsimp only
      simp only [reads, hk, ↓reduceIte, List.map_map]
      rfl
    · refine wEq hnone (fun s => ?_)
      simp [reads, hk]

theorem stateC (K B q : ℕ) (i : Instr) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun s => stateClauses K B (t s) q i) :=
  cnfC_flatMap_const (List.range B) (fun v => readsC K B q v (rdStack i) (newState i v) ht)

theorem rowC (B q k : ℕ) {t j j' : α → ℕ} (ht : N e t) (hj : N e j)
    (hj' : N e j') :
    Cnf e (fun s => (List.range (B + 1)).map fun x =>
      imp [vP (t s) q, vC (t s) k (j s) x] (vC (t s + 1) k (j' s) x)) :=
  cnfC_map_const _ (fun x => clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
    (varC_vC ht (nK k) hj (nK x))
    (clC_imp_nil (varC_vC (natC_succ ht) (nK k) hj' (nK x)))))

theorem cellC (B q k : ℕ) (op : Op) {H t : α → ℕ} (hH : N e H) (ht : N e t) :
    Cnf e (fun s => cellClauses (H s) B (t s) q k op) := by
  cases op using Op.elimCases with
  | keep =>
    exact cnfC_flatMap_range hH
      (φ := fun j s => (List.range (B + 1)).map fun x =>
        imp [vP (t s) q, vC (t s) k j x] (vC (t s + 1) k j x))
      (rowC B q k (natC_snd ht) wIndex wIndex)
  | push tbl =>
    refine cnfC_append ?_ ?_
    · exact cnfC_map_const (List.range B)
        (c := fun v s => imp [vP (t s) q, vQ (t s) v] (vC (t s + 1) k 0 (tbl.getD v 0 + 1)))
        (fun v => clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
          (varC_vQ ht (nK v)) (clC_imp_nil
            (varC_vC (natC_succ ht) (nK k) (nK 0) (nK _)))))
    · exact cnfC_flatMap_range (natC_pred hH)
        (φ := fun j s => (List.range (B + 1)).map fun x =>
          imp [vP (t s) q, vC (t s) k j x] (vC (t s + 1) k (j + 1) x))
        (rowC B q k (natC_snd ht) wIndex (natC_succ wIndex))
  | pop =>
    refine cnfC_append ?_ ?_
    · exact cnfC_flatMap_range (natC_pred hH)
        (φ := fun j s => (List.range (B + 1)).map fun x =>
          imp [vP (t s) q, vC (t s) k (j + 1) x] (vC (t s + 1) k j x))
        (rowC B q k (natC_snd ht) (natC_succ wIndex) wIndex)
    · exact cnfC_cons (clC_imp_cons (varC_vP ht (nK q)) (clC_imp_nil
        (varC_vC (natC_succ ht) (nK k) (natC_pred hH) (nK 0)))) cnfC_nil

theorem stepC (K B : ℕ) (P : List Instr) {H t : α → ℕ} (hH : N e H) (ht : N e t) :
    Cnf e (fun s => stepClauses K (H s) B P (t s)) :=
  cnfC_flatMap_const (List.range (B + 1)) (fun q =>
    cnfC_append (cnfC_append (pcC B q (instrAt P q) ht) (stateC K B q (instrAt P q) ht))
      (cnfC_flatMap_const (List.range K)
        (fun k => cellC B q k (stackOp (instrAt P q) k) hH ht)))

end Words

namespace Words

open Table Cook Micro Search

variable {α : Type} {e : α → Word}

theorem cmRange {n : α → ℕ} {c : ℕ → α → Clause} (hn : N e n)
    (hc : Cl (extended e) (fun y => c y.1 y.2)) :
    Cnf e (fun x => (List.range (n x)).map (fun i => c i x)) := lRange hn hc

theorem initC (c : Code) {zs : α → List ℕ} {m H : α → ℕ}
    (hz : L e un zs) (hm : N e m) (hH : N e H) :
    Cnf e (fun x => initClauses c (zs x) (m x) (H x)) := by
  unfold initClauses
  apply cnfC_append
  · apply cnfC_append (wK _)
    apply cnfC_flatMap_const
    intro k
    by_cases hk : k = c.kin
    · simp only [hk,↓reduceIte]; exact cnfC_nil
    · simp only [hk,↓reduceIte]
      exact cmRange (c := fun j _ => imp [] (vC 0 k j 0)) hH
        (clC_imp_nil (varC_vC (nK 0) (nK k) wIndex (nK 0)))
  · by_cases hk : c.kin < c.nstk
    · simp only [hk,↓reduceIte]
      have hlen := lLen hz
      have hZ : L (extended e) un (fun y => zs y.2) := wLift hz
      have hlen' := natC_snd hlen
      apply cnfC_append
      · apply cnfC_append
        · apply cnfC_append
          · apply cmRange (c := fun j x => imp [] (vC 0 c.kin j ((zs x).getD j 0 + 1))) hlen
            exact clC_imp_nil (varC_vC (nK 0) (nK _) wIndex (natC_succ (lGet hZ wIndex 0)))
          · apply cmRange (c := fun j x => [(vC 0 c.kin ((zs x).length+j) 0,true),
                (vC 0 c.kin ((zs x).length+j) 3,true),(vC 0 c.kin ((zs x).length+j) 4,true)]) hm
            have h (v : ℕ) := vLit (varC_vC (nK 0) (nK c.kin) (nAdd hlen' wIndex) (nK v)) (bK true)
            exact lCons (h 0) (lCons (h 3) (lCons (h 4) (wK [])))
        · apply cmRange (c := fun j x => imp [vC 0 c.kin ((zs x).length+j) 0]
              (vC 0 c.kin ((zs x).length+(j+1)) 0)) (natC_pred hm)
          exact clC_imp_cons (varC_vC (nK 0) (nK _) (nAdd hlen' wIndex) (nK 0))
            (clC_imp_nil (varC_vC (nK 0) (nK _) (nAdd hlen' (natC_succ wIndex)) (nK 0)))
      · apply cmRange (c := fun j x => imp [] (vC 0 c.kin ((zs x).length+m x+j) 0)) hH
        exact clC_imp_nil (varC_vC (nK 0) (nK _) (nAdd (nAdd hlen' (natC_snd hm)) wIndex) (nK 0))
    · simp only [hk,↓reduceIte]; exact cnfC_nil

theorem finalC (c : Code) (b : ℕ) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun x => finalClauses c b (t x)) := by
  unfold finalClauses
  apply cnfC_append
  · exact cnfC_map_const _ (fun p => lCons (vLit (varC_vP ht (nK (p+1))) (bK false)) (wK []))
  · by_cases hk : c.kout < c.nstk
    · simp only [hk,↓reduceIte]
      have h (j v : ℕ) : Cl e (fun x => [(vC (t x) c.kout j v,false)]) := lCons (vLit (varC_vC ht (nK c.kout) (nK j) (nK v)) (bK false)) (wK [])
      apply cnfC_append
      · apply cnfC_append (cnfC_cons (h 0 0) cnfC_nil)
        apply cnfC_flatMap_const
        intro i
        by_cases hi : i = 1
        · simp only [hi,↓reduceIte]; exact cnfC_nil
        · simp only [hi,↓reduceIte]; exact cnfC_cons (h 0 (i+1)) cnfC_nil
      · exact cnfC_map_const _ (fun i => h 1 (i+1))
    · simp only [hk,↓reduceIte]; exact wK _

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

-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_24
/-- The initial configuration on an input, a list of symbol numbers. -/
def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩

/-- The configuration after `t` steps. -/
def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)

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

private theorem wm__gh_jkivilin_8c93b36e_24 : True := trivial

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

theorem encLL_append (S T : List (List ℕ)) : encLL (S ++ T) = encLL S ++ encLL T := by
  simp [encLL]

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_25
  | nil => simp [takeL, takeLA]
  | cons a l ih =>
    rw [takeL] at ih ⊢
    rw [encNs_cons, encN_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [takeLA_un, ih]

private theorem wm__gh_jkivilin_8c93b36e_25 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_26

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
  rw [fetch, un_succ, List.tail_cons, un_length]
  exact fetch_spec P n

private theorem wm__gh_jkivilin_8c93b36e_26 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_27
  unfold skOut skSel
  rw [e3]
  repeat' apply sel_length
  all_goals simp only [List.length_cons, List.length_nil, List.length_append] at *; omega

/-- The measure: a multiple of the length of the program part. -/
def smeasure (y : List Bool) : ℕ := 5 * (unpairB y).1.length + 7

private theorem wm__gh_jkivilin_8c93b36e_27 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_28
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

private theorem wm__gh_jkivilin_8c93b36e_28 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_29
private theorem wm__gh_jkivilin_8c93b36e_29 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_30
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

private theorem wm__gh_jkivilin_8c93b36e_30 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_31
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

private theorem wm__gh_jkivilin_8c93b36e_31 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_32
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b, s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]

private theorem wm__gh_jkivilin_8c93b36e_32 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_33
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

private theorem wm__gh_jkivilin_8c93b36e_33 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_34
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]

private theorem wm__gh_jkivilin_8c93b36e_34 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_35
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

private theorem wm__gh_jkivilin_8c93b36e_35 : True := trivial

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

/-- First symbol written at a step of the trace. -/
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q

/-- Second symbol written at a step of the trace. -/
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_36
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

private theorem wm__gh_jkivilin_8c93b36e_36 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_37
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

private theorem wm__gh_jkivilin_8c93b36e_37 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_38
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

private theorem wm__gh_jkivilin_8c93b36e_38 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_39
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

private theorem wm__gh_jkivilin_8c93b36e_39 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_40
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

private theorem wm__gh_jkivilin_8c93b36e_40 : True := trivial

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

/-! ### Small tools -/

private theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_41
  exact h

private theorem wm__gh_jkivilin_8c93b36e_41 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_42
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

private theorem wm__gh_jkivilin_8c93b36e_42 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_43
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

private theorem wm__gh_jkivilin_8c93b36e_43 : True := trivial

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
    fstRun drD (fun _ => none) (some b) l = dropLA b l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih => cases a <;> cases b <;> simp [fstRun, drD, dropLA, ih, drD_none]

/-- Dropping the first inner list. -/
theorem cpt_dropL :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropL :=
  fst_polyTime _ _ _ drD (fun _ => none) (some false) (fun s => (drD_some false s).symm)

private def hlD : Option Bool → Bool → Option Bool × Option Bool
  | none, _ => (none, none)
  | some _, true => (some true, some true)
  | some true, false => (some false, some false)
  | some false, false => (none, some false)

private theorem hlD_none (l : List Bool) : fstRun hlD (fun _ => none) none l = [] := by
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_44
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, hlD, ih]

private theorem wm__gh_jkivilin_8c93b36e_44 : True := trivial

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

/-! ### Transducers with two outputs per step -/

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_45
  have h5 := cpt_tail1 h4
  have h6 := cpt_tail1 h5
  exact cpt_sel hpc hpc (cpt_sel ho (cpt_const []) (cpt_sel h1 hn1 (cpt_sel h2 hn1
    (cpt_sel h3 hn1 (cpt_sel h4 hn1 (cpt_sel h5 (cpt_sel hv hn2 hn1)
      (cpt_sel h6 (cpt_cons1 true hv) (cpt_const []))))))))

private theorem wm__gh_jkivilin_8c93b36e_45 : True := trivial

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

end

-- ===== the proof =====

-- ===== TOOL.lean =====
/-!
# Side project 88: circuit toolkit (from side project 84)

Folds that append one value per step (`snoc_*`), depths (`dep`, `dep_le`: a potential that grows
along the gates bounds the depths), wire values (`wiresV`), and lists of equal blocks.
-/

namespace SP88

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

section wiresv

open PEqualNP.CircuitLowerBounds

/-- The house value of a gate on the wire values so far. -/
def gateV (op : GateOp) (ins : List ℕ) (W : List Bool) : Bool :=
  op.eval (ins.map fun i => W.getD i false)

def wiresV (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun W g => W ++ [gateV g.op g.inputs W]) W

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
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_46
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

private theorem wm__gh_jkivilin_8c93b36e_46 : True := trivial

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

end wiresv

end SP88

-- ===== HELP.lean =====
/-!
# Side project 88: small arithmetic helpers
-/

namespace SP88

theorem dec_div' (a b n : ℕ) (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

end SP88

-- ===== CIRC.lean =====
/-!
# Side project 88: copies of a circuit, and a normal form

* `copy_wires`: a gate list with its wires renamed, evaluated over a base list of wire values.
* `nCirc`: a circuit of bounded output depth is made into one whose gates only read earlier
  wires, with a list of depths that can be checked gate by gate (`nCirc_spec`).
-/

namespace SP88

open PEqualNP.CircuitLowerBounds

theorem ifp {β : Type} (c : Prop) [Decidable c] (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {β : Type} (c : Prop) [Decidable c] (a b : β) (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-- A gate with its wires renamed. -/
def mapG (ρ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩

theorem wiresV_snoc (gs : List Gate) (g : Gate) (W : List Bool) :
    wiresV (gs ++ [g]) W = wiresV gs W ++ [gateV g.op g.inputs (wiresV gs W)] := by
  rw [wiresV_append]
  rfl

theorem wiresV_getD_lt (gs : List Gate) (W : List Bool) (v : ℕ) (h : v < W.length) :
    (wiresV gs W).getD v false = W.getD v false :=
  snoc_prefix (fun (g : Gate) (W : List Bool) => gateV g.op g.inputs W) false gs W v h

theorem gateV_congr (op : GateOp) (ins : List ℕ) (W W' : List Bool)
    (h : ∀ u ∈ ins, W.getD u false = W'.getD u false) : gateV op ins W = gateV op ins W' := by
  unfold gateV
  congr 1
  exact List.map_congr_left h

/-- The renamed copy computes the wires of the original. -/
theorem copy_wires (ρ : ℕ → ℕ) (x W : List Bool)
    (hin : ∀ r, r < x.length → ρ r < W.length ∧ W.getD (ρ r) false = x.getD r false)
    (hg : ∀ k, ρ (x.length + k) = W.length + k) :
    ∀ bs : List Gate, (∀ k (hk : k < bs.length), ∀ u ∈ bs[k].inputs, u < x.length + k) →
      wiresV (bs.map (mapG ρ)) W = W ++ (wiresV bs x).drop x.length := by
  intro bs
  induction bs using List.reverseRec with
  | nil =>
    intro _
    simp [wiresV]
  | append_singleton bs g ih =>
    intro hr
    have hr' : ∀ k (hk : k < bs.length), ∀ u ∈ bs[k].inputs, u < x.length + k :=
      fun k hk u hu => hr k (by rw [List.length_append]; omega) u (by
        rw [List.getElem_append_left hk]
        exact hu)
    have hrg : ∀ u ∈ g.inputs, u < x.length + bs.length := fun u hu =>
      hr bs.length (by simp) u (by simpa using hu)
    have hlen : (wiresV bs x).length = x.length + bs.length := wiresV_length bs x
    rw [List.map_append, List.map_singleton, wiresV_snoc, wiresV_snoc, ih hr',
      List.drop_append_of_le_length (by omega), List.append_assoc]
    refine congrArg (fun z => W ++ (List.drop x.length (wiresV bs x) ++ [z])) ?_
    show gateV g.op (g.inputs.map ρ) (W ++ (wiresV bs x).drop x.length)
      = gateV g.op g.inputs (wiresV bs x)
    unfold gateV
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    show (W ++ (wiresV bs x).drop x.length).getD (ρ u) false = (wiresV bs x).getD u false
    by_cases h : u < x.length
    · obtain ⟨h1, h2⟩ := hin u h
      rw [List.getD_append _ _ _ _ h1, h2, wiresV_getD_lt bs x u h]
    · obtain ⟨k, rfl⟩ : ∃ k, u = x.length + k := ⟨u - x.length, by omega⟩
      rw [hg, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-! ## Gates that only read existing wires -/

/-- A gate with the same value on `pos` wires that reads only wires below `pos`. -/
def normG (pos : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and => if g.inputs.all (fun u => decide (u < pos)) then g else ⟨GateOp.or, []⟩
  | GateOp.or => ⟨GateOp.or, g.inputs.filter (fun u => decide (u < pos))⟩
  | GateOp.not =>
    if g.inputs.headD pos < pos then ⟨GateOp.not, [g.inputs.headD pos]⟩ else ⟨GateOp.and, []⟩
  | GateOp.mod m => ⟨GateOp.mod m, g.inputs.filter (fun u => decide (u < pos))⟩
  | GateOp.maj => g

theorem any_filter (pos : ℕ) (f : ℕ → Bool) (hf : ∀ u, ¬ u < pos → f u = false) :
    ∀ ins : List ℕ, ((ins.filter (fun u => decide (u < pos))).map f).any id = (ins.map f).any id
  | [] => rfl
  | u :: ins => by
    by_cases h : u < pos
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons,
        List.any_cons, List.any_cons, any_filter pos f hf ins]
    · rw [List.filter_cons_of_neg (by simpa using h), List.map_cons, List.any_cons,
        any_filter pos f hf ins, hf u h]
      rfl

theorem count_filter (pos : ℕ) (f : ℕ → Bool) (hf : ∀ u, ¬ u < pos → f u = false) :
    ∀ ins : List ℕ, ((ins.filter (fun u => decide (u < pos))).map f).count true
      = (ins.map f).count true
  | [] => rfl
  | u :: ins => by
    by_cases h : u < pos
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons,
        List.count_cons, List.count_cons, count_filter pos f hf ins]
    · rw [List.filter_cons_of_neg (by simpa using h), List.map_cons, List.count_cons,
        count_filter pos f hf ins, hf u h]
      simp

theorem normG_eval (pos : ℕ) (g : Gate) (W : List Bool) (hW : W.length = pos) :
    gateV (normG pos g).op (normG pos g).inputs W = gateV g.op g.inputs W := by
  have hf : ∀ u, ¬ u < pos → W.getD u false = false := fun u hu =>
    List.getD_eq_default _ _ (by omega)
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    simp only [normG]
    by_cases h : ins.all (fun u => decide (u < pos)) = true
    · rw [ifp _ _ _ h]
    · rw [ifn _ _ _ h]
      show false = (ins.map fun i => W.getD i false).all id
      simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at h
      obtain ⟨u, hu, hlt⟩ := h
      symm
      rw [List.all_eq_false]
      exact ⟨W.getD u false, List.mem_map.mpr ⟨u, hu, rfl⟩, by rw [hf u hlt]; simp⟩
  | or =>
    simp only [normG]
    exact any_filter pos (fun i => W.getD i false) hf ins
  | not =>
    simp only [normG]
    cases ins with
    | nil =>
      rw [ifn _ _ _ (by simp)]
      rfl
    | cons u t =>
      by_cases h : u < pos
      · rw [ifp _ _ _ (by simpa using h)]
        rfl
      · rw [ifn _ _ _ (by simpa using h)]
        show true = !((List.map (fun i => W.getD i false) (u :: t)).headD false)
        rw [List.map_cons, List.headD_cons, hf u h]
        rfl
  | mod m =>
    simp only [normG]
    show decide (((ins.filter (fun u => decide (u < pos))).map (fun i => W.getD i false)).count true
      % m = 0) = decide ((ins.map (fun i => W.getD i false)).count true % m = 0)
    rw [count_filter pos (fun i => W.getD i false) hf ins]
  | maj => rfl

theorem normG_sub (pos : ℕ) (g : Gate) : ∀ u ∈ (normG pos g).inputs, u ∈ g.inputs ∧
    (g.op ≠ GateOp.maj → u < pos) := by
  obtain ⟨op, ins⟩ := g
  intro u hu
  cases op with
  | and =>
    simp only [normG] at hu
    by_cases h : ins.all (fun u => decide (u < pos)) = true
    · rw [ifp _ _ _ h] at hu
      rw [List.all_eq_true] at h
      exact ⟨hu, fun _ => by simpa using h u hu⟩
    · rw [ifn _ _ _ h] at hu
      simp at hu
  | or =>
    simp only [normG, List.mem_filter, decide_eq_true_eq] at hu
    exact ⟨hu.1, fun _ => hu.2⟩
  | not =>
    simp only [normG] at hu
    by_cases h : ins.headD pos < pos
    · rw [ifp _ _ _ h] at hu
      simp only [List.mem_singleton] at hu
      rw [hu]
      refine ⟨?_, fun _ => h⟩
      cases ins with
      | nil => simp at h
      | cons a t => simp
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_47
    · rw [ifn _ _ _ h] at hu
      simp at hu
  | mod m =>
    simp only [normG, List.mem_filter, decide_eq_true_eq] at hu
    exact ⟨hu.1, fun _ => hu.2⟩
  | maj => exact ⟨hu, fun h => absurd rfl h⟩

private theorem wm__gh_jkivilin_8c93b36e_47 : True := trivial

theorem normG_len (pos : ℕ) (g : Gate) : (normG pos g).inputs.length ≤ g.inputs.length + 1 := by
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    simp only [normG]
    split_ifs <;> simp
  | or =>
    simp only [normG]
    exact (List.length_filter_le _ _).trans (Nat.le_succ _)
  | not =>
    simp only [normG]
    split_ifs <;> simp
  | mod m =>
    simp only [normG]
    exact (List.length_filter_le _ _).trans (Nat.le_succ _)
  | maj => exact Nat.le_succ _

theorem normG_op (pos m : ℕ) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)) :
    (normG pos g).op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) := by
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    simp only [normG]
    split_ifs <;> simp
  | or => simp [normG]
  | not =>
    simp only [normG]
    split_ifs <;> simp
  | mod q =>
    simp only [normG]
    exact h
  | maj => exact h

/-! ## The normal form of a circuit of output depth at most `d` -/

/-- Gate `k` of the normal form: a constant when it is too deep to matter. -/
def nGate (C : Circuit) (n d k : ℕ) : Gate :=
  if dep C n (n + k) ≤ d then normG (n + k) (C.gates.getD k ⟨GateOp.or, []⟩)
  else ⟨GateOp.or, []⟩

def nGates (C : Circuit) (n d : ℕ) : List Gate :=
  (List.range C.gates.length).map (nGate C n d)

/-- The last gate: a copy of the output wire. -/
def bufG (C : Circuit) (n : ℕ) : Gate :=
  if C.output < n + C.gates.length then ⟨GateOp.or, [C.output]⟩ else ⟨GateOp.or, []⟩

/-- The normal form. -/
def nCirc (C : Circuit) (n d : ℕ) : Circuit :=
  ⟨nGates C n d ++ [bufG C n], n + C.gates.length⟩

/-- Its depth certificate. -/
def nDep (C : Circuit) (n d : ℕ) : List ℕ :=
  (List.range C.gates.length).map (fun k => if dep C n (n + k) ≤ d then dep C n (n + k) else 1)
    ++ [d + 1]

theorem nGates_take (C : Circuit) (n d k : ℕ) (hk : k < C.gates.length) :
    (nGates C n d).take (k + 1) = (nGates C n d).take k ++ [nGate C n d k] := by
  unfold nGates
  rw [List.take_add_one, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem nGates_inv (C : Circuit) (x : List Bool) (d : ℕ) : ∀ k, k ≤ C.gates.length →
    (wiresV ((nGates C x.length d).take k) x).length = x.length + k ∧
    ∀ v, v < x.length + k → dep C x.length v ≤ d →
      (wiresV ((nGates C x.length d).take k) x).getD v false = (C.wires x).getD v false := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, fun v hv _ => ?_⟩
    rw [List.take_zero]
    exact (wiresV_getD_lt C.gates x v hv).symm
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    obtain ⟨hlen, hval⟩ := ih (by omega)
    rw [nGates_take C x.length d k hk', wiresV_snoc]
    refine ⟨by rw [List.length_append, hlen]; rfl, fun v hv hd => ?_⟩
    by_cases hlt : v < x.length + k
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hval v hlt hd
    · have hv' : v = x.length + k := by omega
      subst hv'
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
      show gateV (nGate C x.length d k).op (nGate C x.length d k).inputs _ = _
      have hg : C.gates.getD k ⟨GateOp.or, []⟩ = C.gates[k] := List.getD_eq_getElem _ _ hk'
      have e1 : nGate C x.length d k = normG (x.length + k) C.gates[k] := by
        unfold nGate
        rw [ifp _ _ _ hd, hg]
      rw [e1, normG_eval _ _ _ hlen]
      have e2 : (C.wires x).getD (x.length + k) false
          = gateV C.gates[k].op C.gates[k].inputs
            (snocAt (fun (g : Gate) (W : List Bool) => gateV g.op g.inputs W) C.gates x k) :=
        snoc_get (fun (g : Gate) (W : List Bool) => gateV g.op g.inputs W) false C.gates x k hk'
      rw [e2]
      apply gateV_congr
      intro u hu
      have hl2 : (snocAt (fun (g : Gate) (W : List Bool) => gateV g.op g.inputs W) C.gates x k).length = x.length + k :=
        snocAt_length _ _ _ _ hk'.le
      by_cases hu' : u < x.length + k
      · have hdu : dep C x.length u < dep C x.length (x.length + k) :=
          dep_lt C x.length k u hk' hu hu'
        rw [hval u hu' (by omega)]
        exact snoc_early (fun (g : Gate) (W : List Bool) => gateV g.op g.inputs W) false C.gates x k u hk'.le hu'
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

theorem nGates_length (C : Circuit) (n d : ℕ) : (nGates C n d).length = C.gates.length := by
  unfold nGates
  simp

theorem nCirc_eval (C : Circuit) (x : List Bool) (d : ℕ) (hd : C.depth x.length ≤ d) :
    (nCirc C x.length d).eval x = C.eval x := by
  obtain ⟨hlen, hval⟩ := nGates_inv C x d C.gates.length (le_refl _)
  rw [List.take_of_length_le (by rw [nGates_length])] at hlen hval
  show (wiresV (nGates C x.length d ++ [bufG C x.length]) x).getD (x.length + C.gates.length) false
    = (C.wires x).getD C.output false
  rw [wiresV_snoc, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
  show gateV (bufG C x.length).op (bufG C x.length).inputs _ = _
  unfold bufG
  by_cases ho : C.output < x.length + C.gates.length
  · rw [ifp _ _ _ ho]
    show ([(wiresV (nGates C x.length d) x).getD C.output false]).any id = _
    rw [hval C.output ho hd]
    simp
  · rw [ifn _ _ _ ho]
    have hl : (C.wires x).length = x.length + C.gates.length := wiresV_length C.gates x
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

/-- The normal form: same value, operations of the basis, wires in range, and a checkable
list of depths. -/
theorem nCirc_spec (C : Circuit) (n d s m : ℕ)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ g.inputs.length ≤ s)
    (hd : C.depth n ≤ d) :
    (∀ x : List Bool, x.length = n → (nCirc C n d).eval x = C.eval x) ∧
    (nCirc C n d).gates.length = C.gates.length + 1 ∧
    (nDep C n d).length = C.gates.length + 1 ∧
    (nCirc C n d).output = n + C.gates.length ∧
    ∀ k (hk : k < (nCirc C n d).gates.length),
      (nCirc C n d).gates[k].op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ (nCirc C n d).gates[k].inputs.length ≤ s + 1
      ∧ 1 ≤ (nDep C n d).getD k 0 ∧ (nDep C n d).getD k 0 ≤ d + 1
      ∧ ∀ u ∈ (nCirc C n d).gates[k].inputs, u < n + k ∧
          (n ≤ u → (nDep C n d).getD (u - n) 0 < (nDep C n d).getD k 0) := by
  have hgl : (nCirc C n d).gates.length = C.gates.length + 1 := by
    show (nGates C n d ++ [bufG C n]).length = _
    rw [List.length_append, nGates_length]
    rfl
  have hdl : (nDep C n d).length = C.gates.length + 1 := by
    unfold nDep
    simp
  have hdv : ∀ j, j < C.gates.length → (nDep C n d).getD j 0
      = if dep C n (n + j) ≤ d then dep C n (n + j) else 1 := by
    intro j hj
    unfold nDep
    rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  have hdlast : (nDep C n d).getD C.gates.length 0 = d + 1 := by
    unfold nDep
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  refine ⟨fun x hx => by subst hx; exact nCirc_eval C x d hd, hgl, hdl, rfl, fun k hk => ?_⟩
  rw [hgl] at hk
  by_cases hkn : k < C.gates.length
  · have hq : (nCirc C n d).gates[k]? = some (nGate C n d k) := by
      show (nGates C n d ++ [bufG C n])[k]? = _
      rw [List.getElem?_append_left (by rw [nGates_length]; exact hkn)]
      simp [nGates, hkn]
    have hgk : (nCirc C n d).gates[k]'(by rw [hgl]; omega) = nGate C n d k := by
      rw [List.getElem?_eq_getElem (by rw [hgl]; omega)] at hq
      exact Option.some.inj hq
    rw [hgk, hdv k hkn]
    have hg : C.gates.getD k ⟨GateOp.or, []⟩ = C.gates[k] := List.getD_eq_getElem _ _ hkn
    have hmem : C.gates[k] ∈ C.gates := List.getElem_mem hkn
    by_cases hdk : dep C n (n + k) ≤ d
    · have e1 : nGate C n d k = normG (n + k) C.gates[k] := by
        unfold nGate
        rw [ifp _ _ _ hdk, hg]
      rw [e1, ifp _ _ _ hdk]
      refine ⟨normG_op _ m _ (hops _ hmem).1,
        (normG_len _ _).trans (Nat.add_le_add_right (hops _ hmem).2 1),
        dep_gate_pos C n k hkn, by omega, fun u hu => ?_⟩
      obtain ⟨h1, h2⟩ := normG_sub (n + k) C.gates[k] u hu
      have hne : C.gates[k].op ≠ GateOp.maj := by
        intro hc
        have := (hops _ hmem).1
        rw [hc] at this
        simp at this
      have hlt := h2 hne
      refine ⟨hlt, fun hnu => ?_⟩
      have hdu : dep C n u < dep C n (n + k) := dep_lt C n k u hkn h1 hlt
      rw [hdv (u - n) (by omega), show n + (u - n) = u by omega, ifp _ _ _ (by omega)]
      exact hdu
    · have e1 : nGate C n d k = ⟨GateOp.or, []⟩ := by
        unfold nGate
        rw [ifn _ _ _ hdk]
      rw [e1, ifn _ _ _ hdk]
      exact ⟨by simp, by simp, le_refl _, by omega, fun u hu => by simp at hu⟩
  · have hke : k = C.gates.length := by omega
    subst hke
    have hq : (nCirc C n d).gates[C.gates.length]? = some (bufG C n) := by
      show (nGates C n d ++ [bufG C n])[C.gates.length]? = _
      rw [List.getElem?_append_right (by rw [nGates_length])]
      simp [nGates_length]
    have hgk : (nCirc C n d).gates[C.gates.length]'(by rw [hgl]; omega) = bufG C n := by
      rw [List.getElem?_eq_getElem (by rw [hgl]; omega)] at hq
      exact Option.some.inj hq
    rw [hgk, hdlast]
    unfold bufG
    by_cases ho : C.output < n + C.gates.length
    · rw [ifp _ _ _ ho]
      refine ⟨by simp, by simp, by omega, le_refl _, fun u hu => ?_⟩
      simp only [List.mem_singleton] at hu
      subst hu
      refine ⟨ho, fun hnu => ?_⟩
      have hdo : dep C n C.output ≤ d := hd
      rw [hdv (C.output - n) (by omega), show n + (C.output - n) = C.output by omega,
        ifp _ _ _ hdo]
      omega
    · rw [ifn _ _ _ ho]
      exact ⟨by simp, by simp, by omega, le_refl _, fun u hu => by simp at hu⟩

end SP88

-- ===== GC.lean =====
/-!
# Side project 88: the circuit of a guarded clause list

`outC`: on `N` inputs `i`. Wires: the inputs; the constants true and false; the negated inputs;
`V` copies of a gate list `bs` (a circuit on `P + N` inputs), copy `v` with its first `P` inputs
hard-wired to `pre v` and the others to `i`; a NOT of the value of each copy; for every guarded
clause an AND that is true when its guards hold and all its literals are false; the OR of these.

`outC_eval`: the value is "some guarded clause is violated by `σ v = value of copy v`".
-/

namespace SP88

open PEqualNP.CircuitLowerBounds

-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_48
/-- Gates that read only the base wires: their values are appended independently. -/
theorem indep_wires {γ : Type} (W : List Bool) (gf : γ → Gate) (val : γ → Bool) :
    ∀ (l : List γ) (E : List Bool),
      (∀ c ∈ l, ∀ E' : List Bool, gateV (gf c).op (gf c).inputs (W ++ E') = val c) →
      wiresV (l.map gf) (W ++ E) = W ++ E ++ l.map val
  | [], E, _ => by simp [wiresV]
  | c :: l, E, h => by
    have h1 := h c (by simp) E
    have ih := indep_wires W gf val l (E ++ [val c]) (fun c' hc' => h c' (by simp [hc']))
    show wiresV (l.map gf) ((W ++ E) ++ [gateV (gf c).op (gf c).inputs (W ++ E)]) = _
    rw [h1, List.append_assoc, ih]
    simp

private theorem wm__gh_jkivilin_8c93b36e_48 : True := trivial

theorem indep_wires0 {γ : Type} (W : List Bool) (gf : γ → Gate) (val : γ → Bool) (l : List γ)
    (h : ∀ c ∈ l, ∀ E' : List Bool, gateV (gf c).op (gf c).inputs (W ++ E') = val c) :
    wiresV (l.map gf) W = W ++ l.map val := by
  have := indep_wires W gf val l [] h
  rwa [List.append_nil] at this

/-- Blocks of `S` gates each. -/
theorem blocks_wires (W : List Bool) (S : ℕ) (blk : ℕ → List Gate) (vals : ℕ → List Bool)
    (hS : ∀ v, (vals v).length = S) : ∀ V : ℕ,
    (∀ v, v < V → ∀ E : List Bool, E.length = v * S →
      wiresV (blk v) (W ++ E) = W ++ E ++ vals v) →
    wiresV ((List.range V).flatMap blk) W = W ++ (List.range V).flatMap vals
  | 0, _ => by simp [wiresV]
  | V + 1, h => by
    have ih := blocks_wires W S blk vals hS V (fun v hv => h v (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, wiresV_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h V (by omega) _ (flat_len vals S hS V), List.append_assoc]

/-- A guarded clause: guards `(input, value)` and literals `(variable, polarity)`. -/
abbrev GClause : Type := List (ℕ × Bool) × List (ℕ × Bool)

/-- Where copy with prefix `pv` at `base` finds wire `r` of the original. -/
def rho (N P : ℕ) (pv : List Bool) (base r : ℕ) : ℕ :=
  if r < P then (if pv.getD r false = true then N else N + 1)
  else if r < P + N then r - P else base + (r - (P + N))

def baseC (N S v : ℕ) : ℕ := 2 * N + 2 + v * S

/-- The wire with the value of copy `v`. -/
def valW (N P S o v : ℕ) : ℕ := baseC N S v + (o - (P + N))

def baseNV (N S V : ℕ) : ℕ := 2 * N + 2 + V * S

def baseCL (N S V : ℕ) : ℕ := baseNV N S V + V

def guardW (N : ℕ) (p : ℕ × Bool) : ℕ := if p.2 = true then p.1 else N + 2 + p.1

def litW (N P S V o : ℕ) (p : ℕ × Bool) : ℕ :=
  if p.2 = true then baseNV N S V + p.1 else valW N P S o p.1

def layer1 : List Gate := [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]

def layer2 (N : ℕ) : List Gate := (List.range N).map (fun k => (⟨GateOp.not, [k]⟩ : Gate))

def layer3 (N P V : ℕ) (pre : ℕ → List Bool) (bs : List Gate) : List Gate :=
  (List.range V).flatMap (fun v => bs.map (mapG (rho N P (pre v) (baseC N bs.length v))))

def layer4 (N P S V o : ℕ) : List Gate :=
  (List.range V).map (fun v => (⟨GateOp.not, [valW N P S o v]⟩ : Gate))

def layer5 (N P S V o : ℕ) (gc : List GClause) : List Gate :=
  gc.map (fun c => (⟨GateOp.and, c.1.map (guardW N) ++ c.2.map (litW N P S V o)⟩ : Gate))

def layer6 (N S V G : ℕ) : List Gate :=
  [(⟨GateOp.or, (List.range G).map (fun r => baseCL N S V + r)⟩ : Gate)]

/-- The circuit. -/
def outC (N P V : ℕ) (pre : ℕ → List Bool) (bs : List Gate) (o : ℕ) (gc : List GClause) :
    Circuit :=
  ⟨layer1 ++ layer2 N ++ layer3 N P V pre bs ++ layer4 N P bs.length V o
    ++ layer5 N P bs.length V o gc ++ layer6 N bs.length V gc.length,
    baseCL N bs.length V + gc.length⟩

/-- The value of copy `v`. -/
def sig (pre : ℕ → List Bool) (bs : List Gate) (o : ℕ) (i : List Bool) (v : ℕ) : Bool :=
  (wiresV bs (pre v ++ i)).getD o false

/-- A guarded clause is violated: its guards hold and its literals are false. -/
def viol (pre : ℕ → List Bool) (bs : List Gate) (o : ℕ) (i : List Bool) (c : GClause) : Bool :=
  c.1.all (fun p => i.getD p.1 false == p.2) && c.2.all (fun p => sig pre bs o i p.1 != p.2)

theorem all_congr' {γ : Type} (l : List γ) (f g : γ → Bool) (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

section sem

variable (N P V : ℕ) (pre : ℕ → List Bool) (bs : List Gate) (o : ℕ) (i : List Bool)

def W2 : List Bool := i ++ [true, false] ++ (List.range N).map (fun k => !(i.getD k false))

def cvals (v : ℕ) : List Bool := (wiresV bs (pre v ++ i)).drop (P + N)

def W3 : List Bool := W2 N i ++ (List.range V).flatMap (cvals N P pre bs i)

def W4 : List Bool := W3 N P V pre bs i ++ (List.range V).map (fun v => !(sig pre bs o i v))

variable (hi : i.length = N) (hpre : ∀ v, (pre v).length = P)

include hi in
theorem W2_length : (W2 N i).length = 2 * N + 2 := by
  unfold W2
  simp [hi]
  omega

include hi hpre in
theorem cvals_length (v : ℕ) : (cvals N P pre bs i v).length = bs.length := by
  unfold cvals
  rw [List.length_drop, wiresV_length, List.length_append, hpre, hi]
  omega

include hi hpre in
theorem W3_length : (W3 N P V pre bs i).length = baseNV N bs.length V := by
  unfold W3 baseNV
  rw [List.length_append, W2_length N i hi,
    flat_len _ bs.length (cvals_length N P pre bs i hi hpre) V]

include hi hpre in
theorem W4_length : (W4 N P V pre bs o i).length = baseCL N bs.length V := by
  unfold W4 baseCL
  rw [List.length_append, W3_length N P V pre bs i hi hpre]
  simp

include hi in
theorem W2_in (k : ℕ) (hk : k < N) (E : List Bool) :
    (W2 N i ++ E).getD k false = i.getD k false := by
  unfold W2
  rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]

include hi in
theorem W2_true (E : List Bool) : (W2 N i ++ E).getD N false = true := by
  unfold W2
  rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hi,
    Nat.sub_self]
  rfl

include hi in
theorem W2_false (E : List Bool) : (W2 N i ++ E).getD (N + 1) false = false := by
  unfold W2
  rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hi,
    Nat.add_sub_cancel_left]
  rfl

include hi in
theorem W2_ni (k : ℕ) (hk : k < N) (E : List Bool) :
    (W2 N i ++ E).getD (N + 2 + k) false = !(i.getD k false) := by
  unfold W2
  rw [List.getD_append _ _ _ _ (by simp [hi]; omega),
    List.getD_append_right _ _ _ _ (by simp [hi]),
    show N + 2 + k - (i ++ [true, false]).length = k by simp [hi],
    List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

include hi in
theorem lay12 : wiresV (layer1 ++ layer2 N) i = W2 N i := by
  rw [wiresV_append]
  have e1 : wiresV layer1 i = i ++ [true, false] := by
    simp [layer1, wiresV, gateV, GateOp.eval]
  rw [e1]
  unfold layer2 W2
  refine indep_wires0 _ _ _ _ (fun k hk E' => ?_)
  have hk' : k < N := List.mem_range.mp hk
  show GateOp.not.eval ([k].map fun u => ((i ++ [true, false]) ++ E').getD u false) = _
  rw [List.map_singleton, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  rfl

include hi hpre in
theorem lay3 (hr : ∀ k (hk : k < bs.length), ∀ u ∈ bs[k].inputs, u < P + N + k) :
    wiresV (layer3 N P V pre bs) (W2 N i) = W3 N P V pre bs i := by
  unfold layer3 W3
  refine blocks_wires _ bs.length _ _ (cvals_length N P pre bs i hi hpre) V (fun v _ E hE => ?_)
  have hxl : (pre v ++ i).length = P + N := by rw [List.length_append, hpre, hi]
  have hbl : (W2 N i ++ E).length = baseC N bs.length v := by
    rw [List.length_append, W2_length N i hi, hE]
    rfl
  have := copy_wires (rho N P (pre v) (baseC N bs.length v)) (pre v ++ i) (W2 N i ++ E)
    (fun r hr' => ?_) (fun k => ?_) bs (by rw [hxl]; exact hr)
  · rw [this, hxl]
    rfl
  · rw [hxl] at hr'
    unfold rho
    by_cases h1 : r < P
    · have hx : (pre v ++ i).getD r false = (pre v).getD r false :=
        List.getD_append _ _ _ _ (by rw [hpre]; exact h1)
      rw [ifp _ _ _ h1, hx]
      by_cases h2 : (pre v).getD r false = true
      · rw [ifp _ _ _ h2, h2]
        exact ⟨by rw [hbl]; unfold baseC; omega, W2_true N i hi E⟩
      · rw [ifn _ _ _ h2]
        refine ⟨by rw [hbl]; unfold baseC; omega, ?_⟩
        rw [W2_false N i hi E]
        cases h3 : (pre v).getD r false with
        | false => rfl
        | true => exact absurd h3 h2
    · have hx : (pre v ++ i).getD r false = i.getD (r - P) false := by
        rw [List.getD_append_right _ _ _ _ (by rw [hpre]; omega), hpre]
      rw [ifn _ _ _ h1, ifp _ _ _ hr', hx]
      exact ⟨by rw [hbl]; unfold baseC; omega, W2_in N i hi _ (by omega) E⟩
  · rw [hxl, hbl]
    unfold rho
    rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega), Nat.add_sub_cancel_left]

include hi hpre in
/-- The value wire of copy `v`. -/
theorem W3_val (v : ℕ) (hv : v < V) (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length)
    (E : List Bool) :
    (W3 N P V pre bs i ++ E).getD (valW N P bs.length o v) false = sig pre bs o i v := by
  have hlt := idx_lt v V (o - (P + N)) bs.length hv (by omega)
  have hfl := flat_len _ bs.length (cvals_length N P pre bs i hi hpre) V
  rw [List.getD_append _ _ _ _ (by
    rw [W3_length N P V pre bs i hi hpre]
    unfold valW baseC baseNV
    omega)]
  unfold W3 valW baseC
  rw [List.getD_append_right _ _ _ _ (by rw [W2_length N i hi]; omega), W2_length N i hi,
    show 2 * N + 2 + v * bs.length + (o - (P + N)) - (2 * N + 2)
      = v * bs.length + (o - (P + N)) by omega,
    List.getD_eq_getElem?_getD,
    flat_get _ bs.length (cvals_length N P pre bs i hi hpre) V v _ hv (by omega)]
  unfold cvals sig
  rw [List.getElem?_drop, show P + N + (o - (P + N)) = o by omega, ← List.getD_eq_getElem?_getD]

include hi hpre in
theorem lay4 (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length) :
    wiresV (layer4 N P bs.length V o) (W3 N P V pre bs i) = W4 N P V pre bs o i := by
  unfold layer4 W4
  refine indep_wires0 _ _ _ _ (fun v hv E' => ?_)
  show GateOp.not.eval ([valW N P bs.length o v].map fun u =>
    (W3 N P V pre bs i ++ E').getD u false) = _
  rw [List.map_singleton, W3_val N P V pre bs o i hi hpre v (List.mem_range.mp hv) ho1 ho2 E']
  rfl

include hi in
theorem W4_in (k : ℕ) (hk : k < N) (E : List Bool) :
    (W4 N P V pre bs o i ++ E).getD k false = i.getD k false := by
  unfold W4 W3
  rw [List.append_assoc, List.append_assoc]
  exact W2_in N i hi k hk _

include hi in
theorem W4_ni (k : ℕ) (hk : k < N) (E : List Bool) :
    (W4 N P V pre bs o i ++ E).getD (N + 2 + k) false = !(i.getD k false) := by
  unfold W4 W3
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_49
  rw [List.append_assoc, List.append_assoc]
  exact W2_ni N i hi k hk _

include hi hpre in
theorem W4_val (v : ℕ) (hv : v < V) (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length)
    (E : List Bool) :
    (W4 N P V pre bs o i ++ E).getD (valW N P bs.length o v) false = sig pre bs o i v := by
  unfold W4
  rw [List.append_assoc]
  exact W3_val N P V pre bs o i hi hpre v hv ho1 ho2 _

include hi hpre in
theorem W4_nv (v : ℕ) (hv : v < V) (E : List Bool) :
    (W4 N P V pre bs o i ++ E).getD (baseNV N bs.length V + v) false = !(sig pre bs o i v) := by
  rw [List.getD_append _ _ _ _ (by
    rw [W4_length N P V pre bs o i hi hpre]
    unfold baseCL
    omega)]
  unfold W4
  rw [List.getD_append_right _ _ _ _ (by rw [W3_length N P V pre bs i hi hpre]; omega),
    W3_length N P V pre bs i hi hpre, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

include hi hpre in
theorem lay5 (gc : List GClause) (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length)
    (hgc : ∀ c ∈ gc, (∀ p ∈ c.1, p.1 < N) ∧ ∀ p ∈ c.2, p.1 < V) :
    wiresV (layer5 N P bs.length V o gc) (W4 N P V pre bs o i)
      = W4 N P V pre bs o i ++ gc.map (viol pre bs o i) := by
  unfold layer5
  refine indep_wires0 _ _ _ _ (fun c hc E' => ?_)
  obtain ⟨h1, h2⟩ := hgc c hc
  show ((c.1.map (guardW N) ++ c.2.map (litW N P bs.length V o)).map fun u =>
    (W4 N P V pre bs o i ++ E').getD u false).all id = viol pre bs o i c
  unfold viol
  simp only [List.map_append, List.all_append, List.all_map]
  congr 1
  · refine all_congr' _ _ _ (fun p hp => ?_)
    have hp' := h1 p hp
    obtain ⟨k, b⟩ := p
    cases b with
    | true =>
      show (W4 N P V pre bs o i ++ E').getD k false = (i.getD k false == true)
      rw [W4_in N P V pre bs o i hi k hp' E']
      cases i.getD k false <;> rfl
    | false =>
      show (W4 N P V pre bs o i ++ E').getD (N + 2 + k) false = (i.getD k false == false)
      rw [W4_ni N P V pre bs o i hi k hp' E']
      cases i.getD k false <;> rfl
  · refine all_congr' _ _ _ (fun p hp => ?_)
    have hp' := h2 p hp
    obtain ⟨v, b⟩ := p
    cases b with
    | true =>
      show (W4 N P V pre bs o i ++ E').getD (baseNV N bs.length V + v) false
        = (sig pre bs o i v != true)
      rw [W4_nv N P V pre bs o i hi hpre v hp' E']
      cases sig pre bs o i v <;> rfl
    | false =>
      show (W4 N P V pre bs o i ++ E').getD (valW N P bs.length o v) false
        = (sig pre bs o i v != false)
      rw [W4_val N P V pre bs o i hi hpre v hp' ho1 ho2 E']
      cases sig pre bs o i v <;> rfl

private theorem wm__gh_jkivilin_8c93b36e_49 : True := trivial

theorem range_getD_self (l : List Bool) :
    (List.range l.length).map (fun r => l.getD r false) = l := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem h2]
    rfl

include hi hpre in
/-- The value of the circuit: some guarded clause is violated. -/
theorem outC_eval (gc : List GClause)
    (hr : ∀ k (hk : k < bs.length), ∀ u ∈ bs[k].inputs, u < P + N + k)
    (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length)
    (hgc : ∀ c ∈ gc, (∀ p ∈ c.1, p.1 < N) ∧ ∀ p ∈ c.2, p.1 < V) :
    (outC N P V pre bs o gc).eval i = gc.any (viol pre bs o i) := by
  show (wiresV (layer1 ++ layer2 N ++ layer3 N P V pre bs ++ layer4 N P bs.length V o
    ++ layer5 N P bs.length V o gc ++ layer6 N bs.length V gc.length) i).getD
      (baseCL N bs.length V + gc.length) false = _
  rw [wiresV_append, wiresV_append, wiresV_append, wiresV_append, lay12 N i hi,
    lay3 N P V pre bs i hi hpre hr, lay4 N P V pre bs o i hi hpre ho1 ho2,
    lay5 N P V pre bs o i hi hpre gc ho1 ho2 hgc]
  have hl : (W4 N P V pre bs o i ++ gc.map (viol pre bs o i)).length
      = baseCL N bs.length V + gc.length := by
    rw [List.length_append, W4_length N P V pre bs o i hi hpre, List.length_map]
  show (wiresV [(⟨GateOp.or, (List.range gc.length).map (fun r => baseCL N bs.length V + r)⟩ :
    Gate)] (W4 N P V pre bs o i ++ gc.map (viol pre bs o i))).getD _ false = _
  rw [show wiresV [(⟨GateOp.or, (List.range gc.length).map
      (fun r => baseCL N bs.length V + r)⟩ : Gate)]
      (W4 N P V pre bs o i ++ gc.map (viol pre bs o i))
      = (W4 N P V pre bs o i ++ gc.map (viol pre bs o i))
        ++ [gateV GateOp.or ((List.range gc.length).map (fun r => baseCL N bs.length V + r))
          (W4 N P V pre bs o i ++ gc.map (viol pre bs o i))] from rfl,
    List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self]
  show (((List.range gc.length).map (fun r => baseCL N bs.length V + r)).map fun u =>
    (W4 N P V pre bs o i ++ gc.map (viol pre bs o i)).getD u false).any id = _
  rw [List.map_map]
  have e : (List.range gc.length).map ((fun u =>
      (W4 N P V pre bs o i ++ gc.map (viol pre bs o i)).getD u false)
        ∘ (fun r => baseCL N bs.length V + r))
      = (List.range gc.length).map (fun r => (gc.map (viol pre bs o i)).getD r false) := by
    apply List.map_congr_left
    intro r _
    show (W4 N P V pre bs o i ++ gc.map (viol pre bs o i)).getD (baseCL N bs.length V + r) false
      = _
    rw [List.getD_append_right _ _ _ _ (by rw [W4_length N P V pre bs o i hi hpre]; omega),
      W4_length N P V pre bs o i hi hpre, Nat.add_sub_cancel_left]
  have h0 := range_getD_self (gc.map (viol pre bs o i))
  rw [List.length_map] at h0
  rw [e, h0, List.any_map]
  rfl

end sem

end SP88

-- ===== GS.lean =====
/-!
# Side project 88: size, wires and depth of `outC`
-/

namespace SP88

open PEqualNP.CircuitLowerBounds

/-- A property of the gate at each position, from position `off`. -/
def GOK (Q : ℕ → Gate → Prop) (off : ℕ) (gs : List Gate) : Prop :=
  ∀ k (hk : k < gs.length), Q (off + k) gs[k]

theorem GOK_append {Q : ℕ → Gate → Prop} {off : ℕ} {A B : List Gate} (hA : GOK Q off A)
    (hB : GOK Q (off + A.length) B) : GOK Q off (A ++ B) := by
  intro k hk
  by_cases h : k < A.length
  · rw [List.getElem_append_left h]
    exact hA k h
  · rw [List.getElem_append_right (by omega)]
    have := hB (k - A.length) (by rw [List.length_append] at hk; omega)
    rw [show off + A.length + (k - A.length) = off + k by omega] at this
    exact this

theorem GOK_map {γ : Type} {Q : ℕ → Gate → Prop} {off : ℕ} (l : List γ) (f : γ → Gate)
    (h : ∀ k (hk : k < l.length), Q (off + k) (f l[k])) : GOK Q off (l.map f) := by
  intro k hk
  rw [List.getElem_map]
  exact h k (by simpa using hk)

theorem GOK_range {Q : ℕ → Gate → Prop} {off : ℕ} (n : ℕ) (f : ℕ → Gate)
    (h : ∀ k, k < n → Q (off + k) (f k)) : GOK Q off ((List.range n).map f) :=
  GOK_map _ _ (fun k hk => by
    rw [List.getElem_range]
    exact h k (by simpa using hk))

theorem GOK_blocks {Q : ℕ → Gate → Prop} {off : ℕ} (S : ℕ) (blk : ℕ → List Gate)
    (hS : ∀ v, (blk v).length = S) : ∀ V : ℕ,
    (∀ v, v < V → GOK Q (off + v * S) (blk v)) → GOK Q off ((List.range V).flatMap blk)
  | 0, _ => by
    intro k hk
    simp at hk
  | V + 1, h => by
    rw [List.range_succ, List.flatMap_append]
    apply GOK_append (GOK_blocks S blk hS V (fun v hv => h v (by omega)))
    rw [flat_len blk S hS V]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact h V (by omega)

section facts

variable (N P V : ℕ) (pre : ℕ → List Bool) (bs : List Gate) (o : ℕ) (gc : List GClause)

theorem layer3_length : (layer3 N P V pre bs).length = V * bs.length := by
  unfold layer3
  exact flat_len _ bs.length (fun v => by simp) V

theorem outC_size : (outC N P V pre bs o gc).gates.length
    = 2 + N + V * bs.length + V + gc.length + 1 := by
  show (layer1 ++ layer2 N ++ layer3 N P V pre bs ++ layer4 N P bs.length V o
    ++ layer5 N P bs.length V o gc ++ layer6 N bs.length V gc.length).length = _
  simp only [List.length_append, layer3_length]
  simp [layer1, layer2, layer4, layer5, layer6]

theorem outC_output : (outC N P V pre bs o gc).output + 1
    = N + (outC N P V pre bs o gc).gates.length := by
  rw [outC_size]
  show baseCL N bs.length V + gc.length + 1 = _
  unfold baseCL baseNV
  omega

theorem rho_lt (pv : List Bool) (v u : ℕ) (hv : v < V) (hu : u < P + N + bs.length) :
    rho N P pv (baseC N bs.length v) u < baseNV N bs.length V := by
  have h1 := idx_lt v V 0 bs.length hv
  unfold rho baseC baseNV
  split_ifs
  · omega
  · omega
  · omega
  · have := idx_lt v V (u - (P + N)) bs.length hv (by omega)
    omega

theorem valW_lt (v : ℕ) (hv : v < V) (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length) :
    valW N P bs.length o v < baseNV N bs.length V := by
  have := idx_lt v V (o - (P + N)) bs.length hv (by omega)
  unfold valW baseC baseNV
  omega

/-- Operations, fan-in and wires of the circuit. -/
theorem outC_mem (m F Lm : ℕ)
    (hbs : ∀ b ∈ bs, b.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ b.inputs.length ≤ F ∧ ∀ u ∈ b.inputs, u < P + N + bs.length)
    (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length)
    (hgc : ∀ c ∈ gc, (∀ p ∈ c.1, p.1 < N) ∧ (∀ p ∈ c.2, p.1 < V)
      ∧ c.1.length + c.2.length ≤ Lm) :
    ∀ g ∈ (outC N P V pre bs o gc).gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ g.inputs.length ≤ F + Lm + gc.length + 1
      ∧ ∀ u ∈ g.inputs, u < baseCL N bs.length V + gc.length := by
  intro g hg
  have hNV : 2 * N + 2 ≤ baseNV N bs.length V := by unfold baseNV; omega
  have hCL : baseNV N bs.length V + V = baseCL N bs.length V := rfl
  have hg' : g ∈ layer1 ++ layer2 N ++ layer3 N P V pre bs ++ layer4 N P bs.length V o
    ++ layer5 N P bs.length V o gc ++ layer6 N bs.length V gc.length := hg
  simp only [List.mem_append] at hg'
  rcases hg' with ((((h | h) | h) | h) | h) | h
  · simp only [layer1, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by simp, by simp, fun u hu => by simp at hu⟩
    · exact ⟨by simp, by simp, fun u hu => by simp at hu⟩
  · simp only [layer2, List.mem_map, List.mem_range] at h
    obtain ⟨k, hk, rfl⟩ := h
    refine ⟨by simp, by simp, fun u hu => ?_⟩
    simp only [List.mem_singleton] at hu
    omega
  · simp only [layer3, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨v, hv, b, hb, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := hbs b hb
    refine ⟨h1, by show (b.inputs.map _).length ≤ _; rw [List.length_map]; omega, fun u hu => ?_⟩
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    have := rho_lt N P V bs (pre v) v u' hv (h3 u' hu')
    omega
  · simp only [layer4, List.mem_map, List.mem_range] at h
    obtain ⟨v, hv, rfl⟩ := h
    refine ⟨by simp, by simp, fun u hu => ?_⟩
    simp only [List.mem_singleton] at hu
    have := valW_lt N P V bs o v hv ho1 ho2
    omega
  · simp only [layer5, List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_50
    obtain ⟨h1, h2, h3⟩ := hgc c hc
    refine ⟨by simp, by
      show (c.1.map (guardW N) ++ c.2.map (litW N P bs.length V o)).length ≤ _
      rw [List.length_append, List.length_map, List.length_map]
      omega, fun u hu => ?_⟩
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have := h1 p hp
      unfold guardW
      split_ifs <;> omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have hpv := h2 p hp
      have := valW_lt N P V bs o p.1 hpv ho1 ho2
      unfold litW
      split_ifs <;> omega
  · simp only [layer6, List.mem_singleton] at h
    subst h
    refine ⟨by simp, by simp; omega, fun u hu => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    have := List.mem_range.mp hr
    omega

/-! ## Depth -/

/-- The potential of a wire. -/
def hpot (N S V G d0 : ℕ) (Dc : List ℕ) (u : ℕ) : ℕ :=
  if u < N then 0 else if u < 2 * N + 2 then 1
  else if u < baseNV N S V then Dc.getD ((u - (2 * N + 2)) % S) 0 + 1
  else if u < baseCL N S V then d0 + 2 else if u < baseCL N S V + G then d0 + 3 else d0 + 4

variable (G d0 : ℕ) (Dc : List ℕ)

private theorem wm__gh_jkivilin_8c93b36e_50 : True := trivial

theorem h_in (u : ℕ) (h : u < N) : hpot N bs.length V G d0 Dc u = 0 := by
  unfold hpot
  rw [ifp _ _ _ h]

theorem h_c (u : ℕ) (h1 : N ≤ u) (h2 : u < 2 * N + 2) : hpot N bs.length V G d0 Dc u = 1 := by
  unfold hpot
  rw [ifn _ _ _ (by omega), ifp _ _ _ h2]

theorem h_copy (v g : ℕ) (hv : v < V) (hg : g < bs.length) :
    hpot N bs.length V G d0 Dc (baseC N bs.length v + g) = Dc.getD g 0 + 1 := by
  have h1 := idx_lt v V g bs.length hv hg
  unfold hpot baseC baseNV
  rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega), ifp _ _ _ (by omega),
    show 2 * N + 2 + v * bs.length + g - (2 * N + 2) = v * bs.length + g by omega,
    mod_idx v g bs.length hg]

theorem h_nv (v : ℕ) (hv : v < V) :
    hpot N bs.length V G d0 Dc (baseNV N bs.length V + v) = d0 + 2 := by
  unfold hpot baseCL
  have : 2 * N + 2 ≤ baseNV N bs.length V := by unfold baseNV; omega
  rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega), ifn _ _ _ (by omega), ifp _ _ _ (by omega)]

theorem h_cl (r : ℕ) (hr : r < G) :
    hpot N bs.length V G d0 Dc (baseCL N bs.length V + r) = d0 + 3 := by
  unfold hpot
  have : 2 * N + 2 ≤ baseNV N bs.length V := by unfold baseNV; omega
  have : baseNV N bs.length V ≤ baseCL N bs.length V := by unfold baseCL; omega
  rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega), ifn _ _ _ (by omega), ifn _ _ _ (by omega),
    ifp _ _ _ (by omega)]

theorem h_out : hpot N bs.length V G d0 Dc (baseCL N bs.length V + G) = d0 + 4 := by
  unfold hpot
  have : 2 * N + 2 ≤ baseNV N bs.length V := by unfold baseNV; omega
  have : baseNV N bs.length V ≤ baseCL N bs.length V := by unfold baseCL; omega
  rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega), ifn _ _ _ (by omega), ifn _ _ _ (by omega),
    ifn _ _ _ (by omega)]

/-- The depth of the circuit, from a depth certificate of the copied gate list. -/
theorem outC_depth
    (hr : ∀ k (hk : k < bs.length), ∀ u ∈ bs[k].inputs, u < P + N + k)
    (ho1 : P + N ≤ o) (ho2 : o < P + N + bs.length)
    (hgc : ∀ c ∈ gc, (∀ p ∈ c.1, p.1 < N) ∧ ∀ p ∈ c.2, p.1 < V)
    (hDc : ∀ k (hk : k < bs.length), 1 ≤ Dc.getD k 0 ∧ Dc.getD k 0 ≤ d0 ∧
      ∀ u ∈ bs[k].inputs, P + N ≤ u → Dc.getD (u - (P + N)) 0 < Dc.getD k 0) :
    (outC N P V pre bs o gc).depth N ≤ d0 + 4 := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ, h = hpot N bs.length V gc.length d0 Dc := ⟨_, rfl⟩
  have key : GOK (fun idx g => (∀ u ∈ g.inputs, u < N + idx → h u + 1 ≤ h (N + idx))
      ∧ 1 ≤ h (N + idx)) 0 (outC N P V pre bs o gc).gates := by
    show GOK _ 0 (layer1 ++ layer2 N ++ layer3 N P V pre bs ++ layer4 N P bs.length V o
      ++ layer5 N P bs.length V o gc ++ layer6 N bs.length V gc.length)
    have hl1 : layer1.length = 2 := rfl
    have hl2 : (layer2 N).length = N := by simp [layer2]
    have hl3 := layer3_length N P V pre bs
    have hl4 : (layer4 N P bs.length V o).length = V := by simp [layer4]
    have hl5 : (layer5 N P bs.length V o gc).length = gc.length := by simp [layer5]
    refine GOK_append (GOK_append (GOK_append (GOK_append (GOK_append ?_ ?_) ?_) ?_) ?_) ?_
    · intro k hk
      have hk2 : k < 2 := hk
      have e : hpot N bs.length V gc.length d0 Dc (N + (0 + k)) = 1 :=
        h_c N V bs gc.length d0 Dc _ (by omega) (by omega)
      rw [hh, e]
      refine ⟨fun u hu => ?_, le_refl _⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [layer1] at hu
    · rw [hl1]
      refine GOK_range N _ (fun k hk => ?_)
      have e : hpot N bs.length V gc.length d0 Dc (N + (0 + 2 + k)) = 1 :=
        h_c N V bs gc.length d0 Dc _ (by omega) (by omega)
      rw [hh, e]
      refine ⟨fun u hu _ => ?_, le_refl _⟩
      simp only [List.mem_singleton] at hu
      rw [hu, h_in N V bs gc.length d0 Dc k hk]
    · rw [List.length_append, hl1, hl2]
      unfold layer3
      refine GOK_blocks bs.length _ (fun v => by simp) V (fun v hv => ?_)
      refine GOK_map _ _ (fun k hk => ?_)
      obtain ⟨d1, d2, d3⟩ := hDc k hk
      have ew : N + (0 + (2 + N) + v * bs.length + k) = baseC N bs.length v + k := by
        unfold baseC
        omega
      rw [ew, hh, h_copy N V bs gc.length d0 Dc v k hv hk]
      refine ⟨fun u hu _ => ?_, by omega⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      have hru := hr k hk u' hu'
      unfold rho
      by_cases a1 : u' < P
      · rw [ifp _ _ _ a1]
        have e1 : hpot N bs.length V gc.length d0 Dc
            (if (pre v).getD u' false = true then N else N + 1) = 1 := by
          split_ifs
          · exact h_c N V bs gc.length d0 Dc _ (by omega) (by omega)
          · exact h_c N V bs gc.length d0 Dc _ (by omega) (by omega)
        rw [e1]
        omega
      · rw [ifn _ _ _ a1]
        by_cases a2 : u' < P + N
        · rw [ifp _ _ _ a2, h_in N V bs gc.length d0 Dc _ (by omega)]
          omega
        · rw [ifn _ _ _ a2, h_copy N V bs gc.length d0 Dc v _ hv (by omega)]
          have := d3 u' hu' (by omega)
          omega
    · rw [List.length_append, List.length_append, hl1, hl2, hl3]
      unfold layer4
      refine GOK_range V _ (fun v hv => ?_)
      have ew : N + (0 + (2 + N + V * bs.length) + v) = baseNV N bs.length V + v := by
        unfold baseNV
        omega
      rw [ew, hh, h_nv N V bs gc.length d0 Dc v hv]
      refine ⟨fun u hu _ => ?_, by omega⟩
      simp only [List.mem_singleton] at hu
      rw [hu]
      unfold valW
      rw [h_copy N V bs gc.length d0 Dc v _ hv (by omega)]
      have := (hDc (o - (P + N)) (by omega)).2.1
      omega
    · rw [List.length_append, List.length_append, List.length_append, hl1, hl2, hl3, hl4]
      unfold layer5
      refine GOK_map _ _ (fun r hr' => ?_)
      have ew : N + (0 + (2 + N + V * bs.length + V) + r) = baseCL N bs.length V + r := by
        unfold baseCL baseNV
        omega
      rw [ew, hh, h_cl N V bs gc.length d0 Dc r hr']
      obtain ⟨g1, g2⟩ := hgc gc[r] (List.getElem_mem hr')
      refine ⟨fun u hu _ => ?_, by omega⟩
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        have hpN := g1 p hp
        unfold guardW
        split_ifs
        · rw [h_in N V bs gc.length d0 Dc _ hpN]
          omega
        · rw [h_c N V bs gc.length d0 Dc _ (by omega) (by omega)]
          omega
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        have hpV := g2 p hp
        unfold litW
        split_ifs
        · rw [h_nv N V bs gc.length d0 Dc _ hpV]
        · unfold valW
          rw [h_copy N V bs gc.length d0 Dc p.1 _ hpV (by omega)]
          have := (hDc (o - (P + N)) (by omega)).2.1
          omega
    · rw [List.length_append, List.length_append, List.length_append, List.length_append, hl1,
        hl2, hl3, hl4, hl5]
      unfold layer6
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      have ew : N + (0 + (2 + N + V * bs.length + V + gc.length) + 0)
          = baseCL N bs.length V + gc.length := by
        unfold baseCL baseNV
        omega
      rw [ew, hh, h_out N V bs gc.length d0 Dc]
      refine ⟨fun u hu _ => ?_, by omega⟩
      simp only [List.getElem_cons_zero] at hu
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hu
      rw [h_cl N V bs gc.length d0 Dc r (List.mem_range.mp hr')]
  have hd := dep_le (outC N P V pre bs o gc) N h
    (fun k hk i hi hlt => by
      have := (key k hk).1 i hi (by rw [Nat.zero_add]; exact hlt)
      rw [Nat.zero_add] at this
      exact this)
    (fun k hk => by
      have := (key k hk).2
      rw [Nat.zero_add] at this
      exact this)
    (outC N P V pre bs o gc).output (by
      have := outC_output N P V pre bs o gc
      omega)
  have e : h (outC N P V pre bs o gc).output = d0 + 4 := by
    rw [hh]
    exact h_out N V bs gc.length d0 Dc
  rw [e] at hd
  exact hd

end facts

end SP88

-- ===== TAB.lean =====
/-!
# Side project 88: the tableau of the house library, as a function of the last input bits

On `PEqualNP.Outside.L_lib_25639` (`Micro`, `Cook`).

* `dec_tableau`: a polynomial-time relation on pairs gives a code and a time polynomial.
* `asg_sat`, `acc_of_sat`: the tableau with no witness cells is satisfied by the run's
  assignment when the code accepts, and satisfiable only then.
* `tab_guard`: for an input `pz ++ zsOf i`, the tableau is satisfied iff every clause of the two
  reference tableaux (all bits of `i` zero, all one) whose guard holds is satisfied.
-/

namespace SP88

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search PEqualNP.Library

/-- The input symbols of a word. -/
def zsOf (y : List Bool) : List ℕ := y.map (fun b => cond b 1 0)

theorem zsOf_length (y : List Bool) : (zsOf y).length = y.length := by
  unfold zsOf
  simp

theorem zs_lt (y : List Bool) : ∀ z ∈ zsOf y, z < 4 := by
  intro z hz
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
  cases b <;> simp

theorem asg_sat (c : Code) (zs : List ℕ) (T : ℕ) (h : c.outputsWithin zs T [1]) :
    CNF.eval (Cpl.asg c zs) (tableau c zs 0 T) = true := by
  unfold CNF.eval tableau
  rw [List.all_eq_true]
  intro cl hcl
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with (hcl | ⟨t, ht, hcl⟩) | hcl
  · have := Cpl.init_ok c zs [] 0 _ (by simp) cl hcl
    simpa using this
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_51
  · refine Cpl.step_ok c _ t _ _ ?_ cl hcl
    unfold cellsOf
    omega
  · exact Cpl.final_ok c _ _ T h cl hcl

private theorem wm__gh_jkivilin_8c93b36e_51 : True := trivial

theorem acc_of_sat (c : Code) (zs : List ℕ) (T : ℕ) (hz : ∀ z ∈ zs, z < 4)
    (h : Satisfiable (tableau c zs 0 T)) : c.outputsWithin zs T [1] := by
  obtain ⟨w, hw, ho⟩ := accepts_of_sat c zs 0 T hz h
  have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hw0
  simpa using ho

/-- A polynomial-time relation with empty second component, as a code with a time bound. -/
theorem dec_tableau (fR : List Bool × List Bool → Bool)
    (h : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    ∃ (c : Code) (q : Polynomial ℕ), ∀ y : List Bool,
      (fR (y, []) = true ↔ c.outputsWithin (zsOf y) (q.eval y.length) [1]) := by
  obtain ⟨cR⟩ := h
  obtain ⟨c, d, hc⟩ := compile cR.tm cR.inputAlphabet cR.outputAlphabet
  have hrun : ∀ y : List Bool, ∃ n, n ≤ cR.time.eval y.length ∧
      c.outputsWithin (zsOf y) (d * n + d) [bitCode (fR (y, []))] := by
    intro y
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cR.time.eval (encodePair (y, ([] : List Bool))).length ∧
        (flip bind (Turing.TM2.step cR.tm.m))^[n]
          (some (Turing.initList cR.tm
            ((encodePair (y, ([] : List Bool))).map cR.inputAlphabet.invFun))) =
        some (Turing.haltList cR.tm [cR.outputAlphabet.invFun (fR (y, []))]) :=
      ⟨(cR.outputsFun (y, [])).steps, (cR.outputsFun (y, [])).steps_le_m,
        (cR.outputsFun (y, [])).evals_in_steps⟩
    have h := hc (encodePair (y, [])) (fR (y, [])) n hev
    rw [map_symIn_encodePair] at h
    refine ⟨n, by simpa [encodePair] using hn, by simpa [zsOf] using h⟩
  refine ⟨c, Polynomial.C d * cR.time + Polynomial.C d, fun y => ?_⟩
  have hq : (Polynomial.C d * cR.time + Polynomial.C d).eval y.length
      = d * cR.time.eval y.length + d := by simp
  obtain ⟨n, hn, ho⟩ := hrun y
  have hle : d * n + d ≤ d * cR.time.eval y.length + d :=
    Nat.add_le_add_right (Nat.mul_le_mul_left d hn) d
  rw [hq]
  have ho' := Code.outputsWithin_mono c _ hle _ ho
  constructor
  · intro hf
    rw [hf] at ho'
    simpa [bitCode] using ho'
  · intro h1
    have heq : [1] = [bitCode (fR (y, []))] := h1.2.symm.trans ho'.2
    cases hb : fR (y, []) with
    | true => rfl
    | false =>
      rw [hb] at heq
      simp [bitCode] at heq

/-! ## The tableau in four parts -/

/-- Before the input cells: program counter, state, the other stacks. -/
noncomputable def tabA (c : Code) (n T : ℕ) : CNF :=
  [imp [] (vP 0 (c.pc₀ + 1)), imp [] (vQ 0 c.state₀)]
  ++ ((List.range c.nstk).flatMap fun k =>
    if k = c.kin then [] else (List.range (cellsOf n 0 T)).map fun j => imp [] (vC 0 k j 0))

/-- The input cells of the prefix. -/
noncomputable def tabP (c : Code) (pz : List ℕ) : CNF :=
  (List.range pz.length).map fun j => imp [] (vC 0 c.kin j (pz.getD j 0 + 1))

/-- The input cells of the suffix. -/
noncomputable def tabS (c : Code) (Py : ℕ) (s : List ℕ) : CNF :=
  (List.range s.length).map fun j => imp [] (vC 0 c.kin (Py + j) (s.getD j 0 + 1))

/-- After the input cells: the blank cells, the steps, the end. -/
noncomputable def tabB (c : Code) (n T : ℕ) : CNF :=
  (if c.kin < c.nstk then
    (List.range (cellsOf n 0 T)).map fun j => imp [] (vC 0 c.kin (n + 0 + j) 0) else [])
  ++ ((List.range T).flatMap fun t => stepClauses c.nstk (cellsOf n 0 T) (bound c) c.prog t)
  ++ finalClauses c (bound c) T

theorem tab_split (c : Code) (pz s : List ℕ) (T : ℕ) (h : c.kin < c.nstk) :
    tableau c (pz ++ s) 0 T
      = (tabA c (pz.length + s.length) T ++ tabP c pz) ++ tabS c pz.length s
        ++ tabB c (pz.length + s.length) T := by
  have hin : (List.range (pz ++ s).length).map
      (fun j => imp [] (vC 0 c.kin j ((pz ++ s).getD j 0 + 1))) = tabP c pz ++ tabS c pz.length s := by
    unfold tabP tabS
    rw [List.length_append, List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j hj
      rw [List.getD_append _ _ _ _ (List.mem_range.mp hj)]
    · apply List.map_congr_left
      intro j _
      show imp [] (vC 0 c.kin (pz.length + j) ((pz ++ s).getD (pz.length + j) 0 + 1)) = _
      rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  unfold tableau initClauses tabA tabB
  rw [SP88.ifp _ _ _ h, SP88.ifp _ _ _ h, hin, List.length_append]
  simp [List.append_assoc]

theorem tab_nosplit (c : Code) (zs : List ℕ) (T : ℕ) (h : ¬ c.kin < c.nstk) :
    tableau c zs 0 T = tabA c zs.length T ++ tabB c zs.length T := by
  unfold tableau initClauses tabA tabB
  rw [SP88.ifn _ _ _ h, SP88.ifn _ _ _ h]
  simp [List.append_assoc]

/-! ## Guards -/

theorem all_iff_getD {γ : Type} (p : γ → Bool) (d : γ) (l : List γ) :
    l.all p = true ↔ ∀ r, r < l.length → p (l.getD r d) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h r hr
    rw [List.getD_eq_getElem _ _ hr]
    exact h _ (List.getElem_mem hr)
  · intro h a ha
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha
    have := h r hr
    rwa [List.getD_eq_getElem _ _ hr] at this

/-- A list with a zone that depends on bits: it satisfies `p` everywhere iff the two reference
lists do wherever their guards hold. -/
theorem guard_list {γ : Type} (p : γ → Bool) (d : γ) (A B F0 F1 Fi : List γ) (n : ℕ)
    (cnd : ℕ → Bool) (h0 : F0.length = n) (h1 : F1.length = n) (hi : Fi.length = n)
    (hF : ∀ j, j < n → Fi.getD j d = if cnd j = true then F1.getD j d else F0.getD j d) :
    (A ++ Fi ++ B).all p = true ↔ ∀ r, r < (A ++ F0 ++ B).length →
      ((if A.length ≤ r ∧ r < A.length + n then !(cnd (r - A.length)) else true) = true →
        p ((A ++ F0 ++ B).getD r d) = true) ∧
      ((if A.length ≤ r ∧ r < A.length + n then cnd (r - A.length) else true) = true →
        p ((A ++ F1 ++ B).getD r d) = true) := by
  have hlen : ∀ F : List γ, F.length = n → (A ++ F ++ B).length = A.length + n + B.length := by
    intro F hF'
    rw [List.length_append, List.length_append, hF']
  have hget : ∀ F : List γ, F.length = n → ∀ r,
      (A ++ F ++ B).getD r d = if r < A.length then A.getD r d
        else if r < A.length + n then F.getD (r - A.length) d
        else B.getD (r - A.length - n) d := by
    intro F hF' r
    by_cases a1 : r < A.length
    · rw [SP88.ifp _ _ _ a1, List.append_assoc, List.getD_append _ _ _ _ a1]
    · rw [SP88.ifn _ _ _ a1]
      by_cases a2 : r < A.length + n
      · rw [SP88.ifp _ _ _ a2, List.getD_append _ _ _ _ (by rw [List.length_append, hF']; exact a2),
          List.getD_append_right _ _ _ _ (by omega)]
      · rw [SP88.ifn _ _ _ a2,
          List.getD_append_right _ _ _ _ (by rw [List.length_append, hF']; omega),
          List.length_append, hF', Nat.sub_add_eq]
  rw [all_iff_getD p d, hlen Fi hi, hlen F0 h0]
  constructor
  · intro h r hr
    have hr' := h r hr
    rw [hget Fi hi] at hr'
    rw [hget F0 h0, hget F1 h1]
    by_cases a1 : r < A.length
    · rw [SP88.ifp _ _ _ a1] at hr' ⊢
      rw [SP88.ifp _ _ _ a1]
      exact ⟨fun _ => hr', fun _ => hr'⟩
    · rw [SP88.ifn _ _ _ a1] at hr' ⊢
      rw [SP88.ifn _ _ _ a1]
      by_cases a2 : r < A.length + n
      · have hz : A.length ≤ r ∧ r < A.length + n := ⟨by omega, a2⟩
        rw [SP88.ifp _ _ _ a2, hF _ (by omega)] at hr'
        rw [SP88.ifp _ _ _ a2, SP88.ifp _ _ _ a2]
        simp only [hz, and_self, ↓reduceIte]
        cases hc : cnd (r - A.length) with
        | true =>
          rw [hc] at hr'
          exact ⟨fun hx => by simp at hx, fun _ => by simpa using hr'⟩
        | false =>
          rw [hc] at hr'
          exact ⟨fun _ => by simpa using hr', fun hx => by simp at hx⟩
      · rw [SP88.ifn _ _ _ a2] at hr' ⊢
        rw [SP88.ifn _ _ _ a2]
        exact ⟨fun _ => hr', fun _ => hr'⟩
  · intro h r hr
    obtain ⟨g0, g1⟩ := h r hr
    rw [hget F0 h0] at g0
    rw [hget F1 h1] at g1
    rw [hget Fi hi]
    by_cases a1 : r < A.length
    · rw [SP88.ifp _ _ _ a1] at g0 ⊢
      exact g0 (by rw [SP88.ifn _ _ _ (by omega)])
    · rw [SP88.ifn _ _ _ a1] at g0 g1 ⊢
      by_cases a2 : r < A.length + n
      · rw [SP88.ifp _ _ _ a2] at g0 g1 ⊢
        rw [SP88.ifp _ _ _ (⟨by omega, a2⟩ : A.length ≤ r ∧ _)] at g0 g1
        rw [hF _ (by omega)]
        cases hc : cnd (r - A.length) with
        | true =>
          rw [hc] at g1
          simpa using g1 rfl
        | false =>
          rw [hc] at g0
          simpa using g0 rfl
      · rw [SP88.ifn _ _ _ a2] at g0 ⊢
        exact g0 (by rw [SP88.ifn _ _ _ (by omega)])

theorem tabS_getD (c : Code) (Py : ℕ) (s : List ℕ) (j : ℕ) (hj : j < s.length) :
    (tabS c Py s).getD j [] = imp [] (vC 0 c.kin (Py + j) (s.getD j 0 + 1)) := by
  unfold tabS
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-- Where the input cells of the suffix start in the clause list. -/
noncomputable def offS (c : Code) (Py N T : ℕ) : ℕ := (tabA c (Py + N) T).length + Py

/-- The guard of clause `r` for the reference input with all suffix bits equal to `s`. -/
noncomputable def guardB (c : Code) (Py N T : ℕ) (i : List Bool) (s : Bool) (r : ℕ) : Bool :=
  if c.kin < c.nstk ∧ offS c Py N T ≤ r ∧ r < offS c Py N T + N
  then (i.getD (r - offS c Py N T) false == s) else true

/-- The tableau of `pz ++ zsOf i` against the two reference tableaux. -/
theorem tab_guard (c : Code) (pz : List ℕ) (i : List Bool) (T : ℕ) (σ : Assignment) :
    CNF.eval σ (tableau c (pz ++ zsOf i) 0 T) = true ↔
      ∀ r, r < (tableau c (pz ++ List.replicate i.length 0) 0 T).length →
        (guardB c pz.length i.length T i false r = true →
          Clause.eval σ ((tableau c (pz ++ List.replicate i.length 0) 0 T).getD r []) = true) ∧
        (guardB c pz.length i.length T i true r = true →
          Clause.eval σ ((tableau c (pz ++ List.replicate i.length 1) 0 T).getD r []) = true) := by
  by_cases h : c.kin < c.nstk
  · have e0 := tab_split c pz (List.replicate i.length 0) T h
    have e1 := tab_split c pz (List.replicate i.length 1) T h
    have ei := tab_split c pz (zsOf i) T h
    rw [List.length_replicate] at e0 e1
    rw [zsOf_length] at ei
    rw [e0, e1, ei]
    have key := guard_list (Clause.eval σ) ([] : Clause)
      (tabA c (pz.length + i.length) T ++ tabP c pz) (tabB c (pz.length + i.length) T)
      (tabS c pz.length (List.replicate i.length 0)) (tabS c pz.length (List.replicate i.length 1))
      (tabS c pz.length (zsOf i)) i.length (fun j => i.getD j false)
      (by simp [tabS]) (by simp [tabS]) (by simp [tabS, zsOf]) (fun j hj => by
        have hz : (zsOf i).getD j 0 = cond (i.getD j false) 1 0 := by
          unfold zsOf
          rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
          simp
        rw [tabS_getD c _ _ j (by rw [zsOf_length]; exact hj),
          tabS_getD c _ _ j (by rw [List.length_replicate]; exact hj),
          tabS_getD c _ _ j (by rw [List.length_replicate]; exact hj), hz,
          List.getD_replicate _ hj, List.getD_replicate _ hj]
        cases i.getD j false <;> rfl)
    have hoff : (tabA c (pz.length + i.length) T ++ tabP c pz).length
        = offS c pz.length i.length T := by
      unfold offS tabP
      simp
    rw [hoff] at key
    unfold CNF.eval
    rw [key]
    apply forall_congr'
    intro r
    apply imp_congr_right
    intro _
    unfold guardB
    have hg : ∀ s : Bool, (if c.kin < c.nstk ∧ offS c pz.length i.length T ≤ r
        ∧ r < offS c pz.length i.length T + i.length
        then (i.getD (r - offS c pz.length i.length T) false == s) else true)
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_52
        = (if offS c pz.length i.length T ≤ r ∧ r < offS c pz.length i.length T + i.length
          then (i.getD (r - offS c pz.length i.length T) false == s) else true) := by
      intro s
      by_cases a : offS c pz.length i.length T ≤ r ∧ r < offS c pz.length i.length T + i.length
      · rw [SP88.ifp _ _ _ a, SP88.ifp _ _ _ (⟨h, a⟩ : c.kin < c.nstk ∧ _)]
      · rw [SP88.ifn _ _ _ a, SP88.ifn _ _ _ (fun hx => a hx.2)]
    rw [hg false, hg true]
    have hb : ∀ b : Bool, (b == false) = !b := fun b => by cases b <;> rfl
    have hb' : ∀ b : Bool, (b == true) = b := fun b => by cases b <;> rfl
    simp only [hb, hb']
  · have e0 := tab_nosplit c (pz ++ List.replicate i.length 0) T h
    have e1 := tab_nosplit c (pz ++ List.replicate i.length 1) T h
    have ei := tab_nosplit c (pz ++ zsOf i) T h
    simp only [List.length_append, List.length_replicate, zsOf_length] at e0 e1 ei
    rw [e0, e1, ei]
    unfold CNF.eval
    rw [all_iff_getD (Clause.eval σ) ([] : Clause)]
    apply forall_congr'
    intro r
    apply imp_congr_right
    intro _
    unfold guardB
    rw [SP88.ifn _ _ _ (fun hx => h hx.1), SP88.ifn _ _ _ (fun hx => h hx.1)]
    simp

end SP88

-- ===== BR.lean =====
/-!
# Side project 88: the two copies of the micro-machine agree

`Outside/L_lib_25639` (`Micro`) and `Library/Universal/IM` define the same machine on two
copies of the types. `run_conv` moves a run from the first to the second, where the
polynomial-time step on strings (`sstep`) lives.
-/

namespace SP88

open PEqualNP.Outside.L_lib_25639

/-- An instruction, in the library's inductive type. -/
def convI : Micro.Instr → PEqualNP.Library.Universal.Instr
  | (Sum.inl ⟨k, tbl, next⟩) => .push k tbl next
  | (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩)) => .pop k tbl w next
  | (Sum.inr (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩))) => .peek k tbl w next
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next⟩)))) => .load tbl next
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, n1, n2⟩))))) => .branch tbl n1 n2
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl)))))) => .goto tbl
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => .halt

private theorem wm__gh_jkivilin_8c93b36e_52 : True := trivial

def convC (c : Micro.Cfg) : PEqualNP.Library.Universal.Cfg := ⟨c.1, c.2.1, c.2.2⟩

noncomputable def convCode (c : Micro.Code) : PEqualNP.Library.Universal.Code :=
  ⟨c.prog.map convI, c.nstk, c.pc₀, c.state₀, c.kin, c.kout⟩

theorem topIndex_conv (st : List ℕ) :
    PEqualNP.Library.Universal.topIndex st = Micro.topIndex st := by
  cases st <;> rfl

theorem exec_conv (i : Micro.Instr) (v : ℕ) (S : List (List ℕ)) :
    PEqualNP.Library.Universal.exec (convI i) v S = convC (Micro.exec i v S) := by
  rcases i with ⟨k, tbl, next⟩ | ⟨k, tbl, w, next⟩ | ⟨k, tbl, w, next⟩ | ⟨tbl, next⟩
    | ⟨tbl, n, m⟩ | tbl | ⟨⟩ <;>
    simp [convI, convC, PEqualNP.Library.Universal.exec, Micro.exec, topIndex_conv]

theorem step_conv (P : List Micro.Instr) (c : Micro.Cfg) :
    PEqualNP.Library.Universal.step (P.map convI) (convC c) = convC (Micro.step P c) := by
  obtain ⟨pc, v, S⟩ := c
  cases pc with
  | none => rfl
  | some n =>
    cases h : P[n]? with
    | none =>
      simp [PEqualNP.Library.Universal.step, Micro.step, convC, h]
    | some i =>
      have := exec_conv i v S
      simp [PEqualNP.Library.Universal.step, Micro.step, convC, h] at this ⊢
      exact this

theorem run_conv (c : Micro.Code) (input : List ℕ) (t : ℕ) :
    (convCode c).run input t = convC (c.run input t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (PEqualNP.Library.Universal.step (c.prog.map convI))^[t + 1] _ = _
    rw [Function.iterate_succ_apply']
    have ih' : (PEqualNP.Library.Universal.step (c.prog.map convI))^[t]
        ((convCode c).init input) = convC (c.run input t) := ih
    rw [ih', step_conv]
    show _ = convC ((Micro.step c.prog)^[t + 1] (c.init input))
    rw [Function.iterate_succ_apply']
    rfl

end SP88

-- ===== SIM.lean =====
/-!
# Side project 88: the value of a tableau variable, read off the simulated run

Strings only. `lstarD c y qf` decodes a query (the flipped, padded bits of a variable) and
answers from the configuration after `t` string-level steps; `lstarD_spec`: on the code of
`uvar l` it is `Cpl.asg c (zsOf y) (uvar l)`, for every list `l`.
-/

namespace SP88

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words

local notation "Uhd" => PEqualNP.Library.Universal.hd
local notation "UdropN" => PEqualNP.Library.Universal.dropN
local notation "UtakeL" => PEqualNP.Library.Universal.takeL
local notation "UdropL" => PEqualNP.Library.Universal.dropL
local notation "UencLL" => PEqualNP.Library.Universal.encLL
local notation "UencNs" => PEqualNP.Library.Universal.encNs
local notation "UencCfg" => PEqualNP.Library.Universal.encCfg
local notation "Usstep" => PEqualNP.Library.Universal.sstep

/-! ## Codes of lists of numbers -/

/-- Each number in unary, closed by `false`. -/
def codeL (l : List ℕ) : List Bool := l.flatMap (fun a => List.replicate a true ++ [false])

theorem codeL_cons (a : ℕ) (l : List ℕ) :
    codeL (a :: l) = List.replicate a true ++ false :: codeL l := by
  simp [codeL]

/-- The flipped bits of `uvar l`, padded. -/
theorem flip_bits (l : List ℕ) (p : ℕ) :
    ((uvar l).bits ++ List.replicate p false).map not = codeL l ++ List.replicate p true := by
  rw [Words.bits_uvar]
  unfold codeL
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.map_append, List.map_replicate,
      List.map_cons, List.map_nil, Bool.not_false, Bool.not_true] at ih ⊢
    rw [ih]

theorem hd_code (a : ℕ) (r : List Bool) :
    Uhd (List.replicate a true ++ false :: r) = List.replicate a true :=
  PEqualNP.Library.Universal.hd_un a r

theorem dropN_code (a : ℕ) (r : List Bool) :
    UdropN (List.replicate a true ++ false :: r) = r :=
  PEqualNP.Library.Universal.dropN_un a r

theorem dropN_nil : UdropN ([] : List Bool) = [] := rfl

theorem dropN_iter_nil (j : ℕ) : UdropN^[j] ([] : List Bool) = [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, dropN_nil, ih]

theorem dropN_iter_code (p : ℕ) : ∀ (j : ℕ) (l : List ℕ), j ≤ l.length →
    UdropN^[j] (codeL l ++ List.replicate p true) = codeL (l.drop j) ++ List.replicate p true
  | 0, _, _ => rfl
  | j + 1, [], h => by simp at h
  | j + 1, a :: l, h => by
    rw [Function.iterate_succ_apply, codeL_cons, List.append_assoc, List.cons_append,
      dropN_code, dropN_iter_code p j l (by simpa using h)]
    rfl

theorem code_all (l : List ℕ) (p : ℕ) :
    (codeL l ++ List.replicate p true).all id = decide (l = []) := by
  cases l with
  | nil => simp [codeL]
  | cons a l => simp [codeL_cons]

/-- Field `j` of a code. -/
def fld (j : ℕ) (qf : List Bool) : ℕ := (Uhd (UdropN^[j] qf)).length

theorem fld_code (l : List ℕ) (p j : ℕ) (hj : j < l.length) :
    fld j (codeL l ++ List.replicate p true) = l[j] := by
  unfold fld
  rw [dropN_iter_code p j l hj.le, List.drop_eq_getElem_cons hj, codeL_cons, List.append_assoc,
    List.cons_append, hd_code, List.length_replicate]

theorem fld3 (a b t p : ℕ) :
    fld 0 (codeL [a, b, t] ++ List.replicate p true) = a ∧
    fld 1 (codeL [a, b, t] ++ List.replicate p true) = b ∧
    fld 2 (codeL [a, b, t] ++ List.replicate p true) = t :=
  ⟨fld_code _ p 0 (by simp), fld_code _ p 1 (by simp), fld_code _ p 2 (by simp)⟩

theorem fld5 (a k x j t p : ℕ) :
    fld 0 (codeL [a, k, x, j, t] ++ List.replicate p true) = a ∧
    fld 1 (codeL [a, k, x, j, t] ++ List.replicate p true) = k ∧
    fld 2 (codeL [a, k, x, j, t] ++ List.replicate p true) = x ∧
    fld 3 (codeL [a, k, x, j, t] ++ List.replicate p true) = j ∧
    fld 4 (codeL [a, k, x, j, t] ++ List.replicate p true) = t :=
  ⟨fld_code _ p 0 (by simp), fld_code _ p 1 (by simp), fld_code _ p 2 (by simp),
    fld_code _ p 3 (by simp), fld_code _ p 4 (by simp)⟩

/-- The code has exactly `n` fields. -/
def okF (n : ℕ) (qf : List Bool) : Bool :=
  (List.range n).all (fun j => !((UdropN^[j] qf).all id)) && (UdropN^[n] qf).all id

theorem okF_code (l : List ℕ) (p n : ℕ) (hn : 1 ≤ n) :
    okF n (codeL l ++ List.replicate p true) = decide (l.length = n) := by
  unfold okF
  by_cases h : l.length = n
  · rw [decide_eq_true h]
    subst h
    rw [dropN_iter_code p l.length l (le_refl _), List.drop_length, code_all]
    simp only [decide_true, Bool.and_true, List.all_eq_true, List.mem_range]
    intro j hj
    rw [dropN_iter_code p j l hj.le, code_all]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hc
    have := congrArg List.length hc
    simp at this
    omega
  · rw [decide_eq_false h]
    rw [Bool.and_eq_false_iff]
    by_cases hlt : l.length < n
    · left
      rw [List.all_eq_false]
      refine ⟨l.length, List.mem_range.mpr hlt, ?_⟩
      rw [dropN_iter_code p l.length l (le_refl _), List.drop_length, code_all]
      simp
    · right
      rw [dropN_iter_code p n l (by omega), code_all]
      simp only [decide_eq_false_iff_not]
      intro hc
      have := congrArg List.length hc
      simp at this
      omega

/-! ## The encoded run -/

/-- The configuration after `t` steps, as a string. -/
noncomputable def Erun (c : Code) (y : List Bool) (t : ℕ) : List Bool :=
  Usstep^[t] (UencCfg (convCode c).prog ((convCode c).init (zsOf y)))

theorem Erun_spec (c : Code) (y : List Bool) (t : ℕ) :
    Erun c y t = UencCfg (convCode c).prog (convC (c.run (zsOf y) t)) := by
  unfold Erun
  rw [PEqualNP.Library.Universal.sstep_iter, ← run_conv]
  rfl

noncomputable def pcLen (w : List Bool) : ℕ := (unpair (unpair w).2).1.length

noncomputable def stLen (w : List Bool) : ℕ := (unpair (unpair (unpair w).2).2).1.length

noncomputable def stkW (w : List Bool) : List Bool := (unpair (unpair (unpair w).2).2).2

noncomputable def cellLen (w : List Bool) (k j : ℕ) : ℕ :=
  (Uhd (UdropN^[j] (UtakeL (UdropL^[k] (stkW w))))).length

-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_53
private theorem wm__gh_jkivilin_8c93b36e_53 : True := trivial

theorem pairB_conv (a b : List Bool) : PEqualNP.Library.Universal.pairB a b = pairB a b := rfl

theorem encCfg_parts (P : List PEqualNP.Library.Universal.Instr)
    (cfg : PEqualNP.Library.Universal.Cfg) :
    pcLen (UencCfg P cfg) = (PEqualNP.Library.Universal.encPc cfg.pc).length ∧
    stLen (UencCfg P cfg) = cfg.state ∧ stkW (UencCfg P cfg) = UencLL cfg.stk := by
  unfold pcLen stLen stkW PEqualNP.Library.Universal.encCfg
  simp only [pairB_conv, unpairB_pairB]
  refine ⟨trivial, ?_, trivial⟩
  show (PEqualNP.Library.Universal.un cfg.state).length = cfg.state
  unfold PEqualNP.Library.Universal.un
  simp

theorem encPc_len (o : Option ℕ) : (PEqualNP.Library.Universal.encPc o).length = pcCode o := by
  cases o with
  | none => rfl
  | some n => simp [PEqualNP.Library.Universal.encPc, PEqualNP.Library.Universal.un, pcCode]

theorem pcLen_run (c : Code) (y : List Bool) (t : ℕ) :
    pcLen (Erun c y t) = pcCode (c.run (zsOf y) t).pc := by
  rw [Erun_spec, (encCfg_parts _ _).1]
  exact encPc_len _

theorem stLen_run (c : Code) (y : List Bool) (t : ℕ) :
    stLen (Erun c y t) = (c.run (zsOf y) t).state := by
  rw [Erun_spec, (encCfg_parts _ _).2.1]
  rfl

theorem cell_spec (S : List (List ℕ)) (k j : ℕ) :
    (Uhd (UdropN^[j] (UtakeL (UdropL^[k] (UencLL S))))).length = Cpl.cellOf (S.getD k []) j := by
  rw [PEqualNP.Library.Universal.dropL_iter_encLL]
  have hk : S.getD k [] = (S.drop k).headD [] := by
    rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
  rw [hk]
  cases S.drop k with
  | nil =>
    show (Uhd (UdropN^[j] (UtakeL []))).length = _
    rw [PEqualNP.Library.Universal.takeL_nil, dropN_iter_nil]
    simp [PEqualNP.Library.Universal.hd, Cpl.cellOf]
  | cons l r =>
    rw [PEqualNP.Library.Universal.encLL_cons, PEqualNP.Library.Universal.takeL_encNs,
      PEqualNP.Library.Universal.dropN_iter_encNs, List.headD_cons]
    unfold Cpl.cellOf
    by_cases hj : j < l.length
    · rw [List.drop_eq_getElem_cons hj, PEqualNP.Library.Universal.encNs_cons,
        PEqualNP.Library.Universal.encN, List.append_assoc, List.singleton_append,
        PEqualNP.Library.Universal.hd_un, List.getElem?_eq_getElem hj]
      show (PEqualNP.Library.Universal.un (l[j] + 1)).length = _
      unfold PEqualNP.Library.Universal.un
      simp
    · rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]
      simp [PEqualNP.Library.Universal.encNs, PEqualNP.Library.Universal.hd]

theorem cellLen_run (c : Code) (y : List Bool) (t k j : ℕ) :
    cellLen (Erun c y t) k j = Cpl.cellOf ((c.run (zsOf y) t).stk.getD k []) j := by
  unfold cellLen
  rw [Erun_spec, (encCfg_parts _ _).2.2]
  exact cell_spec _ k j

/-! ## The decision -/

/-- The value of the variable coded by `qf` in the run on `y`. -/
noncomputable def lstarD (c : Code) (y qf : List Bool) : Bool :=
  if fld 0 qf = 0 then okF 3 qf && decide (pcLen (Erun c y (fld 2 qf)) = fld 1 qf)
  else if fld 0 qf = 1 then okF 3 qf && decide (stLen (Erun c y (fld 2 qf)) = fld 1 qf)
  else if fld 0 qf = 2 then
    okF 5 qf && decide (cellLen (Erun c y (fld 4 qf)) (fld 1 qf) (fld 3 qf) = fld 2 qf)
  else false

theorem lstarD_spec (c : Code) (y : List Bool) (l : List ℕ) (p : ℕ) :
    lstarD c y (codeL l ++ List.replicate p true) = Cpl.asg c (zsOf y) (uvar l) := by
  have key : lstarD c y (codeL l ++ List.replicate p true) = true ↔ Cpl.Holds c (zsOf y) (uvar l) := by
    unfold lstarD Cpl.Holds
    constructor
    · intro h
      by_cases k0 : fld 0 (codeL l ++ List.replicate p true) = 0
      · rw [SP88.ifp _ _ _ k0, Bool.and_eq_true, okF_code l p 3 (by norm_num)] at h
        obtain ⟨h1, h2⟩ := h
        have hl : l.length = 3 := by simpa using h1
        obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = [a, b, t] := by
          match l, hl with
          | [a, b, t], _ => exact ⟨a, b, t, rfl⟩
        rw [fld_code _ p 0 (by simp)] at k0
        rw [fld_code _ p 1 (by simp), fld_code _ p 2 (by simp), pcLen_run] at h2
        have h3 : pcCode (c.run (zsOf y) t).pc = b := by simpa using h2
        have ka : a = 0 := k0
        subst ka
        exact ⟨t, Or.inl (by rw [h3]; rfl)⟩
      · rw [SP88.ifn _ _ _ k0] at h
        by_cases k1 : fld 0 (codeL l ++ List.replicate p true) = 1
        · rw [SP88.ifp _ _ _ k1, Bool.and_eq_true, okF_code l p 3 (by norm_num)] at h
          obtain ⟨h1, h2⟩ := h
          have hl : l.length = 3 := by simpa using h1
          obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = [a, b, t] := by
            match l, hl with
            | [a, b, t], _ => exact ⟨a, b, t, rfl⟩
          rw [fld_code _ p 0 (by simp)] at k1
          rw [fld_code _ p 1 (by simp), fld_code _ p 2 (by simp), stLen_run] at h2
          have h3 : (c.run (zsOf y) t).state = b := by simpa using h2
          have ka : a = 1 := k1
          subst ka
          exact ⟨t, Or.inr (Or.inl (by rw [h3]; rfl))⟩
        · rw [SP88.ifn _ _ _ k1] at h
          by_cases k2 : fld 0 (codeL l ++ List.replicate p true) = 2
          · rw [SP88.ifp _ _ _ k2, Bool.and_eq_true, okF_code l p 5 (by norm_num)] at h
            obtain ⟨h1, h2⟩ := h
            have hl : l.length = 5 := by simpa using h1
            obtain ⟨a, k, x, j, t, rfl⟩ : ∃ a k x j t, l = [a, k, x, j, t] := by
              match l, hl with
              | [a, k, x, j, t], _ => exact ⟨a, k, x, j, t, rfl⟩
            rw [fld_code _ p 0 (by simp)] at k2
            rw [fld_code _ p 1 (by simp), fld_code _ p 2 (by simp), fld_code _ p 3 (by simp),
              fld_code _ p 4 (by simp), cellLen_run] at h2
            have h3 : Cpl.cellOf ((c.run (zsOf y) t).stk.getD k []) j = x := by simpa using h2
            have ka : a = 2 := k2
            subst ka
            exact ⟨t, Or.inr (Or.inr ⟨k, j, by rw [h3]; rfl⟩)⟩
          · rw [SP88.ifn _ _ _ k2] at h
            exact absurd h (by simp)
    · rintro ⟨t, h | h | ⟨k, j, h⟩⟩
      · have hl := Cpl.uvar_inj _ _ h
        subst hl
        obtain ⟨f0, f1, f2⟩ := fld3 0 (pcCode (c.run (zsOf y) t).pc) t p
        rw [f0, f1, f2, SP88.ifp _ _ _ rfl, okF_code _ p 3 (by norm_num), pcLen_run]
        simp
      · have hl := Cpl.uvar_inj _ _ h
        subst hl
        obtain ⟨f0, f1, f2⟩ := fld3 1 (c.run (zsOf y) t).state t p
        rw [f0, f1, f2, SP88.ifn _ _ _ (by norm_num), SP88.ifp _ _ _ rfl,
          okF_code _ p 3 (by norm_num), stLen_run]
        simp
      · have hl := Cpl.uvar_inj _ _ h
        subst hl
        obtain ⟨f0, f1, f2, f3, f4⟩ :=
          fld5 2 k (Cpl.cellOf ((c.run (zsOf y) t).stk.getD k []) j) j t p
        rw [f0, f1, f2, f3, f4, SP88.ifn _ _ _ (by norm_num), SP88.ifn _ _ _ (by norm_num),
          SP88.ifp _ _ _ rfl, okF_code _ p 5 (by norm_num), cellLen_run]
        simp
  cases h1 : lstarD c y (codeL l ++ List.replicate p true) with
  | true =>
    symm
    rw [Cpl.asg_iff]
    exact key.mp h1
  | false =>
    symm
    cases h2 : Cpl.asg c (zsOf y) (uvar l) with
    | false => rfl
    | true =>
      rw [Cpl.asg_iff] at h2
      rw [key.mpr h2] at h1
      exact absurd h1 (by simp)

end SP88

-- ===== SIMT.lean =====
/-!
# Side project 88: the decision `lstarD` as a term of the Words calculus
-/

namespace SP88

open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

local notation "Uhd" => PEqualNP.Library.Universal.hd
local notation "UdropN" => PEqualNP.Library.Universal.dropN
local notation "UtakeL" => PEqualNP.Library.Universal.takeL
local notation "UdropL" => PEqualNP.Library.Universal.dropL
local notation "UencLL" => PEqualNP.Library.Universal.encLL
local notation "UencNs" => PEqualNP.Library.Universal.encNs
local notation "UencCfg" => PEqualNP.Library.Universal.encCfg
local notation "Usstep" => PEqualNP.Library.Universal.sstep

variable {α : Type} {e : α → Word}

/-- Iterating a function with a non-increasing measure that bounds its growth. -/
theorem wIterM {g : Word → Word} (hg : WordTime g) (m : Word → ℕ) (a : ℕ)
    (hm : ∀ y, m (g y) ≤ m y) (hgl : ∀ y, (g y).length ≤ y.length + m y)
    (ha : ∀ y, m y ≤ a * y.length + a) {cnt : α → ℕ} {arg : α → Word}
    (hc : N e cnt) (harg : W e arg) : W e (fun x => g^[cnt x] (arg x)) := by
  obtain ⟨cn, hcn, ecn⟩ := hc
  obtain ⟨ar, har, ear⟩ := harg
  exact ⟨_, cpt_iterMeasure hg m a hm hgl ha hcn har, fun x => by
    show g^[(cn (e x)).length] (ar (e x)) = _
    rw [ecn, ear, un_length]⟩

/-- Iterating a function that does not lengthen. -/
theorem wIterL {g : Word → Word} (hg : WordTime g) (hgl : ∀ y, (g y).length ≤ y.length)
    {cnt : α → ℕ} {arg : α → Word} (hc : N e cnt) (harg : W e arg) :
    W e (fun x => g^[cnt x] (arg x)) :=
  wIterM hg (fun _ => 0) 0 (fun _ => le_refl _) (fun y => hgl y) (fun _ => by simp) hc harg

theorem wUhd {f : α → Word} (hf : W e f) : W e (fun x => Uhd (f x)) :=
  wOne hf PEqualNP.Library.Universal.cpt_hd

theorem wUdropN {f : α → Word} (hf : W e f) : W e (fun x => UdropN (f x)) :=
  wOne hf PEqualNP.Library.Universal.cpt_dropN

theorem wUtakeL {f : α → Word} (hf : W e f) : W e (fun x => UtakeL (f x)) :=
  wOne hf PEqualNP.Library.Universal.cpt_takeL

theorem wDropNk {qf : α → Word} (hq : W e qf) : ∀ j : ℕ, W e (fun x => UdropN^[j] (qf x))
  | 0 => hq
  | j + 1 => wEq (wUdropN (wDropNk hq j))
      (fun x => (Function.iterate_succ_apply' UdropN j (qf x)).symm)

theorem nFld {qf : α → Word} (hq : W e qf) (j : ℕ) : N e (fun x => fld j (qf x)) :=
  wLen (wUhd (wDropNk hq j))

theorem bOkF {qf : α → Word} (hq : W e qf) (n : ℕ) : B e (fun x => okF n (qf x)) := by
  have h1 : ∀ k : ℕ, B e (fun x => (List.range k).all
      (fun j => !((UdropN^[j] (qf x)).all id))) := by
    intro k
    induction k with
    | zero => exact wEq (bK true) (fun x => by simp)
    | succ k ih =>
      refine wEq (bAnd ih (bNot (bAll (wDropNk hq k)))) (fun x => ?_)
      dsimp only
      rw [List.range_succ, List.all_append]
      simp
  exact bAnd (h1 n) (bAll (wDropNk hq n))

/-! ## The initial configuration -/

theorem encLL_rep (n : ℕ) : UencLL (List.replicate n []) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, PEqualNP.Library.Universal.encLL_cons, ih]
    rfl

theorem set_rep : ∀ (n k : ℕ) (z : List ℕ), k < n →
    (List.replicate n ([] : List ℕ)).set k z
      = List.replicate k [] ++ z :: List.replicate (n - k - 1) []
  | 0, _, _, h => by omega
  | n + 1, 0, z, _ => by
    rw [List.replicate_succ, List.set_cons_zero]
    simp
  | n + 1, k + 1, z, h => by
    rw [List.replicate_succ, List.set_cons_succ, set_rep n k z (by omega), List.replicate_succ]
    simp

theorem init_stk (c : Code) (zs : List ℕ) :
    UencLL ((List.replicate c.nstk []).set c.kin zs)
      = if c.kin < c.nstk then List.replicate c.kin false
          ++ (UencNs zs ++ false :: List.replicate (c.nstk - c.kin - 1) false)
        else List.replicate c.nstk false := by
  by_cases h : c.kin < c.nstk
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_54
  · rw [SP88.ifp _ _ _ h, set_rep _ _ _ h, PEqualNP.Library.Universal.encLL_append,
      PEqualNP.Library.Universal.encLL_cons, encLL_rep, encLL_rep]
  · rw [SP88.ifn _ _ _ h, List.set_eq_of_length_le (by simp; omega), encLL_rep]

private theorem wm__gh_jkivilin_8c93b36e_54 : True := trivial

theorem encNs_zs (y : List Bool) :
    UencNs (zsOf y) = y.flatMap (fun b => if b = true then [true, true, false] else [true, false]) := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    have e : zsOf (b :: y) = cond b 1 0 :: zsOf y := rfl
    rw [e, PEqualNP.Library.Universal.encNs_cons, ih, List.flatMap_cons]
    cases b <;> rfl

theorem flat_range (l : List Bool) (f : Bool → Word) :
    (List.range l.length).flatMap (fun i => f (l.getD i false)) = l.flatMap f := by
  conv_rhs => rw [← rangeGet l false]
  rw [List.flatMap_map]

theorem wSym {y : α → Word} (hy : W e y) : W e (fun x => UencNs (zsOf (y x))) := by
  refine wEq (wRange (f := fun i x => if (y x).getD i false = true then [true, true, false]
    else [true, false]) (wLen hy) (wIf (bGet (wLift hy) wIndex) (wK _) (wK _))) (fun x => ?_)
  rw [encNs_zs]
  exact flat_range (y x) (fun b => if b = true then [true, true, false] else [true, false])

theorem init_eq (c : Code) (zs : List ℕ) :
    UencCfg (convCode c).prog ((convCode c).init zs)
      = pairB (PEqualNP.Library.Universal.encP (convCode c).prog)
          (pairB (List.replicate (c.pc₀ + 1) true) (pairB (List.replicate c.state₀ true)
            (UencLL ((List.replicate c.nstk []).set c.kin zs)))) := rfl

theorem wInit (c : Code) {y : α → Word} (hy : W e y) :
    W e (fun x => UencCfg (convCode c).prog ((convCode c).init (zsOf (y x)))) := by
  have hstk : W e (fun x => UencLL ((List.replicate c.nstk []).set c.kin (zsOf (y x)))) := by
    by_cases h : c.kin < c.nstk
    · refine wEq (wApp (wK (List.replicate c.kin false))
        (wApp (wSym hy) (wK (false :: List.replicate (c.nstk - c.kin - 1) false)))) (fun x => ?_)
      rw [init_stk, SP88.ifp _ _ _ h]
    · refine wEq (wK (List.replicate c.nstk false)) (fun x => ?_)
      rw [init_stk, SP88.ifn _ _ _ h]
  exact wEq (wPair (wK _) (wPair (wK _) (wPair (wK _) hstk))) (fun x => (init_eq c _).symm)

theorem wErun (c : Code) {y : α → Word} {t : α → ℕ} (hy : W e y) (ht : N e t) :
    W e (fun x => Erun c (y x) (t x)) :=
  wIterM PEqualNP.Library.Universal.cpt_sstep PEqualNP.Library.Universal.smeasure 7
    PEqualNP.Library.Universal.smeasure_sstep PEqualNP.Library.Universal.sstep_length
    PEqualNP.Library.Universal.smeasure_le ht (wInit c hy)

theorem nCell {w : α → Word} {k j : α → ℕ} (hw : W e w) (hk : N e k) (hj : N e j) :
    N e (fun x => cellLen (w x) (k x) (j x)) :=
  wLen (wUhd (wIterL PEqualNP.Library.Universal.cpt_dropN
    PEqualNP.Library.Universal.dropN_length hj
    (wUtakeL (wIterL PEqualNP.Library.Universal.cpt_dropL
      PEqualNP.Library.Universal.dropL_length hk (wSnd (wSnd (wSnd hw)))))))

/-- The decision is polynomial time. -/
theorem bLstar (c : Code) {y qf : α → Word} (hy : W e y) (hq : W e qf) :
    B e (fun x => lstarD c (y x) (qf x)) := by
  have hE2 := wErun c hy (nFld hq 2)
  have hE4 := wErun c hy (nFld hq 4)
  have A0 : B e (fun x => okF 3 (qf x)
      && decide (pcLen (Erun c (y x) (fld 2 (qf x))) = fld 1 (qf x))) :=
    bAnd (bOkF hq 3) (nEq (wLen (wFst (wSnd hE2))) (nFld hq 1))
  have A1 : B e (fun x => okF 3 (qf x)
      && decide (stLen (Erun c (y x) (fld 2 (qf x))) = fld 1 (qf x))) :=
    bAnd (bOkF hq 3) (nEq (wLen (wFst (wSnd (wSnd hE2)))) (nFld hq 1))
  have A2 : B e (fun x => okF 5 (qf x)
      && decide (cellLen (Erun c (y x) (fld 4 (qf x))) (fld 1 (qf x)) (fld 3 (qf x))
        = fld 2 (qf x))) :=
    bAnd (bOkF hq 5) (nEq (nCell hE4 (nFld hq 1) (nFld hq 3)) (nFld hq 2))
  refine wEq (propIf (nEq (nFld hq 0) (nK 0)) A0
    (propIf (nEq (nFld hq 0) (nK 1)) A1 (propIf (nEq (nFld hq 0) (nK 2)) A2 (bK false))))
    (fun x => ?_)
  dsimp only
  unfold lstarD
  split_ifs <;> rfl

end SP88

-- ===== DECW.lean =====
/-!
# Side project 88: witness circuits as raw words

Every word is the code of a circuit of AND, OR, NOT gates of fan-in at most two (`decW`):
a header with a width parameter `M` and the output wire, then records of `4 M + 5` bits (three
operation bits and two wire fields). `validW` tests the wire and size conditions of the
statement. `encW` codes a circuit that satisfies them, up to the normal form of its gates.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Table
open PEqualNP.Outside.L_lib_25639.Words

noncomputable def wM (Wc : Word) : ℕ := (unpair Wc).1.length

noncomputable def wOut (Wc : Word) : ℕ := (unpair (unpair Wc).2).1.length

noncomputable def wBody (Wc : Word) : Word := (unpair (unpair Wc).2).2

/-- The width of a wire field. -/
def wF (M : ℕ) : ℕ := 2 * M + 1

/-- The width of a record. -/
def wR (M : ℕ) : ℕ := 3 + 2 * wF M

noncomputable def wS (Wc : Word) : ℕ := (wBody Wc).length / wR (wM Wc)

noncomputable def recW (Wc : Word) (g : ℕ) : Word :=
  ((wBody Wc).drop (g * wR (wM Wc))).take (wR (wM Wc))

noncomputable def fA (Wc : Word) (g : ℕ) : ℕ :=
  (unpair (((recW Wc g).drop 3).take (wF (wM Wc)))).1.length

noncomputable def fB (Wc : Word) (g : ℕ) : ℕ :=
  (unpair (((recW Wc g).drop (3 + wF (wM Wc))).take (wF (wM Wc)))).1.length

/-- The gate of three operation bits and two wires. -/
def opG (b0 b1 b2 : Bool) (a b : ℕ) : Gate :=
  if b2 = true then ⟨GateOp.or, []⟩
  else if b0 = true then (if b1 = true then ⟨GateOp.and, []⟩ else ⟨GateOp.or, [a, b]⟩)
  else (if b1 = true then ⟨GateOp.not, [a]⟩ else ⟨GateOp.and, [a, b]⟩)

/-- Its value from the values of the two wires. -/
def gvB (b0 b1 b2 va vb : Bool) : Bool :=
  if b2 = true then false
  else if b0 = true then (if b1 = true then true else va || vb)
  else (if b1 = true then !va else va && vb)

theorem opG_val (b0 b1 b2 : Bool) (a b : ℕ) (W : List Bool) :
    gateV (opG b0 b1 b2 a b).op (opG b0 b1 b2 a b).inputs W
      = gvB b0 b1 b2 (W.getD a false) (W.getD b false) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [opG, gvB, gateV, GateOp.eval]

theorem opG_ok (b0 b1 b2 : Bool) (a b : ℕ) :
    (opG b0 b1 b2 a b).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
    (opG b0 b1 b2 a b).inputs.length ≤ 2 ∧
    ∀ u ∈ (opG b0 b1 b2 a b).inputs, u = a ∨ u = b := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [opG]

noncomputable def decGate (Wc : Word) (g : ℕ) : Gate :=
  opG ((recW Wc g).getD 0 false) ((recW Wc g).getD 1 false) ((recW Wc g).getD 2 false)
    (fA Wc g) (fB Wc g)

/-- The circuit coded by a word. -/
noncomputable def decW (Wc : Word) : Circuit := ⟨(List.range (wS Wc)).map (decGate Wc), wOut Wc⟩

theorem decW_size (Wc : Word) : (decW Wc).size = wS Wc := by
  unfold decW Circuit.size
  simp

/-- The conditions of the statement, tested on the code. -/
noncomputable def validW (Nn bound : ℕ) (Wc : Word) : Bool :=
  decide (wS Wc ≤ bound) && decide (wOut Wc < Nn + wS Wc) &&
    (List.range (wS Wc)).all (fun g => decide (fA Wc g < Nn + wS Wc)
      && decide (fB Wc g < Nn + wS Wc))

theorem decW_ok (Nn bound : ℕ) (Wc : Word) (h : validW Nn bound Wc = true) :
    (∀ g ∈ (decW Wc).gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 ∧ ∀ u ∈ g.inputs, u < Nn + (decW Wc).size) ∧
    (decW Wc).output < Nn + (decW Wc).size ∧ (decW Wc).size ≤ bound := by
  unfold validW at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [decW_size]
  refine ⟨fun g hg => ?_, h2, h1⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
  have hk' := List.mem_range.mp hk
  obtain ⟨o1, o2, o3⟩ := opG_ok ((recW Wc k).getD 0 false) ((recW Wc k).getD 1 false)
    ((recW Wc k).getD 2 false) (fA Wc k) (fB Wc k)
  refine ⟨o1, o2, fun u hu => ?_⟩
  rcases o3 u hu with rfl | rfl
  · exact (h3 k hk').1
  · exact (h3 k hk').2

/-! ## Evaluation by a fold -/

/-- One gate: append its value. -/
noncomputable def evStep (Wc : Word) (g : ℕ) (w : Word) : Word :=
  w ++ [gvB ((recW Wc g).getD 0 false) ((recW Wc g).getD 1 false) ((recW Wc g).getD 2 false)
    (w.getD (fA Wc g) false) (w.getD (fB Wc g) false)]

theorem ev_fold (Wc z : Word) :
    (List.range (wS Wc)).foldl (fun w g => evStep Wc g w) z = (decW Wc).wires z := by
  show _ = wiresV ((List.range (wS Wc)).map (decGate Wc)) z
  unfold wiresV
  rw [List.foldl_map]
  congr 1
  funext w g
  unfold evStep decGate
  rw [opG_val]

theorem fold_take (f : ℕ → Word → Word) (b : ℕ) (init : Word)
    (hf : ∀ k w, (f k w).length = w.length + 1) : ∀ n : ℕ, init.length + n ≤ b →
    (List.range n).foldl (fun a i => (f i a).take b) init = (List.range n).foldl (fun a i => f i a) init ∧
      ((List.range n).foldl (fun a i => f i a) init).length = init.length + n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := fold_take f b init hf n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_append, h1]
    simp only [List.foldl_cons, List.foldl_nil]
    have hl : (f n ((List.range n).foldl (fun a i => f i a) init)).length = init.length + (n + 1) := by
      rw [hf, h2]
      omega
    exact ⟨List.take_of_length_le (by omega), hl⟩

/-- The value of the coded circuit, with the wire list cut at its final length. -/
noncomputable def evW (Wc z : Word) : Bool :=
  ((List.range (wS Wc)).foldl (fun w g => (evStep Wc g w).take (z.length + wS Wc)) z).getD
    (wOut Wc) false

theorem evW_eq (Wc z : Word) : evW Wc z = (decW Wc).eval z := by
  unfold evW
  rw [(fold_take (evStep Wc) (z.length + wS Wc) z (fun k w => by unfold evStep; simp) (wS Wc)
    (le_refl _)).1, ev_fold]
  rfl

/-! ## Coding a circuit -/

/-- A wire field. -/
def fieldE (M a : ℕ) : Word :=
  List.replicate a true ++ false :: List.replicate (2 * M - a) false

theorem fieldE_len (M a : ℕ) (h : a ≤ 2 * M) : (fieldE M a).length = wF M := by
  unfold fieldE wF
  simp
  omega

theorem tw_rep (a : ℕ) (r : Word) :
    (List.replicate a true ++ false :: r).takeWhile id = List.replicate a true ∧
    (List.replicate a true ++ false :: r).dropWhile id = false :: r := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, ih.1, ih.2]

theorem fieldE_dec (M a : ℕ) (h : a ≤ M) : (unpair (fieldE M a)).1.length = a := by
  unfold unpair fieldE
  simp only [(tw_rep a _).1, (tw_rep a _).2, List.tail_cons, List.length_replicate,
    List.length_take]
  omega

/-- The normal form of a gate: operation bits and two wires. -/
def normOp (g : Gate) : Bool × Bool × Bool × ℕ × ℕ :=
  match g.op, g.inputs with
  | GateOp.and, [] => (true, true, false, 0, 0)
  | GateOp.and, [a] => (false, false, false, a, a)
  | GateOp.and, a :: b :: _ => (false, false, false, a, b)
  | GateOp.or, [] => (false, false, true, 0, 0)
  | GateOp.or, [a] => (true, false, false, a, a)
  | GateOp.or, a :: b :: _ => (true, false, false, a, b)
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_55
  | GateOp.not, [] => (true, true, false, 0, 0)
  | GateOp.not, a :: _ => (false, true, false, a, 0)
  | _, _ => (false, false, true, 0, 0)

/-- The gate of the normal form. -/
def nrm (g : Gate) : Gate :=
  opG (normOp g).1 (normOp g).2.1 (normOp g).2.2.1 (normOp g).2.2.2.1 (normOp g).2.2.2.2

private theorem wm__gh_jkivilin_8c93b36e_55 : True := trivial

theorem nrm_val (g : Gate) (W : List Bool)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hin : g.inputs.length ≤ 2) :
    gateV (nrm g).op (nrm g).inputs W = gateV g.op g.inputs W := by
  obtain ⟨op, ins⟩ := g
  unfold nrm
  rw [opG_val]
  cases op with
  | and =>
    match ins, hin with
    | [], _ => simp [normOp, gvB, gateV, GateOp.eval]
    | [a], _ => simp [normOp, gvB, gateV, GateOp.eval]
    | [a, b], _ => simp [normOp, gvB, gateV, GateOp.eval]
  | or =>
    match ins, hin with
    | [], _ => simp [normOp, gvB, gateV, GateOp.eval]
    | [a], _ => simp [normOp, gvB, gateV, GateOp.eval]
    | [a, b], _ => simp [normOp, gvB, gateV, GateOp.eval]
  | not =>
    match ins, hin with
    | [], _ => simp [normOp, gvB, gateV, GateOp.eval]
    | [a], _ => simp [normOp, gvB, gateV, GateOp.eval]
    | [a, b], _ => simp [normOp, gvB, gateV, GateOp.eval]
  | mod m => simp at hop
  | maj => simp at hop

theorem normOp_wires (g : Gate) (K : ℕ) (hK : 0 < K) (h : ∀ u ∈ g.inputs, u < K) :
    (normOp g).2.2.2.1 < K ∧ (normOp g).2.2.2.2 < K := by
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    match ins, h with
    | [], _ => exact ⟨hK, hK⟩
    | [a], h => exact ⟨h a (by simp), h a (by simp)⟩
    | a :: b :: r, h => exact ⟨h a (by simp), h b (by simp)⟩
  | or =>
    match ins, h with
    | [], _ => exact ⟨hK, hK⟩
    | [a], h => exact ⟨h a (by simp), h a (by simp)⟩
    | a :: b :: r, h => exact ⟨h a (by simp), h b (by simp)⟩
  | not =>
    match ins, h with
    | [], _ => exact ⟨hK, hK⟩
    | a :: r, h => exact ⟨h a (by simp), hK⟩
  | mod m => exact ⟨hK, hK⟩
  | maj => exact ⟨hK, hK⟩

/-- The record of a gate. -/
def recE (M : ℕ) (g : Gate) : Word :=
  [(normOp g).1, (normOp g).2.1, (normOp g).2.2.1] ++ fieldE M (normOp g).2.2.2.1
    ++ fieldE M (normOp g).2.2.2.2

/-- The code of a circuit on `Nn` inputs. -/
noncomputable def encW (Nn : ℕ) (W : Circuit) : Word :=
  pairB (un (Nn + W.size)) (pairB (un W.output) (W.gates.flatMap (recE (Nn + W.size))))

theorem blocks_len {γ : Type} (f : γ → Word) (R : ℕ) : ∀ l : List γ,
    (∀ a ∈ l, (f a).length = R) → (l.flatMap f).length = l.length * R
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      blocks_len f R l (fun b hb => h b (by simp [hb])), List.length_cons]
    ring

theorem blocks_get {γ : Type} (f : γ → Word) (R : ℕ) : ∀ (l : List γ) (g : ℕ) (hg : g < l.length),
    (∀ a ∈ l, (f a).length = R) → ((l.flatMap f).drop (g * R)).take R = f l[g]
  | [], g, hg, _ => by simp at hg
  | a :: l, 0, _, h => by
    rw [List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.take_left' (h a (by simp))]
    rfl
  | a :: l, g + 1, hg, h => by
    have hl := h a (by simp)
    have e : (f a ++ l.flatMap f).drop ((f a).length + g * R) = (l.flatMap f).drop (g * R) := by
      rw [← List.drop_drop, List.drop_left]
    rw [List.flatMap_cons, show (g + 1) * R = (f a).length + g * R by rw [hl]; ring, e,
      blocks_get f R l g (by simpa using hg) (fun b hb => h b (by simp [hb]))]
    rfl

section roundtrip

variable (Nn : ℕ) (W : Circuit)
  (hW : ∀ g ∈ W.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
    g.inputs.length ≤ 2 ∧ ∀ u ∈ g.inputs, u < Nn + W.size)

theorem enc_M : wM (encW Nn W) = Nn + W.size := by
  unfold wM encW
  simp only [unpairB_pairB, un_length]

theorem enc_out : wOut (encW Nn W) = W.output := by
  unfold wOut encW
  simp only [unpairB_pairB, un_length]

theorem enc_body : wBody (encW Nn W) = W.gates.flatMap (recE (Nn + W.size)) := by
  unfold wBody encW
  simp only [unpairB_pairB]

include hW in
theorem rec_len : ∀ g ∈ W.gates, (recE (Nn + W.size) g).length = wR (Nn + W.size) := by
  intro g hg
  obtain ⟨_, _, h3⟩ := hW g hg
  have hpos : 0 < Nn + W.size := by
    have : 0 < W.gates.length := List.length_pos_of_mem hg
    unfold Circuit.size
    omega
  obtain ⟨n1, n2⟩ := normOp_wires g _ hpos h3
  unfold recE wR
  rw [List.length_append, List.length_append, fieldE_len _ _ (by omega),
    fieldE_len _ _ (by omega)]
  simp
  omega

include hW in
theorem enc_S : wS (encW Nn W) = W.size := by
  unfold wS
  rw [enc_body, enc_M, blocks_len _ _ _ (rec_len Nn W hW)]
  exact Nat.mul_div_cancel _ (by unfold wR; omega)

include hW in
theorem enc_gate (g : ℕ) (hg : g < W.gates.length) :
    decGate (encW Nn W) g = nrm W.gates[g] := by
  have hmem : W.gates[g] ∈ W.gates := List.getElem_mem hg
  obtain ⟨_, _, h3⟩ := hW _ hmem
  have hpos : 0 < Nn + W.size := by
    unfold Circuit.size
    omega
  obtain ⟨n1, n2⟩ := normOp_wires W.gates[g] _ hpos h3
  have hrec : recW (encW Nn W) g = recE (Nn + W.size) W.gates[g] := by
    unfold recW
    rw [enc_body, enc_M]
    exact blocks_get _ _ _ g hg (rec_len Nn W hW)
  have hfl1 := fieldE_len (Nn + W.size) (normOp W.gates[g]).2.2.2.1 (by omega)
  have hfl2 := fieldE_len (Nn + W.size) (normOp W.gates[g]).2.2.2.2 (by omega)
  have hA : fA (encW Nn W) g = (normOp W.gates[g]).2.2.2.1 := by
    unfold fA
    rw [hrec, enc_M]
    unfold recE
    rw [List.append_assoc, List.drop_left' (by rfl), List.take_left' hfl1,
      fieldE_dec _ _ (by omega)]
  have hB : fB (encW Nn W) g = (normOp W.gates[g]).2.2.2.2 := by
    unfold fB
    rw [hrec, enc_M]
    unfold recE
    rw [List.drop_left' (by rw [List.length_append, hfl1]; rfl), List.take_of_length_le (by omega),
      fieldE_dec _ _ (by omega)]
  unfold decGate nrm
  rw [hA, hB, hrec]
  rfl

include hW in
theorem enc_gates : (decW (encW Nn W)).gates = W.gates.map nrm := by
  show (List.range (wS (encW Nn W))).map (decGate (encW Nn W)) = _
  rw [enc_S Nn W hW]
  apply List.ext_getElem
  · simp [Circuit.size]
  · intro k h1 h2
    have hk : k < W.gates.length := by simpa using h2
    rw [List.getElem_map, List.getElem_range, List.getElem_map, enc_gate Nn W hW k hk]

theorem wiresV_map_congr (f : Gate → Gate) : ∀ (gs : List Gate) (z : List Bool),
    (∀ g ∈ gs, ∀ w : List Bool, gateV (f g).op (f g).inputs w = gateV g.op g.inputs w) →
    wiresV (gs.map f) z = wiresV gs z
  | [], _, _ => rfl
  | g :: gs, z, h => by
    show wiresV (gs.map f) (z ++ [gateV (f g).op (f g).inputs z])
      = wiresV gs (z ++ [gateV g.op g.inputs z])
    rw [h g (by simp), wiresV_map_congr f gs _ (fun g' hg' => h g' (by simp [hg']))]

include hW in
/-- The coded circuit computes the same function. -/
theorem enc_eval (z : List Bool) : (decW (encW Nn W)).eval z = W.eval z := by
  show (wiresV (decW (encW Nn W)).gates z).getD (wOut (encW Nn W)) false
    = (wiresV W.gates z).getD W.output false
  rw [enc_gates Nn W hW, enc_out, wiresV_map_congr nrm W.gates z (fun g hg w =>
    nrm_val g w (hW g hg).1 (hW g hg).2.1)]

include hW in
/-- The code of a circuit that satisfies the conditions passes the test. -/
theorem enc_valid (bound : ℕ) (hout : W.output < Nn + W.size) (hsize : W.size ≤ bound) :
    validW Nn bound (encW Nn W) = true := by
  unfold validW
  rw [enc_S Nn W hW, enc_out]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hsize, hout⟩, fun g hg => ?_⟩
  have hg' : g < W.gates.length := hg
  have hmem : W.gates[g] ∈ W.gates := List.getElem_mem hg'
  obtain ⟨_, _, h3⟩ := hW _ hmem
  have hpos : 0 < Nn + W.size := by omega
  obtain ⟨n1, n2⟩ := normOp_wires W.gates[g] _ hpos h3
  have hd := enc_gate Nn W hW g hg'
  have hrec : recW (encW Nn W) g = recE (Nn + W.size) W.gates[g] := by
    unfold recW
    rw [enc_body, enc_M]
    exact blocks_get _ _ _ g hg' (rec_len Nn W hW)
  have hfl1 := fieldE_len (Nn + W.size) (normOp W.gates[g]).2.2.2.1 (by omega)
  have hA : fA (encW Nn W) g = (normOp W.gates[g]).2.2.2.1 := by
    unfold fA
    rw [hrec, enc_M]
    unfold recE
    rw [List.append_assoc, List.drop_left' (by rfl), List.take_left' hfl1,
      fieldE_dec _ _ (by omega)]
  have hB : fB (encW Nn W) g = (normOp W.gates[g]).2.2.2.2 := by
    unfold fB
    rw [hrec, enc_M]
    unfold recE
    rw [List.drop_left' (by rw [List.length_append, hfl1]; rfl), List.take_of_length_le (by
      rw [fieldE_len _ _ (by omega)]), fieldE_dec _ _ (by omega)]
  rw [hA, hB]
  exact ⟨n1, n2⟩

end roundtrip

end SP88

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

private noncomputable def tagD (_ : Unit) (s : Bool ⊕ Bool) : Unit × Option Bool × Option Bool :=
  ((), some s.isLeft, some (Sum.elim id id s))
private noncomputable def tag (l : List (Bool ⊕ Bool)) : Word := l.flatMap fun s => [s.isLeft, Sum.elim id id s]
private theorem tag_run (l : List (Bool ⊕ Bool)) : tag l = fstRun2 tagD (fun _ => none) () l := by
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_56
  induction l with
  | nil => rfl
  | cons s l ih => simp [tag, fstRun2, tagD] at ih ⊢; exact ih
private theorem tagTime : ComputableInPolyTime encodePair id (fun p => tag (encodePair p)) :=
  fst2_polyTime _ _ _ tagD (fun _ => none) () fun _ => tag_run _

private theorem wm__gh_jkivilin_8c93b36e_56 : True := trivial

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

/-! ## The hierarchy -/

end SP71

-- ===== FOLD.lean =====
/-!
# Side project 88: a fold over a range with a word state (from side project 84)
-/

namespace SP88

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

end fold

end SP88

-- ===== FDEC.lean =====
/-!
# Side project 88: the check of one address as a polynomial-time function of one word

`Fdec c₀ ex idx₁ idx₂ idx₃ chk y`, for `y = pairB (pairB x Wc) i`: the length of `i`, the test
`validW` of the coded circuit, and `chk` on the three values of the coded circuit.
`bFdec`: it is a term of the Words calculus.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Table
open PEqualNP.Outside.L_lib_25639.Words PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library
open SP71

variable {α : Type} {e : α → Word}

/-! ## The logarithm -/

/-- Doubling while twice the power is at most `u`. -/
def lg (u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => if 2 * (lg u k).2 ≤ u then ((lg u k).1 + 1, 2 * (lg u k).2) else lg u k

theorem lg_succ (u k : ℕ) : lg u (k + 1)
    = if 2 * (lg u k).2 ≤ u then ((lg u k).1 + 1, 2 * (lg u k).2) else lg u k := rfl

theorem lg_inv (u : ℕ) (hu : 1 ≤ u) : ∀ k : ℕ, (lg u k).2 = 2 ^ (lg u k).1 ∧ (lg u k).1 ≤ k ∧
    (lg u k).2 ≤ u ∧ (u < 2 * (lg u k).2 ∨ (lg u k).1 = k)
  | 0 => ⟨rfl, le_refl _, hu, Or.inr rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := lg_inv u hu k
    by_cases h : 2 * (lg u k).2 ≤ u
    · rw [lg_succ, SP88.ifp _ _ _ h]
      refine ⟨?_, by show (lg u k).1 + 1 ≤ k + 1; omega, h, Or.inr ?_⟩
      · show 2 * (lg u k).2 = 2 ^ ((lg u k).1 + 1)
        rw [h1, pow_succ, Nat.mul_comm]
      · show (lg u k).1 + 1 = k + 1
        rcases h4 with h4 | h4
        · omega
        · rw [h4]
    · rw [lg_succ, SP88.ifn _ _ _ h]
      exact ⟨h1, by omega, h3, Or.inl (by omega)⟩

theorem lg_log (u : ℕ) (hu : 1 ≤ u) : (lg u u).1 = Nat.log 2 u := by
  obtain ⟨h1, h2, h3, h4⟩ := lg_inv u hu u
  have hlt : u < 2 * (lg u u).2 := by
    rcases h4 with h4 | h4
    · exact h4
    · exfalso
      rw [h1, h4] at h3
      have := Nat.lt_two_pow_self (n := u)
      omega
  symm
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← h1]
    exact h3
  · rw [pow_succ, ← h1]
    omega

noncomputable def stL (u k : ℕ) : Word := pairB (un (lg u k).1) (un (lg u k).2)

noncomputable def stepL (a : Word) (u : ℕ) : Word :=
  if 2 * (unpair a).2.length ≤ u
  then pairB (un ((unpair a).1.length + 1)) (un (2 * (unpair a).2.length)) else a
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_57

private theorem wm__gh_jkivilin_8c93b36e_57 : True := trivial

theorem stepL_st (u k : ℕ) : stepL (stL u k) u = stL u (k + 1) := by
  unfold stepL stL
  simp only [unpairB_pairB, un_length]
  rw [lg_succ]
  by_cases h : 2 * (lg u k).2 ≤ u
  · rw [SP88.ifp _ _ _ h, SP88.ifp _ _ _ h]
  · rw [SP88.ifn _ _ _ h, SP88.ifn _ _ _ h]

theorem nLG {u : α → ℕ} (hu : N e u) (hpos : ∀ x, 1 ≤ u x) :
    W e (fun x => stL (u x) (u x)) := by
  have hstep : W (extended (ext2 e)) (fun y => stepL y.2.1 (u y.2.2)) := by
    have A : W (extended (ext2 e)) (fun y => y.2.1) := wLift w2Fst
    have U : N (extended (ext2 e)) (fun y => u y.2.2) := wLift (w2Lift hu)
    exact propIf (nLe (nMul (nK 2) (wLen (wSnd A))) U)
      (wPair (nAdd (wLen (wFst A)) (nK 1)) (nMul (nK 2) (wLen (wSnd A)))) A
  have h := wFoldW (n := u) (b := fun x => 4 * u x + 1)
    (init := fun _ => pairB (un 0) (un 1)) (step := fun _ a x => stepL a (u x)) hu
    (nAdd (nMul (nK 4) hu) (nK 1)) (wK _) hstep
  refine wEq h (fun x => ?_)
  have key : ∀ k, k ≤ u x → (List.range k).foldl
      (fun a _ => (stepL a (u x)).take (4 * u x + 1)) (pairB (un 0) (un 1)) = stL (u x) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [stepL_st]
      apply List.take_of_length_le
      obtain ⟨_, h2, h3, _⟩ := lg_inv (u x) (hpos x) (k + 1)
      unfold stL
      rw [pairB_length, un_length, un_length]
      omega
  exact key (u x) (le_refl _)

theorem nLog {u : α → ℕ} (hu : N e u) (hpos : ∀ x, 1 ≤ u x) :
    N e (fun x => Nat.log 2 (u x)) :=
  wEq (wLen (wFst (nLG hu hpos))) (fun x => by
    dsimp only
    rw [← lg_log (u x) (hpos x)]
    unfold stL
    simp only [unpairB_pairB, un_length])

/-! ## Terms for the coded circuit -/

theorem bIf {p a b : α → Bool} (hp : B e p) (ha : B e a) (hb : B e b) :
    B e (fun x => if p x = true then a x else b x) :=
  wEq (wIf hp ha hb) (fun x => by
    dsimp only
    cases p x <;> rfl)

theorem bGv {b0 b1 b2 va vb : α → Bool} (h0 : B e b0) (h1 : B e b1) (h2 : B e b2)
    (ha : B e va) (hb : B e vb) : B e (fun x => gvB (b0 x) (b1 x) (b2 x) (va x) (vb x)) :=
  wEq (bIf h2 (bK false) (bIf h0 (bIf h1 (bK true) (bOr ha hb)) (bIf h1 (bNot ha) (bAnd ha hb))))
    (fun _ => rfl)

section wterms

variable {wc : α → Word} (hW : W e wc)

include hW

theorem nWM : N e (fun x => wM (wc x)) := wLen (wFst hW)

theorem nWOut : N e (fun x => wOut (wc x)) := wLen (wFst (wSnd hW))

theorem wWBody : W e (fun x => wBody (wc x)) := wSnd (wSnd hW)

theorem nWF : N e (fun x => wF (wM (wc x))) := nAdd (nMul (nK 2) (nWM hW)) (nK 1)

theorem nWR : N e (fun x => wR (wM (wc x))) := nAdd (nK 3) (nMul (nK 2) (nWF hW))

theorem nWS : N e (fun x => wS (wc x)) := nDiv (wLen (wWBody hW)) (nWR hW)

theorem wRec {g : α → ℕ} (hg : N e g) : W e (fun x => recW (wc x) (g x)) :=
  wTake (nWR hW) (wDrop (nMul hg (nWR hW)) (wWBody hW))

theorem nFA {g : α → ℕ} (hg : N e g) : N e (fun x => fA (wc x) (g x)) :=
  wLen (wFst (wTake (nWF hW) (wDrop (nK 3) (wRec hW hg))))

theorem nFB {g : α → ℕ} (hg : N e g) : N e (fun x => fB (wc x) (g x)) :=
  wLen (wFst (wTake (nWF hW) (wDrop (nAdd (nK 3) (nWF hW)) (wRec hW hg))))

theorem bValid {Nn bound : α → ℕ} (hN : N e Nn) (hb : N e bound) :
    B e (fun x => validW (Nn x) (bound x) (wc x)) :=
  bAnd (bAnd (nLe (nWS hW) hb) (nLt (nWOut hW) (nAdd hN (nWS hW))))
    (wForall (f := fun g x => decide (fA (wc x) g < Nn x + wS (wc x))
        && decide (fB (wc x) g < Nn x + wS (wc x))) (nWS hW)
      (bAnd (nLt (nFA (wLift hW) wIndex) (nAdd (wLift hN) (nWS (wLift hW))))
        (nLt (nFB (wLift hW) wIndex) (nAdd (wLift hN) (nWS (wLift hW))))))

theorem bEv {z : α → Word} (hz : W e z) : B e (fun x => evW (wc x) (z x)) := by
  have hstep : W (extended (ext2 e)) (fun y => evStep (wc y.2.2) y.1 y.2.1) := by
    have A : W (extended (ext2 e)) (fun y : ℕ × Word × α => y.2.1) := wLift w2Fst
    have Wc' : W (extended (ext2 e)) (fun y : ℕ × Word × α => wc y.2.2) := wLift (w2Lift hW)
    have G : N (extended (ext2 e)) (fun y : ℕ × Word × α => y.1) := wIndex
    have R := wRec Wc' G
    exact wApp A (bGv (bGet R (nK 0)) (bGet R (nK 1)) (bGet R (nK 2)) (bGet A (nFA Wc' G))
      (bGet A (nFB Wc' G)))
  have h := wFoldW (n := fun x => wS (wc x)) (b := fun x => (z x).length + wS (wc x)) (init := z)
    (step := fun g w x => evStep (wc x) g w) (nWS hW) (nAdd (wLen hz) (nWS hW)) hz hstep
  exact bGet h (nWOut hW)

end wterms

/-! ## The check -/

/-- The number of address bits. -/
def NN (c₀ n : ℕ) : ℕ := n + c₀ * (Nat.log 2 (n + 2) + 1)

/-- The check of the address `i` for the input `x` and the coded circuit `Wc`. -/
noncomputable def Fdec (c₀ ex : ℕ) (idx₁ idx₂ idx₃ : Word × Word → Word)
    (chk : Word × Word → Bool) (y : Word) : Bool :=
  decide ((unpair y).2.length = NN c₀ (unpair (unpair y).1).1.length) &&
    (validW (NN c₀ (unpair (unpair y).1).1.length) ((unpair (unpair y).1).1.length ^ ex + ex)
        (unpair (unpair y).1).2 &&
      chk ((unpair (unpair y).1).1,
        [evW (unpair (unpair y).1).2 (idx₁ ((unpair (unpair y).1).1, (unpair y).2))]
          ++ ([evW (unpair (unpair y).1).2 (idx₂ ((unpair (unpair y).1).1, (unpair y).2))]
            ++ ([evW (unpair (unpair y).1).2 (idx₃ ((unpair (unpair y).1).1, (unpair y).2))]
              ++ (unpair y).2))))

/-- A polynomial-time function of a pair, applied to two computed words. -/
theorem wRelW {r : Word × Word → Word}
    (hR : ComputableInPolyTime encodePair (fun y : Word => y) r) {f g : α → Word}
    (hf : W e f) (hg : W e g) : W e (fun x => r (f x, g x)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun s => r (u s, v s), cpt_comp (cpt_pair hu hv) hR, fun x => by
    show r (u (e x), v (e x)) = r (f x, g x)
    rw [eu, ev]⟩

theorem bFdec (c₀ ex : ℕ) {idx₁ idx₂ idx₃ : Word × Word → Word} {chk : Word × Word → Bool}
    (h1 : ComputableInPolyTime encodePair (fun y : Word => y) idx₁)
    (h2 : ComputableInPolyTime encodePair (fun y : Word => y) idx₂)
    (h3 : ComputableInPolyTime encodePair (fun y : Word => y) idx₃)
    (hchk : ComputableInPolyTime encodePair Computability.encodeBool chk)
    {y : α → Word} (hy : W e y) :
    B e (fun x => Fdec c₀ ex idx₁ idx₂ idx₃ chk (y x)) := by
  have X := wFst (wFst hy)
  have WC := wSnd (wFst hy)
  have I := wSnd hy
  have hNN : N e (fun x => NN c₀ (unpair (unpair (y x)).1).1.length) :=
    nAdd (wLen X) (nMul (nK c₀) (nAdd (nLog (nAdd (wLen X) (nK 2)) (fun _ => by omega)) (nK 1)))
  exact bAnd (nEq (wLen I) hNN) (bAnd (bValid WC hNN (nAdd (nPow (wLen X) ex) (nK ex)))
    (bRel hchk X (wApp (bEv WC (wRelW h1 X I)) (wApp (bEv WC (wRelW h2 X I))
      (wApp (bEv WC (wRelW h3 X I)) I)))))

end SP88

-- ===== WRAP.lean =====
/-!
# Side project 88: the two languages

* `Lstar_P`: the trace language (the value of a tableau variable) is in P.
* `fdec_code`: the check `Fdec` as a code with a time polynomial.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library
open SP71

variable {α : Type} {e : α → Word}

/-- A Boolean function computed from a pair, as a machine on the pair encoding. -/
theorem cptOfB {χ : Word × Word → Bool} (h : B ePair χ) :
    ComputableInPolyTime encodePair Computability.encodeBool χ := by
  obtain ⟨g, hg, hc⟩ := h
  obtain ⟨c⟩ := cpt_comp pairTime hg
  refine ⟨⟨c.toTM2ComputableAux, c.time, fun y => ?_⟩⟩
  have := c.outputsFun y
  have e : g (pairB y.1 y.2) = [χ y] := hc y
  rw [e] at this
  exact this

theorem map_range_not (q : Word) :
    (List.range q.length).map (fun i => !(q.getD i false)) = q.map not := by
  conv_rhs => rw [← rangeGet q false]
  rw [List.map_map]
  rfl

theorem wFlip {q : α → Word} (hq : W e q) : W e (fun x => (q x).map not) :=
  wEq (bMap (f := fun i x => !((q x).getD i false)) (wLen hq) (bNot (bGet (wLift hq) wIndex)))
    (fun x => map_range_not (q x))

/-- The trace language: `s = pairB (pairB x (pairB Wc q)) i`, the value of the variable with
padded bits `q` in the run on `pairB (pairB x Wc) i`. -/
noncomputable def LstarF (c : Code) (s : Word) : Bool :=
  lstarD c (pairB (pairB (unpair (unpair s).1).1 (unpair (unpair (unpair s).1).2).1) (unpair s).2)
    ((unpair (unpair (unpair s).1).2).2.map not)

theorem LstarF_spec (c : Code) (x Wc i : Word) (l : List ℕ) (p : ℕ) :
    LstarF c (pairB (pairB x (pairB Wc ((uvar l).bits ++ List.replicate p false))) i)
      = Cpl.asg c (zsOf (pairB (pairB x Wc) i)) (uvar l) := by
  unfold LstarF
  simp only [unpairB_pairB]
  rw [flip_bits]
  exact lstarD_spec c _ l p

theorem Lstar_P (c : Code) : ({s | LstarF c s = true} : Language Bool) ∈ P := by
  have hs : W (id : Word → Word) id := wId
  exact inP (bLstar c
    (wPair (wPair (wFst (wFst hs)) (wFst (wSnd (wFst hs)))) (wSnd hs))
    (wFlip (wSnd (wSnd (wFst hs)))))

/-- The check as a code: it accepts `zsOf y` within the time bound exactly when `Fdec` holds. -/
theorem fdec_code (c₀ ex : ℕ) {idx₁ idx₂ idx₃ : Word × Word → Word} {chk : Word × Word → Bool}
    (h1 : ComputableInPolyTime encodePair (fun y : Word => y) idx₁)
    (h2 : ComputableInPolyTime encodePair (fun y : Word => y) idx₂)
    (h3 : ComputableInPolyTime encodePair (fun y : Word => y) idx₃)
    (hchk : ComputableInPolyTime encodePair Computability.encodeBool chk) :
    ∃ (c : Code) (q : Polynomial ℕ), ∀ y : Word,
      (Fdec c₀ ex idx₁ idx₂ idx₃ chk y = true ↔
        c.outputsWithin (zsOf y) (q.eval y.length) [1]) :=
  dec_tableau (fun p => Fdec c₀ ex idx₁ idx₂ idx₃ chk p.1)
    (cptOfB (bFdec c₀ ex h1 h2 h3 hchk pFst))

end SP88

-- ===== ENC.lean =====
/-!
# Side project 88: the house encodings as terms

* `wEncNat`: `encodeNat` of a number given in unary (one fold, by halving).
* `wHouseList`: `encodeList` of a list term.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Table
open PEqualNP.Outside.L_lib_25639.Words PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

variable {α : Type} {e : α → Word}

/-- The bit pairs of `m`, lowest bit first, with fuel. -/
def binF : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, m => if m = 0 then [] else true :: decide (m % 2 = 1) :: binF k (m / 2)

theorem binF_zero : ∀ k : ℕ, binF k 0 = []
  | 0 => rfl
  | _ + 1 => rfl
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_58

private theorem wm__gh_jkivilin_8c93b36e_58 : True := trivial

theorem bits_step (m : ℕ) (hm : m ≠ 0) : Nat.bits m = decide (m % 2 = 1) :: Nat.bits (m / 2) := by
  have h1 := Nat.bit_testBit_zero_shiftRight_one m
  have h2 : (Nat.bit (m.testBit 0) (m >>> 1)).bits = m.testBit 0 :: (m >>> 1).bits := by
    apply Nat.bits_append_bit
    intro h0
    by_contra hb
    have hb' : m.testBit 0 = false := by simpa using hb
    rw [hb', h0] at h1
    exact hm (by simpa using h1.symm)
  rw [h1] at h2
  rw [h2, Nat.testBit_zero, Nat.shiftRight_eq_div_pow]

theorem binF_bits : ∀ (k m : ℕ), m ≤ k → binF k m = (Nat.bits m).flatMap (fun b => [true, b])
  | 0, m, h => by
    have : m = 0 := by omega
    subst this
    simp [binF]
  | k + 1, m, h => by
    by_cases hm : m = 0
    · subst hm
      simp [binF]
    · rw [binF, SP88.ifn _ _ _ hm, binF_bits k (m / 2) (by omega), bits_step m hm]
      rfl

theorem binF_len : ∀ (k m : ℕ), (binF k m).length ≤ 2 * m
  | 0, _ => by simp [binF]
  | k + 1, m => by
    by_cases hm : m = 0
    · rw [binF, SP88.ifp _ _ _ hm]
      simp
    · rw [binF, SP88.ifn _ _ _ hm]
      have := binF_len k (m / 2)
      simp only [List.length_cons]
      omega

/-- One halving step on `pairB (un m) out`. -/
noncomputable def stB (a : Word) : Word :=
  if (unpair a).1.length = 0 then a
  else pairB (un ((unpair a).1.length / 2))
    ((unpair a).2 ++ ([true] ++ [decide ((unpair a).1.length % 2 = 1)]))

theorem stB_iter : ∀ (k m : ℕ) (acc : Word),
    stB^[k] (pairB (un m) acc) = pairB (un (m / 2 ^ k)) (acc ++ binF k m)
  | 0, m, acc => by simp [binF]
  | k + 1, m, acc => by
    rw [Function.iterate_succ_apply]
    by_cases hm : m = 0
    · subst hm
      have e : stB (pairB (un 0) acc) = pairB (un 0) acc := by
        unfold stB
        simp only [unpairB_pairB, un_length]
        rfl
      rw [e, stB_iter k 0 acc, binF_zero, binF_zero]
      simp
    · have e : stB (pairB (un m) acc)
          = pairB (un (m / 2)) (acc ++ ([true] ++ [decide (m % 2 = 1)])) := by
        unfold stB
        simp only [unpairB_pairB, un_length]
        rw [SP88.ifn _ _ _ hm]
      rw [e, stB_iter k (m / 2) _, binF, SP88.ifn _ _ _ hm, Nat.div_div_eq_div_mul, pow_succ,
        Nat.mul_comm 2]
      simp

theorem fold_take_iter (g : Word → Word) (b : ℕ) (init : Word) : ∀ k : ℕ,
    (∀ j, j ≤ k → (g^[j] init).length ≤ b) →
    (List.range k).foldl (fun a _ => (g a).take b) init = g^[k] init
  | 0, _ => rfl
  | k + 1, h => by
    rw [List.range_succ, List.foldl_append, fold_take_iter g b init k (fun j hj => h j (by omega)),
      Function.iterate_succ_apply']
    simp only [List.foldl_cons, List.foldl_nil]
    have := h (k + 1) (le_refl _)
    rw [Function.iterate_succ_apply'] at this
    exact List.take_of_length_le this

/-- `encodeNat` of a unary number. -/
theorem wEncNat {n : α → ℕ} (hn : N e n) : W e (fun x => encodeNat (n x)) := by
  have hstep : W (extended (ext2 e)) (fun y => stB y.2.1) := by
    have A : W (extended (ext2 e)) (fun y : ℕ × Word × α => y.2.1) := wLift w2Fst
    exact propIf (nEq (wLen (wFst A)) (nK 0)) A
      (wPair (nDiv (wLen (wFst A)) (nK 2))
        (wApp (wSnd A) (wApp (wK [true]) (nEq (nMod (wLen (wFst A)) (nK 2)) (nK 1)))))
  have h := wFoldW (n := n) (b := fun x => 4 * n x + 1) (init := fun x => pairB (un (n x)) [])
    (step := fun _ a _ => stB a) hn (nAdd (nMul (nK 4) hn) (nK 1)) (wPair hn (wK [])) hstep
  refine wEq (wApp (wSnd h) (wK [false])) (fun x => ?_)
  have hb : ∀ j, j ≤ n x → (stB^[j] (pairB (un (n x)) [])).length ≤ 4 * n x + 1 := by
    intro j _
    rw [stB_iter, pairB_length, un_length, List.nil_append]
    have h1 := binF_len j (n x)
    have h2 : n x / 2 ^ j ≤ n x := Nat.div_le_self _ _
    omega
  rw [fold_take_iter stB _ _ (n x) hb, stB_iter]
  simp only [unpairB_pairB, List.nil_append]
  rw [binF_bits (n x) (n x) (le_refl _)]
  rfl

theorem flat_rangeG {β : Type} (l : List β) (df : β) (f : β → Word) :
    (List.range l.length).flatMap (fun i => f (l.getD i df)) = l.flatMap f := by
  conv_rhs => rw [← rangeGet l df]
  rw [List.flatMap_map]

/-- The house encoding of a list term. -/
theorem wHouseList {β : Type} {v : β → Word} {l : α → List β} (hl : L e v l) (df : β) :
    W e (fun x => encodeList v (l x)) := by
  refine wEq (wApp (wRange (f := fun i x => [true] ++ v ((l x).getD i df)) (lLen hl)
    (wApp (wK [true]) (lGet (l := fun y : ℕ × α => l y.2) (v := v) (wLift hl) wIndex df)))
    (wK [false])) (fun x => ?_)
  unfold encodeList
  rw [flat_rangeG (l x) df (fun a => [true] ++ v a)]
  rfl

end SP88

-- ===== DECB.lean =====
/-!
# Side project 88: the guessed ACC0 circuit as a raw word, with its depth list

Every word is the code of a gate list with operations AND, OR, NOT, MOD `m` (`decB`): a header
with a width parameter and a fan-in bound `FB`, then records of fixed width (three operation
bits and `FB` fields, each a wire or empty). A second word holds one depth per gate. `validB`
tests that gates read earlier wires only and that the depths are a certificate. `encB`, `encD`
code a gate list that satisfies this.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Table
open PEqualNP.Outside.L_lib_25639.Words

noncomputable def bM (Bc : Word) : ℕ := (unpair Bc).1.length

noncomputable def bFB (Bc : Word) : ℕ := (unpair (unpair Bc).2).1.length

noncomputable def bBody (Bc : Word) : Word := (unpair (unpair Bc).2).2

/-- The width of a field: a presence bit and a wire. -/
def bFW (M : ℕ) : ℕ := 2 * M + 2

/-- The width of a record. -/
def bRW (M FB : ℕ) : ℕ := 3 + FB * bFW M

noncomputable def bS (Bc : Word) : ℕ := (bBody Bc).length / bRW (bM Bc) (bFB Bc)

noncomputable def recB (Bc : Word) (k : ℕ) : Word :=
  ((bBody Bc).drop (k * bRW (bM Bc) (bFB Bc))).take (bRW (bM Bc) (bFB Bc))

noncomputable def fldB (Bc : Word) (k j : ℕ) : Word :=
  ((recB Bc k).drop (3 + j * bFW (bM Bc))).take (bFW (bM Bc))

noncomputable def presB (Bc : Word) (k j : ℕ) : Bool := (fldB Bc k j).getD 0 false

noncomputable def wireB (Bc : Word) (k j : ℕ) : ℕ := (unpair ((fldB Bc k j).drop 1)).1.length

/-- The wires read by gate `k`: the non-empty fields, in order. -/
noncomputable def insB (Bc : Word) (k : ℕ) : List ℕ :=
  (List.range (bFB Bc)).flatMap (fun j => if presB Bc k j = true then [wireB Bc k j] else [])

def opB (m : ℕ) (b0 b1 b2 : Bool) : GateOp :=
  if b2 = true then GateOp.or
  else if b0 = true then (if b1 = true then GateOp.mod m else GateOp.or)
  else (if b1 = true then GateOp.not else GateOp.and)

theorem opB_mem (m : ℕ) (b0 b1 b2 : Bool) :
    opB m b0 b1 b2 ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [opB]

noncomputable def gateB (m : ℕ) (Bc : Word) (k : ℕ) : Gate :=
  ⟨opB m ((recB Bc k).getD 0 false) ((recB Bc k).getD 1 false) ((recB Bc k).getD 2 false),
    insB Bc k⟩

/-- The gate list coded by a word. -/
noncomputable def decB (m : ℕ) (Bc : Word) : List Gate := (List.range (bS Bc)).map (gateB m Bc)

/-- The width of a depth entry. -/
def dW (d0 : ℕ) : ℕ := 2 * d0 + 1

noncomputable def dcB (d0 : ℕ) (Dc : Word) (k : ℕ) : ℕ :=
  (unpair ((Dc.drop (k * dW d0)).take (dW d0))).1.length

/-- The depth list. -/
noncomputable def dcL (d0 : ℕ) (Bc Dc : Word) : List ℕ := (List.range (bS Bc)).map (dcB d0 Dc)

/-- Gates read earlier wires only, and the depths are a certificate. -/
noncomputable def validB (ell d0 : ℕ) (Bc Dc : Word) : Bool :=
  decide (1 ≤ bS Bc) && (List.range (bS Bc)).all (fun k =>
    decide (1 ≤ dcB d0 Dc k) && decide (dcB d0 Dc k ≤ d0) &&
      (List.range (bFB Bc)).all (fun j => !presB Bc k j ||
        (decide (wireB Bc k j < ell + k) &&
          (decide (wireB Bc k j < ell)
            || decide (dcB d0 Dc (wireB Bc k j - ell) < dcB d0 Dc k)))))

theorem decB_length (m : ℕ) (Bc : Word) : (decB m Bc).length = bS Bc := by
  unfold decB
  simp

theorem decB_get (m : ℕ) (Bc : Word) (k : ℕ) (hk : k < (decB m Bc).length) :
    (decB m Bc)[k] = gateB m Bc k := by
  have hk' : k < bS Bc := by rw [decB_length] at hk; exact hk
  have hq : (decB m Bc)[k]? = some (gateB m Bc k) := by
    unfold decB
    rw [List.getElem?_map, List.getElem?_range hk']
    rfl
  rw [List.getElem?_eq_getElem hk] at hq
  exact Option.some.inj hq

theorem dcL_get (d0 : ℕ) (Bc Dc : Word) (k : ℕ) (hk : k < bS Bc) :
    (dcL d0 Bc Dc).getD k 0 = dcB d0 Dc k := by
  unfold dcL
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem mem_insB (Bc : Word) (k u : ℕ) (hu : u ∈ insB Bc k) :
    ∃ j, j < bFB Bc ∧ presB Bc k j = true ∧ u = wireB Bc k j := by
  unfold insB at hu
  obtain ⟨j, hj, hu'⟩ := List.mem_flatMap.mp hu
  by_cases hp : presB Bc k j = true
  · rw [SP88.ifp _ _ _ hp] at hu'
    exact ⟨j, List.mem_range.mp hj, hp, by simpa using hu'⟩
  · rw [SP88.ifn _ _ _ hp] at hu'
    simp at hu'

theorem insB_length (Bc : Word) (k : ℕ) : (insB Bc k).length ≤ bFB Bc := by
  unfold insB
  have : ∀ n : ℕ, ((List.range n).flatMap
      (fun j => if presB Bc k j = true then [wireB Bc k j] else [])).length ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hp : presB Bc k n = true
      · rw [SP88.ifp _ _ _ hp]
        simp only [List.length_singleton]
        omega
      · rw [SP88.ifn _ _ _ hp]
        simp only [List.length_nil]
        omega
  exact this _

/-- What the test gives. -/
theorem decB_ok (m ell d0 : ℕ) (Bc Dc : Word) (h : validB ell d0 Bc Dc = true) :
    1 ≤ (decB m Bc).length ∧
    (∀ b ∈ decB m Bc, b.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ b.inputs.length ≤ bFB Bc) ∧
    (∀ k (hk : k < (decB m Bc).length), ∀ u ∈ (decB m Bc)[k].inputs, u < ell + k) ∧
    (∀ k (hk : k < (decB m Bc).length), 1 ≤ (dcL d0 Bc Dc).getD k 0 ∧
      (dcL d0 Bc Dc).getD k 0 ≤ d0 ∧
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_59
      ∀ u ∈ (decB m Bc)[k].inputs, ell ≤ u →
        (dcL d0 Bc Dc).getD (u - ell) 0 < (dcL d0 Bc Dc).getD k 0) := by
  unfold validB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hlen := decB_length m Bc
  refine ⟨by rw [hlen]; exact h1, fun b hb => ?_, fun k hk u hu => ?_, fun k hk => ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨opB_mem m _ _ _, insB_length Bc k⟩
  · have hk' : k < bS Bc := by rw [hlen] at hk; exact hk
    rw [decB_get] at hu
    obtain ⟨j, hj, hp, rfl⟩ := mem_insB Bc k u hu
    rcases (h2 k hk').2 j hj with hf | hf
    · rw [hf] at hp
      exact absurd hp (by simp)
    · exact hf.1
  · have hk' : k < bS Bc := by rw [hlen] at hk; exact hk
    obtain ⟨⟨d1, d2⟩, d3⟩ := h2 k hk'
    rw [dcL_get d0 Bc Dc k hk']
    refine ⟨d1, d2, fun u hu hge => ?_⟩
    rw [decB_get] at hu
    obtain ⟨j, hj, hp, rfl⟩ := mem_insB Bc k _ hu
    rcases d3 j hj with hf | hf
    · rw [hf] at hp
      exact absurd hp (by simp)
    · rcases hf.2 with hlt | hlt
      · omega
      · rw [dcL_get d0 Bc Dc _ (by have := hf.1; omega)]
        exact hlt

/-! ## Coding a gate list -/

/-- A field: a wire or empty. -/
def fldE (M : ℕ) (o : Option ℕ) : Word :=
  match o with
  | some a => true :: fieldE M a
  | none => false :: List.replicate (2 * M + 1) false

private theorem wm__gh_jkivilin_8c93b36e_59 : True := trivial

theorem fldE_len (M : ℕ) (o : Option ℕ) (h : ∀ a, o = some a → a ≤ 2 * M) :
    (fldE M o).length = bFW M := by
  cases o with
  | none => simp [fldE, bFW]
  | some a =>
    have := fieldE_len M a (h a rfl)
    simp only [fldE, List.length_cons, this, wF, bFW]

def opBits (op : GateOp) : List Bool :=
  match op with
  | GateOp.and => [false, false, false]
  | GateOp.or => [true, false, false]
  | GateOp.not => [false, true, false]
  | GateOp.mod _ => [true, true, false]
  | GateOp.maj => [false, false, true]

theorem opBits_len (op : GateOp) : (opBits op).length = 3 := by
  cases op <;> rfl

theorem opBits_dec (m : ℕ) (op : GateOp)
    (h : op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)) :
    opB m ((opBits op).getD 0 false) ((opBits op).getD 1 false) ((opBits op).getD 2 false) = op := by
  cases op with
  | and => rfl
  | or => rfl
  | not => rfl
  | mod q =>
    have hq : q = m := by simpa using h
    subst hq
    rfl
  | maj => simp at h

/-- The record of a gate. -/
def recBE (M FB : ℕ) (g : Gate) : Word :=
  opBits g.op ++ (List.range FB).flatMap (fun j => fldE M g.inputs[j]?)

noncomputable def encB (M FB : ℕ) (gs : List Gate) : Word :=
  pairB (un M) (pairB (un FB) (gs.flatMap (recBE M FB)))

/-- The depth word. -/
def encD (d0 : ℕ) (ds : List ℕ) : Word := ds.flatMap (fieldE d0)

theorem range_opt (l : List ℕ) : ∀ n : ℕ,
    (List.range n).flatMap (fun j => (l[j]?).toList) = l.take n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, range_opt l n, List.take_add_one]
    simp

section roundtrip

variable (m M FB : ℕ) (gs : List Gate)
  (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
    g.inputs.length ≤ FB ∧ ∀ u ∈ g.inputs, u ≤ M)

theorem encB_M : bM (encB M FB gs) = M := by
  unfold bM encB
  simp only [unpairB_pairB, un_length]

theorem encB_FB : bFB (encB M FB gs) = FB := by
  unfold bFB encB
  simp only [unpairB_pairB, un_length]

theorem encB_body : bBody (encB M FB gs) = gs.flatMap (recBE M FB) := by
  unfold bBody encB
  simp only [unpairB_pairB]

include hgs in
theorem fld_len (g : Gate) (hg : g ∈ gs) (j : ℕ) : (fldE M g.inputs[j]?).length = bFW M := by
  apply fldE_len
  intro a ha
  have := (hgs g hg).2.2 a (List.mem_of_getElem? ha)
  omega

include hgs in
theorem recBE_len (g : Gate) (hg : g ∈ gs) : (recBE M FB g).length = bRW M FB := by
  unfold recBE bRW
  rw [List.length_append, opBits_len,
    blocks_len _ (bFW M) (List.range FB) (fun j _ => fld_len m M FB gs hgs g hg j)]
  simp

include hgs in
theorem encB_S : bS (encB M FB gs) = gs.length := by
  unfold bS
  rw [encB_body, encB_M, encB_FB, blocks_len _ _ _ (recBE_len m M FB gs hgs)]
  exact Nat.mul_div_cancel _ (by unfold bRW; omega)

include hgs in
theorem encB_rec (k : ℕ) (hk : k < gs.length) : recB (encB M FB gs) k = recBE M FB gs[k] := by
  unfold recB
  rw [encB_body, encB_M, encB_FB]
  exact blocks_get _ _ _ k hk (recBE_len m M FB gs hgs)

include hgs in
theorem encB_fld (k : ℕ) (hk : k < gs.length) (j : ℕ) (hj : j < FB) :
    fldB (encB M FB gs) k j = fldE M gs[k].inputs[j]? := by
  have hmem : gs[k] ∈ gs := List.getElem_mem hk
  unfold fldB
  rw [encB_rec m M FB gs hgs k hk, encB_M]
  unfold recBE
  have e : (opBits gs[k].op ++ (List.range FB).flatMap (fun j => fldE M gs[k].inputs[j]?)).drop
      (3 + j * bFW M)
      = ((List.range FB).flatMap (fun j => fldE M gs[k].inputs[j]?)).drop (j * bFW M) := by
    rw [← List.drop_drop, ← opBits_len gs[k].op, List.drop_left]
  rw [e]
  have := blocks_get (fun j => fldE M gs[k].inputs[j]?) (bFW M) (List.range FB) j
    (by simpa using hj) (fun j' _ => fld_len m M FB gs hgs gs[k] hmem j')
  rw [this, List.getElem_range]

include hgs in
theorem encB_ins (k : ℕ) (hk : k < gs.length) : insB (encB M FB gs) k = gs[k].inputs := by
  have hmem : gs[k] ∈ gs := List.getElem_mem hk
  unfold insB
  rw [encB_FB]
  have e : (List.range FB).flatMap (fun j => if presB (encB M FB gs) k j = true
      then [wireB (encB M FB gs) k j] else [])
      = (List.range FB).flatMap (fun j => (gs[k].inputs[j]?).toList) := by
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    unfold presB wireB
    rw [encB_fld m M FB gs hgs k hk j hj']
    cases ho : gs[k].inputs[j]? with
    | none => simp [fldE]
    | some a =>
      have ha : a ≤ M := (hgs _ hmem).2.2 a (List.mem_of_getElem? ho)
      simp only [fldE, List.getD_cons_zero, ite_true, List.drop_succ_cons, List.drop_zero,
        Option.toList_some]
      rw [fieldE_dec M a ha]
  rw [e, range_opt, List.take_of_length_le (hgs _ hmem).2.1]

include hgs in
/-- Decoding the code gives the gate list back. -/
theorem encB_dec : decB m (encB M FB gs) = gs := by
  apply List.ext_getElem
  · rw [decB_length, encB_S m M FB gs hgs]
  · intro k h1 h2
    rw [decB_get]
    unfold gateB
    rw [encB_ins m M FB gs hgs k h2, encB_rec m M FB gs hgs k h2]
    have hb : ∀ i, i < 3 → (recBE M FB gs[k]).getD i false = (opBits gs[k].op).getD i false := by
      intro i hi
      unfold recBE
      rw [List.getD_append _ _ _ _ (by rw [opBits_len]; exact hi)]
    rw [hb 0 (by norm_num), hb 1 (by norm_num), hb 2 (by norm_num),
      opBits_dec m _ (hgs _ (List.getElem_mem h2)).1]

end roundtrip

theorem encD_get (d0 : ℕ) (ds : List ℕ) (hds : ∀ a ∈ ds, a ≤ d0) (k : ℕ) (hk : k < ds.length) :
    dcB d0 (encD d0 ds) k = ds[k] := by
  unfold dcB encD
  rw [blocks_get (fieldE d0) (dW d0) ds k hk (fun a ha => fieldE_len d0 a (by
    have := hds a ha
    omega)), fieldE_dec d0 _ (hds _ (List.getElem_mem hk))]

end SP88

-- ===== BDEF.lean =====
/-!
# Side project 88: the circuit `bC (x, w)` and what its value means

`w = pairB Wc (pairB Bc Dc)`. If the test `validB` of the guessed circuit fails, `bC` is the
circuit "true". Otherwise it is `outC` with: the gate list `decB m Bc`; for every clause index
`r` of the two reference tableaux a pair of guarded clauses; one copy per literal position,
with the string `fixS ++ padq (variable)` hard-wired.

`bC_sem`: on an address `i`, the value is false iff the assignment computed by the guessed
circuit satisfies the tableau of the check on `pairB (pairB x Wc) i`.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words

/-! ## Lengths of encoded formulas -/

theorem flat_mem_len {γ : Type} (f : γ → Word) : ∀ (l : List γ) (a : γ), a ∈ l →
    (f a).length ≤ (l.flatMap f).length
  | [], _, h => by simp at h
  | b :: l, a, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := flat_mem_len f l a h'
      omega

theorem flat_ge_len {γ : Type} (f : γ → Word) (hf : ∀ a, 1 ≤ (f a).length) : ∀ l : List γ,
    l.length ≤ (l.flatMap f).length
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := flat_ge_len f hf l
    have := hf b
    omega

theorem enc_clause_len (φ : CNF) (cl : Clause) (h : cl ∈ φ) :
    cl.length ≤ (encList (encList litBits) φ).length := by
  have h1 : (pairB (encList litBits cl) []).length ≤ (encList (encList litBits) φ).length :=
    flat_mem_len (fun a => pairB (encList litBits a) []) φ cl h
  have h2 : cl.length ≤ (encList litBits cl).length :=
    flat_ge_len (fun a => pairB (litBits a) []) (fun a => by rw [pairB_length]; omega) cl
  rw [pairB_length] at h1
  omega

theorem enc_lit_len (φ : CNF) (cl : Clause) (l : Literal) (h : cl ∈ φ) (hl : l ∈ cl) :
    l.1.bits.length ≤ (encList (encList litBits) φ).length := by
  have h1 : (pairB (encList litBits cl) []).length ≤ (encList (encList litBits) φ).length :=
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_60
    flat_mem_len (fun a => pairB (encList litBits a) []) φ cl h
  have h2 : (pairB (litBits l) []).length ≤ (encList litBits cl).length :=
    flat_mem_len (fun a => pairB (litBits a) []) cl l hl
  rw [pairB_length] at h1 h2
  have h3 : (litBits l).length = 2 * l.1.bits.length + 2 := by
    unfold litBits
    rw [pairB_length]
    simp
  simp only [List.length_nil] at h1 h2
  omega

/-! ## The parameters -/

section defs

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) (m d0 : ℕ)

/-- The part of `pairB (pairB x Wc) i` before `i`. -/
noncomputable def pfxY (x Wc : Word) : Word :=
  List.replicate (pairB x Wc).length true ++ false :: pairB x Wc

private theorem wm__gh_jkivilin_8c93b36e_60 : True := trivial

theorem y_eq (x Wc i : Word) : pairB (pairB x Wc) i = pfxY x Wc ++ i := by
  unfold pfxY
  show List.replicate (pairB x Wc).length true ++ false :: (pairB x Wc ++ i) = _
  simp

/-- The time bound of the check on this input. -/
noncomputable def Tof (x Wc : Word) : ℕ := qT.eval ((pfxY x Wc).length + NN c₀ x.length)

/-- The reference tableau with all address symbols equal to `s`. -/
noncomputable def tbR (s : ℕ) (x Wc : Word) : CNF :=
  tableau c (zsOf (pfxY x Wc) ++ List.replicate (NN c₀ x.length) s) 0 (Tof c₀ qT x Wc)

/-- The width of a query, and of a clause in slots. -/
noncomputable def Lq (x Wc : Word) : ℕ :=
  (encList (encList litBits) (tbR c₀ c qT 0 x Wc)).length
    + (encList (encList litBits) (tbR c₀ c qT 1 x Wc)).length

/-- The part of the trace string before the query. -/
noncomputable def fixS (x Wc : Word) : Word :=
  List.replicate (2 * x.length + (2 * Wc.length + Lq c₀ c qT x Wc + 1) + 1) true
    ++ false :: (List.replicate x.length true ++ false ::
      (x ++ (List.replicate Wc.length true ++ false :: Wc)))

theorem s_eq (x Wc q i : Word) (hq : q.length = Lq c₀ c qT x Wc) :
    pairB (pairB x (pairB Wc q)) i = fixS c₀ c qT x Wc ++ q ++ i := by
  unfold fixS
  have e1 : (pairB x (pairB Wc q)).length
      = 2 * x.length + (2 * Wc.length + Lq c₀ c qT x Wc + 1) + 1 := by
    rw [pairB_length, pairB_length, hq]
  show List.replicate (pairB x (pairB Wc q)).length true ++ false :: (pairB x (pairB Wc q) ++ i) = _
  rw [e1]
  show _ ++ false :: ((List.replicate x.length true ++ false ::
    (x ++ (List.replicate Wc.length true ++ false :: (Wc ++ q)))) ++ i) = _
  simp

/-- The number of hard-wired inputs of the guessed circuit. -/
noncomputable def Pof (x Wc : Word) : ℕ := (fixS c₀ c qT x Wc).length + Lq c₀ c qT x Wc

/-- Guarded clause `g`: clause `g / 2` of reference `g % 2`. -/
noncomputable def clG (x Wc : Word) (g : ℕ) : Clause :=
  if g % 2 = 1 then (tbR c₀ c qT 1 x Wc).getD (g / 2) [] else (tbR c₀ c qT 0 x Wc).getD (g / 2) []

/-- The variable of slot `v`. -/
noncomputable def varS (x Wc : Word) (v : ℕ) : ℕ :=
  ((clG c₀ c qT x Wc (v / Lq c₀ c qT x Wc)).getD (v % Lq c₀ c qT x Wc) (0, false)).1

/-- The bits of a variable, padded to the query width. -/
def padq (L u : ℕ) : Word := u.bits ++ List.replicate (L - u.bits.length) false

/-- The hard-wired prefix of slot `v`. -/
noncomputable def preS (x Wc : Word) (v : ℕ) : Word :=
  fixS c₀ c qT x Wc ++ padq (Lq c₀ c qT x Wc) (varS c₀ c qT x Wc v)

/-- Where the address cells start, for this input. -/
noncomputable def offX (x Wc : Word) : ℕ :=
  offS c (zsOf (pfxY x Wc)).length (NN c₀ x.length) (Tof c₀ qT x Wc)

/-- The guarded clause `g`. -/
noncomputable def gclS (x Wc : Word) (g : ℕ) : GClause :=
  (if c.kin < c.nstk ∧ offX c₀ c qT x Wc ≤ g / 2 ∧ g / 2 < offX c₀ c qT x Wc + NN c₀ x.length
    then [(g / 2 - offX c₀ c qT x Wc, decide (g % 2 = 1))] else [],
   (List.range (clG c₀ c qT x Wc g).length).map
    (fun a => (g * Lq c₀ c qT x Wc + a, ((clG c₀ c qT x Wc g).getD a (0, false)).2)))

/-- The number of clauses of a reference tableau. -/
noncomputable def Gof (x Wc : Word) : ℕ := (tbR c₀ c qT 0 x Wc).length

noncomputable def wcOf (w : Word) : Word := (unpair w).1

noncomputable def bcOf (w : Word) : Word := (unpair (unpair w).2).1

noncomputable def dcOf (w : Word) : Word := (unpair (unpair w).2).2

/-- The number of inputs of the guessed circuit. -/
noncomputable def ellOf (x Wc : Word) : ℕ := Pof c₀ c qT x Wc + NN c₀ x.length

/-- The circuit built from `(x, w)`. -/
noncomputable def bC (x w : Word) : Circuit :=
  if validB (ellOf c₀ c qT x (wcOf w)) d0 (bcOf w) (dcOf w) = true then
    outC (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
      (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
      (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1)
      ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w)))
  else ⟨[⟨GateOp.and, []⟩], NN c₀ x.length⟩

/-- The assignment computed by the guessed circuit at the address `i`. -/
noncomputable def sigA (x w i : Word) (u : ℕ) : Bool :=
  (wiresV (decB m (bcOf w)) (fixS c₀ c qT x (wcOf w) ++ padq (Lq c₀ c qT x (wcOf w)) u ++ i)).getD
    (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1) false

end defs

/-! ## Facts about the parameters -/

section facts

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) (m d0 : ℕ) (x Wc : Word)

theorem clG_mem (g : ℕ) (hne : clG c₀ c qT x Wc g ≠ []) :
    clG c₀ c qT x Wc g ∈ tbR c₀ c qT 0 x Wc ∨ clG c₀ c qT x Wc g ∈ tbR c₀ c qT 1 x Wc := by
  unfold clG at hne ⊢
  by_cases h : g % 2 = 1
  · rw [SP88.ifp _ _ _ h] at hne ⊢
    right
    by_cases hl : g / 2 < (tbR c₀ c qT 1 x Wc).length
    · rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    · rw [List.getD_eq_default _ _ (by omega)] at hne
      exact absurd rfl hne
  · rw [SP88.ifn _ _ _ h] at hne ⊢
    left
    by_cases hl : g / 2 < (tbR c₀ c qT 0 x Wc).length
    · rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    · rw [List.getD_eq_default _ _ (by omega)] at hne
      exact absurd rfl hne

theorem clG_len (g : ℕ) : (clG c₀ c qT x Wc g).length ≤ Lq c₀ c qT x Wc := by
  by_cases hne : clG c₀ c qT x Wc g = []
  · rw [hne]
    exact Nat.zero_le _
  · unfold Lq
    rcases clG_mem c₀ c qT x Wc g hne with h | h
    · have := enc_clause_len _ _ h
      omega
    · have := enc_clause_len _ _ h
      omega

theorem clG_bits (g a : ℕ) :
    ((clG c₀ c qT x Wc g).getD a (0, false)).1.bits.length ≤ Lq c₀ c qT x Wc := by
  by_cases ha : a < (clG c₀ c qT x Wc g).length
  · have hne : clG c₀ c qT x Wc g ≠ [] := by
      intro h
      rw [h] at ha
      simp at ha
    rw [List.getD_eq_getElem _ _ ha]
    have hl := List.getElem_mem ha
    unfold Lq
    rcases clG_mem c₀ c qT x Wc g hne with h | h
    · have := enc_lit_len _ _ _ h hl
      omega
    · have := enc_lit_len _ _ _ h hl
      omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem padq_len (L u : ℕ) (h : u.bits.length ≤ L) : (padq L u).length = L := by
  unfold padq
  rw [List.length_append, List.length_replicate]
  omega

theorem preS_len (v : ℕ) : (preS c₀ c qT x Wc v).length = Pof c₀ c qT x Wc := by
  unfold preS Pof
  rw [List.length_append, padq_len _ _ (by unfold varS; exact clG_bits c₀ c qT x Wc _ _)]

theorem varS_slot (g a : ℕ) (ha : a < Lq c₀ c qT x Wc) :
    varS c₀ c qT x Wc (g * Lq c₀ c qT x Wc + a) = ((clG c₀ c qT x Wc g).getD a (0, false)).1 := by
  unfold varS
  rw [(dec_div' g a _ ha).1, (dec_div' g a _ ha).2]

end facts

end SP88

-- ===== BSEM.lean =====
/-!
# Side project 88: the value of `bC`

`bC_sem`: when the guessed circuit passes its test, `bC (x, w)` is false on the address `i` iff
the assignment `sigA` (the guessed circuit with the variable's padded bits hard-wired) satisfies
the tableau of the check on `pairB (pairB x Wc) i`. `bC_triv`: otherwise it is true.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words

theorem range_all_getD {γ : Type} (l : List γ) (d : γ) (p : γ → Bool) :
    (List.range l.length).all (fun a => p (l.getD a d)) = l.all p := by
  conv_rhs => rw [← rangeGet l d]
  rw [List.all_map]
  rfl

theorem all_ne_any (f : ℕ → Bool) (cl : Clause) :
    cl.all (fun l => f l.1 != l.2) = !(cl.any (fun l => f l.1 == l.2)) := by
  induction cl with
  | nil => rfl
  | cons a cl ih =>
    rw [List.all_cons, List.any_cons, ih]
    cases f a.1 <;> cases a.2 <;> simp

section sem

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) (m d0 : ℕ) (x w i : Word)

theorem bC_triv (hi : i.length = NN c₀ x.length)
    (hv : ¬ validB (ellOf c₀ c qT x (wcOf w)) d0 (bcOf w) (dcOf w) = true) :
    (bC c₀ c qT m d0 x w).eval i = true := by
  unfold bC
  rw [SP88.ifn _ _ _ hv]
  show (wiresV [⟨GateOp.and, []⟩] i).getD (NN c₀ x.length) false = true
  show (i ++ [gateV GateOp.and [] i]).getD (NN c₀ x.length) false = true
  rw [List.getD_append_right _ _ _ _ (by omega), hi, Nat.sub_self]
  rfl

/-- The value of one guarded clause. -/
theorem viol_gcl (g : ℕ) :
    viol (preS c₀ c qT x (wcOf w)) (decB m (bcOf w))
        (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1) i (gclS c₀ c qT x (wcOf w) g)
      = (guardB c (zsOf (pfxY x (wcOf w))).length (NN c₀ x.length) (Tof c₀ qT x (wcOf w)) i
          (decide (g % 2 = 1)) (g / 2)
        && !(Clause.eval (sigA c₀ c qT m x w i) (clG c₀ c qT x (wcOf w) g))) := by
  unfold viol gclS
  congr 1
  · unfold guardB offX
    by_cases hz : c.kin < c.nstk ∧
        offS c (zsOf (pfxY x (wcOf w))).length (NN c₀ x.length) (Tof c₀ qT x (wcOf w)) ≤ g / 2 ∧
        g / 2 < offS c (zsOf (pfxY x (wcOf w))).length (NN c₀ x.length) (Tof c₀ qT x (wcOf w))
          + NN c₀ x.length
    · rw [SP88.ifp _ _ _ hz, SP88.ifp _ _ _ hz]
      simp
    · rw [SP88.ifn _ _ _ hz, SP88.ifn _ _ _ hz]
      rfl
  · rw [List.all_map]
    have e : (List.range (clG c₀ c qT x (wcOf w) g).length).all
        ((fun p : ℕ × Bool => sig (preS c₀ c qT x (wcOf w)) (decB m (bcOf w))
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_61
          (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1) i p.1 != p.2)
          ∘ fun a => (g * Lq c₀ c qT x (wcOf w) + a,
            ((clG c₀ c qT x (wcOf w) g).getD a (0, false)).2))
        = (List.range (clG c₀ c qT x (wcOf w) g).length).all (fun a =>
          (fun l : Literal => sigA c₀ c qT m x w i l.1 != l.2)
            ((clG c₀ c qT x (wcOf w) g).getD a (0, false))) := by
      apply all_congr'
      intro a ha
      have ha' : a < Lq c₀ c qT x (wcOf w) :=
        lt_of_lt_of_le (List.mem_range.mp ha) (clG_len c₀ c qT x (wcOf w) g)
      show (sig (preS c₀ c qT x (wcOf w)) (decB m (bcOf w))
        (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1) i (g * Lq c₀ c qT x (wcOf w) + a)
          != ((clG c₀ c qT x (wcOf w) g).getD a (0, false)).2) = _
      unfold sig preS sigA
      rw [varS_slot c₀ c qT x (wcOf w) g a ha']
    rw [e, range_all_getD (clG c₀ c qT x (wcOf w) g) (0, false)
      (fun l : Literal => sigA c₀ c qT m x w i l.1 != l.2), all_ne_any]
    rfl

private theorem wm__gh_jkivilin_8c93b36e_61 : True := trivial

theorem bC_sem (hi : i.length = NN c₀ x.length)
    (hv : validB (ellOf c₀ c qT x (wcOf w)) d0 (bcOf w) (dcOf w) = true) :
    (bC c₀ c qT m d0 x w).eval i = false ↔
      CNF.eval (sigA c₀ c qT m x w i)
        (tableau c (zsOf (pairB (pairB x (wcOf w)) i)) 0 (Tof c₀ qT x (wcOf w))) = true := by
  obtain ⟨hS1, _, hrange, _⟩ := decB_ok m (ellOf c₀ c qT x (wcOf w)) d0 (bcOf w) (dcOf w) hv
  have hSl := decB_length m (bcOf w)
  unfold bC
  rw [SP88.ifp _ _ _ hv]
  have hev := outC_eval (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
    (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
    (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1) i hi
    (preS_len c₀ c qT x (wcOf w))
    ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w))) hrange
    (by unfold ellOf; omega) (by unfold ellOf; omega)
    (by
      intro c' hc'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc'
      have hg' := List.mem_range.mp hg
      unfold gclS
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · by_cases hz : c.kin < c.nstk ∧ offX c₀ c qT x (wcOf w) ≤ g / 2 ∧
            g / 2 < offX c₀ c qT x (wcOf w) + NN c₀ x.length
        · rw [SP88.ifp _ _ _ hz] at hp
          simp only [List.mem_singleton] at hp
          rw [hp]
          show g / 2 - offX c₀ c qT x (wcOf w) < _
          omega
        · rw [SP88.ifn _ _ _ hz] at hp
          simp at hp
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        have ha' : a < Lq c₀ c qT x (wcOf w) :=
          lt_of_lt_of_le (List.mem_range.mp ha) (clG_len c₀ c qT x (wcOf w) g)
        exact idx_lt g _ a _ hg' ha')
  rw [hev]
  have hz : zsOf (pairB (pairB x (wcOf w)) i) = zsOf (pfxY x (wcOf w)) ++ zsOf i := by
    rw [y_eq]
    unfold zsOf
    rw [List.map_append]
  rw [hz, tab_guard, hi]
  have hany : ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w))).any
      (viol (preS c₀ c qT x (wcOf w)) (decB m (bcOf w))
        (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1) i) = false ↔
      ∀ g, g < 2 * Gof c₀ c qT x (wcOf w) →
        (guardB c (zsOf (pfxY x (wcOf w))).length (NN c₀ x.length) (Tof c₀ qT x (wcOf w)) i
          (decide (g % 2 = 1)) (g / 2) = true →
          Clause.eval (sigA c₀ c qT m x w i) (clG c₀ c qT x (wcOf w) g) = true) := by
    rw [List.any_eq_false]
    constructor
    · intro h g hg hgd
      have := h _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩)
      rw [viol_gcl, hgd] at this
      simpa using this
    · intro h c' hc'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc'
      have := h g (List.mem_range.mp hg)
      rw [viol_gcl]
      cases hgd : guardB c (zsOf (pfxY x (wcOf w))).length (NN c₀ x.length)
          (Tof c₀ qT x (wcOf w)) i (decide (g % 2 = 1)) (g / 2) with
      | false => simp
      | true =>
        rw [this hgd]
        simp
  rw [hany]
  constructor
  · intro h r hr
    have hr' : r < Gof c₀ c qT x (wcOf w) := hr
    have h0 := h (2 * r) (by omega)
    have h1 := h (2 * r + 1) (by omega)
    have e0 : clG c₀ c qT x (wcOf w) (2 * r) = (tbR c₀ c qT 0 x (wcOf w)).getD r [] := by
      unfold clG
      rw [SP88.ifn _ _ _ (by omega), show 2 * r / 2 = r by omega]
    have e1 : clG c₀ c qT x (wcOf w) (2 * r + 1) = (tbR c₀ c qT 1 x (wcOf w)).getD r [] := by
      unfold clG
      rw [SP88.ifp _ _ _ (by omega), show (2 * r + 1) / 2 = r by omega]
    rw [e0, show 2 * r / 2 = r by omega,
      show decide (2 * r % 2 = 1) = false by simp] at h0
    rw [e1, show (2 * r + 1) / 2 = r by omega,
      show decide ((2 * r + 1) % 2 = 1) = true by simp] at h1
    exact ⟨h0, h1⟩
  · intro h g hg
    have hr : g / 2 < Gof c₀ c qT x (wcOf w) := by omega
    obtain ⟨h0, h1⟩ := h (g / 2) hr
    unfold clG
    by_cases hp : g % 2 = 1
    · rw [SP88.ifp _ _ _ hp, show decide (g % 2 = 1) = true by simpa using hp]
      exact h1
    · rw [SP88.ifn _ _ _ hp, show decide (g % 2 = 1) = false by simpa using hp]
      exact h0

end sem

end SP88

-- ===== BT1.lean =====
/-!
# Side project 88: terms for the parameters of `bC`

For word terms `X`, `Wc`: the numbers `NN`, `Tof`, `Lq`, `Gof`, `Pof`, `ellOf`, `offX`, the
words `pfxY`, `fixS`, and the two reference tableaux as `Cnf` terms.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library
open SP71

/-! ## The number of clauses before the input cells -/

theorem blank_len (kin H : ℕ) (f : ℕ → ℕ → Clause) : ∀ K : ℕ,
    ((List.range K).flatMap fun k => if k = kin then [] else (List.range H).map (f k)).length
      = (if kin < K then K - 1 else K) * H
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, blank_len kin H f K]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : K = kin
    · subst h
      rw [SP88.ifp _ _ _ rfl, SP88.ifn _ _ _ (lt_irrefl _), SP88.ifp _ _ _ (Nat.lt_succ_self _)]
      simp
    · rw [SP88.ifn _ _ _ h]
      simp only [List.length_map, List.length_range]
      by_cases h2 : kin < K
      · rw [SP88.ifp _ _ _ h2, SP88.ifp _ _ _ (by omega)]
        have e : K + 1 - 1 = (K - 1) + 1 := by omega
        rw [e, Nat.add_mul, Nat.one_mul]
      · rw [SP88.ifn _ _ _ h2, SP88.ifn _ _ _ (by omega), Nat.add_mul, Nat.one_mul]

theorem tabA_length (c : Code) (n T : ℕ) :
    (tabA c n T).length = 2 + (if c.kin < c.nstk then c.nstk - 1 else c.nstk) * cellsOf n 0 T := by
  unfold tabA
  rw [List.length_append, blank_len]
  rfl

section terms

variable {α : Type} {e : α → Word}

theorem lZs {y : α → Word} (hy : W e y) : L e un (fun a => zsOf (y a)) := by
  have hb : N (extended e) (fun z : ℕ × α => cond ((y z.2).getD z.1 false) 1 0) := by
    refine wEq (wIf (bGet (wLift hy) wIndex) (nK 1) (nK 0)) (fun z => ?_)
    dsimp only
    cases (y z.2).getD z.1 false <;> rfl
  refine wEq (lRange (f := fun i a => cond ((y a).getD i false) 1 0) (wLen hy) hb) (fun a => ?_)
  dsimp only
  congr 1
  unfold zsOf
  conv_rhs => rw [← rangeGet (y a) false]
  rw [List.map_map]
  rfl

theorem lRep {n : α → ℕ} (hn : N e n) (s : ℕ) : L e un (fun a => List.replicate (n a) s) := by
  refine wEq (lRange (f := fun _ _ => s) hn (nK s)) (fun a => ?_)
  dsimp only
  congr 1
  simp

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) {X Wc : α → Word} (hX : W e X) (hWc : W e Wc)

include hX in
theorem nNN : N e (fun a => NN c₀ (X a).length) :=
  nAdd (wLen hX) (nMul (nK c₀) (nAdd (nLog (nAdd (wLen hX) (nK 2)) (fun _ => by omega)) (nK 1)))

include hX hWc in
theorem wPfxY : W e (fun a => pfxY (X a) (Wc a)) :=
  wEq (wPair (wPair hX hWc) (wK [])) (fun a => by
    unfold pfxY
    show List.replicate (pairB (X a) (Wc a)).length true ++ false :: (pairB (X a) (Wc a) ++ []) = _
    rw [List.append_nil])

include hX hWc in
theorem nTof : N e (fun a => Tof c₀ qT (X a) (Wc a)) :=
  wEq (nPoly qT (wApp (wPfxY hX hWc) (wRepeat (nNN c₀ hX) true))) (fun a => by
    dsimp only
    unfold Tof
    rw [List.length_append, List.length_replicate])

include hX hWc in
theorem cTb (s : ℕ) : Cnf e (fun a => tbR c₀ c qT s (X a) (Wc a)) := by
  have hz : L e un (fun a => zsOf (pfxY (X a) (Wc a)) ++ List.replicate (NN c₀ (X a).length) s) :=
    lApp (lZs (wPfxY hX hWc)) (lRep (nNN c₀ hX) s)
  have hT := nTof c₀ qT hX hWc
  have hh := nAdd (nAdd (nAdd (lLen hz) (nK 0)) hT) (nK 2)
  exact cnfC_append (cnfC_append (initC c hz (nK 0) hh)
    (cnfC_flatMap_range (φ := fun t a => stepClauses c.nstk
      (cellsOf (zsOf (pfxY (X a) (Wc a)) ++ List.replicate (NN c₀ (X a).length) s).length 0
        (Tof c₀ qT (X a) (Wc a))) (bound c) c.prog t) hT
      (stepC c.nstk (bound c) c.prog (natC_snd hh) wIndex))) (finalC c (bound c) hT)

include hX hWc in
theorem nLq : N e (fun a => Lq c₀ c qT (X a) (Wc a)) :=
  nAdd (wLen (cTb c₀ c qT hX hWc 0)) (wLen (cTb c₀ c qT hX hWc 1))

include hX hWc in
theorem nGof : N e (fun a => Gof c₀ c qT (X a) (Wc a)) := lLen (cTb c₀ c qT hX hWc 0)

include hX hWc in
theorem wFixS : W e (fun a => fixS c₀ c qT (X a) (Wc a)) :=
  wApp (wRepeat (nAdd (nAdd (nMul (nK 2) (wLen hX))
      (nAdd (nAdd (nMul (nK 2) (wLen hWc)) (nLq c₀ c qT hX hWc)) (nK 1))) (nK 1)) true)
    (wApp (wK [false]) (wApp (wRepeat (wLen hX) true) (wApp (wK [false])
      (wApp hX (wApp (wRepeat (wLen hWc) true) (wApp (wK [false]) hWc))))))

include hX hWc in
theorem nPof : N e (fun a => Pof c₀ c qT (X a) (Wc a)) :=
  nAdd (wLen (wFixS c₀ c qT hX hWc)) (nLq c₀ c qT hX hWc)

include hX hWc in
theorem nEll : N e (fun a => ellOf c₀ c qT (X a) (Wc a)) :=
  nAdd (nPof c₀ c qT hX hWc) (nNN c₀ hX)

include hX hWc in
theorem nOffX : N e (fun a => offX c₀ c qT (X a) (Wc a)) := by
  have hPy : N e (fun a => (zsOf (pfxY (X a) (Wc a))).length) := lLen (lZs (wPfxY hX hWc))
  have hH : N e (fun a => cellsOf ((zsOf (pfxY (X a) (Wc a))).length + NN c₀ (X a).length) 0
      (Tof c₀ qT (X a) (Wc a))) :=
    nAdd (nAdd (nAdd (nAdd hPy (nNN c₀ hX)) (nK 0)) (nTof c₀ qT hX hWc)) (nK 2)
  refine wEq (nAdd (nAdd (nK 2) (nMul (nK (if c.kin < c.nstk then c.nstk - 1 else c.nstk)) hH))
    hPy) (fun a => ?_)
  dsimp only
  unfold offX offS
  rw [tabA_length]

end terms

end SP88

-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_62
-- ===== BT2.lean =====
/-!
# Side project 88: terms for the coded ACC0 circuit and its test
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Table
open PEqualNP.Outside.L_lib_25639.Words PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

variable {α : Type} {e : α → Word}

section bterms

variable {bc : α → Word} (hB : W e bc)

include hB

private theorem wm__gh_jkivilin_8c93b36e_62 : True := trivial

theorem nBM : N e (fun x => bM (bc x)) := wLen (wFst hB)

theorem nBFB : N e (fun x => bFB (bc x)) := wLen (wFst (wSnd hB))

theorem wBBody : W e (fun x => bBody (bc x)) := wSnd (wSnd hB)

theorem nBFW : N e (fun x => bFW (bM (bc x))) := nAdd (nMul (nK 2) (nBM hB)) (nK 2)

theorem nBRW : N e (fun x => bRW (bM (bc x)) (bFB (bc x))) :=
  nAdd (nK 3) (nMul (nBFB hB) (nBFW hB))

theorem nBS : N e (fun x => bS (bc x)) := nDiv (wLen (wBBody hB)) (nBRW hB)

theorem wRecB {k : α → ℕ} (hk : N e k) : W e (fun x => recB (bc x) (k x)) :=
  wTake (nBRW hB) (wDrop (nMul hk (nBRW hB)) (wBBody hB))

theorem wFldB {k j : α → ℕ} (hk : N e k) (hj : N e j) : W e (fun x => fldB (bc x) (k x) (j x)) :=
  wTake (nBFW hB) (wDrop (nAdd (nK 3) (nMul hj (nBFW hB))) (wRecB hB hk))

theorem bPresB {k j : α → ℕ} (hk : N e k) (hj : N e j) :
    B e (fun x => presB (bc x) (k x) (j x)) := bGet (wFldB hB hk hj) (nK 0)

theorem nWireB {k j : α → ℕ} (hk : N e k) (hj : N e j) :
    N e (fun x => wireB (bc x) (k x) (j x)) := wLen (wFst (wDrop (nK 1) (wFldB hB hk hj)))

end bterms

theorem nDcB (d0 : ℕ) {dc : α → Word} (hD : W e dc) {k : α → ℕ} (hk : N e k) :
    N e (fun x => dcB d0 (dc x) (k x)) :=
  wLen (wFst (wTake (nK (dW d0)) (wDrop (nMul hk (nK (dW d0))) hD)))

theorem bValidB (d0 : ℕ) {bc dc : α → Word} {ell : α → ℕ} (hB : W e bc) (hD : W e dc)
    (hell : N e ell) : B e (fun x => validB (ell x) d0 (bc x) (dc x)) := by
  have B1 : W (extended e) (fun y : ℕ × α => bc y.2) := wLift hB
  have D1 : W (extended e) (fun y : ℕ × α => dc y.2) := wLift hD
  have K1 : N (extended e) (fun y : ℕ × α => y.1) := wIndex
  have B2 : W (extended (extended e)) (fun z : ℕ × ℕ × α => bc z.2.2) := wLift B1
  have D2 : W (extended (extended e)) (fun z : ℕ × ℕ × α => dc z.2.2) := wLift D1
  have K2 : N (extended (extended e)) (fun z : ℕ × ℕ × α => z.2.1) := wLift K1
  have J2 : N (extended (extended e)) (fun z : ℕ × ℕ × α => z.1) := wIndex
  have L2 : N (extended (extended e)) (fun z : ℕ × ℕ × α => ell z.2.2) := wLift (wLift hell)
  have WI := nWireB B2 K2 J2
  have inner : B (extended (extended e)) (fun z : ℕ × ℕ × α =>
      !presB (bc z.2.2) z.2.1 z.1 ||
        (decide (wireB (bc z.2.2) z.2.1 z.1 < ell z.2.2 + z.2.1) &&
          (decide (wireB (bc z.2.2) z.2.1 z.1 < ell z.2.2)
            || decide (dcB d0 (dc z.2.2) (wireB (bc z.2.2) z.2.1 z.1 - ell z.2.2)
              < dcB d0 (dc z.2.2) z.2.1)))) :=
    bOr (bNot (bPresB B2 K2 J2))
      (bAnd (nLt WI (nAdd L2 K2))
        (bOr (nLt WI L2) (nLt (nDcB d0 D2 (nSub WI L2)) (nDcB d0 D2 K2))))
  have mid : B (extended e) (fun y : ℕ × α =>
      decide (1 ≤ dcB d0 (dc y.2) y.1) && decide (dcB d0 (dc y.2) y.1 ≤ d0) &&
        (List.range (bFB (bc y.2))).all (fun j => !presB (bc y.2) y.1 j ||
          (decide (wireB (bc y.2) y.1 j < ell y.2 + y.1) &&
            (decide (wireB (bc y.2) y.1 j < ell y.2)
              || decide (dcB d0 (dc y.2) (wireB (bc y.2) y.1 j - ell y.2)
                < dcB d0 (dc y.2) y.1))))) :=
    bAnd (bAnd (nLe (nK 1) (nDcB d0 D1 K1)) (nLe (nDcB d0 D1 K1) (nK d0)))
      (wForall (f := fun j (y : ℕ × α) => !presB (bc y.2) y.1 j ||
          (decide (wireB (bc y.2) y.1 j < ell y.2 + y.1) &&
            (decide (wireB (bc y.2) y.1 j < ell y.2)
              || decide (dcB d0 (dc y.2) (wireB (bc y.2) y.1 j - ell y.2)
                < dcB d0 (dc y.2) y.1)))) (nBFB B1) inner)
  exact bAnd (nLe (nK 1) (nBS hB))
    (wForall (f := fun k x => decide (1 ≤ dcB d0 (dc x) k) && decide (dcB d0 (dc x) k ≤ d0) &&
        (List.range (bFB (bc x))).all (fun j => !presB (bc x) k j ||
          (decide (wireB (bc x) k j < ell x + k) &&
            (decide (wireB (bc x) k j < ell x)
              || decide (dcB d0 (dc x) (wireB (bc x) k j - ell x) < dcB d0 (dc x) k)))))
      (nBS hB) mid)

end SP88

-- ===== BT3.lean =====
/-!
# Side project 88: encoded gates as terms

The house encoding of a gate and of a circuit (`gateEnc`, `circEnc`), and terms for: a gate from
an operation number and an input list term (`wGate`); the renamed wire `rho` (`nRho`); a renamed
gate of the coded ACC0 circuit (`wGate3`); a guarded clause's literals (`wCl`) and the
hard-wired prefix of a slot (`wPreS`).
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

/-- The number of an operation in the encoding of the statement. -/
def opc (op : GateOp) : ℕ :=
  match op with
  | GateOp.and => 0
  | GateOp.or => 1
  | GateOp.not => 2
  | GateOp.maj => 3
  | GateOp.mod q => q + 4

/-- The encoding of a gate. -/
def gateEnc (g : Gate) : Word := encodeNat (opc g.op) ++ encodeList encodeNat g.inputs

/-- The encoding of a circuit, as in the statement. -/
def circEnc (C : Circuit) : Word := encodeList gateEnc C.gates ++ encodeNat C.output

theorem opc_opB (m : ℕ) (b0 b1 b2 : Bool) :
    opc (opB m b0 b1 b2) = if b2 = true then 1
      else if b0 = true then (if b1 = true then m + 4 else 1) else (if b1 = true then 2 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

variable {α : Type} {e : α → Word}

/-- A gate from its operation number and its input list. -/
theorem wGate {opn : α → ℕ} {ins : α → List ℕ} (ho : N e opn) (hi : L e encodeNat ins)
    {g : α → Gate} (hg : ∀ x, opc (g x).op = opn x ∧ (g x).inputs = ins x) :
    W e (fun x => gateEnc (g x)) :=
  wEq (wApp (wEncNat ho) (wHouseList hi 0)) (fun x => by
    unfold gateEnc
    rw [(hg x).1, (hg x).2])

theorem lNil {β : Type} (v : β → Word) : L e v (fun _ => ([] : List β)) := wK []

theorem lOne {n : α → ℕ} (hn : N e n) : L e encodeNat (fun x => [n x]) :=
  lCons (wEncNat hn) (lNil encodeNat)

/-- A conditional between two list terms. -/
theorem lIf {β : Type} {v : β → Word} {p : α → Prop} [DecidablePred p] {a b : α → List β}
    (hp : Test e p) (ha : L e v a) (hb : L e v b) : L e v (fun x => if p x then a x else b x) :=
  wEq (propIf hp ha hb) (fun x => by
    dsimp only
    split_ifs <;> rfl)

/-- The renamed wire. -/
theorem nRho {Nn P base r : α → ℕ} {pv : α → Word} (hN : N e Nn) (hP : N e P) (hb : N e base)
    (hr : N e r) (hpv : W e pv) : N e (fun x => rho (Nn x) (P x) (pv x) (base x) (r x)) :=
  nIf (nLt hr hP) (nIf (bTrue (bGet hpv hr)) hN (nAdd hN (nK 1)))
    (nIf (nLt hr (nAdd hP hN)) (nSub hr hP) (nAdd hb (nSub hr (nAdd hP hN))))

theorem map_ins (ρ : ℕ → ℕ) (Bc : Word) (k : ℕ) :
    (insB Bc k).map ρ = (List.range (bFB Bc)).flatMap
      (fun j => if presB Bc k j = true then [ρ (wireB Bc k j)] else []) := by
  unfold insB
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  split_ifs <;> rfl

/-- A gate of the coded circuit with its wires renamed. -/
theorem wGate3 (m : ℕ) {Nn P base k : α → ℕ} {pv bc : α → Word} (hN : N e Nn) (hP : N e P)
    (hb : N e base) (hk : N e k) (hpv : W e pv) (hB : W e bc) :
    W e (fun x => gateEnc (mapG (rho (Nn x) (P x) (pv x) (base x)) (gateB m (bc x) (k x)))) := by
  have R := wRecB hB hk
  have hop : N e (fun x => if (recB (bc x) (k x)).getD 2 false = true then 1
      else if (recB (bc x) (k x)).getD 0 false = true
        then (if (recB (bc x) (k x)).getD 1 false = true then m + 4 else 1)
        else (if (recB (bc x) (k x)).getD 1 false = true then 2 else 0)) :=
    nIf (bTrue (bGet R (nK 2))) (nK 1)
      (nIf (bTrue (bGet R (nK 0))) (nIf (bTrue (bGet R (nK 1))) (nK (m + 4)) (nK 1))
        (nIf (bTrue (bGet R (nK 1))) (nK 2) (nK 0)))
  have hins : L e encodeNat (fun x => (List.range (bFB (bc x))).flatMap
      (fun j => if presB (bc x) (k x) j = true
        then [rho (Nn x) (P x) (pv x) (base x) (wireB (bc x) (k x) j)] else [])) :=
    lJoinRange (f := fun j x => if presB (bc x) (k x) j = true
        then [rho (Nn x) (P x) (pv x) (base x) (wireB (bc x) (k x) j)] else []) (nBFB hB)
      (lIf (bTrue (bPresB (wLift hB) (wLift hk) wIndex))
        (lOne (nRho (wLift hN) (wLift hP) (wLift hb) (nWireB (wLift hB) (wLift hk) wIndex)
          (wLift hpv))) (lNil encodeNat))
  exact wGate hop hins (fun x => ⟨opc_opB m _ _ _, map_ins _ _ _⟩)

section clause

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) {X Wc : α → Word} (hX : W e X) (hWc : W e Wc)

include hX hWc

/-- The literals of a guarded clause. -/
theorem wCl {g : α → ℕ} (hg : N e g) :
    L e litBits (fun a => clG c₀ c qT (X a) (Wc a) (g a)) :=
  wEq (propIf (nEq (nMod hg (nK 2)) (nK 1))
      (lGet (v := encList litBits) (cTb c₀ c qT hX hWc 1) (nDiv hg (nK 2)) [])
      (lGet (v := encList litBits) (cTb c₀ c qT hX hWc 0) (nDiv hg (nK 2)) []))
    (fun a => by
      dsimp only
      unfold clG
      split_ifs <;> rfl)

/-- The hard-wired prefix of a slot. -/
theorem wPreS {v : α → ℕ} (hv : N e v) : W e (fun a => preS c₀ c qT (X a) (Wc a) (v a)) := by
  have hLq := nLq c₀ c qT hX hWc
  have hbits : W e (fun a => (varS c₀ c qT (X a) (Wc a) (v a)).bits) :=
    litV (lGet (v := litBits) (wCl c₀ c qT hX hWc (nDiv hv hLq)) (nMod hv hLq) (0, false))
  exact wApp (wFixS c₀ c qT hX hWc) (wApp hbits (wRepeat (nSub hLq (wLen hbits)) false))

end clause

end SP88

-- ===== BT4.lean =====
/-!
# Side project 88: the encoding of `bC (x, w)` as a term

`wBC`: for word terms `X`, `Wd`, the word `circEnc (bC … (X a) (Wd a))` is a term of the Words
calculus.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

variable {α : Type} {e : α → Word}

/-! ## The layers with numbers given by terms -/

theorem lLayer2 {Nn : α → ℕ} (hN : N e Nn) : L e gateEnc (fun a => layer2 (Nn a)) :=
  lRange (f := fun k _ => (⟨GateOp.not, [k]⟩ : Gate)) hN
    (wGate (nK 2) (lOne wIndex) (fun _ => ⟨rfl, rfl⟩))

theorem nBaseNV {Nn S V : α → ℕ} (hN : N e Nn) (hS : N e S) (hV : N e V) :
    N e (fun a => baseNV (Nn a) (S a) (V a)) :=
  nAdd (nAdd (nMul (nK 2) hN) (nK 2)) (nMul hV hS)

theorem nBaseCL {Nn S V : α → ℕ} (hN : N e Nn) (hS : N e S) (hV : N e V) :
    N e (fun a => baseCL (Nn a) (S a) (V a)) := nAdd (nBaseNV hN hS hV) hV

theorem nValW {Nn P S o v : α → ℕ} (hN : N e Nn) (hP : N e P) (hS : N e S) (ho : N e o)
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_63
    (hv : N e v) : N e (fun a => valW (Nn a) (P a) (S a) (o a) (v a)) :=
  nAdd (nAdd (nAdd (nMul (nK 2) hN) (nK 2)) (nMul hv hS)) (nSub ho (nAdd hP hN))

private theorem wm__gh_jkivilin_8c93b36e_63 : True := trivial

theorem lLayer4 {Nn P S V o : α → ℕ} (hN : N e Nn) (hP : N e P) (hS : N e S) (hV : N e V)
    (ho : N e o) : L e gateEnc (fun a => layer4 (Nn a) (P a) (S a) (V a) (o a)) :=
  lRange (f := fun v a => (⟨GateOp.not, [valW (Nn a) (P a) (S a) (o a) v]⟩ : Gate)) hV
    (wGate (g := fun y : ℕ × α => (⟨GateOp.not, [valW (Nn y.2) (P y.2) (S y.2) (o y.2) y.1]⟩ : Gate))
      (nK 2) (lOne (nValW (Nn := fun y : ℕ × α => Nn y.2) (P := fun y : ℕ × α => P y.2)
        (S := fun y : ℕ × α => S y.2) (o := fun y : ℕ × α => o y.2) (wLift hN) (wLift hP)
        (wLift hS) (wLift ho) wIndex))
      (fun _ => ⟨rfl, rfl⟩))

theorem lLayer6 {Nn S V G : α → ℕ} (hN : N e Nn) (hS : N e S) (hV : N e V) (hG : N e G) :
    L e gateEnc (fun a => layer6 (Nn a) (S a) (V a) (G a)) :=
  lCons (v := gateEnc)
    (a := fun a => (⟨GateOp.or, (List.range (G a)).map (fun r => baseCL (Nn a) (S a) (V a) + r)⟩ : Gate))
    (wGate (nK 1) (lRange (v := encodeNat) (f := fun r a => baseCL (Nn a) (S a) (V a) + r) hG
      (wEncNat (nAdd (wLift (nBaseCL hN hS hV)) wIndex))) (fun _ => ⟨rfl, rfl⟩))
    (lNil gateEnc)

/-- The copies, with the gate list read from its code. -/
theorem layer3_eq (m Nn P V : ℕ) (pre : ℕ → Word) (Bc : Word) :
    layer3 Nn P V pre (decB m Bc) = (List.range V).flatMap (fun v =>
      (List.range (bS Bc)).map (fun k =>
        mapG (rho Nn P (pre v) (baseC Nn (bS Bc) v)) (gateB m Bc k))) := by
  unfold layer3
  rw [decB_length]
  unfold decB
  simp only [List.map_map]
  rfl

theorem lLayer3 (m : ℕ) {Nn P V : α → ℕ} {pre : α → ℕ → Word} {bc : α → Word} (hN : N e Nn)
    (hP : N e P) (hV : N e V) (hpre : W (extended e) (fun y => pre y.2 y.1)) (hB : W e bc) :
    L e gateEnc (fun a => layer3 (Nn a) (P a) (V a) (pre a) (decB m (bc a))) := by
  have hB1 : W (extended e) (fun y : ℕ × α => bc y.2) := wLift hB
  have inner : L (extended e) gateEnc (fun y : ℕ × α => (List.range (bS (bc y.2))).map (fun k =>
      mapG (rho (Nn y.2) (P y.2) (pre y.2 y.1) (baseC (Nn y.2) (bS (bc y.2)) y.1))
        (gateB m (bc y.2) k))) :=
    lRange (f := fun k (y : ℕ × α) =>
        mapG (rho (Nn y.2) (P y.2) (pre y.2 y.1) (baseC (Nn y.2) (bS (bc y.2)) y.1))
          (gateB m (bc y.2) k)) (nBS hB1)
      (wGate3 m (wLift (wLift hN)) (wLift (wLift hP))
        (nAdd (nAdd (nMul (nK 2) (wLift (wLift hN))) (nK 2))
          (nMul (wLift wIndex) (wLift (nBS hB1))))
        wIndex (wLift hpre) (wLift hB1))
  refine wEq (lJoinRange (f := fun v a => (List.range (bS (bc a))).map (fun k =>
    mapG (rho (Nn a) (P a) (pre a v) (baseC (Nn a) (bS (bc a)) v)) (gateB m (bc a) k))) hV inner)
    (fun a => ?_)
  dsimp only
  rw [layer3_eq]

/-! ## The clause layer -/

section clauses

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) {X Wc : α → Word} (hX : W e X) (hWc : W e Wc)

theorem layer5_eq (Nn P S V o G2 : ℕ) (gcl : ℕ → GClause) :
    layer5 Nn P S V o ((List.range G2).map gcl) = (List.range G2).map (fun g =>
      (⟨GateOp.and, (gcl g).1.map (guardW Nn) ++ (gcl g).2.map (litW Nn P S V o)⟩ : Gate)) := by
  unfold layer5
  rw [List.map_map]
  rfl

include hX hWc in
theorem lGuards {g : α → ℕ} (hg : N e g) :
    L e encodeNat (fun a => (gclS c₀ c qT (X a) (Wc a) (g a)).1.map (guardW (NN c₀ (X a).length))) := by
  have hN := nNN c₀ hX
  have hoff := nOffX c₀ c qT hX hWc
  have hr := nDiv hg (nK 2)
  have hk : Test e (fun _ => c.kin < c.nstk) := bK (decide (c.kin < c.nstk))
  refine wEq (lIf (tAnd hk (tAnd (nLe hoff hr) (nLt hr (nAdd hoff hN))))
    (lOne (nIf (nEq (nMod hg (nK 2)) (nK 1)) (nSub hr hoff)
      (nAdd (nAdd hN (nK 2)) (nSub hr hoff)))) (lNil encodeNat)) (fun a => ?_)
  dsimp only
  congr 1
  unfold gclS
  split_ifs <;> simp_all [guardW]

attribute [local irreducible] Lq tbR clG in
include hX hWc in
theorem lLits {g Nn P S V o : α → ℕ} (hg : N e g) (hN : N e Nn) (hP : N e P) (hS : N e S)
    (hV : N e V) (ho : N e o) :
    L e encodeNat (fun a => (gclS c₀ c qT (X a) (Wc a) (g a)).2.map
      (litW (Nn a) (P a) (S a) (V a) (o a))) := by
  have hcl := wCl c₀ c qT hX hWc hg
  have hK := nLq c₀ c qT hX hWc
  have hcl1 : L (extended e) litBits (fun y : ℕ × α => clG c₀ c qT (X y.2) (Wc y.2) (g y.2)) :=
    wLift hcl
  have hpol : B (extended e) (fun y : ℕ × α =>
      ((clG c₀ c qT (X y.2) (Wc y.2) (g y.2)).getD y.1 (0, false)).2) :=
    litB (lGet (v := litBits) hcl1 wIndex (0, false))
  have hslot : N (extended e) (fun y : ℕ × α => g y.2 * Lq c₀ c qT (X y.2) (Wc y.2) + y.1) :=
    nAdd (nMul (wLift hg) (wLift hK)) wIndex
  have hel : N (extended e) (fun y : ℕ × α =>
      if ((clG c₀ c qT (X y.2) (Wc y.2) (g y.2)).getD y.1 (0, false)).2 = true
      then baseNV (Nn y.2) (S y.2) (V y.2) + (g y.2 * Lq c₀ c qT (X y.2) (Wc y.2) + y.1)
      else valW (Nn y.2) (P y.2) (S y.2) (o y.2) (g y.2 * Lq c₀ c qT (X y.2) (Wc y.2) + y.1)) :=
    nIf (bTrue hpol) (nAdd (wLift (nBaseNV hN hS hV)) hslot)
      (nValW (Nn := fun y : ℕ × α => Nn y.2) (P := fun y : ℕ × α => P y.2)
        (S := fun y : ℕ × α => S y.2) (o := fun y : ℕ × α => o y.2) (wLift hN) (wLift hP)
        (wLift hS) (wLift ho) hslot)
  refine wEq (lRange (v := encodeNat) (f := fun i a =>
      if ((clG c₀ c qT (X a) (Wc a) (g a)).getD i (0, false)).2 = true
      then baseNV (Nn a) (S a) (V a) + (g a * Lq c₀ c qT (X a) (Wc a) + i)
      else valW (Nn a) (P a) (S a) (o a) (g a * Lq c₀ c qT (X a) (Wc a) + i)) (lLen hcl)
    (wEncNat hel)) (fun a => ?_)
  dsimp only
  refine congrArg (encList encodeNat) ?_
  unfold gclS
  rw [List.map_map]
  refine List.map_congr_left (fun i _ => ?_)
  simp only [Function.comp, litW]

include hX hWc in
theorem lLayer5 {P S V o G2 : α → ℕ} (hP : N e P) (hS : N e S) (hV : N e V) (ho : N e o)
    (hG2 : N e G2) :
    L e gateEnc (fun a => layer5 (NN c₀ (X a).length) (P a) (S a) (V a) (o a)
      ((List.range (G2 a)).map (gclS c₀ c qT (X a) (Wc a)))) := by
  have hN := nNN c₀ hX
  refine wEq (lRange (f := fun g a => (⟨GateOp.and,
      (gclS c₀ c qT (X a) (Wc a) g).1.map (guardW (NN c₀ (X a).length))
        ++ (gclS c₀ c qT (X a) (Wc a) g).2.map
          (litW (NN c₀ (X a).length) (P a) (S a) (V a) (o a))⟩ : Gate)) hG2
    (wGate (nK 0) (lApp (lGuards c₀ c qT (wLift hX) (wLift hWc) wIndex)
      (lLits c₀ c qT (wLift hX) (wLift hWc) wIndex (wLift hN) (wLift hP) (wLift hS) (wLift hV)
        (wLift ho))) (fun _ => ⟨rfl, rfl⟩))) (fun a => ?_)
  dsimp only
  rw [layer5_eq]

end clauses

/-! ## The whole encoding -/

theorem wBC (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) (m d0 : ℕ) {X Wd : α → Word} (hX : W e X)
    (hWd : W e Wd) : W e (fun a => circEnc (bC c₀ c qT m d0 (X a) (Wd a))) := by
  have hWc : W e (fun a => wcOf (Wd a)) := wFst hWd
  have hBc : W e (fun a => bcOf (Wd a)) := wFst (wSnd hWd)
  have hDc : W e (fun a => dcOf (Wd a)) := wSnd (wSnd hWd)
  have hN := nNN c₀ hX
  have hP := nPof c₀ c qT hX hWc
  have hK := nLq c₀ c qT hX hWc
  have hG := nGof c₀ c qT hX hWc
  have hEll := nEll c₀ c qT hX hWc
  have hS := nBS hBc
  have hG2 := nMul (nK 2) hG
  have hV := nMul hG2 hK
  have ho := nSub (nAdd hEll hS) (nK 1)
  have hpre : W (extended e) (fun y : ℕ × α => preS c₀ c qT (X y.2) (wcOf (Wd y.2)) y.1) :=
    wPreS c₀ c qT (wLift hX) (wLift hWc) wIndex
  have gates := lApp (lApp (lApp (lApp (lApp
    (wK (e := e) (encList gateEnc layer1)) (lLayer2 hN))
    (lLayer3 (pre := fun a v => preS c₀ c qT (X a) (wcOf (Wd a)) v) m hN hP hV hpre hBc))
    (lLayer4 hN hP hS hV ho))
    (lLayer5 c₀ c qT hX hWc hP hS hV ho hG2)) (lLayer6 hN hS hV hG2)
  have hyes := wApp (wHouseList gates ⟨GateOp.and, []⟩) (wEncNat (nAdd (nBaseCL hN hS hV) hG2))
  have hno := wApp (wK (e := e) (encodeList gateEnc [⟨GateOp.and, []⟩])) (wEncNat hN)
  refine wEq (wIf (bValidB d0 hBc hDc hEll) hyes hno) (fun a => ?_)
  unfold bC
  by_cases hv : validB (ellOf c₀ c qT (X a) (wcOf (Wd a))) d0 (bcOf (Wd a)) (dcOf (Wd a)) = true
  · rw [SP88.ifp _ _ _ hv, SP88.ifp _ _ _ hv]
    unfold circEnc outC
    simp only [decB_length, List.length_map, List.length_range]
  · rw [SP88.ifn _ _ _ hv, SP88.ifn _ _ _ hv]
    rfl

end SP88

-- ===== BIN.lean =====
/-!
# Side project 88: `buildC` is polynomial time in the statement's encodings

The input is `encodeList (fun bit => [bit]) x ++ w`; `xOf`, `wOf` read `x` and `w` off any
word. `buildC_time`: the map `(x, w) ↦ bC … x w` is computed in polynomial time from that
encoding to `circEnc`.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

/-- The statement's encoding of the input pair. -/
def encIn (p : List Bool × List Bool) : Word := encodeList (fun bit => [bit]) p.1 ++ p.2

theorem encIn_eq (x w : Word) :
    encIn (x, w) = x.flatMap (fun b => [true, b]) ++ false :: w := by
  unfold encIn encodeList
  simp

theorem pairs_get : ∀ (x r : Word) (i : ℕ), i < x.length →
    (x.flatMap (fun b => [true, b]) ++ r).getD (2 * i) false = true ∧
    (x.flatMap (fun b => [true, b]) ++ r).getD (2 * i + 1) false = x.getD i false
  | [], _, _, h => by simp at h
  | b :: x, r, 0, _ => by simp
  | b :: x, r, i + 1, h => by
    have ih := pairs_get x r i (by simpa using h)
    have e : (b :: x).flatMap (fun b => [true, b]) ++ r
        = true :: b :: (x.flatMap (fun b => [true, b]) ++ r) := by simp
    rw [e, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact ih

theorem pairs_end : ∀ (x r : Word),
    (x.flatMap (fun b => [true, b]) ++ false :: r).getD (2 * x.length) false = false ∧
    (x.flatMap (fun b => [true, b]) ++ false :: r).drop (2 * x.length + 1) = r
  | [], _ => by simp
  | b :: x, r => by
    have ih := pairs_end x r
    have e : (b :: x).flatMap (fun b => [true, b]) ++ false :: r
        = true :: b :: (x.flatMap (fun b => [true, b]) ++ false :: r) := by simp
    rw [e, List.length_cons, show 2 * (x.length + 1) = 2 * x.length + 1 + 1 by ring,
      List.getD_cons_succ, List.getD_cons_succ]
    exact ⟨ih.1, by simpa using ih.2⟩

theorem pairs_len : ∀ x : Word, (x.flatMap (fun b => [true, b])).length = 2 * x.length
  | [] => rfl
  | b :: x => by
    rw [List.flatMap_cons, List.length_append, pairs_len x, List.length_cons]
    simp
    omega

/-- The number of leading pairs. -/
def xLen (s : Word) : ℕ :=
  ((List.range s.length).flatMap (fun j =>
    if (List.range (j + 1)).all (fun i => s.getD (2 * i) false) = true then [true] else [])).length

def xOf (s : Word) : Word := (List.range (xLen s)).map (fun i => s.getD (2 * i + 1) false)

def wOf (s : Word) : Word := s.drop (2 * xLen s + 1)

theorem count_lt (n k : ℕ) (h : k ≤ n) :
    ((List.range n).flatMap (fun j => if j < k then [true] else [])).length = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hk : k ≤ n
    · rw [ih k hk, SP88.ifn _ _ _ (by omega)]
      rfl
    · have hkn : k = n + 1 := by omega
      subst hkn
      have e : ((List.range n).flatMap (fun j => if j < n + 1 then [true] else [])).length = n := by
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_64
        have : (List.range n).flatMap (fun j => if j < n + 1 then [true] else [])
            = (List.range n).flatMap (fun j => if j < n then [true] else []) := by
          apply List.flatMap_congr
          intro j hj
          have := List.mem_range.mp hj
          rw [SP88.ifp _ _ _ (by omega), SP88.ifp _ _ _ this]
        rw [this]
        exact ih n (le_refl _)
      rw [e, SP88.ifp _ _ _ (Nat.lt_succ_self _)]
      rfl

private theorem wm__gh_jkivilin_8c93b36e_64 : True := trivial

theorem xLen_enc (x w : Word) : xLen (encIn (x, w)) = x.length := by
  unfold xLen
  rw [encIn_eq]
  have hall : ∀ j, (List.range (j + 1)).all
      (fun i => (x.flatMap (fun b => [true, b]) ++ false :: w).getD (2 * i) false)
      = decide (j < x.length) := by
    intro j
    by_cases hj : j < x.length
    · rw [decide_eq_true hj, List.all_eq_true]
      intro i hi
      exact (pairs_get x _ i (by have := List.mem_range.mp hi; omega)).1
    · rw [decide_eq_false hj, List.all_eq_false]
      exact ⟨x.length, List.mem_range.mpr (by omega), by rw [(pairs_end x w).1]; simp⟩
  have e : (List.range (x.flatMap (fun b => [true, b]) ++ false :: w).length).flatMap (fun j =>
      if (List.range (j + 1)).all
        (fun i => (x.flatMap (fun b => [true, b]) ++ false :: w).getD (2 * i) false) = true
      then [true] else [])
      = (List.range (x.flatMap (fun b => [true, b]) ++ false :: w).length).flatMap
        (fun j => if j < x.length then [true] else []) := by
    apply List.flatMap_congr
    intro j _
    rw [hall j]
    simp
  rw [e]
  apply count_lt
  rw [List.length_append, pairs_len]
  simp
  omega

theorem xOf_enc (x w : Word) : xOf (encIn (x, w)) = x := by
  unfold xOf
  rw [xLen_enc, encIn_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, (pairs_get x _ i h2).2, List.getD_eq_getElem _ _ h2]

theorem wOf_enc (x w : Word) : wOf (encIn (x, w)) = w := by
  unfold wOf
  rw [xLen_enc, encIn_eq]
  exact (pairs_end x w).2

section terms

variable {α : Type} {e : α → Word}

theorem nXLen {s : α → Word} (hs : W e s) : N e (fun a => xLen (s a)) := by
  have h := wRange (f := fun j a => if (List.range (j + 1)).all
      (fun i => (s a).getD (2 * i) false) = true then [true] else []) (wLen hs)
    (wIf (wForall (f := fun i (y : ℕ × α) => (s y.2).getD (2 * i) false) (nAdd wIndex (nK 1))
      (bGet (wLift (wLift hs)) (nMul (nK 2) wIndex))) (wK [true]) (wK []))
  refine wEq (wLen h) (fun a => rfl)

theorem wXOf {s : α → Word} (hs : W e s) : W e (fun a => xOf (s a)) :=
  bMap (f := fun i a => (s a).getD (2 * i + 1) false) (nXLen hs)
    (bGet (wLift hs) (nAdd (nMul (nK 2) wIndex) (nK 1)))

theorem wWOf {s : α → Word} (hs : W e s) : W e (fun a => wOf (s a)) :=
  wDrop (nAdd (nMul (nK 2) (nXLen hs)) (nK 1)) hs

end terms

/-- `buildC` in the encodings of the statement. -/
theorem buildC_time (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) (m d0 : ℕ) :
    ComputableInPolyTime encIn circEnc
      (fun p : List Bool × List Bool => bC c₀ c qT m d0 p.1 p.2) := by
  have hs : W (id : Word → Word) id := wId
  obtain ⟨g, ⟨cg⟩, eg⟩ := wBC c₀ c qT m d0 (wXOf hs) (wWOf hs)
  refine ⟨⟨cg.toTM2ComputableAux, cg.time, fun p => ?_⟩⟩
  have := cg.outputsFun (encIn p)
  have e : g (encIn p) = circEnc (bC c₀ c qT m d0 p.1 p.2) := by
    have := eg (encIn p)
    simp only [id] at this
    rw [this, xOf_enc p.1 p.2, wOf_enc p.1 p.2]
  rw [e] at this
  exact this

end SP88

-- ===== DIR.lean =====
/-!
# Side project 88: the two directions

* `bwd`: if `bC (x, w)` is false on every address, the coded circuit `decW (wcOf w)` is a
  witness circuit as in the statement and the check passes at every address.
* `fwd`: from a witness circuit `W` and an ACC0 circuit `C` for the trace language at the right
  length, the word `wOfWC` makes `bC` false on every address.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

/-! ## Small facts -/

theorem uvar_surj : ∀ u : ℕ, ∃ l : List ℕ, u = uvar l := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases hu : u = 0
    · exact ⟨[], by rw [hu]; rfl⟩
    · obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hu
      obtain ⟨v, hv⟩ := hm
      have hlt : v < u := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 1 * (2 * v + 1) ≤ 2 ^ k * (2 * v + 1) := Nat.mul_le_mul_right _ this
        rw [hkm, hv]
        omega
      obtain ⟨l, hl⟩ := ih v hlt
      exact ⟨k :: l, by rw [hkm, hv, hl]; rfl⟩

theorem clause_congr (σ σ' : Assignment) : ∀ cl : Clause, (∀ l ∈ cl, σ l.1 = σ' l.1) →
    Clause.eval σ cl = Clause.eval σ' cl
  | [], _ => rfl
  | a :: cl, h => by
    have ih := clause_congr σ σ' cl (fun l hl => h l (by simp [hl]))
    unfold Clause.eval at ih ⊢
    rw [List.any_cons, List.any_cons, ih]
    unfold Literal.eval
    rw [h a (by simp)]

theorem fdec_unfold (c₀ ex : ℕ) (idx₁ idx₂ idx₃ : Word × Word → Word) (chk : Word × Word → Bool)
    (x Wc i : Word) :
    Fdec c₀ ex idx₁ idx₂ idx₃ chk (pairB (pairB x Wc) i) =
      (decide (i.length = NN c₀ x.length) &&
        (validW (NN c₀ x.length) (x.length ^ ex + ex) Wc &&
          chk (x, evW Wc (idx₁ (x, i)) :: evW Wc (idx₂ (x, i)) :: evW Wc (idx₃ (x, i)) :: i))) := by
  unfold Fdec
  simp only [unpairB_pairB]
  rfl

theorem y_len (x Wc i : Word) : (pairB (pairB x Wc) i).length = (pfxY x Wc).length + i.length := by
  rw [y_eq, List.length_append]

section dirs

variable (c₀ ex : ℕ) (idx₁ idx₂ idx₃ : Word × Word → Word) (chk : Word × Word → Bool)
  (c : Code) (qT : Polynomial ℕ)
  (hcode : ∀ y : Word, Fdec c₀ ex idx₁ idx₂ idx₃ chk y = true ↔
    c.outputsWithin (zsOf y) (qT.eval y.length) [1])

include hcode in
/-- From an unsatisfiable `bC (x, w)` to a witness circuit. -/
theorem bwd (m d0 : ℕ) (x w : Word)
    (h : ∀ i : Word, i.length = NN c₀ x.length → (bC c₀ c qT m d0 x w).eval i = false) :
    ∃ W : Circuit,
      (∀ g ∈ W.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ 2 ∧ ∀ u ∈ g.inputs, u < NN c₀ x.length + W.size) ∧
      W.output < NN c₀ x.length + W.size ∧ W.size ≤ x.length ^ ex + ex ∧
      ∀ i : Word, i.length = NN c₀ x.length →
        chk (x, W.eval (idx₁ (x, i)) :: W.eval (idx₂ (x, i)) :: W.eval (idx₃ (x, i)) :: i) = true := by
  have hv : validB (ellOf c₀ c qT x (wcOf w)) d0 (bcOf w) (dcOf w) = true := by
    by_contra hv
    have h0 := h (List.replicate (NN c₀ x.length) false) (by simp)
    rw [bC_triv c₀ c qT m d0 x w _ (by simp) hv] at h0
    exact absurd h0 (by simp)
  have hF : ∀ i : Word, i.length = NN c₀ x.length →
      Fdec c₀ ex idx₁ idx₂ idx₃ chk (pairB (pairB x (wcOf w)) i) = true := by
    intro i hi
    have hsat := (bC_sem c₀ c qT m d0 x w i hi hv).mp (h i hi)
    have hacc := acc_of_sat c _ _ (zs_lt _) ⟨_, hsat⟩
    rw [hcode, y_len, hi]
    exact hacc
  have hval : validW (NN c₀ x.length) (x.length ^ ex + ex) (wcOf w) = true := by
    have h0 := hF (List.replicate (NN c₀ x.length) false) (by simp)
    rw [fdec_unfold] at h0
    simp only [Bool.and_eq_true] at h0
    exact h0.2.1
  obtain ⟨g1, g2, g3⟩ := decW_ok _ _ _ hval
  refine ⟨decW (wcOf w), g1, g2, g3, fun i hi => ?_⟩
  have h0 := hF i hi
  rw [fdec_unfold] at h0
  simp only [Bool.and_eq_true] at h0
  rw [← evW_eq, ← evW_eq, ← evW_eq]
  exact h0.2.2

/-- The word built from a witness circuit and an ACC0 circuit for the trace language. -/
noncomputable def wOfWC (d s : ℕ) (x : Word) (W C : Circuit) : Word :=
  pairB (encW (NN c₀ x.length) W)
    (pairB (encB (ellOf c₀ c qT x (encW (NN c₀ x.length) W)
        + (nCirc C (ellOf c₀ c qT x (encW (NN c₀ x.length) W)) d).gates.length) (s + 1)
        (nCirc C (ellOf c₀ c qT x (encW (NN c₀ x.length) W)) d).gates)
      (encD (d + 1) (nDep C (ellOf c₀ c qT x (encW (NN c₀ x.length) W)) d)))

end dirs

end SP88

-- ===== FWD.lean =====
/-!
# Side project 88: the forward direction

`fwd`: a witness circuit `W` for `x` and an ACC0 circuit `C` deciding the trace language at
length `ellOf x (encW N W)` give a word (`wOfWC`) for which `bC` is false on every address.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The code of a gate list with a depth certificate passes the test. -/
theorem validB_enc (m ell d0 M FB : ℕ) (gs : List Gate) (ds : List ℕ)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ FB ∧ ∀ u ∈ g.inputs, u ≤ M)
    (hlen : ds.length = gs.length) (h1 : 1 ≤ gs.length)
    (hk : ∀ k (hk : k < gs.length), 1 ≤ ds.getD k 0 ∧ ds.getD k 0 ≤ d0 ∧
      ∀ u ∈ gs[k].inputs, u < ell + k ∧ (ell ≤ u → ds.getD (u - ell) 0 < ds.getD k 0)) :
    validB ell d0 (encB M FB gs) (encD d0 ds) = true := by
  have hds : ∀ a ∈ ds, a ≤ d0 := by
    intro a ha
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem ha
    have := (hk k (by omega)).2.1
    rwa [List.getD_eq_getElem _ _ hk'] at this
  have hd : ∀ k, k < gs.length → dcB d0 (encD d0 ds) k = ds.getD k 0 := by
    intro k hk'
    rw [encD_get d0 ds hds k (by omega), List.getD_eq_getElem _ _ (by omega)]
  unfold validB
  rw [encB_S m M FB gs hgs, encB_FB]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨h1, fun k hk' => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hk k hk'
  rw [hd k hk']
  refine ⟨⟨c1, c2⟩, fun j hj => ?_⟩
  have hmem : gs[k] ∈ gs := List.getElem_mem hk'
  unfold presB wireB
  rw [encB_fld m M FB gs hgs k hk' j hj]
  cases ho : gs[k].inputs[j]? with
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_65
  | none =>
    left
    simp [fldE]
  | some a =>
    right
    have hain : a ∈ gs[k].inputs := List.mem_of_getElem? ho
    have ha : a ≤ M := (hgs _ hmem).2.2 a hain
    obtain ⟨b1, b2⟩ := c3 a hain
    have hw : (unpair ((fldE M (some a)).drop 1)).1.length = a := by
      simp only [fldE, List.drop_succ_cons, List.drop_zero]
      exact fieldE_dec M a ha
    rw [hw]
    refine ⟨b1, ?_⟩
    by_cases hlt : a < ell
    · exact Or.inl hlt
    · right
      rw [hd (a - ell) (by omega)]
      exact b2 (by omega)

section fwd

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) (x Wc : Word)

private theorem wm__gh_jkivilin_8c93b36e_65 : True := trivial

theorem tb_cl_bits (s : ℕ) (hs : s = 0 ∨ s = 1) (r : ℕ) :
    ∀ l ∈ (tbR c₀ c qT s x Wc).getD r [], l.1.bits.length ≤ Lq c₀ c qT x Wc := by
  intro l hl
  by_cases hr : r < (tbR c₀ c qT s x Wc).length
  · rw [List.getD_eq_getElem _ _ hr] at hl
    have hmem := List.getElem_mem hr
    have := enc_lit_len _ _ _ hmem hl
    unfold Lq
    rcases hs with rfl | rfl <;> omega
  · rw [List.getD_eq_default _ _ (by omega)] at hl
    simp at hl

end fwd

section main

variable (c₀ ex : ℕ) (idx₁ idx₂ idx₃ : Word × Word → Word) (chk : Word × Word → Bool)
  (c : Code) (qT : Polynomial ℕ)
  (hcode : ∀ y : Word, Fdec c₀ ex idx₁ idx₂ idx₃ chk y = true ↔
    c.outputsWithin (zsOf y) (qT.eval y.length) [1])

include hcode in
theorem fwd (m d s : ℕ) (x : Word) (W C : Circuit)
    (hW : ∀ g ∈ W.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 ∧ ∀ u ∈ g.inputs, u < NN c₀ x.length + W.size)
    (hWo : W.output < NN c₀ x.length + W.size) (hWs : W.size ≤ x.length ^ ex + ex)
    (hchk : ∀ i : Word, i.length = NN c₀ x.length →
      chk (x, W.eval (idx₁ (x, i)) :: W.eval (idx₂ (x, i)) :: W.eval (idx₃ (x, i)) :: i) = true)
    (hCops : ∀ g ∈ C.gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
        ∧ g.inputs.length ≤ s)
    (hCd : C.depth (ellOf c₀ c qT x (encW (NN c₀ x.length) W)) ≤ d)
    (hCdec : ∀ z : Word, z.length = ellOf c₀ c qT x (encW (NN c₀ x.length) W) →
      (C.eval z = true ↔ LstarF c z = true)) :
    ∀ i : Word, i.length = NN c₀ x.length →
      (bC c₀ c qT m (d + 1) x (wOfWC c₀ c qT d s x W C)).eval i = false := by
  intro i hi
  obtain ⟨Wc, hWc⟩ : ∃ Wc, Wc = encW (NN c₀ x.length) W := ⟨_, rfl⟩
  obtain ⟨ell, hell⟩ : ∃ ell, ell = ellOf c₀ c qT x Wc := ⟨_, rfl⟩
  rw [← hWc, ← hell] at hCd hCdec
  obtain ⟨gs, hgsd⟩ : ∃ gs, gs = (nCirc C ell d).gates := ⟨_, rfl⟩
  obtain ⟨ds, hdsd⟩ : ∃ ds, ds = nDep C ell d := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, w = wOfWC c₀ c qT d s x W C := ⟨_, rfl⟩
  have hw' : w = pairB Wc (pairB (encB (ell + gs.length) (s + 1) gs) (encD (d + 1) ds)) := by
    rw [hwd, hgsd, hdsd, hell, hWc]
    rfl
  have hw1 : wcOf w = Wc := by rw [hw']; unfold wcOf; simp only [unpairB_pairB]
  have hw2 : bcOf w = encB (ell + gs.length) (s + 1) gs := by
    rw [hw']; unfold bcOf; simp only [unpairB_pairB]
  have hw3 : dcOf w = encD (d + 1) ds := by rw [hw']; unfold dcOf; simp only [unpairB_pairB]
  obtain ⟨hev, hgl, hdl, hout, hkk⟩ := nCirc_spec C ell d s m hCops hCd
  rw [← hgsd] at hgl hkk
  rw [← hdsd] at hdl hkk
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ s + 1 ∧ ∀ u ∈ g.inputs, u ≤ ell + gs.length := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨a1, a2, _, _, a5⟩ := hkk k hk
    exact ⟨a1, a2, fun u hu => by have := (a5 u hu).1; omega⟩
  have hvalid : validB ell (d + 1) (encB (ell + gs.length) (s + 1) gs) (encD (d + 1) ds) = true :=
    validB_enc m ell (d + 1) _ _ gs ds hgs (by omega) (by omega)
      (fun k hk => ⟨(hkk k hk).2.2.1, (hkk k hk).2.2.2.1, (hkk k hk).2.2.2.2⟩)
  rw [← hwd]
  have hv : validB (ellOf c₀ c qT x (wcOf w)) (d + 1) (bcOf w) (dcOf w) = true := by
    rw [hw1, hw2, hw3, ← hell]
    exact hvalid
  rw [bC_sem c₀ c qT m (d + 1) x w i hi hv, hw1]
  -- the check accepts
  have hF : Fdec c₀ ex idx₁ idx₂ idx₃ chk (pairB (pairB x Wc) i) = true := by
    rw [fdec_unfold, hWc]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hi, enc_valid _ W hW _ hWo hWs, ?_⟩
    rw [evW_eq, evW_eq, evW_eq, enc_eval _ W hW, enc_eval _ W hW, enc_eval _ W hW]
    exact hchk i hi
  have hacc := (hcode _).mp hF
  rw [y_len, hi] at hacc
  have hsat := asg_sat c (zsOf (pairB (pairB x Wc) i)) (Tof c₀ qT x Wc) hacc
  -- the guessed circuit computes the run's assignment on short variables
  have hsig : ∀ u : ℕ, u.bits.length ≤ Lq c₀ c qT x Wc →
      sigA c₀ c qT m x w i u = Cpl.asg c (zsOf (pairB (pairB x Wc) i)) u := by
    intro u hu
    obtain ⟨z, hz⟩ : ∃ z, z = fixS c₀ c qT x Wc ++ padq (Lq c₀ c qT x Wc) u ++ i := ⟨_, rfl⟩
    have hzl : z.length = ell := by
      rw [hz, hell, List.length_append, List.length_append, padq_len _ _ hu, hi]
      rfl
    have e1 : sigA c₀ c qT m x w i u = (nCirc C ell d).eval z := by
      unfold sigA
      rw [hw1, hw2, encB_dec m _ _ gs hgs, encB_S m _ _ gs hgs, ← hell, ← hz, hgl, hgsd]
      show _ = ((nCirc C ell d).wires z).getD (nCirc C ell d).output false
      rw [hout]
      rfl
    obtain ⟨l, hl⟩ := uvar_surj u
    have hzs : z = pairB (pairB x (pairB Wc (padq (Lq c₀ c qT x Wc) u))) i := by
      rw [hz, s_eq c₀ c qT x Wc _ i (padq_len _ _ hu)]
    rw [e1, hev z hzl, bool_eq_of_iff (hCdec z hzl), hzs, hl]
    exact LstarF_spec c x Wc i l _
  -- transfer satisfaction clause by clause
  have hz : zsOf (pairB (pairB x Wc) i) = zsOf (pfxY x Wc) ++ zsOf i := by
    rw [y_eq]
    unfold zsOf
    rw [List.map_append]
  rw [hz, tab_guard] at hsat ⊢
  intro r hr
  obtain ⟨g0, g1⟩ := hsat r hr
  rw [hi] at g0 g1 ⊢
  have c0 := clause_congr (sigA c₀ c qT m x w i)
    (Cpl.asg c (zsOf (pfxY x Wc) ++ zsOf i)) ((tbR c₀ c qT 0 x Wc).getD r [])
    (fun l hl => by rw [← hz]; exact hsig l.1 (tb_cl_bits c₀ c qT x Wc 0 (Or.inl rfl) r l hl))
  have c1 := clause_congr (sigA c₀ c qT m x w i)
    (Cpl.asg c (zsOf (pfxY x Wc) ++ zsOf i)) ((tbR c₀ c qT 1 x Wc).getD r [])
    (fun l hl => by rw [← hz]; exact hsig l.1 (tb_cl_bits c₀ c qT x Wc 1 (Or.inr rfl) r l hl))
  exact ⟨fun hg => by rw [show (tableau c (zsOf (pfxY x Wc) ++ List.replicate (NN c₀ x.length) 0) 0
      (Tof c₀ qT x Wc)) = tbR c₀ c qT 0 x Wc from rfl, c0]; exact g0 hg,
    fun hg => by rw [show (tableau c (zsOf (pfxY x Wc) ++ List.replicate (NN c₀ x.length) 1) 0
      (Tof c₀ qT x Wc)) = tbR c₀ c qT 1 x Wc from rfl, c1]; exact g1 hg⟩

end main

end SP88

-- ===== PB.lean =====
/-!
# Side project 88: polynomially bounded functions of one number

`PB f`: `f n ≤ C (n + 1)^D` for some constants. Closed under sums, products, polynomials;
`PB.final`: such an `f` is at most `n^c + c` for some `c`.
-/

namespace SP88

theorem poly_bound (p : Polynomial ℕ) : ∃ C D : ℕ, ∀ x : ℕ, p.eval x ≤ C * (x + 1) ^ D := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ p.natDegree := by have := Finset.mem_range.mp hi; omega
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ x) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos x) hi'))

theorem peval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))

/-- Polynomially bounded. -/
def PB (f : ℕ → ℕ) : Prop := ∃ C D : ℕ, ∀ n, f n ≤ C * (n + 1) ^ D

theorem PB.mono {f g : ℕ → ℕ} (hg : PB g) (h : ∀ n, f n ≤ g n) : PB f := by
  obtain ⟨C, D, hC⟩ := hg
  exact ⟨C, D, fun n => (h n).trans (hC n)⟩

theorem PB.const (k : ℕ) : PB (fun _ => k) := ⟨k, 0, fun n => by simp⟩

theorem PB.id : PB (fun n => n) := ⟨1, 1, fun n => by simp⟩

theorem PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n + g n) := by
  obtain ⟨C, D, hC⟩ := hf
  obtain ⟨C', D', hC'⟩ := hg
  refine ⟨C + C', max D D', fun n => ?_⟩
  have h1 : (n + 1) ^ D ≤ (n + 1) ^ max D D' := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ D' ≤ (n + 1) ^ max D D' := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc f n + g n ≤ C * (n + 1) ^ D + C' * (n + 1) ^ D' := Nat.add_le_add (hC n) (hC' n)
    _ ≤ C * (n + 1) ^ max D D' + C' * (n + 1) ^ max D D' :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (C + C') * (n + 1) ^ max D D' := by ring

theorem PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n * g n) := by
  obtain ⟨C, D, hC⟩ := hf
  obtain ⟨C', D', hC'⟩ := hg
  refine ⟨C * C', D + D', fun n => ?_⟩
  calc f n * g n ≤ (C * (n + 1) ^ D) * (C' * (n + 1) ^ D') := Nat.mul_le_mul (hC n) (hC' n)
    _ = C * C' * (n + 1) ^ (D + D') := by rw [pow_add]; ring

theorem PB.pow {f : ℕ → ℕ} (hf : PB f) (k : ℕ) : PB (fun n => f n ^ k) := by
  induction k with
  | zero => exact (PB.const 1).mono (fun n => by simp)
  | succ k ih => exact (ih.mul hf).mono (fun n => by rw [pow_succ])

/-- A polynomial of a polynomially bounded function. -/
theorem PB.poly (p : Polynomial ℕ) {f : ℕ → ℕ} (hf : PB f) : PB (fun n => p.eval (f n)) := by
  obtain ⟨C, D, hC⟩ := poly_bound p
  exact ((PB.const C).mul ((hf.add (PB.const 1)).pow D)).mono (fun n => hC (f n))

/-- The form of the statement. -/
theorem PB.final {f : ℕ → ℕ} (hf : PB f) : ∃ c : ℕ, ∀ n, f n ≤ n ^ c + c := by
  obtain ⟨C, D, hC⟩ := hf
  refine ⟨C + 2 * D + C * 2 ^ D, fun n => (hC n).trans ?_⟩
  by_cases hn : n < 2
  · have h1 : (n + 1) ^ D ≤ 2 ^ D := Nat.pow_le_pow_left (by omega) D
    have h2 : C * (n + 1) ^ D ≤ C * 2 ^ D := Nat.mul_le_mul_left _ h1
    omega
  · have hn2 : 2 ≤ n := by omega
    have h1 : n + 1 ≤ n ^ 2 := by nlinarith
    have h2 : (n + 1) ^ D ≤ n ^ (2 * D) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h1 D
    have h3 : C ≤ n ^ C := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hn2 C)
    have h4 : C * (n + 1) ^ D ≤ n ^ C * n ^ (2 * D) := Nat.mul_le_mul h3 h2
    have h5 : n ^ C * n ^ (2 * D) = n ^ (C + 2 * D) := (pow_add n C (2 * D)).symm
    have h6 : n ^ (C + 2 * D) ≤ n ^ (C + 2 * D + C * 2 ^ D) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    omega

end SP88

-- ===== BND.lean =====
/-!
# Side project 88: the shape of `bC (x, w)`

`bC_struct`: operations, fan-in, wires, output, size and depth of `bC (x, w)`, for every `w`.
`lq_bound`, `ell_bound`: the parameters are polynomially bounded in the lengths of `x`, `Wc`.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library
open SP71

section struct

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ) (m d0 : ℕ) (x w : Word)

theorem gclS_ok (g : ℕ) (hg : g < 2 * Gof c₀ c qT x (wcOf w)) :
    (∀ p ∈ (gclS c₀ c qT x (wcOf w) g).1, p.1 < NN c₀ x.length) ∧
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_66
    (∀ p ∈ (gclS c₀ c qT x (wcOf w) g).2,
      p.1 < 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) ∧
    (gclS c₀ c qT x (wcOf w) g).1.length + (gclS c₀ c qT x (wcOf w) g).2.length
      ≤ 1 + Lq c₀ c qT x (wcOf w) := by
  unfold gclS
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · by_cases hz : c.kin < c.nstk ∧ offX c₀ c qT x (wcOf w) ≤ g / 2 ∧
        g / 2 < offX c₀ c qT x (wcOf w) + NN c₀ x.length
    · rw [SP88.ifp _ _ _ hz] at hp
      simp only [List.mem_singleton] at hp
      rw [hp]
      show g / 2 - offX c₀ c qT x (wcOf w) < _
      omega
    · rw [SP88.ifn _ _ _ hz] at hp
      simp at hp
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have ha' : a < Lq c₀ c qT x (wcOf w) :=
      lt_of_lt_of_le (List.mem_range.mp ha) (clG_len c₀ c qT x (wcOf w) g)
    exact idx_lt g _ a _ hg ha'
  · have h1 : (if c.kin < c.nstk ∧ offX c₀ c qT x (wcOf w) ≤ g / 2 ∧
        g / 2 < offX c₀ c qT x (wcOf w) + NN c₀ x.length
        then [(g / 2 - offX c₀ c qT x (wcOf w), decide (g % 2 = 1))] else []).length ≤ 1 := by
      split_ifs <;> simp
    have h2 := clG_len c₀ c qT x (wcOf w) g
    simp only [List.length_map, List.length_range]
    omega

/-- The shape of the built circuit. -/
theorem bC_struct :
    (∀ g ∈ (bC c₀ c qT m d0 x w).gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ bFB (bcOf w) + (1 + Lq c₀ c qT x (wcOf w))
        + 2 * Gof c₀ c qT x (wcOf w) + 1 ∧
      ∀ u ∈ g.inputs, u < NN c₀ x.length + (bC c₀ c qT m d0 x w).size) ∧
    (bC c₀ c qT m d0 x w).output < NN c₀ x.length + (bC c₀ c qT m d0 x w).size ∧
    (bC c₀ c qT m d0 x w).size ≤ 3 + NN c₀ x.length
      + 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w) * bS (bcOf w)
      + 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w) + 2 * Gof c₀ c qT x (wcOf w) ∧
    (bC c₀ c qT m d0 x w).depth (NN c₀ x.length) ≤ d0 + 4 := by
  by_cases hv : validB (ellOf c₀ c qT x (wcOf w)) d0 (bcOf w) (dcOf w) = true
  · obtain ⟨hS1, hops, hrange, hcert⟩ :=
      decB_ok m (ellOf c₀ c qT x (wcOf w)) d0 (bcOf w) (dcOf w) hv
    have hSl := decB_length m (bcOf w)
    have hgcl : ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w))).length
        = 2 * Gof c₀ c qT x (wcOf w) := by simp
    have hgc : ∀ c' ∈ (List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w)),
        (∀ p ∈ c'.1, p.1 < NN c₀ x.length) ∧
        (∀ p ∈ c'.2, p.1 < 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) ∧
        c'.1.length + c'.2.length ≤ 1 + Lq c₀ c qT x (wcOf w) := by
      intro c' hc'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc'
      exact gclS_ok c₀ c qT x w g (List.mem_range.mp hg)
    have ho1 : Pof c₀ c qT x (wcOf w) + NN c₀ x.length
        ≤ ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1 := by unfold ellOf; omega
    have ho2 : ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1
        < Pof c₀ c qT x (wcOf w) + NN c₀ x.length + (decB m (bcOf w)).length := by
      unfold ellOf; omega
    have hbC : bC c₀ c qT m d0 x w = outC (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
        (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
        (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1)
        ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w))) := by
      unfold bC
      rw [SP88.ifp _ _ _ hv]
    rw [hbC]
    have hsize := outC_size (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
      (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
      (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1)
      ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w)))
    have hout := outC_output (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
      (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
      (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1)
      ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w)))
    have hmem := outC_mem (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
      (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
      (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1)
      ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w)))
      m (bFB (bcOf w)) (1 + Lq c₀ c qT x (wcOf w))
      (fun b hb => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        refine ⟨(hops _ (List.getElem_mem hk)).1, (hops _ (List.getElem_mem hk)).2, fun u hu => ?_⟩
        have := hrange k hk u hu
        unfold ellOf at this
        omega)
      ho1 ho2 hgc
    have hdep := outC_depth (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
      (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
      (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1)
      ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w)))
      d0 (dcL d0 (bcOf w) (dcOf w)) hrange ho1 ho2
      (fun c' hc' => ⟨(hgc c' hc').1, (hgc c' hc').2.1⟩) hcert
    have hout' : (outC (NN c₀ x.length) (Pof c₀ c qT x (wcOf w))
        (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)) (preS c₀ c qT x (wcOf w))
        (decB m (bcOf w)) (ellOf c₀ c qT x (wcOf w) + bS (bcOf w) - 1)
        ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w)))).output
        = baseCL (NN c₀ x.length) (decB m (bcOf w)).length
          (2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w))
          + ((List.range (2 * Gof c₀ c qT x (wcOf w))).map (gclS c₀ c qT x (wcOf w))).length :=
      rfl
    rw [hout'] at hout
    refine ⟨fun g hg => ?_, ?_, ?_, hdep⟩
    · obtain ⟨a1, a2, a3⟩ := hmem g hg
      refine ⟨a1, by rw [hgcl] at a2; exact a2, fun u hu => ?_⟩
      have := a3 u hu
      unfold Circuit.size
      omega
    · rw [hout']
      unfold Circuit.size
      omega
    · unfold Circuit.size
      rw [hsize, hgcl, hSl]
      omega
  · have hbC : bC c₀ c qT m d0 x w = ⟨[⟨GateOp.and, []⟩], NN c₀ x.length⟩ := by
      unfold bC
      rw [SP88.ifn _ _ _ hv]
    rw [hbC]
    refine ⟨fun g hg => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_singleton] at hg
      subst hg
      exact ⟨by simp, by simp, fun u hu => by simp at hu⟩
    · simp [Circuit.size]
    · simp only [Circuit.size, List.length_singleton]
      omega
    · simp [Circuit.depth, Circuit.depths]

end struct

/-! ## Polynomial bounds on the parameters -/

section pbounds

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ)

private theorem wm__gh_jkivilin_8c93b36e_66 : True := trivial

theorem n_bound {f : Word × Word → ℕ} (h : N ePair f) :
    ∃ q : Polynomial ℕ, ∀ x Wc : Word, f (x, Wc) ≤ q.eval (2 * x.length + Wc.length + 1) := by
  obtain ⟨g, hg, eg⟩ := h
  obtain ⟨q, hq⟩ := output_length_poly g hg
  refine ⟨q, fun x Wc => ?_⟩
  have := hq (ePair (x, Wc))
  rw [eg, un_length] at this
  unfold ePair at this
  rw [pairB_length] at this
  exact this

theorem lq_bound : ∃ q : Polynomial ℕ, ∀ x Wc : Word,
    Lq c₀ c qT x Wc ≤ q.eval (2 * x.length + Wc.length + 1) :=
  n_bound (f := fun p => Lq c₀ c qT p.1 p.2) (nLq c₀ c qT pFst pSnd)

theorem ell_bound : ∃ q : Polynomial ℕ, ∀ x Wc : Word,
    ellOf c₀ c qT x Wc ≤ q.eval (2 * x.length + Wc.length + 1) :=
  n_bound (f := fun p => ellOf c₀ c qT p.1 p.2) (nEll c₀ c qT pFst pSnd)

theorem gof_le (x Wc : Word) : Gof c₀ c qT x Wc ≤ Lq c₀ c qT x Wc := by
  have h : (tbR c₀ c qT 0 x Wc).length
      ≤ (encList (encList litBits) (tbR c₀ c qT 0 x Wc)).length :=
    flat_ge_len (fun a : Clause => pairB (encList litBits a) [])
      (fun a => by rw [pairB_length]; omega) (tbR c₀ c qT 0 x Wc)
  unfold Gof Lq
  omega

theorem NN_le (n : ℕ) : NN c₀ n ≤ n + c₀ * (n + 3) := by
  unfold NN
  have : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) n

end pbounds

end SP88

-- ===== CST.lean =====
/-!
# Side project 88: the constants

* `acc_bound`: for a witness length exponent `cw`, the size and fan-in of `bC (x, w)` are at
  most `N^ca + ca`.
* `wlen_bound`: the word `wOfWC` built from a witness circuit and an ACC0 circuit of polynomial
  size has length at most `|x|^cw + cw`.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_25639 PEqualNP.Outside.L_lib_25639.Micro
open PEqualNP.Outside.L_lib_25639.Cook PEqualNP.Search
open PEqualNP.Outside.L_lib_25639.Table PEqualNP.Outside.L_lib_25639.Words
open PEqualNP.Outside.L_lib_25639.Machines PEqualNP.Library

/-! ## Lengths of the parts of a word -/

theorem wc_len (w : Word) : (wcOf w).length ≤ w.length := by
  have := unpairB_length w
  unfold wcOf
  simp only [unpairB] at this
  omega

theorem bc_len (w : Word) : (bcOf w).length ≤ w.length := by
  have h1 := unpairB_length w
  have h2 := unpairB_length (unpair w).2
  unfold bcOf
  simp only [unpairB] at h1 h2
  omega

theorem bS_le (Bc : Word) : bS Bc ≤ Bc.length := by
  have h1 := unpairB_length Bc
  have h2 := unpairB_length (unpair Bc).2
  unfold bS bBody
  simp only [unpairB] at h1 h2
  exact (Nat.div_le_self _ _).trans (by omega)

theorem bFB_le (Bc : Word) : bFB Bc ≤ Bc.length := by
  have h1 := unpairB_length Bc
  have h2 := unpairB_length (unpair Bc).2
  unfold bFB
  simp only [unpairB] at h1 h2
  omega

section acc

variable (c₀ : ℕ) (c : Code) (qT : Polynomial ℕ)

/-- Size and fan-in of `bC` are polynomial in `N`. -/
theorem acc_bound (cw : ℕ) : ∃ ca : ℕ, ∀ x w : Word, w.length ≤ x.length ^ cw + cw →
    3 + NN c₀ x.length
      + 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w) * bS (bcOf w)
      + 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w) + 2 * Gof c₀ c qT x (wcOf w)
        ≤ NN c₀ x.length ^ ca + ca ∧
    bFB (bcOf w) + (1 + Lq c₀ c qT x (wcOf w)) + 2 * Gof c₀ c qT x (wcOf w) + 1
      ≤ NN c₀ x.length ^ ca + ca := by
  obtain ⟨qK, hqK⟩ := lq_bound c₀ c qT
  obtain ⟨om, hom⟩ : ∃ om : ℕ → ℕ, om = fun n => n ^ cw + cw := ⟨_, rfl⟩
  obtain ⟨ka, hka⟩ : ∃ ka : ℕ → ℕ, ka = fun n => qK.eval (2 * n + om n + 1) := ⟨_, rfl⟩
  have hPom : PB om := by
    rw [hom]
    exact (PB.id.pow cw).add (PB.const cw)
  have hPka : PB ka := by
    rw [hka]
    exact PB.poly qK ((((PB.const 2).mul PB.id).add hPom).add (PB.const 1))
  have hPf : PB (fun n => 3 + (n + c₀ * (n + 3)) + 2 * ka n * ka n * om n + 2 * ka n * ka n
      + 2 * ka n + (om n + (1 + ka n) + 2 * ka n + 1)) :=
    ((((((PB.const 3).add (PB.id.add ((PB.const c₀).mul (PB.id.add (PB.const 3))))).add
      ((((PB.const 2).mul hPka).mul hPka).mul hPom)).add (((PB.const 2).mul hPka).mul hPka)).add
      ((PB.const 2).mul hPka)).add
      (((hPom.add ((PB.const 1).add hPka)).add ((PB.const 2).mul hPka)).add (PB.const 1)))
  obtain ⟨ca, hca⟩ := hPf.final
  refine ⟨ca, fun x w hw => ?_⟩
  have hn : x.length ≤ NN c₀ x.length := Nat.le_add_right _ _
  have hfin : x.length ^ ca + ca ≤ NN c₀ x.length ^ ca + ca :=
    Nat.add_le_add_right (Nat.pow_le_pow_left hn ca) ca
  have hw' : w.length ≤ om x.length := by rw [hom]; exact hw
  have hK : Lq c₀ c qT x (wcOf w) ≤ ka x.length := by
    rw [hka]
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_67
    refine (hqK x (wcOf w)).trans (peval_mono qK ?_)
    have := wc_len w
    omega
  have hG : Gof c₀ c qT x (wcOf w) ≤ ka x.length := (gof_le c₀ c qT x (wcOf w)).trans hK
  have hS : bS (bcOf w) ≤ om x.length := (bS_le _).trans ((bc_len w).trans hw')
  have hFB : bFB (bcOf w) ≤ om x.length := (bFB_le _).trans ((bc_len w).trans hw')
  have hNN := NN_le c₀ x.length
  have hc := hca x.length
  have p1 : 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w) * bS (bcOf w)
      ≤ 2 * ka x.length * ka x.length * om x.length :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hG) hK) hS
  have p2 : 2 * Gof c₀ c qT x (wcOf w) * Lq c₀ c qT x (wcOf w)
      ≤ 2 * ka x.length * ka x.length := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hG) hK
  have p3 : 2 * Gof c₀ c qT x (wcOf w) ≤ 2 * ka x.length := Nat.mul_le_mul_left 2 hG
  constructor <;> omega

end acc

/-! ## The length of the witness word -/

/-- A bound for the code of a witness circuit. -/
def lamW (Nn Sw : ℕ) : ℕ := 4 * (Nn + Sw) + Sw * (4 * (Nn + Sw) + 5) + 2

/-- A bound for the code of the ACC0 circuit. -/
def lamB (ell s : ℕ) : ℕ :=
  2 * (ell + (s + 1)) + 2 * (s + 1) + (s + 1) * (3 + (s + 1) * (2 * (ell + (s + 1)) + 2)) + 2

private theorem wm__gh_jkivilin_8c93b36e_67 : True := trivial

theorem lamW_mono {a a' b b' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') : lamW a b ≤ lamW a' b' := by
  unfold lamW
  gcongr

theorem lamB_mono {a a' b b' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') : lamB a b ≤ lamB a' b' := by
  unfold lamB
  gcongr

theorem encW_len (Nn : ℕ) (W : Circuit)
    (hW : ∀ g ∈ W.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 ∧ ∀ u ∈ g.inputs, u < Nn + W.size)
    (hout : W.output < Nn + W.size) : (encW Nn W).length ≤ lamW Nn W.size := by
  unfold encW
  rw [pairB_length, pairB_length, un_length, un_length,
    blocks_len _ _ _ (rec_len Nn W hW)]
  unfold lamW wR wF Circuit.size
  have e : W.gates.length * (3 + 2 * (2 * (Nn + W.gates.length) + 1))
      = W.gates.length * (4 * (Nn + W.gates.length) + 5) := by ring
  rw [e]
  unfold Circuit.size at hout
  omega

theorem encB_len (m M FB s ell : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ FB ∧ ∀ u ∈ g.inputs, u ≤ M)
    (hM : M ≤ ell + (s + 1)) (hFB : FB ≤ s + 1) (hl : gs.length ≤ s + 1) :
    (encB M FB gs).length ≤ lamB ell s := by
  unfold encB
  rw [pairB_length, pairB_length, un_length, un_length,
    blocks_len _ _ _ (recBE_len m M FB gs hgs)]
  unfold lamB bRW bFW
  have h1 : gs.length * (3 + FB * (2 * M + 2))
      ≤ (s + 1) * (3 + (s + 1) * (2 * (ell + (s + 1)) + 2)) := by gcongr
  omega

theorem encD_len (d0 : ℕ) (ds : List ℕ) (hds : ∀ a ∈ ds, a ≤ d0) :
    (encD d0 ds).length = ds.length * dW d0 := by
  unfold encD
  exact blocks_len _ _ _ (fun a ha => fieldE_len d0 a (by have := hds a ha; omega))

section wlen

variable (c₀ ex : ℕ) (c : Code) (qT : Polynomial ℕ)

/-- The witness word is polynomially long. -/
theorem wlen_bound (m d : ℕ) (p : Polynomial ℕ) : ∃ cw : ℕ, ∀ (x : Word) (W C : Circuit),
    (∀ g ∈ W.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 ∧ ∀ u ∈ g.inputs, u < NN c₀ x.length + W.size) →
    W.output < NN c₀ x.length + W.size → W.size ≤ x.length ^ ex + ex →
    (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp)
      ∧ g.inputs.length ≤ p.eval (ellOf c₀ c qT x (encW (NN c₀ x.length) W))) →
    C.size ≤ p.eval (ellOf c₀ c qT x (encW (NN c₀ x.length) W)) →
    C.depth (ellOf c₀ c qT x (encW (NN c₀ x.length) W)) ≤ d →
    (wOfWC c₀ c qT d (p.eval (ellOf c₀ c qT x (encW (NN c₀ x.length) W))) x W C).length
      ≤ x.length ^ cw + cw := by
  obtain ⟨qE, hqE⟩ := ell_bound c₀ c qT
  obtain ⟨sg, hsg⟩ : ∃ sg : ℕ → ℕ, sg = fun n => n ^ ex + ex := ⟨_, rfl⟩
  obtain ⟨Nb, hNb⟩ : ∃ Nb : ℕ → ℕ, Nb = fun n => n + c₀ * (n + 3) := ⟨_, rfl⟩
  obtain ⟨lw, hlw⟩ : ∃ lw : ℕ → ℕ, lw = fun n => lamW (Nb n) (sg n) := ⟨_, rfl⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℕ → ℕ, Lb = fun n => qE.eval (2 * n + lw n + 1) := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : ℕ → ℕ, sb = fun n => p.eval (Lb n) := ⟨_, rfl⟩
  have hPsg : PB sg := by rw [hsg]; exact (PB.id.pow ex).add (PB.const ex)
  have hPNb : PB Nb := by
    rw [hNb]; exact PB.id.add ((PB.const c₀).mul (PB.id.add (PB.const 3)))
  have hPlw : PB lw := by
    rw [hlw]
    unfold lamW
    exact (((PB.const 4).mul (hPNb.add hPsg)).add
      (hPsg.mul (((PB.const 4).mul (hPNb.add hPsg)).add (PB.const 5)))).add (PB.const 2)
  have hPLb : PB Lb := by
    rw [hLb]
    exact PB.poly qE ((((PB.const 2).mul PB.id).add hPlw).add (PB.const 1))
  have hPsb : PB sb := by rw [hsb]; exact PB.poly p hPLb
  have hPlb : PB (fun n => lamB (Lb n) (sb n)) := by
    unfold lamB
    have h1 : PB (fun n => sb n + 1) := hPsb.add (PB.const 1)
    have h2 : PB (fun n => Lb n + (sb n + 1)) := hPLb.add h1
    exact ((((PB.const 2).mul h2).add ((PB.const 2).mul h1)).add
      (h1.mul ((PB.const 3).add (h1.mul (((PB.const 2).mul h2).add (PB.const 2)))))).add
      (PB.const 2)
  have hPtot : PB (fun n => 2 * lw n + (2 * lamB (Lb n) (sb n) + (sb n + 1) * dW (d + 1) + 1) + 1) :=
    (((PB.const 2).mul hPlw).add ((((PB.const 2).mul hPlb).add
      ((hPsb.add (PB.const 1)).mul (PB.const (dW (d + 1))))).add (PB.const 1))).add (PB.const 1)
  obtain ⟨cw, hcw⟩ := hPtot.final
  refine ⟨cw, fun x W C hW hWo hWs hCops hCs hCd => ?_⟩
  obtain ⟨Wc, hWc⟩ : ∃ Wc, Wc = encW (NN c₀ x.length) W := ⟨_, rfl⟩
  obtain ⟨ell, hell⟩ : ∃ ell, ell = ellOf c₀ c qT x Wc := ⟨_, rfl⟩
  rw [← hWc, ← hell] at hCops hCs hCd ⊢
  obtain ⟨_, hgl, hdl, _, hkk⟩ := nCirc_spec C ell d (p.eval ell) m hCops hCd
  have hgs : ∀ g ∈ (nCirc C ell d).gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ p.eval ell + 1 ∧
      ∀ u ∈ g.inputs, u ≤ ell + (nCirc C ell d).gates.length := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨a1, a2, _, _, a5⟩ := hkk k hk
    exact ⟨a1, a2, fun u hu => by have := (a5 u hu).1; omega⟩
  have hds : ∀ a ∈ nDep C ell d, a ≤ d + 1 := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have := (hkk k (by omega)).2.2.2.1
    rwa [List.getD_eq_getElem _ _ hk] at this
  have hCs' : C.gates.length ≤ p.eval ell := hCs
  -- the three lengths
  have l1 : Wc.length ≤ lw x.length := by
    rw [hWc, hlw]
    refine (encW_len _ W hW hWo).trans (lamW_mono ?_ ?_)
    · rw [hNb]; exact NN_le c₀ x.length
    · rw [hsg]; exact hWs
  have hellb : ell ≤ Lb x.length := by
    rw [hell, hLb]
    exact (hqE x Wc).trans (peval_mono qE (by omega))
  have hsb' : p.eval ell ≤ sb x.length := by rw [hsb]; exact peval_mono p hellb
  have l2 : (encB (ell + (nCirc C ell d).gates.length) (p.eval ell + 1)
      (nCirc C ell d).gates).length ≤ lamB (Lb x.length) (sb x.length) :=
    (encB_len m _ _ (p.eval ell) ell _ hgs (by omega) (le_refl _) (by omega)).trans
      (lamB_mono hellb hsb')
  have l3 : (encD (d + 1) (nDep C ell d)).length ≤ (sb x.length + 1) * dW (d + 1) := by
    rw [encD_len _ _ hds, hdl]
    exact Nat.mul_le_mul_right _ (by omega)
  have hlen : (wOfWC c₀ c qT d (p.eval ell) x W C).length
      = 2 * Wc.length + (2 * (encB (ell + (nCirc C ell d).gates.length) (p.eval ell + 1)
          (nCirc C ell d).gates).length + (encD (d + 1) (nDep C ell d)).length + 1) + 1 := by
    unfold wOfWC
    rw [← hWc, ← hell, pairB_length, pairB_length]
  rw [hlen]
  have := hcw x.length
  omega

end wlen

end SP88

-- ===== M0.lean =====
/-!
# Side project 88: MOD 0 gates are not needed

A MOD 0 gate is true exactly when none of its inputs is: a NOT of an OR. `m0C` replaces every
gate by two (the gate or an OR, then a NOT or a copy), so that wire `n + j` of the circuit is
wire `n + 2 j + 1` of the new one. `ac0mod0`: `AC0Mod 0 ⊆ AC0Mod 1`.
-/

namespace SP88

open PEqualNP.CircuitLowerBounds

def rho0 (n u : ℕ) : ℕ := if u < n then u else n + 2 * (u - n) + 1

def g0a (n : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.mod 0 => ⟨GateOp.or, g.inputs.map (rho0 n)⟩
  | _ => ⟨g.op, g.inputs.map (rho0 n)⟩

def g0b (g : Gate) (w : ℕ) : Gate :=
  match g.op with
  | GateOp.mod 0 => ⟨GateOp.not, [w]⟩
  | _ => ⟨GateOp.or, [w]⟩

def blk0 (C : Circuit) (n k : ℕ) : List Gate :=
  [g0a n (C.gates.getD k ⟨GateOp.or, []⟩), g0b (C.gates.getD k ⟨GateOp.or, []⟩) (n + 2 * k)]

def m0C (C : Circuit) (n : ℕ) : Circuit :=
  ⟨(List.range C.gates.length).flatMap (blk0 C n), rho0 n C.output⟩

theorem nor_count : ∀ L : List Bool, (!(L.any id)) = decide (L.count true % 0 = 0)
  | [] => rfl
  | a :: L => by
    have ih := nor_count L
    simp only [Nat.mod_zero] at ih ⊢
    cases a <;> simp [ih]

theorem g0a_inputs (n : ℕ) (g : Gate) : (g0a n g).inputs = g.inputs.map (rho0 n) := by
  obtain ⟨op, ins⟩ := g
  cases op with
  | mod q => cases q <;> rfl
  | and => rfl
  | or => rfl
  | not => rfl
  | maj => rfl

/-- The pair of gates computes the gate. -/
theorem pair_val (n : ℕ) (g : Gate) (W Wc : List Bool) (w : ℕ) (hw : W.length = w)
    (hin : ∀ u ∈ g.inputs, W.getD (rho0 n u) false = Wc.getD u false) :
    gateV (g0b g w).op (g0b g w).inputs (W ++ [gateV (g0a n g).op (g0a n g).inputs W])
      = gateV g.op g.inputs Wc := by
  have hL : (g.inputs.map (rho0 n)).map (fun i => W.getD i false)
      = g.inputs.map (fun i => Wc.getD i false) := by
    rw [List.map_map]
    exact List.map_congr_left hin
  have hlast : ∀ a : Bool, (W ++ [a]).getD w false = a := by
    intro a
    rw [List.getD_append_right _ _ _ _ (by omega), hw, Nat.sub_self]
    rfl
  obtain ⟨op, ins⟩ := g
  cases op with
  | mod q =>
    cases q with
    | zero =>
      show GateOp.not.eval ([w].map fun i => (W ++ [GateOp.or.eval ((ins.map (rho0 n)).map
        fun i => W.getD i false)]).getD i false) = _
      rw [List.map_singleton, hlast, hL]
      exact nor_count _
    | succ q =>
      show GateOp.or.eval ([w].map fun i => (W ++ [(GateOp.mod (q + 1)).eval
        ((ins.map (rho0 n)).map fun i => W.getD i false)]).getD i false) = _
      rw [List.map_singleton, hlast, hL]
      simp [GateOp.eval, gateV]
  | and =>
    show GateOp.or.eval ([w].map fun i => (W ++ [GateOp.and.eval
      ((ins.map (rho0 n)).map fun i => W.getD i false)]).getD i false) = _
    rw [List.map_singleton, hlast, hL]
    simp [GateOp.eval, gateV]
  | or =>
    show GateOp.or.eval ([w].map fun i => (W ++ [GateOp.or.eval
      ((ins.map (rho0 n)).map fun i => W.getD i false)]).getD i false) = _
    rw [List.map_singleton, hlast, hL]
    simp [GateOp.eval, gateV]
  | not =>
    show GateOp.or.eval ([w].map fun i => (W ++ [GateOp.not.eval
      ((ins.map (rho0 n)).map fun i => W.getD i false)]).getD i false) = _
    rw [List.map_singleton, hlast, hL]
    simp [GateOp.eval, gateV]
  | maj =>
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_68
    show GateOp.or.eval ([w].map fun i => (W ++ [GateOp.maj.eval
      ((ins.map (rho0 n)).map fun i => W.getD i false)]).getD i false) = _
    rw [List.map_singleton, hlast, hL]
    simp [GateOp.eval, gateV]

private theorem wm__gh_jkivilin_8c93b36e_68 : True := trivial

theorem m0_inv (C : Circuit) (x : List Bool) : ∀ k, k ≤ C.gates.length →
    (wiresV ((List.range k).flatMap (blk0 C x.length)) x).length = x.length + 2 * k ∧
    (∀ r, r < x.length →
      (wiresV ((List.range k).flatMap (blk0 C x.length)) x).getD r false = x.getD r false) ∧
    ∀ j, j < k → (wiresV ((List.range k).flatMap (blk0 C x.length)) x).getD
      (x.length + 2 * j + 1) false = (C.wires x).getD (x.length + j) false := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, fun r _ => rfl, fun j hj => by omega⟩
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    obtain ⟨Wk, hWk⟩ : ∃ Wk, Wk = wiresV ((List.range k).flatMap (blk0 C x.length)) x := ⟨_, rfl⟩
    rw [← hWk] at i1 i2 i3
    have hg : C.gates.getD k ⟨GateOp.or, []⟩ = C.gates[k] := List.getD_eq_getElem _ _ hk'
    obtain ⟨Sk, hSk⟩ : ∃ Sk, Sk = snocAt (fun (g : Gate) (W : List Bool) => gateV g.op g.inputs W)
        C.gates x k := ⟨_, rfl⟩
    have hSl : Sk.length = x.length + k := by rw [hSk]; exact snocAt_length _ _ _ _ hk'.le
    have hin : ∀ u ∈ C.gates[k].inputs, Wk.getD (rho0 x.length u) false = Sk.getD u false := by
      intro u _
      unfold rho0
      by_cases hu : u < x.length
      · rw [ifp _ _ _ hu, i2 u hu, hSk]
        unfold snocAt
        exact (snoc_prefix _ false _ x u hu).symm
      · rw [ifn _ _ _ hu]
        by_cases hj : u - x.length < k
        · have := i3 (u - x.length) hj
          rw [this, show x.length + (u - x.length) = u by omega, hSk]
          exact snoc_early _ false C.gates x k u hk'.le (by omega)
        · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have hval := pair_val x.length C.gates[k] Wk Sk (x.length + 2 * k) i1 hin
    have hget : (C.wires x).getD (x.length + k) false = gateV C.gates[k].op C.gates[k].inputs Sk := by
      rw [hSk]
      exact snoc_get (fun (g : Gate) (W : List Bool) => gateV g.op g.inputs W) false C.gates x k hk'
    have e : wiresV ((List.range (k + 1)).flatMap (blk0 C x.length)) x
        = Wk ++ [gateV (g0a x.length C.gates[k]).op (g0a x.length C.gates[k]).inputs Wk]
          ++ [gateV (g0b C.gates[k] (x.length + 2 * k)).op
            (g0b C.gates[k] (x.length + 2 * k)).inputs
            (Wk ++ [gateV (g0a x.length C.gates[k]).op (g0a x.length C.gates[k]).inputs Wk])] := by
      rw [List.range_succ, List.flatMap_append, wiresV_append, ← hWk]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blk0, hg]
      rfl
    rw [e]
    refine ⟨by simp [i1]; omega, fun r hr => ?_, fun j hj => ?_⟩
    · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
      exact i2 r hr
    · by_cases hjk : j < k
      · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
        exact i3 j hjk
      · have hje : j = k := by omega
        subst hje
        rw [List.getD_append_right _ _ _ _ (by simp [i1]),
          show x.length + 2 * j + 1 - (Wk ++ [gateV (g0a x.length C.gates[j]).op
            (g0a x.length C.gates[j]).inputs Wk]).length = 0 by simp [i1]]
        rw [hget]
        exact hval

theorem m0C_eval (C : Circuit) (x : List Bool) : (m0C C x.length).eval x = C.eval x := by
  obtain ⟨i1, i2, i3⟩ := m0_inv C x C.gates.length (le_refl _)
  show (wiresV ((List.range C.gates.length).flatMap (blk0 C x.length)) x).getD
    (rho0 x.length C.output) false = (C.wires x).getD C.output false
  have hl : (C.wires x).length = x.length + C.gates.length := wiresV_length C.gates x
  unfold rho0
  by_cases ho : C.output < x.length
  · rw [ifp _ _ _ ho, i2 _ ho]
    exact (wiresV_getD_lt C.gates x _ ho).symm
  · rw [ifn _ _ _ ho]
    by_cases hj : C.output - x.length < C.gates.length
    · rw [i3 _ hj, show x.length + (C.output - x.length) = C.output by omega]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

theorem m0C_size (C : Circuit) (n : ℕ) : (m0C C n).gates.length = 2 * C.gates.length := by
  show ((List.range C.gates.length).flatMap (blk0 C n)).length = _
  rw [flat_len (blk0 C n) 2 (fun _ => rfl)]
  omega

theorem m0C_ops (C : Circuit) (n s : ℕ)
    (h : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod 0} : Set GateOp)
      ∧ g.inputs.length ≤ s) :
    ∀ g ∈ (m0C C n).gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod 1} : Set GateOp)
      ∧ g.inputs.length ≤ s + 1 := by
  intro g hg
  obtain ⟨k, hk, hg'⟩ := List.mem_flatMap.mp hg
  have hk' := List.mem_range.mp hk
  have hgk : C.gates.getD k ⟨GateOp.or, []⟩ = C.gates[k] := List.getD_eq_getElem _ _ hk'
  obtain ⟨h1, h2⟩ := h _ (List.getElem_mem hk')
  unfold blk0 at hg'
  rw [hgk] at hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
  generalize C.gates[k] = g0 at h1 h2 hg'
  obtain ⟨op, ins⟩ := g0
  have h2' : ins.length ≤ s := h2
  rcases hg' with rfl | rfl
  · cases op with
    | mod q =>
      have hq : q = 0 := by simpa using h1
      subst hq
      exact ⟨by simp [g0a], by simp [g0a]; omega⟩
    | and => exact ⟨by simp [g0a], by simp [g0a]; omega⟩
    | or => exact ⟨by simp [g0a], by simp [g0a]; omega⟩
    | not => exact ⟨by simp [g0a], by simp [g0a]; omega⟩
    | maj => simp at h1
  · cases op with
    | mod q =>
      have hq : q = 0 := by simpa using h1
      subst hq
      exact ⟨by simp [g0b], by simp [g0b]⟩
    | and => exact ⟨by simp [g0b], by simp [g0b]⟩
    | or => exact ⟨by simp [g0b], by simp [g0b]⟩
    | not => exact ⟨by simp [g0b], by simp [g0b]⟩
    | maj => simp at h1

/-- The potential for the depth of `m0C`. -/
def h0 (C : Circuit) (n v : ℕ) : ℕ :=
  if v < n then 0
  else if (v - n) % 2 = 0 then 2 * dep C n (n + (v - n) / 2) - 1
  else 2 * dep C n (n + (v - n) / 2)

theorem m0C_depth (C : Circuit) (n : ℕ) : (m0C C n).depth n ≤ 2 * C.depth n := by
  have key : GOK (fun idx g => (∀ u ∈ g.inputs, u < n + idx → h0 C n u + 1 ≤ h0 C n (n + idx))
      ∧ 1 ≤ h0 C n (n + idx)) 0 (m0C C n).gates := by
    show GOK _ 0 ((List.range C.gates.length).flatMap (blk0 C n))
    refine GOK_blocks 2 (blk0 C n) (fun _ => rfl) _ (fun k hk => ?_)
    have hgk : C.gates.getD k ⟨GateOp.or, []⟩ = C.gates[k] := List.getD_eq_getElem _ _ hk
    have hpos := dep_gate_pos C n k hk
    have ea : h0 C n (n + (0 + k * 2 + 0)) = 2 * dep C n (n + k) - 1 := by
      unfold h0
      rw [ifn _ _ _ (by omega), ifp _ _ _ (by omega),
        show (n + (0 + k * 2 + 0) - n) / 2 = k by omega]
    have eb : h0 C n (n + (0 + k * 2 + 1)) = 2 * dep C n (n + k) := by
      unfold h0
      rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega),
        show (n + (0 + k * 2 + 1) - n) / 2 = k by omega]
    intro i hi
    have hi2 : i < 2 := hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · show (∀ u ∈ (g0a n (C.gates.getD k ⟨GateOp.or, []⟩)).inputs, _) ∧ _
      rw [hgk, ea, g0a_inputs]
      refine ⟨fun u hu hlt => ?_, by omega⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      unfold rho0 at hlt ⊢
      by_cases a1 : u' < n
      · rw [ifp _ _ _ a1] at hlt ⊢
        unfold h0
        rw [ifp _ _ _ a1]
        omega
      · rw [ifn _ _ _ a1] at hlt ⊢
        have hdl := dep_lt C n k u' hk hu' (by omega)
        unfold h0
        rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega),
          show (n + 2 * (u' - n) + 1 - n) / 2 = u' - n by omega,
          show n + (u' - n) = u' by omega]
        omega
    · show (∀ u ∈ (g0b (C.gates.getD k ⟨GateOp.or, []⟩) (n + 2 * k)).inputs, _) ∧ _
      rw [eb]
      refine ⟨fun u hu _ => ?_, by omega⟩
      have hu' : u = n + 2 * k := by
        generalize C.gates.getD k ⟨GateOp.or, []⟩ = g0 at hu
        obtain ⟨op, ins⟩ := g0
        cases op with
        | mod q => cases q <;> simpa [g0b] using hu
        | and => simpa [g0b] using hu
        | or => simpa [g0b] using hu
        | not => simpa [g0b] using hu
        | maj => simpa [g0b] using hu
      rw [hu']
      have : h0 C n (n + 2 * k) = 2 * dep C n (n + k) - 1 := by
        rw [← ea]
        congr 1
        omega
      omega
  have hd := dep_le (m0C C n) n (h0 C n)
    (fun k hk i hi hlt => by
      have := (key k hk).1 i hi (by rw [Nat.zero_add]; exact hlt)
      rw [Nat.zero_add] at this
      exact this)
    (fun k hk => by
      have := (key k hk).2
      rw [Nat.zero_add] at this
      exact this)
  show dep (m0C C n) n (rho0 n C.output) ≤ 2 * dep C n C.output
  have hsz := m0C_size C n
  unfold rho0
  by_cases ho : C.output < n
  · rw [ifp _ _ _ ho, dep_input _ _ _ ho]
    exact Nat.zero_le _
  · rw [ifn _ _ _ ho]
    by_cases hj : C.output - n < C.gates.length
    · have := hd (n + 2 * (C.output - n) + 1) (by omega)
      have e : h0 C n (n + 2 * (C.output - n) + 1) = 2 * dep C n C.output := by
        unfold h0
        rw [ifn _ _ _ (by omega), ifn _ _ _ (by omega),
          show (n + 2 * (C.output - n) + 1 - n) / 2 = C.output - n by omega,
          show n + (C.output - n) = C.output by omega]
      omega
    · have hlen : ((m0C C n).depths n).length = n + (m0C C n).gates.length := by
        rw [depths_eq, snoc_length, List.length_replicate]
      unfold dep
      rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _

/-- AC0 with MOD 0 gates is inside AC0 with MOD 1 gates. -/
theorem ac0mod0 : AC0Mod 0 ⊆ AC0Mod 1 := by
  rintro L ⟨p, d, hL⟩
  refine ⟨Polynomial.C 2 * p + Polynomial.C 1, 2 * d, fun n => ?_⟩
  obtain ⟨C, h1, h2, h3, h4⟩ := hL n
  have he : (Polynomial.C 2 * p + Polynomial.C 1).eval n = 2 * p.eval n + 1 := by simp
  refine ⟨m0C C n, fun g hg => ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨a1, a2⟩ := m0C_ops C n (p.eval n) h1 g hg
    exact ⟨a1, by
      show g.inputs.length ≤ (Polynomial.C 2 * p + Polynomial.C 1).eval n
      rw [he]; omega⟩
  · show (m0C C n).gates.length ≤ (Polynomial.C 2 * p + Polynomial.C 1).eval n
    rw [m0C_size, he]
    have : C.gates.length ≤ p.eval n := h2
    omega
  · exact (m0C_depth C n).trans (Nat.mul_le_mul_left 2 h3)
  · subst hx
    rw [m0C_eval]
    exact h4 x rfl

end SP88

-- ===== MAIN.lean =====
/-!
# Side project 88: the theorem (hub 5d30868f6e30)
-/

open PEqualNP.Library PEqualNP.CircuitLowerBounds in
theorem OG.S0eaa80e5c4cdcf94bc38ab12c1d585fd : open PEqualNP.Library PEqualNP.CircuitLowerBounds in P ⊆ ACC0 → ∀ (c₀ e : ℕ) (idx₁ idx₂ idx₃ : List Bool × List Bool → List Bool) (chk : List Bool × List Bool → Bool), ComputableInPolyTime encodePair (fun y : List Bool => y) idx₁ → ComputableInPolyTime encodePair (fun y : List Bool => y) idx₂ → ComputableInPolyTime encodePair (fun y : List Bool => y) idx₃ → ComputableInPolyTime encodePair Computability.encodeBool chk → ∃ (m d c_acc c_w : ℕ) (buildC : List Bool × List Bool → Circuit), 1 ≤ m ∧ ComputableInPolyTime (fun p : List Bool × List Bool => encodeList (fun bit => [bit]) p.1 ++ p.2) (fun C : Circuit => encodeList (fun g => encodeNat (match g.op with | GateOp.and => 0 | GateOp.or => 1 | GateOp.not => 2 | GateOp.maj => 3 | GateOp.mod q => q + 4) ++ encodeList encodeNat g.inputs) C.gates ++ encodeNat C.output) buildC ∧ (∀ x w : List Bool, let N := x.length + c₀ * (Nat.log 2 (x.length + 2) + 1); w.length ≤ x.length ^ c_w + c_w → (∀ g ∈ (buildC (x, w)).gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧ g.inputs.length ≤ N ^ c_acc + c_acc ∧ ∀ u ∈ g.inputs, u < N + (buildC (x, w)).size) ∧ (buildC (x, w)).output < N + (buildC (x, w)).size ∧ (buildC (x, w)).size ≤ N ^ c_acc + c_acc ∧ (buildC (x, w)).depth N ≤ d) ∧ ∀ x : List Bool, let N := x.length + c₀ * (Nat.log 2 (x.length + 2) + 1); (∃ W : Circuit, (∀ g ∈ W.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧ ∀ u ∈ g.inputs, u < N + W.size) ∧ W.output < N + W.size ∧ W.size ≤ x.length ^ e + e ∧ ∀ i : List Bool, i.length = N → chk (x, W.eval (idx₁ (x, i)) :: W.eval (idx₂ (x, i)) :: W.eval (idx₃ (x, i)) :: i) = true) ↔ ∃ w : List Bool, w.length ≤ x.length ^ c_w + c_w ∧ ∀ i : List Bool, i.length = N → (buildC (x, w)).eval i = false := by
  intro hP c₀ e idx₁ idx₂ idx₃ chk h1 h2 h3 hchk
  obtain ⟨c, qT, hcode⟩ := SP88.fdec_code c₀ e h1 h2 h3 hchk
  obtain ⟨m, hm, p, d, hSD⟩ : ∃ m, 1 ≤ m ∧ ∃ (p : Polynomial ℕ) (d : ℕ),
      ({s | SP88.LstarF c s = true} : Language Bool) ∈
        SizeDepth {GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} (fun n => p.eval n) d := by
    obtain ⟨m, hLm⟩ := hP (SP88.Lstar_P c)
    by_cases h0 : m = 0
    · subst h0
      obtain ⟨p, d, h⟩ := SP88.ac0mod0 hLm
      exact ⟨1, le_refl _, p, d, h⟩
-- github.com/jkivilin/pequalnp-related-findings · williams-unif/HandIn.lean · wm__gh_jkivilin_8c93b36e_69
    · obtain ⟨p, d, h⟩ := hLm
      exact ⟨m, by omega, p, d, h⟩
  obtain ⟨cw, hcw⟩ := SP88.wlen_bound c₀ e c qT m d p
  obtain ⟨ca, hca⟩ := SP88.acc_bound c₀ c qT cw
  refine ⟨m, d + 1 + 4, ca, cw, fun q => SP88.bC c₀ c qT m (d + 1) q.1 q.2, hm,
    SP88.buildC_time c₀ c qT m (d + 1), ?_, ?_⟩
  · intro x w N hw
    obtain ⟨s1, s2, s3, s4⟩ := SP88.bC_struct c₀ c qT m (d + 1) x w
    obtain ⟨b1, b2⟩ := hca x w hw
    exact ⟨fun g hg => ⟨(s1 g hg).1, (s1 g hg).2.1.trans b2, (s1 g hg).2.2⟩, s2, s3.trans b1, s4⟩
  · intro x N
    constructor
    · rintro ⟨W, hW, hWo, hWs, hck⟩
      obtain ⟨C, hC1, hC2, hC3, hC4⟩ :=
        hSD (SP88.ellOf c₀ c qT x (SP88.encW (SP88.NN c₀ x.length) W))
      exact ⟨SP88.wOfWC c₀ c qT d
          (p.eval (SP88.ellOf c₀ c qT x (SP88.encW (SP88.NN c₀ x.length) W))) x W C,
        hcw x W C hW hWo hWs hC1 hC2 hC3,
        SP88.fwd c₀ e idx₁ idx₂ idx₃ chk c qT hcode m d _ x W C hW hWo hWs hck hC1 hC3
          (fun z hz => hC4 z hz)⟩
    · rintro ⟨w, _, h⟩
      exact SP88.bwd c₀ e idx₁ idx₂ idx₃ chk c qT hcode m (d + 1) x w h

-- End of williams-unif/HandIn.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8c93b36e
