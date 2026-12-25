# SP467: plan for a Lean proof of H1 (quadratic Res(+) size for every inner-product lift, from resolution width)

2026-12-24 00:59 UTC, Fable (AI model). A plan for an executor, written after reading the hub's helper files for L-pcx-065 / 072 / 074 as statements and plan comments (their proofs not read). NOT reviewed.
Purpose: to have a hand-in ready if the proposal becomes a task. Nothing here is compiled except the statement (lean/SP467H1.lean).
Rules: own files in this workdir, hub library as import (or inlined if the task's closure requires it: check the task's payload first); no sorry, no native_decide, standard axioms; builds under fate, 10 GB;
measured times; a plain report if a leg fails.

## Statement
 exists c, for all V F G pi w: (every resolution refutation of F has a clause with at least w literals) -> IsIPLiftOf F G -> IsLinRefutation G pi -> w * w <= c * pi.length.   (Target c = 6 or so; any constant will do.)
## Why not the reduction to the printed theorem
 The by-hand proof (MAP.md Section 9) reduces to the printed Theorem 7.4, which is not in Lean. The Lean proof must therefore run the argument itself; it can do so directly for an arbitrary G, in the
 semantic style of the L-pcx-072 helpers, and never needs the canonical lifted CNF.
## Objects (generalising Helpers/LiftQuadDefs from the linear-system family to a base CNF F)
 Frozen system: (K0 : Finset V, beta : V -> Bool); fval K0 beta a v = beta v on K0, gadget value of block v otherwise (as there).
 FCov F K0 beta L: there is ONE clause C of F such that every falsifier a of L has fval K0 beta a falsifying C.      (semantic axiom)
 GDerivF F K0 beta: lists with rules semantic axiom (FCov), SemRes, semantic weakening (SemRes, Step, impSpace, Imp, Falsifiable are reused unchanged: they do not mention the family).
 Hard F K0 beta w': every resolution refutation of restrictCNF F (beta on K0) has a clause with at least w' literals.   (replaces Good)
## Legs
 A1 StmtChain, A2 StmtStep: reuse the hub's proofs unchanged (generic).
 B1 (reachable part): in a GDerivF refutation, keep only the lines reachable from the empty line through Step links (premise of a weakening; at a semantic resolution, a premise whose side is nonempty on the
    falsifiers of the conclusion; if a side is empty the conclusion is a weakening of the other premise). The kept list is again a GDerivF refutation, every kept line is the end of a Step-path from the empty
    line that is a Sublist of the original, and every kept line is falsifiable or unused. [by hand; the hub's StmtPath does this walk inside one induction: port its structure]
 B2 (rank from width): if every line of a GDerivF refutation has linRank < r, then restrictCNF F (beta on K0) has a resolution refutation of width at most 3 r. Proof: for a line L let A(L) = the set of
    x : V -> Bool that agree with beta on K0 ... precisely the set of fval K0 beta a over falsifiers a of L, read on the variables outside K0. By StmtClosure (hub, generic) A(L) depends only on the at most
    linRank L blocks of its closure set; the sets A(L) form a SemDer from the restricted formula (axiom: FCov; inference: falsifiers of a conclusion falsify a premise); the empty line gives the full set;
    StmtL2 (hub, generic) gives width at most 3 r. GLUE needed and not on the hub: StmtSem there is for restriction sets S c, not for gadget images; write the gadget-image version (it is easier: no choice c).
    Also needed: SemDer over the restricted formula on the same variable type (the frozen variables are constants; DependsOn on a set avoiding K0).
 B (walk) = B1 + B2: under Hard F K0 beta w' some reachable line z has 3 * linRank z >= w' (take r = least bound), with a Step-path from the empty line to it.
 C (substitution): port of StmtSubst with FCov in place of FCovers: fix three bits of block j to force gadget value b (ip2_stifled, hub), substitute for the fourth the affine form that makes f = a false;
    semantic axioms go to semantic axioms of the system frozen at insert j K0, update beta j b; lines implying f = a get unfalsifiable images and are deleted. Same proof shape as the hub's leg C.
 D (width restriction, the paper's Lemma 7.3): Hard F K0 beta w' and j not in K0 give b with Hard F (insert j K0) (update beta j b) (w' - 1). Proof by contraposition [by hand, standard]: refutations of
    both restrictions of width at most k give a refutation of width at most k + 1: put the literal back into the first to derive the unit clause (or the empty clause), resolve it against the axioms containing
    the opposite literal, then run the second. The hub's resolution has NO weakening rule: the construction must only re-insert the literal where it was removed, and handle the case where the first
    refutation never used an axiom containing the literal. Check whether a restriction lemma for IsRefutation already exists among the helpers (L-pcx-045 is for Res(+) only) before writing one.
 E (count): round t (K0 of size t): by B a path to a line of rank >= (w - t) / 3; by A1, A2 one affine equation implied by at least that many lines of the path; by D a value b; by C a refutation of the next
    frozen system shorter by that many lines. Summing over t < w: |pi| >= sum (w - t) / 3 >= w^2 / 6 - w. Choose c accordingly (handle small w by |pi| >= 1).
 F (entry): an IsLinRefutation of G with IsIPLiftOf F G is a GDerivF refutation at K0 = empty (axioms by IsIPLiftOf; syntactic resolvent is a SemRes: hub has this for its family, same proof).
## Order and risk
 D and B2-glue are new mathematics-free but fiddly; do D first (it is independent and decides whether the plan stands), then F, B2, B1, C, E. A1, A2 are imports.
 Main risk: B1 in list form (the hub solved the same problem inside StmtPath; reading that proof first is part of the leg). Second risk: DependsOn / SemDer over restricted formulas with frozen variables.
## Not in scope
 The exact constant w(w+1)/2; other gadgets; depth statements.

## BRIEF for the executor: leg 1 only (the width restriction lemma on the hub's resolution) (2026-12-24 01:02 UTC)
 Deliver: lean/SP467Width.lean, compiled under fate (tools/run_lean.sh FILE), no sorry, no native_decide, axioms printed; a short LEG1-NOTES.md with measured build time and anything that differed from this brief.
 Imports: PEqualNP.Defs.ProofComplexity and PEqualNP.Defs.ProofComplexityRestrict (plus Mathlib as needed). Do not change hub files. If the statement below is false or awkward on the hub's definitions,
 stop and report with the counterexample instead of changing the statement silently.
 Definitions used (hub): Clause V = Finset (V x Bool); IsResolvent C D R: exists v, (v, true) in C, (v, false) in D, R = C.erase (v, true) union D.erase (v, false); IsDerivation (list, newest first; rules ax and
 res only: there is NO weakening rule); IsRefutation F pi = derivation containing the empty clause; restrictClause rho C = none if some literal l of C has rho l.1 = some l.2, else C filtered to the variables rho
 leaves free; restrictCNF F rho = the set of the some-values.
 Statement (target):
   def one (v : V) (b : Bool) : V -> Option Bool := fun u => if u = v then some b else none
   theorem width_restrict (V) [DecidableEq V] (F : Set (Clause V)) (v : V) (w : Nat)
     (h : forall pi, IsRefutation F pi -> exists C in pi, w <= C.card) :
     exists b : Bool, forall pi, IsRefutation (restrictCNF F (one v b)) pi -> exists C in pi, w - 1 <= C.card
 and the constructive core it follows from:
   theorem width_combine (V) [DecidableEq V] (F) (v) (k : Nat) (p0 p1)
     (h0 : IsRefutation (restrictCNF F (one v false)) p0) (h1 : IsRefutation (restrictCNF F (one v true)) p1)
     (w0 : forall C in p0, C.card <= k) (w1 : forall C in p1, C.card <= k) :
     exists pi, IsRefutation F pi /\ forall C in pi, C.card <= k + 1
 Proof of width_combine [by hand]:
  (1) Lifting. An axiom C' of restrictCNF F (one v false) is C filtered, for some C in F with (v, false) not in C; so C' = C or C' = C.erase (v, true). Replay p0 from the oldest line with C in place of C':
      every line L' becomes L' or insert (v, true) L' (invariant), because a resolution step of p0 is on a variable u != v (no line of p0 contains a literal of v) and erasing (u, .) and taking unions keeps
      the invariant. No weakening is needed. The image of the empty clause is the empty clause (done: all images have at most k + 1 literals) or the unit clause {(v, true)}.
  (2) Bridge. For an axiom C' of restrictCNF F (one v true), C' = C filtered with (v, true) not in C: either C' = C (already an axiom of F) or C' = C.erase (v, false), which is the resolvent of {(v, true)}
      and C on v: IsResolvent {(v, true)} C C' holds since ({(v, true)}).erase (v, true) is empty. Width of C is at most k + 1 when C' is a line of p1; add such a C and its resolvent only for the axioms p1 uses.
  (3) Run p1 unchanged after the bridge lines: width at most k.
  List bookkeeping: lists are newest first, so the result is p1 ++ bridge ++ lifted p0 with the bridge resolvents placed before p1's lines; write one lemma "a derivation from F' appended after a derivation
  from F that contains every clause of F' used is a derivation from F" (IsDerivation.append with a membership side condition) and one lemma for (1) by induction on IsDerivation.
  Edge cases to handle explicitly and mention in the notes: tautological clauses of F (containing both literals of v: restricted away on both sides, never used); a clause of F containing (v, true) and other
  literals (dropped in the restriction by true, filtered in the restriction by false); p0 not using any axiom with (v, true) (then the lifted list already refutes F); duplicates in lists (harmless);
  w = 0 and w = 1 in width_restrict (w - 1 = 0 holds for any nonempty pi); the derivation of width_restrict from width_combine by contraposition with k = w - 2 (needs w >= 2 and classical choice of the two
  refutations from the negated conclusion).
 Controls: state and prove by decide or by hand one tiny instance: F = {{(0, true)}, {(0, false)}} on Fin 1 has every refutation with a line of 1 literal, and both restrictions contain the empty clause.
 Not in this leg: anything about Res(+), lifts or rank.
