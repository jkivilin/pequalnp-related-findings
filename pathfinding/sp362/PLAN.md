# 362: plan (Fable, 2026-12-18 17:04). Xiao's Lemma 4.2 in Lean, for any connected graph

Executor: Opus xhigh. No time or size cap: prove first, report the measured time (start and end from
date in PROGRESS.md and DONE.md). Lean, Mathlib only. No sorry, no native_decide, no axiom or opaque
declarations; #print axioms for every main theorem. Work in side-project362_workdir/lean/ only.
Compile from ~/sources/pequalnp/pequalnp-proofs/lean with
  fate run --mem 10G --name sp362 -- nice $HOME/.elan/bin/lake env lean FILE
Write NOTES.md (every definition next to the quoted paper text, with page), PROGRESS.md, DONE.md.
Post nothing. Papers only: Xiao's paper says it has its own Lean formalization in a repository; that
repository is third-party code and must NOT be opened, fetched or searched for. Work from the paper.

## Where this sits
Xiao (arXiv 2612.22450 v1, unrefereed; text and PDF in side-project349_workdir/papers/) proves
AC0[p]-Frege lower bounds for Tseitin mod q in three steps:
  Lemma 4.1 (an equivariant "decoder" s for which most labelings are good)
  -> Lemma 4.2 (a "local evaluation through degree L" of the Tseitin formula, Definition 3.1)
  -> Proposition 3.2 (a local evaluation forces large proofs).
Projects 360 and 361 formalized a replacement for Lemma 4.1 on any connected bounded-degree graph,
conditional on spectral hypotheses: side-project361_workdir/lean/TheoremBCor.lean, theorem
premise_lemma42_exact (q >= 3) and TheoremACor.lean, premise_lemma42_q2_half (q = 2). Their conclusion:
an s with XEquiv (Xiao's (4.1)) such that at least half of all edge labelings are XGood (Xiao's (4.2)).
Our claim since project 351, so far only by hand: the PROOF of Lemma 4.2 uses nothing about Xiao's
particular graph beyond (4.1), (4.2), connectivity and the fraction 1/2, so it holds for every connected
graph. This project turns that claim into a Lean theorem, or finds where it fails.
Read first: the paper's Section 2 (the formula F_{b,q} and the proof system; quote the exact definition
of the CNF: variables, edge clauses, vertex clauses, widths), Definition 3.1, and Section 4 in full
(Lemma 4.2 with its proof, equations (4.3)-(4.6)); side-project361_workdir/DONE.md and the definitions
Orient, ELab, toQ, cob, XEquiv, XGood, esupp in TheoremBCor.lean; side-project350_workdir/NOTES.md
(clause width: Proposition 3.2 is stated for width 3, the mod-q clauses have width q; 350's Prop 3.2').

## Targets, in order
T1. The setting, standalone (a new file lean/Lemma42.lean that does NOT copy the 361 files; restate the
    few definitions it needs, identical in content to 361's: Orient, ELab := G.edgeSet -> ZMod q, cob,
    XEquiv, XGood, the support of an edge labeling). G a finite connected simple graph, q >= 2 with
    NeZero, K a field with an element omega of multiplicative order q (take "omega : K, orderOf omega = q"
    or IsPrimitiveRoot omega q as the hypothesis; the characteristic p != q of the paper is only used to
    get such an omega and to invert q: state "(q : K) != 0" explicitly if needed).
T2. Representatives. For a potential class [g] in (Z/q)^V / <1>, a representative of minimum support
    nu([g]); the paper's fact "two representatives of support less than n/2 agree at some vertex and
    differ by a constant, so they coincide". Formalize what is needed: if g and g + k 1 both have
    support < n/2 then k = 0. Decide whether to work with classes (a quotient) or with functions modulo
    an explicit constant, as 361 does (XEquiv and XGood are stated with "exists t"); the latter is
    probably easier. Record the choice and why it is the same mathematics.
T3. The shifts. V := functions (labeling classes modulo im B^T) -> K, or avoid the quotient: work on
    W := (ELab -> K) and note in NOTES how the paper's V is the quotient; choose what proves. Define
    X_e by (4.3): X_e v[c] = omega^(beta . nu(s(c+e) - s(c))) v[c+e], where beta is the charge vector
    (vertex -> Z/q) of the Tseitin formula. Prove (4.4): for a good c and any sequence of unit shifts
    using at most L distinct edges (repetitions allowed), the product applied to v[c] is
    omega^(beta . d_c(a)) v[c + a] with a the sum; in particular such products commute on v[c] and
    X_e^q acts as identity there. The telescoping step uses: both d_c(a + e) - d_c(a) and
    nu(s(c+a+e) - s(c+a)) represent the same class and have small support (n/20 + n/20 < n/2).
T4. The vertex relations (4.5): for a vertex v with at most L incident edges (degree <= L), the product
    of X_e^(B_{v,e}) over the edges at v acts on U (the span of the good classes) as omega^(beta_v).
    Uses equivariance at g = 1_v.
T5. dim U >= dim V / 2 from "at least half of all labelings are good" (and goodness is invariant under
    c -> c + B^T g by (4.1); prove that invariance).
T6. Fourier projections (4.6): T_{e,a} = q^{-1} sum_j omega^(-a j) X_e^j. On U, within products involving
    at most L distinct edges: the T_{e,a} for fixed e are orthogonal idempotents summing to the
    identity, and X_e T_{e,a} = omega^a T_{e,a}. Then the two families of relations: (i) edge clauses
    ("exactly one value per edge") are killed; (ii) for a forbidden tuple at v, the product of its
    indicators is killed, because (omega^(sum B a) - omega^(beta_v)) is a nonzero scalar.
T7. Definition 3.1 and the statement of Lemma 4.2. Formalize "CNF", "local evaluation through degree D"
    exactly as Definition 3.1 (linear maps T_i, subspace U; property 1: for u in U the value of
    T_{i_s} ... T_{i_1} u for s <= D depends only on the SET {i_1..i_s}; property 2: for every clause C,
    deg f_C <= D and f_C(T) u = 0 on U). Formalize the Tseitin mod q CNF on G with charge beta as the
    paper's Section 2 defines F_{b,q}, for a general graph. Prove:
      THEOREM (Lemma 4.2 for any connected graph). If s satisfies XEquiv and at least half of all edge
      labelings are XGood with parameter L, and L is at least the largest clause degree, then the
      Tseitin CNF has a local evaluation through degree L over K with dim U >= dim V / 2.
    Check the hypothesis on L and the clause degrees against the paper: where does the proof need
    "L distinct edges" versus "degree D"? A monomial of degree s in the Boolean variables x_{e,a}
    involves at most s distinct edges; a vertex clause at a vertex of degree Delta involves Delta edges.
    State the exact relation between D, L and Delta that the proof needs. If Definition 3.1's property 1
    (dependence only on the set) needs more than (4.4) gives (for example for words that repeat an
    edge with different values a), say exactly what is proved and what is not.
T8 (after T7). One combined statement in a second file (a copy of 361's TheoremBCor.lean with the new
    material below a marked line, as 361 did with 360): spectral hypotheses on at least (1 - deltaS) q^m
    labelings with deltaS + deltaF <= 1/2 imply that the Tseitin CNF on G has a local evaluation through
    degree L with dim U >= dim V / 2. Same for q = 2 from TheoremACor.lean.
NOT in this project: Proposition 3.2 (it needs the proof system of Section 2.2 formalized). After T7,
write in NOTES what a formalization of Proposition 3.2 would need (the definitions of Section 2.2 and
the lemmas 3.3-3.5), so that a later project can decide.

## Checks about correctness
- A tiny instance: for the triangle or the 4-cycle with q = 2 and K = F_3 (omega = -1), exhibit s by
  hand or by decide and check the conclusion's shape (for example that U is nonzero), or explain why a
  tiny instance cannot satisfy the hypothesis (n/20 < 1 forces s(c + a) - s(c) constant, i.e. a = 0
  effect: then say so, it is informative about how vacuous small cases are).
- The charge: Tseitin is unsatisfiable only when the total charge is nonzero. The theorem above does not
  need that; check that nothing in the proof uses it, and say where the paper uses it (Proposition 3.2
  or the refutation side).
- Every use of "sufficiently large b" in the paper's proof must become an explicit hypothesis.

## What counts
Success: T3-T6 (the operator statements (4.4), (4.5), (4.6)) for a general connected graph.
Full success: T7, and T8.
A failure worth as much: a step of the paper's proof of Lemma 4.2 that does not go through as written
for a general graph, or at all, with the precise statement that fails and a counterexample if one
exists. Report it for a second reader before drawing any conclusion about the paper.
Partial results are reported as partial with the remaining goals listed.

## Deliverables
lean/Lemma42.lean, lean/TseitinLocalEval.lean (T8) and its q = 2 companion, logs, sha256; NOTES.md;
DONE.md with exact statements, axioms, measured time, what is not done, and the sentence: "conditional
on unproved spectral hypotheses about most labelings; Proposition 3.2 of Xiao's unrefereed paper is not
formalized here".
