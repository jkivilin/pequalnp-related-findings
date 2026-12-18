# 363: plan (Fable, 2026-12-18 17:47). Xiao's Proposition 3.2 in Lean: from a local evaluation to a size bound

Executor: Opus xhigh. No time or size cap: prove first, report the measured time (start and end from
date, in PROGRESS.md and DONE.md). Lean, Mathlib only. No sorry, no native_decide, no axiom or opaque
declarations; #print axioms for every main theorem. Work in side-project363_workdir/lean/ only.
Compile from ~/sources/pequalnp/pequalnp-proofs/lean with
  fate run --mem 10G --name sp363 -- nice $HOME/.elan/bin/lake env lean FILE
Write NOTES.md (every definition next to the quoted paper text with page), PROGRESS.md, DONE.md.
Post nothing. Papers only. Xiao's paper says it has its own Lean formalization in a repository: that is
third-party code and must NOT be opened, fetched or searched for; neither may any other repository.
The paper cites Pang's calculus [11, Definition 8.1]; do not fetch it either. Work from Xiao's text; where
his text leaves a rule ambiguous, make the choice explicit in NOTES and prove the theorem for it.

## Where this sits
Xiao, arXiv 2612.22450 v1 (unrefereed), text and PDF in side-project349_workdir/papers/. Chain:
  spectral hypotheses on most labelings            [open; hypotheses of our theorems]
  -> equivariant decoder, half the labelings good  [Lean: 360, 361]
  -> local evaluation of Tseitin mod q (Def. 3.1)  [Lean: 362, lean/Lemma42.lean, TseitinLocalEval.lean]
  -> size lower bound in AC0[p]-Frege              [Proposition 3.2: by hand only; THIS project]
Statement (paper p. 4): "Proposition 3.2 (Size versus degree). Suppose a CNF of width at most three has
a local evaluation through degree D with dim U >= dim V / 2. If it has a refutation of depth at most
d >= 1 and size S in the system of Section 2.2, then D < 100(p + 1)((p - 1) ceil(4 log(4S + 4)))^d."
(log is the natural logarithm.)
Read first, completely: the paper's Section 2.2, Section 3 (3.1 Lemma 3.3, 3.2 Lemma 3.4, 3.3 with
(3.2)-(3.4), Lemma 3.5, the proof of Proposition 3.2) and Appendix A (proof of Lemma 3.5). In the text
file: Section 2.2 starts near line 147, Lemma 3.3 at 316, Lemma 3.4 at 338, Lemma 3.5 at 474, the proof
of Proposition 3.2 at 485, the appendix proof at 873; use the PDF where a formula is garbled.
Then: side-project362_workdir/NOTES.md Section 4 (the executor's list of what is needed);
side-project362_workdir/lean/Lemma42.lean for Clause, fC, wordOp, polyOp, canonOrd, LocalEval,
polyOp_order_indep (copy these definitions verbatim into the new file, so the final theorem connects);
side-project349_workdir/VERDICT.md (a by-hand check of the paper: "no gap found"; it is one reader's
check, not a proof); side-project350_workdir/NOTES.md Section 2 (the constant-width variant 3.2').

## Stages. Each ends in compiled theorems; stop conditions are about correctness only.
S1. The proof system of Section 2.2, as definitions:
    formulas (variable leaves, negation, disjunctions of SETS of children, MOD_{p,j} gates on MULTISETS,
    bottom as the empty disjunction, the singleton-disjunction identification), lines, the axioms and
    rules (initial clauses, excluded middle, weakening, cut, merging and unmerging as two whole-line
    rules, the empty-test axioms, the recurrence (2.1), the four clauses (2.2), fresh variables),
    refutation = list of lines ending in bottom, depth (negations free), size (sum of node counts of
    all written lines).
    Two sanity theorems are REQUIRED, because a wrong definition makes a lower bound worthless:
    (a) soundness: if the CNF has a satisfying assignment (extended to fresh variables as the rules
        require), no refutation exists; equivalently every derived line is true under it;
    (b) non-emptiness: an explicit refutation of a small unsatisfiable CNF (for example {x}, {not x},
        and one that uses a MOD gate and the rules (2.1)/(2.2)) with its depth and size computed.
    If "fresh Boolean variables are allowed" needs an interpretation (extension variables defined by
    what?), quote the paper's sentence, choose the weakest reading that the paper's proof handles, and
    say so.
S2. Boolean evaluation on U. From Definition 3.1: any two polynomials of degree at most D that agree on
    the Boolean cube give the same operator on U (multilinear reduction), and the same for ordered
    products of polynomial operators with total degree at most D (the paragraph after Definition 3.1).
    362 proved order independence (polyOp_order_indep); build on it.
S3. Lemma 3.3 (rank comparison) with Section 3.1's setup: the word set M of words of length at most a,
    a subspace W <= U minimising dim(MW)/dim W, Z = MW, 1 <= r <= 2, Boolean evaluation on Z through
    degree D - a, and rank(F|Z) <= r rank(F|W). This is finite-dimensional linear algebra plus a
    Petridis-type minimality argument; state exactly what is proved.
S4. Lemma 3.4 (rank reduction): for Boolean-valued g_i of degree at most a there is Q = sum c_i g_i,
    c_i in {0,1}, with R(P(1 - Q^(p-1))) <= (1 - 1/(2r)) R(P), under h + (p+3) a <= D.
S5. Section 3.3: the parameters (3.2) t = ceil(4 log(4S+4)), a = ((p-1) t)^d, D >= 100 (p+1) a; the
    polynomial B_A attached to each formula A (negation, MOD gates through (sum - j)^(p-1), disjunctions
    through t rounds of Lemma 3.4, equation (3.3)); the degree bound ((p-1) t)^j at depth j; the count
    2 S (3/4)^t < 1 that gives one common nonzero vector xi in W; (3.4).
S6. Lemma 3.5 (preservation of lines) with Appendix A: induction over the lines of the refutation;
    every rule of S1 must be covered, including merging/unmerging, the empty tests, (2.1) and (2.2), and
    the degree accounting. Initial clauses use LocalEval.kill.
S7. Proposition 3.2 as a theorem about S1's refutations and 362's LocalEval:
      THEOREM. p prime, K a field of characteristic p, F a CNF of width at most 3 with a LocalEval
      through degree D on a nonzero finite-dimensional V with dim V <= 2 dim U; a refutation of F of
      depth at most d >= 1 and size S. Then D < 100 (p+1) ((p-1) ceil(4 log(4S+4)))^d.
    Then the constant-width variant needed for Tseitin with q > 3 or degree > 3 (350's 3.2': say what
    changes in (A.2) and in the bound), as a second theorem.
S8. The chain. In a copy of side-project362_workdir/lean/TseitinLocalEval.lean (verbatim above a marked
    line, as 361 and 362 did) and of its q = 2 companion: spectral hypotheses on at least
    (1 - deltaS) q^m labelings with deltaS + deltaF <= 1/2, graph connected with n >= 2, maximum degree
    at most 3 (or the constant-width theorem), p prime not dividing q: every refutation of the Tseitin
    formula of depth d and size S satisfies L < 100 (p+1) ((p-1) ceil(4 log(4S+4)))^d (with D = L, or
    the exact D the hypotheses q <= D <= L, deg <= D allow). This needs the total charge to make the
    formula unsatisfiable only for the statement to be interesting, not for its proof: say which.

Order and independence: S3 and S4 are pure linear algebra and can be done before S1. S1's sanity
theorems before S6. If a stage stalls, go on with the stages that do not depend on it and state the
final theorem with the stalled statement as an explicit hypothesis, named and quoted from the paper;
that is a partial result and must be labelled so.

## What counts
Smallest real progress: S3 and S4 (Lemmas 3.3 and 3.4) compiled, or S1 with both sanity theorems.
Full success: S7. Beyond: S8, which puts the whole chain from the spectral hypotheses to the size bound
in Lean, conditional only on the spectral statement.
A failure is worth as much as a success here, since the paper is unrefereed: a step of the proof of
Proposition 3.2 that does not go through as written. Report the exact statement, the page, what was
tried, and a counterexample if one exists; mark it "for a second reader" and draw no conclusion about
the paper's theorem from one failed step. A repair that proves a weaker bound is welcome and must state
the weaker bound.

## Checks about correctness
- The final theorem must quantify over ALL refutations in the system of S1; no restriction (for
  example on the use of fresh variables or on line order) may be added silently.
- Every constant in the bound (100, p + 1, p - 1, 4 log(4S + 4), the natural logarithm) must be the
  paper's, or the difference stated.
- "Width at most three": where exactly does the proof use it (Appendix A, (A.2))? Record it.
- No statement about Tseitin, random graphs or spectral hypotheses appears as proved beyond 360-362.

## Deliverables
lean/Prop32.lean (S1-S7, standalone, with 362's definitions copied verbatim and marked), the two chain
files for S8, logs, sha256 files; NOTES.md; DONE.md with exact statements, axioms, measured time, the
list of what is not done and of every choice made where the paper is ambiguous, and the sentence:
"conditional on unproved spectral hypotheses about most labelings; the proof system is our reading of
Section 2.2 of an unrefereed paper".
