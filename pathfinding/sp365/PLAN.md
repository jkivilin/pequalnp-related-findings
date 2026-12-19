# 365: plan (Fable, 2026-12-18 20:50). Discharge the two GUE hypotheses: towards an unconditional Lean theorem

Executor: Opus xhigh. No time or size cap: prove first, report the measured time (start and end from
date in PROGRESS.md and DONE.md). Lean, Mathlib only. No sorry, no native_decide, no axiom or opaque
declarations; #print axioms for every main theorem. Work in side-project365_workdir/lean/ only.
Compile from ~/sources/pequalnp/pequalnp-proofs/lean with
  fate run --mem 12G --name sp365 -- nice $HOME/.elan/bin/lake env lean FILE
(364's file needed 8.1 GB; keep the allocator's limit in mind and split files if needed).
Write NOTES.md, PROGRESS.md, DONE.md. Post nothing. Papers only: no repository may be opened, fetched
or searched for (Xiao's paper mentions its own Lean formalization: off limits); do not fetch new papers.
If a cited result is needed and cannot be proved, state it as a named hypothesis with the citation as
printed in Xiao's paper.

## Where this sits
Project 364 (side-project364_workdir, lean/GUEChain.lean, 14,367 lines; DONE.md, REVIEW.md and the
second reader's addendum there) proved in Lean:
  gb_chain_F2:  HypGap  and  HypHaar  and numeric conditions (GbNum, DelocNum, a failure budget <= 1/2)
                => every refutation of Tseitin mod q (q in {2,3}) on Xiao's graph G_b in the proof
                   system of his Section 2.2 has L < 100 (p+1) ((p-1) ceil(4 log(4S+4)))^d.
Two hypotheses about the Gaussian Hermitian matrix law gueLaw b remain:
  HypHaar: the coordinate moduli of the top eigenvector (topMod) are a.e. measurable and distributed as
           the moduli of a normalized standard complex Gaussian vector.
  HypGap:  with probability at least 1 - deltaG, lam1 - lam2 >= gap (GapEv, Mathlib's ordered
           eigenvalues).
The adversarial reader of 364 judged both true as formalized. This project proves them, as far as it
goes, and then states the theorem with no hypothesis left except numbers.
Paper: Xiao, arXiv 2612.22450 v1 (unrefereed), side-project349_workdir/papers/. Section 5.2 for (5.2),
(5.3); Appendix B (text file from about line 665) for "a direct proof with the slightly weaker gap
b^(-0.77)", Proposition B.1.
Start each file as a verbatim copy of the 364 file it extends (marked line, diff checked at start and
end), as 361-364 did.

## Part H: HypHaar
Statement to prove: HypHaar b hb exactly as defined in 364.
Available from 364 (read its stage F2 lemmas first): the law gueLaw is invariant under conjugation by a
fixed unitary (used there for the norm bound: gueLaw_apply, exists_unitary_col, vOf_conj, v_tail), the
top eigenvalue event machinery, measurability of the Gaussian side (normMod).
Suggested route, any correct route is fine:
 H1. Almost sure simplicity of the top eigenvalue under gueLaw (or of the whole spectrum): the
     discriminant is a nonzero polynomial in the entries and the law has a density (Xiao, Section 5.2).
     If the polynomial argument is long, a direct route: lam1 = lam2 is a null event because ... state
     and prove the version actually needed for H2-H4.
 H2. A.e. measurability of topMod. On the event of a simple top eigenvalue the moduli of the top unit
     eigenvector do not depend on the choice; exhibit a measurable function equal to topMod there (for
     example through the adjugate / spectral projector of lam1, or through a limit of power iterations),
     or prove measurability of the top eigenvalue and of the rank-one projector as functions of the
     matrix.
 H3. Invariance: for every fixed unitary U, the law of (moduli of U v) equals ... careful: moduli are
     not equivariant under U. Work with the rank-one projector P = v v^* (well defined, U-equivariant:
     P(U A U^*) = U P(A) U^*) or with v modulo phase; the law of P is invariant under conjugation.
 H4. Uniqueness: a probability measure on unit vectors modulo phase (or on rank-one projectors) that is
     invariant under all unitaries equals the law of alpha/|alpha| modulo phase for a standard complex
     Gaussian alpha. A route that needs only Fubini: for an invariant law mu and Haar measure on U(b),
     mu = int (U_* mu) dU = int (law of U x) d mu(x), and the law of U x for Haar U is the same for every
     unit x. Mathlib has Haar measure on compact groups; check that the unitary group has the needed
     instances (topological group, compact, measurable multiplication). If Haar on U(b) is not usable,
     an alternative: use the Gaussian itself as the averaging family (for independent Gaussian matrix
     G, its QR or just the vector G x / |G x|), which needs only product Gaussian measures.
 H5. Conclude HypHaar. Then gb_chain with HypHaar discharged.
Smallest real progress in H: H1 and H2 (the a.e. measurability clause), or H4 as a standalone theorem
about invariant laws on the sphere.

## Part G: HypGap by Appendix B
Proposition B.1 (paper): "For the normalized complex Hermitian Gaussian matrix of Section 5,
Pr{lam1 >= 1, ||A|| <= 4, lam1 - lam2 >= b^(-0.77)} = 1 - o(1)." 364 already proved the first two.
Read Appendix B completely first and write its structure into NOTES.md as a numbered list of claims
with the page and the dependencies, then formalize claim by claim. From the opening lines: a coupling
of the eigenvalues with those of a tridiagonal matrix (unitary tridiagonalization; Xiao cites
[8, Corollary 2.3] and sketches the construction: expose a column, rotate its tail, repeat), a
deterministic comparison (B.1), and a comparison of the inverse top gap with the sum of all inverse
gaps from the top eigenvalue, where leading terms cancel.
 G1. Tridiagonalization of the Gaussian Hermitian matrix: the law of the eigenvalues equals the law of
     the eigenvalues of the tridiagonal matrix with independent entries as the paper states them. 364
     has the first step of exactly this (splitL_preserving: the first row and column are independent of
     the minor; exists_unitary_col): iterate it.
 G2-Gk. The remaining claims of Appendix B as you have listed them.
 The result needed: HypGap b hb gap deltaG for an explicit gap(b) and deltaG(b) with explicit b0. The
 paper says "1 - o(1)"; a formal statement needs explicit bounds, so extract them from the proof and
 state what you get. If a claim cannot be proved, isolate it as a named hypothesis (quoted, with the
 paper's citation) that is strictly smaller than HypGap, and say why it stalled.
Smallest real progress in G: G1 (tridiagonal model with the eigenvalue law), or the deterministic parts
of Appendix B.

## Part N: numbers, and the final theorem
 N1. Check that the gap exponent of Part G (0.77 or what was proved) is compatible with 364's numeric
     conditions GbNum and DelocNum, and find an explicit infinite family of admissible parameters as
     functions of b (for b >= b0, L = L(b), etc.). Prove in Lean that the numeric conditions hold for
     that family: these are real inequalities with exp, log, sin and powers at large b; choose simple
     dominating bounds so that they are provable (crude is fine; say how crude).
 N2. Final theorem, with every hypothesis that remains written in its statement:
       for q in {2, 3}, p prime not dividing q, b >= b0, every charge, every refutation of Tseitin mod q
       on G_b of depth at most d >= 1 and size S:  L(b) < 100 (p+1) ((p-1) ceil(4 log(4S+4)))^d.
     Then the size form: S >= exp(c * L(b)^(1/d)) - 1 or the exact inversion you can prove.
     And non-emptiness: for a charge of total sum nonzero the formula is unsatisfiable (prove it for
     G_b), so the statement is about a formula that has refutations only if ... say what is known; do
     not claim existence of refutations unless proved.
 N3. The same statement with Xiao's reading of constants for comparison: his Theorem 1.1 has
     b < (48 (p-1) (floor(log2 S) + 2))^(100 d) for b >= 10^6000 (his Section 6). State how ours compares.

## What counts
Any of H5 (HypHaar proved), a strictly smaller hypothesis than HypGap, or N1 is real progress.
Full success: N2 with no hypothesis left: an unconditional Lean theorem, for explicit b >= b0, about
Tseitin mod q on G_b in the formalized proof system. That would be an independent formal verification
of Xiao's Theorem 1.1 for q in {2, 3} (in our reading of his proof system), made without his repository.
If a step of Appendix B does not go through as written: report the exact claim, the page, what was
tried, and a counterexample if one exists; mark it for a second reader; draw no conclusion about the
paper from one failed step.

## Checks about correctness
- Elaborated statements of 364's theorems and definitions (HypHaar, HypGap, GapEv, topMod, gueLaw)
  must be unchanged; the new theorems must prove those exact propositions, not variants. If a variant
  is easier, prove the variant AND the implication to the original.
- Every probability bound explicit; no "o(1)" hidden in a definition.
- The final theorem's hypotheses are numbers and nothing else, or the remaining named hypotheses are
  listed in its statement and in DONE.md.
- Nothing about sparse random graphs appears.

## Deliverables
lean/Haar.lean (Part H), lean/Gap.lean (Part G), lean/Final.lean (Part N; may be one file with the
364 copy above a marked line if memory allows, else split with the shared prefix copied), logs, sha256
files; NOTES.md with the claim list of Appendix B; DONE.md with exact statements, axioms, measured
time, what is not done, the remaining hypotheses by name, and the sentence "the proof system is our
reading of Section 2.2 of an unrefereed paper; fresh variables are free atoms".
