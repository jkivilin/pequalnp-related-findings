# 364: plan (Fable, 2026-12-18 19:07). Replace the open spectral premise by statements about the GUE:
# Xiao's own graph G_b in our Lean chain

Executor: Opus xhigh. No time or size cap: prove first, report the measured time (start and end from
date in PROGRESS.md and DONE.md). Lean, Mathlib only. No sorry, no native_decide, no axiom or opaque
declarations; #print axioms for every main theorem. Work in side-project364_workdir/lean/ only.
Compile from ~/sources/pequalnp/pequalnp-proofs/lean with
  fate run --mem 10G --name sp364 -- nice $HOME/.elan/bin/lake env lean FILE
Write NOTES.md (definitions next to the quoted paper text with page), PROGRESS.md, DONE.md. Post nothing.
Papers only: no repository of any kind may be opened, fetched or searched for (Xiao's paper mentions its
own Lean formalization: off limits). Do not fetch new papers; if a cited result is needed, state it as a
named hypothesis with its citation as printed in Xiao's paper.

## The idea
Our chain (projects 360-363, archived in the workdirs side-project360..363_workdir) proves in Lean:
  [spectral hypotheses for at least half of all labelings of a connected graph G]
  => every refutation of Tseitin mod q on G in Xiao's proof system is large.
The premise is an OPEN statement about random signings of sparse graphs. Xiao's paper (arXiv 2612.22450
v1, unrefereed; side-project349_workdir/papers/) avoids exactly this: on his graph G_b (b paths of
length b joined by cross edges, degree 3, Section 2.1) a labeling c is first integrated along the paths
(Section 5.1), which leaves a b x b array h(c); the Hermitian matrix is A(h)_ij = Z_ij zeta^(h_ij) with
ONE fixed Gaussian matrix Z. "For fixed h this is a normalized Gaussian unitary ensemble (GUE) matrix",
so the spectral facts needed are facts about the GUE, which is established mathematics:
  (5.2)  1 <= lam1, ||A|| <= 4, lam1 - lam2 >= b^(-3/4)   with probability 1 - o(1)
         [Xiao cites Ramirez-Rider-Virag, Theorem 1.1 and Proposition 3.5; his Appendix B gives a direct
         proof of the gap b^(-0.77)];
  (5.3)  sup-norm and small-coordinate bounds for the top eigenvector, from unitary invariance.
Goal: put Xiao's graph into our chain, so that the final Lean theorem is
  [one explicit statement about the GUE measure] => the size lower bound for Tseitin mod q on G_b,
and then prove as much of that GUE statement as possible. This would replace an open conjecture by a
statement that random matrix theory is believed to settle, and would be an independent formal check of
the non-spectral part of Xiao's Theorem 1.1.

## Read first
- The paper: Section 2.1 (the graph G_b, orientation, charge), Section 4.1, Section 5 in full (5.1 path
  integration and (5.1); 5.2; 5.3 Lemma 5.1; 5.4; Lemma 5.2; the proof of Lemma 4.1), Appendix B.
  In the text file Section 5.1 starts near line 432; use the PDF for formulas and Figure 1.
- side-project360_workdir/DONE.md, side-project361_workdir/DONE.md, side-project362_workdir/DONE.md,
  side-project363_workdir/DONE.md, and the hub-facing caveats in their REVIEW.md files.
- The Lean sources: side-project363_workdir/lean/ChainTseitin.lean is the full chain for q >= 3 (it
  contains 360-362 verbatim). Key matrix-level statements that do NOT mention a graph and can be reused
  as they are: SP360C.lemma0, lemma0_count, theoremB_core, phase_step, aligned_close, the probability
  lemmas (count_tail, complex_tail_exact, small_ball_exact, arc_bound_q), EU_union. Key graph-level
  statements that must be generalized: phaseAdj and everything built on it (the decoder, GoodEvent,
  good_of_events, prob_bound, theoremB_exact), 361's edge labelings, 362's lemma42 (already for any
  graph), 363's prop32 (already for any CNF).

## Stages
A. Weighted matrices. Generalize the q >= 3 decoder theory from phaseAdj G q c (entries zeta^(c_ij) on
   the edges of G) to a fixed Hermitian weight matrix Z on a finite index set of "centres":
     wAdj Z h i j = Z i j * zeta^(h i j)   for an antisymmetric array h with values in Z/q
   (diagonal Z i i unchanged). Everything that used "A(c + a) and A(c) differ only on I x I", gauge
   covariance under h_ij -> h_ij + r_i - r_j, Hermitian symmetry, and the bound of the quadratic form
   from below now takes its inputs from hypotheses on Z (in particular the lower bound of the form
   comes from ||A|| <= Delta as a hypothesis, not from a degree bound). Deliver the analogue of
   theoremB_exact for wAdj: for an array h with the spectral hypotheses on wAdj Z h,
   P*(h is not L-good for the decoder) <= the same bound, where "L-good" is the matrix-level notion:
   every change of h confined to the rows and columns of at most L centres moves the rounded centre
   labels, up to a constant, on at most a stated number of centres. NOTE the difference from the
   graph case: a perturbation is "rows and columns of at most L centres" (Xiao's Lemma 5.1 and 5.2),
   not "at most L entries"; the union bound runs over such perturbations: count them and state the
   resulting Lambda exactly (Xiao: "at most (1 + q m)^L perturbations" of c, not of h: decide which
   family the union bound needs and say so).
B. The graph G_b and path integration (Section 2.1, 5.1). Define G_b, its orientation, the path
   potentials t(c) and the array h(c) of (5.1). Prove: (i) c -> c + B^T g changes h by r_i - r_j with r
   the values of g at the first vertices of the paths; (ii) changing at most L entries of c changes h
   only in rows and columns of at most L centres, and changes t on at most L paths; (iii) the map from
   labelings c to arrays h pushes the uniform measure on labelings to the uniform measure on
   antisymmetric arrays (or: every h has the same number of preimages).
C. The decoder on G_b and Xiao's (4.1), (4.2): s(c) = t(c) + (rounded centre labels of h(c)), as in
   the proof of Lemma 4.1. Prove XEquiv for it and: if h(c) is L-good at the matrix level with at most
   b/40 (or the right constant) exceptional centres, then c is XGood with threshold n/20, n = b^2.
   Get the constants from the paper's proof of Lemma 4.1 and state them.
D. Averaging over Z. For each fixed h, wAdj Z h has the same law as Z when Z has independent
   rotation-invariant entries (prove the measure-preservation for the product Gaussian measure). State
   ONE hypothesis about the GUE:
     HypGUE b L deltaS: the probability, over the Gaussian Hermitian matrix Z normalized as in the
     paper, that Z fails the pointwise spectral hypotheses of stage A (existence of v, lam1, lam2 and
     parameters with the inequalities) is at most deltaS.
   Write it with the measure defined explicitly (independent N(0, 1/(2b)) real and imaginary parts
   above the diagonal, N(0, 1/b) on the diagonal). Then: under HypGUE with deltaS + deltaF <= 1/2 there
   exist Z and (alpha, theta) such that at least half of all labelings of G_b are XGood for the decoder
   (two averaging steps; the bad sets need not be measurable: use covers as 361 did).
E. The chain. With 362's lemma42 and 363's prop32 (G_b has maximum degree 3; q in {2, 3} for width 3,
   or the constant-width form): under HypGUE, every refutation of Tseitin mod q on G_b of depth d and
   size S satisfies L < 100 (p+1) ((p-1) ceil(4 log(4S+4)))^d. State the admissible L in terms of b
   that the parameter inequalities allow (Xiao: L = floor(b^(1/100)), b >= 10^6000; ours may differ:
   compute what our inequalities give and say for which b the statement is non-empty, by hand in NOTES,
   labelled).
F. Discharging HypGUE, as far as it goes, each part a separate theorem:
   F1. (5.3) from unitary invariance: for the Gaussian measure, the top eigenvector's coordinate moduli
       are distributed as normalized independent complex Gaussians. If "the top eigenvector of a GUE
       matrix is Haar distributed" is long in Lean, state it as hypothesis HypHaar and prove (5.3) from
       it; the sup-norm and small-coordinate counts from independent exponentials are elementary.
   F2. ||A|| <= 4 and lam1 >= 1 with high probability: attempt, or hypothesis HypNorm.
   F3. The gap lam1 - lam2 >= b^(-3/4): this is the hard one. State it as hypothesis HypGap with Xiao's
       citation (Ramirez-Rider-Virag Theorem 1.1 and Proposition 3.5, as he cites them). Then read
       Appendix B ("a direct proof with the slightly weaker gap b^(-0.77)") and report what it would
       take to formalize; attempt it only after A-E are done.
   The final theorem must list exactly which of HypHaar, HypNorm, HypGap remain.
G. The same for q = 2 (real symmetric case, GOE or the real part): only if Xiao's construction covers
   q = 2 with the same complex matrix (it does: zeta = -1); then nothing new is needed. Say so.

## What counts
Smallest real progress: stage A (the weighted matrix-level Theorem B) or stage B (path integration with
its three properties). Main result: stage E, a Lean theorem "HypGUE => lower bound on G_b". Beyond:
any part of F proved.
Report as findings: any place where Xiao's Section 5 needs more than our stage-A theorem gives (for
example the perturbation family), any constant that makes the statement empty for all b, and whether
his L = b^(1/100) and b >= 10^6000 are consistent with what our inequalities need.
A stage that stalls becomes a named hypothesis of the final theorem, quoted from the paper and labelled.

## Checks about correctness
- HypGUE must be a statement about one explicitly defined probability measure and one explicitly
  defined event; it must not mention labelings, graphs or decoders.
- Non-vacuity cannot be shown by a small example (362: nothing below 20 vertices is good). Say what b
  would be needed and that non-vacuity rests on HypGUE.
- Nothing about sparse random graphs appears. The earlier conditional theorems stay as they are.
- The final theorem quantifies over all refutations in 363's Refutation, with its documented readings
  (fresh variables are free atoms; rules as printed in Section 2.2).

## Deliverables
lean/Weighted.lean (A), lean/Gb.lean (B, C), lean/GUEChain.lean (D, E, F; may copy 363's
ChainTseitin.lean verbatim above a marked line, as before), logs, sha256 files; NOTES.md; DONE.md with
exact statements, axioms, measured time, the remaining hypotheses by name, and the sentence
"conditional on the stated GUE hypotheses; the proof system is our reading of Section 2.2 of an
unrefereed paper".
