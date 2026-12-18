# 364: Fable review as planner (2026-12-18 18:40Z)

Read by me in lean/GUEChain.lean: gbAdj, Gb, lexOrient, pe, tPot, hQ, hOf, gueMeasure, gueMat, gueLaw,
SpecEv, GbNum, HypGUE, NormEv, GapEv, topVec, topMod, normMod, HypNorm, HypGap, HypHaar, and the
statements of gb_chain and gb_chain_F2. Compared with the paper's Section 2.1 and Sections 5.1-5.2
(side-project349_workdir/papers/arxiv_2612.22450.txt). Checked: the sha256 file matches GUEChain.lean;
logs/GUEChain.log has 185 axiom lines, no sorryAx, and ends with the timing line; no sorry,
native_decide, axiom or opaque declarations by grep. The coordinator recompiled the file.
NOT read: any proof; NOTES.md and DONE.md; the weighted decoder theory of stage A, stage C, stage D,
and the proofs of the norm bound and of delocalization; the numbers in finding 4.
An adversarial reader is checking whether HypGap and HypHaar are true as formalized; this review does
not replace that.

## G_b and path integration against the paper: faithful
- Paper (2.1): "Replace center i by a path (i,1) -> (i,2) -> ... -> (i,b). For i < j add the cross edge
  (i,j) -> (j,i)." Lean: vertices Fin b x Fin b; adjacent iff same first coordinate and consecutive
  second coordinates, or first coordinates differ and the pair is (i,j), (j,i). Same graph; the
  vertices (i,i) have no cross edge in both. lexOrient gives the paper's orientation: path edges
  forward, cross edges from (i,j) to (j,i) for i < j.
- Paper (5.1): "Integrate c along the path of each center, setting its first vertex potential to zero
  ... On path edges it satisfies B^T t = c", with (B^T g)_e = g_tail - g_head. Lean tPot: t at the
  first vertex is 0 and t_{k+1} = t_k - c on the path edge: the same.
- Paper: "h_ij(c) = c_{(i,j)->(j,i)} - t(c)_{i,j} + t(c)_{j,i}" for i < j. Lean hQ is this formula on
  the antisymmetric extension of c, 0 on the diagonal; for i < j it is the paper's value.
The three properties of stage B (gauge behaviour, locality, equal fibres) are reported proved
(hOf_cob, hOf_pert, hOf_surj and hOf_fibres); I read only their names.

## The matrix law and HypGUE against (5.2)-(5.3): faithful in form, parametrized
- Paper: Z Hermitian with entries above the diagonal "(X + iY)/sqrt(2b)" and diagonal entries
  "X/sqrt(b)". Lean gueMeasure: independent N(0, 1/b) on the diagonal and N(0, 1/(2b)) for the real
  and imaginary parts above it; gueLaw is its image on matrices. The same law.
- SpecEv(b, L, gap, mu, eps0, K) for one matrix: a unit eigenvector with eigenvalue lam1 in [1, 4],
  the form at least -4 |x|^2, the form at most lam1 along v and lam2 on its complement with
  lam1 - lam2 >= gap, every 4L coordinates of v of total mass at most mu, at most K coordinates with
  |v_i|^2 b < eps0^2. This is (5.2) plus (5.3) with thresholds left as parameters; the sup-norm bound
  of (5.3) enters as the mass of 4L coordinates, which is what our theorems use.
- HypGUE: gueLaw of the complement of SpecEv is at most deltaS. One measure, one event, no graph,
  labeling or decoder. This is what the plan asked for.

## gb_chain and gb_chain_F2
gb_chain: q in {2, 3}, b >= 2, HypGUE, the numeric conditions GbNum, deltaS + deltaF <= 1/2, p prime
not dividing q, any charge; every refutation (363's Refutation) of Tseitin mod q on G_b with Xiao's
orientation, of depth at most d >= 1, satisfies L < 100 (p+1) ((p-1) ceil(4 log(4 size + 4)))^d.
gb_chain_F2: the same with HypGUE replaced by HypGap (the gap event, through Mathlib's ordered
eigenvalues), HypHaar (the coordinate moduli of Mathlib's top eigenvector are a.e. measurable and
distributed as those of a normalized complex Gaussian vector) and numeric conditions; the norm bound
and lam1 >= 1 are reported proved (hypNorm_holds).
Both are what stage E and F of the plan asked for. The open spectral statement about sparse random
graphs is gone from this theorem; what remains are two statements about the GUE.

## What must be said with it
1. HypGap and HypHaar are hypotheses. They are believed consequences of known random matrix theory
   (Xiao cites Ramirez-Rider-Virag for the gap; unitary invariance for the eigenvector), but nothing
   here proves them, and whether they are true exactly as formalized (the choice of eigenvector made by
   Mathlib, the a.e. measurability clause, the eigenvalue ordering) is the adversarial reader's
   question, not settled by this review.
2. The numeric conditions have no solution for b <= 10^60, and the conclusion is non-trivial only from
   about b = 10^80 (executor's finding 4, floating point, not checked by me). The theorem is about
   astronomically large instances, as Xiao's own is (b >= 10^6000 in his statement).
3. For a charge of total zero the formula is satisfiable and the statement is empty.
4. The proof system is our formalization of the rules printed in Section 2.2 of an unrefereed paper;
   fresh variables are free atoms.
5. This is a formal check of the non-spectral part of Xiao's Theorem 1.1 for q in {2, 3}, made without
   his repository. It is not a proof of his theorem: the gap statement is assumed.

## Against the plan
Stages A-E done; F partly (norm bound proved; delocalization proved from HypHaar; the gap and the Haar
statement remain; Appendix B not attempted). The three risks I named: (1) the perturbation family did
need a new version of Lemma 0 and of the core (the *_rc theorems), reported as finding 1; (2) the
constants make the statement empty below about b = 10^70, reported as finding 4; (3) the gap stays a
hypothesis. All three were reported as findings, as asked.

## Verdict
Confirmed as planner: the graph, the path integration, the matrix law and the spectral event match the
paper's text on the points I read, and gb_chain states what was planned. Open until the adversarial
review reports: the truth of HypGap and HypHaar as formalized, and the joint satisfiability of the
numeric conditions.

## Adversarial second reader (Claude Opus 5.5, xhigh): vacuity

Verdict: not vacuous. HypHaar is true as formalized (topMod is the modulus vector of the top unit eigenvector, determined up to phase when lambda1 is simple, which fails only on a null set; the law is unitarily invariant, and both sides see only moduli). HypGap is true as formalized (kTop, kSnd are the largest two eigenvalues; gap b^{-3/4} against the b^{-2/3} edge scale, failure far below 0.2), but no explicit finite-b bound is proved. Numeric conditions hold jointly at explicit parameter sets (scripts/check.py, scripts/explicit.py), e.g. b = 1e100, q = 3, L = 1e6.

Correction to finding 4 (DONE.md, NOTES.md): every refutation has size S >= b^2 (soundness plus one initial line per vertex), and q = 2 forces p >= 3, so the conclusion is automatic below L = 100(p+1)((p-1) ceil(4 ln(4b^2+4)))^d. The theorem first says something at depth 1 from about b = 1e94 (q = 3) or 1e98 (q = 2), and at depth 2 from about 1e126 (q = 3) or 1e130 (q = 2); not from 1e80 as first stated.

## Coordinator check

Recompiled before and after watermarking: exit 0, 185 axiom prints, all within the standard three (Gb_connected uses only propext and Quot.sound); no sorry, native_decide, axiom or opaque.
