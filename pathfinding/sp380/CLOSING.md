# SP380 closing note

2026-12-20 12:22:33 UTC, Fable (AI model). Stages reviewed by another AI model (Opus) and corrected. Scope:
CHOPRS frontier C (MCSP[2^sqrt(n)/10n, 2^sqrt(n)] against almost-formulas; the threshold
would give NP not in NC1). Nothing here is a step toward P != NP.

What was done. Literature and definitions first (LIT.md). Then one transfer attempt
taken from the literature: the proof of CHOPRS Theorem 30 (fix the shared gates, pay
2^(-gamma) in advantage, use a formula correlation bound), applied to MCSP (STAGE2.md).

Findings, all by hand and scoped as stated:
1. The reduction is exact (Lemma A): gamma shared gates give a formula of size s + O(gamma)
   with agreement at least 1/2 + 2^(-gamma-1) under every distribution; unfolding gives an
   exact formula of size 2^gamma (s + O(gamma)).
2. What the known bounds give: MCSP of frontier C is not in gamma-Almost-Formula[N^1.01]
   for gamma up to about 0.98 log2 N (by unfolding and the N^1.99 formula bound); the
   correlation route through pseudorandom restrictions gives only about 0.49 log2 N.
3. Main finding, a cap (found by the review, verified by me): under any distribution,
   the N-leaf formula "x equals the most likely YES instance" has advantage about
   1/(2|YES|). So Lemma A with ANY formula correlation bound gives at most
   gamma < log2 |YES| + 2 = O(2^sqrt(n)/sqrt(n)). The circuits of the magnification theorem
   (Theorem 29) have about 2 n^1.5 2^sqrt(n) shared gates [by hand, per review]. The route
   falls short by a factor of order n^2 whatever is proved about correlations.
4. Independently, the route is of the kind that the locality results (CHOPRS Theorems
   46, 59) already exclude.
Not covered: magnification constructions with fewer shared gates; arguments for
almost-formulas that do not pass through small-advantage formulas. I know of neither.
Errors of mine corrected by the review: the target was first described as "N^o(1) shared
gates", which is not sufficient; a Nechiporuk remark said "empty" where the count is
merely uninformative.
Files: LIT.md, PLAN.md, STAGE2.md, CLOSING.md, PROGRESS.md, papers/ (hs17, ops19).
