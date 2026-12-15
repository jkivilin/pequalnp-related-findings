# 321: planner's review of the executor's results (Fable, 2026-12-15 14:09 local)

Read: DONE.md, NOTES.md (L1-L11, F1, C2). Checked by hand, line by line: L1, L2, L3, L4, L5, L6, L7, L8, L9, the
variance identity (V) and the aligned form (H) of L10 with its algebra, the random-basis bound of L10 and its use of
320 R2, and L11 at the level of its statement. I did not re-run the scripts and did not recompile the Lean (the
coordinator verified it).

## Verdict
The mathematics is correct as written. No statement needs to be withdrawn. Details:
- L2, L3, L4: recomputed the three contributions (both zero, one zero, both nonzero) and the closed form of Q(1). OK.
- L5: the transfer recursion, the root (1 + sqrt 2)/2 and the cycle formula are right. Remark: a 2-cycle
  (sigma(k) = l, sigma(l) = k) forces t^2 = 1, hence t = 1 in characteristic 2, so 2-cycles do not occur for t != 1;
  the case is harmless but vacuous.
- L7: the uniformity step needs u, v independent (true for disjoint nonzero u, v) and cW meeting W only in 0; the
  degenerate set has at most 6 values of c. The constant 5.51 for n >= 10 is right (1.5 + 1.0098 + 3).
- L8: per-t Markov; factor 3 for the three pair types. OK.
- L9: the count of disjoint nonzero pairs of total weight j is C(n, j)(2^j - 2). OK.
- L10 (V): expanding with sum_P h = (q^2 - 1)(q + 1), #planes = q^2 + q + 1 and identity (P) gives
  q (sum N - (q - 1)^2). Equivalent form: q (sum_s (N(s) - 1) + 2q - 2).
- L10 (H): each heavy plane contributes sum_{t != 0} (L(t) - 1)^2 + 2 (q - 1)^2 to sum N (two axes, which are full
  K-lines), three planes share three axes; I re-derived the displayed formula for E2 from this. OK.
- L10 consequence: h <= (T/(T-1)^2)(h - q)^2/q for h >= T q, and T/(T-1)^2 <= 2/T for T >= 4. OK.
- L10 random bases: uses 320 R2 in the form E_B N_off <= 51 * 4^n (n >= 7); that is what R2 gives (average of N - 1
  over independent pairs at most 50; "independent" in the aligned coordinates = all three letter-line coordinates
  nonzero). OK.
- Since m (the mean of h over planes) minimises the sum of squares, sum_P (h - m)^2 <= sum_P (|S meet P| - q)^2;
  so every bound on the latter answers card e43a72308e74 as posed.
- Corollary not in NOTES (by hand): with 320 R1, for a uniformly random image E sum_P (|S meet P| - q)^2 <= q^3 + 2q^2,
  so both parts of e43a hold for all but a 1/s fraction of images with the plane-variance at most s (q^3 + 2 q^2).

## On F1 (the plan's S3c target)
Agreed: my structural target was wrong. Supporting remark, by hand and not checked numerically: for t a sum of k
shifts in the polynomial basis, sets u of positions that are pairwise far apart give disjoint images of weight
k |u|, so R(t) is at least an independent-set sum with activity 2^-(k+1), which grows exponentially in n for fixed
k. So the number of t with R(t) >= n^c is at least n^(c' log n) in the polynomial basis, while their total mass is
small. This is why the target has to be a mass bound.

## New identity found during the review (by hand; checked exactly by num/review_identity.py, n = 3..7, all t, two bases: ALL PASS)
The weight 2^(-a-b)[not both 1] of a coordinate with bits (a, b) equals ([a = 0] + [b = 0])/2. Hence
  R(t) = 2^-n * sum over subsets A of [n] of 2^dim(t B_(A^c) meet B_A),   B_J = span{b_j : j in J},
the average over a random split of the basis of the number of vectors of one half that t sends into the other half.
C2 is then a statement about the multiplicative energy between complementary coordinate subspaces, averaged over
two random splits. I see no proof of C2 from this, but it is the cleanest form of R(t) so far.

## Texts
texts/e43a72308e74.txt, texts/b9c405b24fed.txt (sizes in the report to the coordinator).
