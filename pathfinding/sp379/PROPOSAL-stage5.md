# SP379 proposal for stage 5 (one page; second revision, after the stage 4 review)

2026-12-20 11:57:58 UTC, Fable. A fine-grained tightening BELOW the locality wall; not magnification, and no
claim of progress toward P != NP.

## Where the frontier stands [cited, STAGE4.md]
MCSP[(log n)^d] against probabilistic formulas (Chen-Jin-Williams STOC 2020):
 - proven: n^(2 - K/log log n)/(log n)^d (Thm 1.5);
 - thresholds: n^2 (log n)^omega(1) gives parity-P not in NC1 (Thm 1.4); n^(2+eps) gives also
   "NP has no n^k-size formulas for all k" (Thm 1.3(3));
 - the locality wall sits at the oracle upper bound n^2 O~((log n)^d), which is ABOVE the
   proven bound. Closing the factor n^(K/log log n) would bring the proven bound to within
   polylog factors of that wall from below; it would not touch the wall.

## Where the loss comes from: answered by the paper [cited]
Thm 3.2 (R 803-810): pseudorandom restrictions "samplable using O(log n) random bits" with
shrinkage E[L(F|rho)] <= (p^2 L(F) + p sqrt(L(F))) n^(C/log log n); the text before it:
"an optimal O(log n) seed length, albeit an n^o(1)-size loss". Per the review, the factor
comes from a constant per stage over r = O(log n / log log n) stages (R 510-512,
1066-1074, 1121-1133; I have not read those passages myself). Thm 1.5 is then Thm 3.2 +
Thm 5.2 (R 1520-1523): the hitting strings have Kt complexity O(log n) and "circuit size
polylog n".

## The attempt: an MCSP-only route with a longer seed
Idea (the reviewer's, unverified by anyone): the O(log n) seed is what MKtP needs
(Kt = O(log n)). For MCSP[(log n)^d] the hitting strings only need circuit size at most
(log n)^d. So a restriction family with a POLYLOG seed whose restricted inputs are
computed by circuits of size (log n)^d, and whose shrinkage loses only polylog(n), would
give n^2/polylog(n) for MCSP[(log n)^d] by the same Thm 5.2. Fewer stages with more
randomness per stage is the natural way to try.

## Precise obstruction to look for
(i) Whether Thm 3.2's stage structure allows trading seed length for stages: what forces
    r = O(log n/log log n), and what each stage costs in seed bits and in loss.
(ii) Whether the restricted strings stay locally computable: the i-th bit of the hitting
    string from the seed by a circuit of size (log n)^d (this, not Kt, is what Thm 5.2
    needs for MCSP; to be confirmed in its statement).
(iii) The union bound over the O(n) formulas of the distribution and the tail bounds
    behind "(Shrinkage)": expectation alone may not suffice.

## First measurable steps
1. Read Sections 3 and 5.2 (in hand): write Thm 3.2's construction as a table per stage
   (seed bits, restriction probability, loss factor) and Thm 5.2's exact hypothesis on
   the hitting set. Output: the table and the hypothesis, with line numbers.
2. Decide (i) and (ii) on paper for a seed of (log n)^a bits. Output: "polylog loss
   possible with the paper's own tools / needs a named better tool / blocked at step X".
3. Only if possible: the statement and a proof by hand; then Lean statements in the
   stage-2 pattern (asymptotic membership, checked at small n).
Literature note from the review, not exhaustive (ECCC was down): no n^2/polylog bound for
MCSP[polylog] against probabilistic formulas was found after 2020.
