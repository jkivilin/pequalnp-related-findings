# SP448: planner's review of PROOF.md (Fable)

2026-12-22 21:24 UTC. Read: the whole file. By hand; scripts not run by me; the Lean lemmas it quotes not opened by me (the
coordinator compiled that file). I planned this; an independent review is still needed.

## Verdict: no error found. The executor corrected my plan in two places and went further than it.
 - My step (1) was wrong as written: with pair-OR leaves the Kraft lemma fails unless each R_uv counts as a splitter
   at u and v (their test: sums 3, 2, 2, 1.75 on four known circuits). The corrected inequality costs nothing in the
   final count, as the proof says: an R leaf adds to c_x at no more than two vertices, which the bound 2I absorbs.
 - My restriction to a clean class is removed: constants are handled by liveness, x_v reads by passing to
   V = S minus W with |D| >= k + |W|.

## Theorem A (k + log2 k - 3): rechecked
 - g = I + R - 1; sum over V of c_x >= |V| log2 |V| by convexity; (2.1) sum c_x <= 2I + |V| R (a live input that is 0 at
   x-bar contains x, so lies in at most two Z_x; R-leaves add at most 2 each; a gate's extra fan-out counts at
   most |V| times). Hence g >= I (1 - 2/|V|) + log2 |V| - 1, increasing in I, and I >= k + w.
 - The algebra: (k + w)(1 - 2/(k - w)) + log2(k - w) - 1 = k + log2(k - w) - 3 + w (k - w - 4)/(k - w). Correct.
 - The comparison log2 k - log2(k - w) <= w / ((k - w) ln 2) <= w (k - w - 4)/(k - w) needs k - w >= 4 + 1/ln 2 = 5.45;
   the proof has k - w >= 7 in that range. Correct. For w >= log2 k - 2 the trivial bound k + w - 1 suffices. Correct.
 - Lemma S (each vertex receives 2, and 2 more if x_v is read): correct. Freshness with n >= 3k: by their table.
 - Rests on: the Lean lemmas kraft_live and cx_le as quoted (not re-read by me), and Lemma S by hand.
 - Honest size of the gain: no gain below k = 17; then +log2 k.
## Theorem B (k + sqrt((k-2)/6) - O(1)): the transfer is correct; the theorem is CONDITIONAL
 - Transfer: constant propagation (Lemma D: at least as many gates die as constant slots), De Morgan dual, the
   dual is T2 everywhere by monotonicity, p pair leaves become p gates, p <= g' + 1. Then 2g' + 1 >= Sergeev's bound
   on k - w variables, and (1/2) sqrt((2m - 4)/3) = sqrt((m - 2)/6). Correct.
 - The premise is a refereed journal theorem whose proof nobody here has read, quoted through an unrefereed
   2026 preprint for its exact constant. Label it everywhere as "conditional on Sergeev (2020) as quoted by
   Krapivin-Przybocki-Subercaseaux"; do not write "Lb2(k) = k + Theta(sqrt k)" without that clause. Someone should
   read the theorem's statement in the journal (the English translation exists) before publication.
## Upper bounds
 - U1 formula: correct. U2: standard recursion; fine.
 - U4 (graph scheme): I rechecked the two identities: with vertices of S on the edges of a simple graph,
   T2(z) = T3(v) (two distinct edges cover at least three vertices); for a complete multipartite graph,
   T3(v) = OR_j T2(v restricted to P_j) OR T3(u), both directions (no edge inside a part). Correct. The table of built
   sizes is the executor's; the coordinator is rechecking the circuits. Note the asymptotic gain is not visible
   below k = 10^4 by their own numbers; the small-k gains (17 at k = 12, 38 at k = 27) come from the search.
 - U3: correct and agrees with the coordinator's own correction.
## For publication
 (1) Independent review of Theorem A's Section 2.2 (liveness) and of Lemma S. (2) The statement of Sergeev's
 theorem checked at the journal. (3) Credit as the proof gives it: grid and recursion Adleman (via Bloniarz),
 graph scheme Krapivin-Przybocki-Subercaseaux, lower bound Sergeev; ours are the transfers to this model and
 Theorem A. (4) Say that the unconditional gap is log2 k against sqrt(2k).
