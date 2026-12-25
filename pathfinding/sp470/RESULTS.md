# SP470 results, written as they come

2026-12-24 04:02 UTC, Fable (AI model). Reviewed section by section by independent AI reviews (status and corrections noted in each section; DONE.md has the summary). [computed] unless marked. Model: formulas over AND / OR of fan-in 2; M = least depth with variable leaves (monotone), D = least depth with negated variables
allowed as leaves. Everything about D below is inherited from sp466 (exactly 26 classes of monotone 6-input functions have D = 4 < M = 5; all other monotone functions of at most 6 inputs have D = M).

## S1: is M = D for every slice function?  True for at most 5 inputs; FALSE at 6 inputs.
 Two of sp466's 26 classes are 3-slice functions of 6 inputs (0 below weight 3, 1 above, mixed on weight 3); they are dual to each other, 360 functions each:
  feeaeae8fc88c000: true on 9 of the 20 three-sets: 234 125 245 345 126 136 236 146 156.
     depth 4 with one negation: (((x6 x1) | (x5 x4)) & ((x4 ~x5) | (x3 | x2))) | (((x5 x1) & (x6 | x2)) | ((x6 | x4) & (x3 x2)))
  feeaece8eee0e000: true on 11 of the 20 three-sets (the complement pattern of the first, up to renaming).
     depth 4 with one negation: (((x5 x3) & (x6 | ~x4)) | ((x6 | x4) & (x2 | x1))) & (((x6 x2) | (x5 | x3)) & ((x3 x2) | (x4 | x1)))
 So on a slice function a single negated input can save one level of depth already at 6 inputs. (Certification as in sp466: the formulas are re-evaluated there; M >= 5 and D >= 4 by closure.)
## S2: all slice functions of 6 inputs (tools/slice6.c, out/slice6.out; control: the level sizes 8, 38, 498, 38212, 5649790 equal those of sp466's independent checker)
 Number of k-slice functions by monotone depth 0..5:
   k = 0 or 6:        2 functions: 1 0 0 1 0 0          (a constant, and the OR or AND of all six inputs)
   k = 1 or 5:       64 functions: 0 0 0 22 42 0
   k = 2 or 4:   32,768 functions: 0 0 0 0 27,464 5,304
   k = 3:     1,048,576 functions: 0 0 0 0 304,530 744,046
 D = M for all of them except the 720 functions of the two classes of S1 (D = 4, M = 5). So at 6 inputs: 744,046 of the 3-slice functions have monotone depth 5, and for 743,326 of those
 negations do not help; for 720 they save one level. No slice function at k other than 3 is helped.
## S3, first part: the triangle function on the 6 edges of K4 (same program)
 TRI4 (some triangle is present): monotone depth 4, and D = 4 (not among the 26 classes).
 Its slices: k = 0: depth 3; k = 1: 4; k = 2: 5; k = 3: 5; k = 4: 4; k = 5: 4; k = 6: 3. None is among the 26 classes, so D = M for every slice.
 Reading [by hand]: only k = 3 and 4 are genuine slices (for the other k every graph with k edges has the same answer, so the slice is a threshold function; k = 2 is "at least 3 of 6",
 depth 5). The genuine k = 3 slice is deeper than the function (5 against 4), and as deep as the threshold "at least 4 of 6" it contains above the slice; the k = 4 slice has depth 4.
 One reading, not proved: at this size the cost of a slice is the cost of the threshold it contains, not of the clique part; if so, the question "does the slice of a clique function keep the
 clique's hardness" cannot be seen at 6 inputs.

## S2b: monotone formula SIZE of the slice functions of 6 inputs (2026-12-24 04:05 UTC) (tools/slice_sizes.py on the table of monotone sizes from sp465; out/slice_sizes.out)
 k = 1 or 5 (64 functions): sizes 5: 6, 6: 16, 8: 20, 10: 15, 13: 6, 16: 1.
 k = 2 or 4 (32,768): sizes 10: 1,075, 11: 3,810, 12: 9,583, 13: 9,240, 14: 4,775, 15: 2,562, 16: 1,551, 17: 36, 18: 136.
 k = 3 (1,048,576): sizes 11: 20, 12: 7,770, 13: 77,880, 14: 276,676, 15: 400,662, 16: 230,030, 17: 50,780, 18: 4,712, 19: 46.
 Two facts read off: (i) the 46 monotone functions of 6 inputs with the largest monotone formula size, 19, are ALL 3-slice functions (sp465 found 46 functions of size 19 in total);
 (ii) only 2 x 57 + 2 x 1,075 = 2,264 slice functions have monotone size at most 10, the range in which sp465 proves "size with negations = monotone size"; for every 3-slice function the question
 whether negations reduce formula size is open here (monotone size 11 or more, beyond the reach of our closure for sizes with negations).

## S5: the depth form of the pseudo-complement transfer [by hand; CORRECTED 2026-12-25 01:04 UTC after an independent AI review: my first version had an extra "+ 2" and extra thresholds]
 Claim: for a k-slice function g of n inputs, M(g) <= D(g) + t, where t is the monotone depth of the threshold function "at least k of n - 1 inputs".
 Proof. Take a formula phi of depth D(g) with negations at the leaves; as a function of its leaves it is monotone. Replace each leaf "not x_i" by a monotone formula of depth t for
 T_i = "at least k of the inputs other than x_i", giving a monotone formula psi of depth at most D(g) + t. On an input of weight exactly k, T_i = 1 exactly when x_i = 0, so psi = g there.
 On an input of weight less than k every T_i is 0, which is at most "not x_i", so psi <= g = 0. On an input of weight more than k every T_i is 1 (at least k ones remain without x_i), which is
 at least "not x_i", so psi >= g = 1. Hence psi = g everywhere; no correction is needed.
 This is Wegener's Theorem 13.1 applied to formulas; Wegener (Section 8.3) states the depth and formula transfer in words. It is not a new statement.
 Small-case comparison: at n = 6, k = 3 the bound gives M <= 4 + 5 = 9 (the threshold "at least 3 of 5" is majority of five, depth 5), while the true values are M = 5, D = 4 for the two gap
 classes; the bound from the number of negated inputs (depth + 1 for one negation, sp466) is the tight one there.
## S4: where the two classical arguments for Clique need inputs of different weights (2026-12-24 04:12 UTC) [by hand; statements read by me in the saved texts where marked; reviewed, step 1 of (a) corrected]
 Setting. The target is the central slice g of the (n/2)-clique function: g(G) = 1 if G has more than N/2 edges, 0 if fewer, and "G has a clique on n/2 vertices" if exactly N/2.
 Every input that decides anything about g by itself has weight N/2: positive tests must be graphs with exactly N/2 edges containing the clique, negative tests graphs with exactly N/2 edges
 without it. (Heavier graphs are 1-inputs for the trivial reason, lighter ones 0-inputs.)
 (a) Razborov 1985 / Alon-Boppana 1987. Positive tests: bare cliques, with no other edge. Negative tests: complete (s - 1)-partite graphs, one per colouring [read: Alon-Boppana Section 3].
   Three steps use this choice:
   1. The lattice. Approximators are ORs of clique indicators of small vertex sets, and an AND of two indicators on X and Y is replaced by the indicator of X union Y. This is exact on every
      graph whose edges form one clique. [CORRECTED 2026-12-24 07:06 UTC after an independent AI review; my first version claimed that this step fails on the slice. It does not: a bare clique on m vertices with
      m(m-1)/2 = N/2, so m about n / sqrt(2) > n / 2, has exactly N/2 edges and contains an (n/2)-clique, so bare cliques ARE 1-inputs of the slice (for the n where such m exists; infinitely many).
      So step 1 alone is no obstruction.] What breaks is the regime. First, the loss on positive tests when large indicators are trimmed is about (m / n)^(l + 1) per indicator, and m / n is about
      0.7 here, not a small quantity as in the classical proof. Second, and decisively, the 0-inputs of weight N/2 (for example a complete bipartite graph with n/2 + n/2 vertices minus n/4
      edges, or a random graph with N/2 edges) are separated from these 1-inputs by small monotone circuits: "contains a triangle" for the bipartite ones, a threshold on the number of
      triangles for the random ones. So this choice of tests cannot give a lower bound at all. [the two examples rechecked by me: the bipartite graph has n^2/4 edges, n/4 more than N/2; a bare
      clique on 0.707 n vertices has about 0.059 n^3 triangles against about 0.021 n^3 in a random graph of density 1/2]
   2. The negative tests. A complete (s - 1)-partite graph has almost all N edges, far more than N/2: for the slice function it is a 1-input. The counting of wrongly accepted negative tests is
      over objects that are not negative any more.
   3. The gap in weight is the mechanism, not an accident: the bound says a small monotone circuit that accepts the LIGHT positive tests must accept some HEAVY negative test. With equal weights
      there is no such implication to exploit: monotonicity relates only comparable inputs, and two different inputs of equal weight are never comparable.
 (b) Rossman 2014. Theorem 1.4 [read]: a monotone circuit of size O(n^(k/4)) that outputs 1 on almost all k-cliques, "n-vertex graphs consisting of a single k-clique with no additional edges",
   outputs 1 on the random graph G(n, p^(1 + delta)) almost surely; that graph has no k-clique and has far more edges than a bare clique. Theorem 1.2 [read] is then stated for circuits correct "on
   both G(n, p) and G(n, p+)". So the engine is again: light positive tests force acceptance of heavier negative tests. The second density is exactly the heavier negative test. The single-density
   statement is the author's conjecture, and for general (non-monotone) circuits of unbounded depth nothing of the kind is known.
 (c) What this says about L3. In both arguments the hard pair is (minimal 1-input, much heavier 0-input). A slice function has no such pair by definition: its minimal 1-inputs and maximal 0-inputs
   lie on the levels k - 1, k, k + 1. So the known monotone method for Clique does not merely fail to extend to slices for technical reasons; the phenomenon it measures is absent there.
   Together with the linear-size monotone real circuits for every slice function (PLAN.md C6) this is the precise wall: a proof of L3 needs an argument that (i) separates two inputs of EQUAL
   weight, (ii) fails for monotone real circuits, and (iii) is not a natural property in the sense of Section 4. No known lower-bound technique has all three.

## S3, second part: the triangle function on the 10 edges of K5 (2026-12-24 12:27 UTC) [computed by an executor (an AI model) from the brief in PLAN.md Section 7; read by me from its run log out/k5/run.log;
##     and from its final report as relayed to me; every refutation was proof-checked in its run ("VERIFIED")]
 TRI5 (some triangle is present): no monotone formula of depth 4 or 5 (both refuted, proofs checked); a monotone formula of depth 6 exists by hand (an OR of the 10 triangles). So M(TRI5) = 6.
 With negations: no formula of depth 4 (refuted, proof checked); depth 5: NOT decided (the instance timed out after one hour, and again after 12 hours with a native solver; the partial proof of that run was
 deleted and nothing was checked). So D(TRI5) is 5 or 6.
 The genuine slices (k = 3, 4, 5, 6): no monotone formula and no formula with negations of depth 4 (all eight refuted, proofs checked); every depth-5 instance timed out after one hour, monotone
 ones for all four slices and the two with negations that were run (k = 3, 4; k = 5, 6 skipped by plan). So for each slice M and D are at least 5 and otherwise undecided; no slice instance is extended.
 From the executor's interim report (2026-12-24 13:18 UTC) [relayed]: controls first: the 6-input instances are byte-identical to those of sp466 and reproduce its answers, also when embedded in 10 inputs; for the
 threshold "at least 2 of 10" depth 4 is refuted, monotone depth 6 is found, and BOTH depth-5 instances time out after one hour, although both must be unsatisfiable (every formula for this function, with or without negations,
 needs at least 10 log2 10 > 33 leaves by the Krichevskii / Hansel bound, and depth 5 allows 32). So a one-hour timeout at depth 5 shows the reach of the solver, nothing about the function. For the slices, the
 depth-5 instances with negations were run for k = 3 and 4 only (timeouts); in all, 27 instances, 9.1 hours of solving, 61 seconds of proof checking. The long run of TRI5 at depth 5 with
 negations started at 13:17 UTC with a 12-hour cap; if it ends unsatisfiable with a proof too large to check, it will be reported as "unsatisfiable, unchecked", not as D = 6.
 Final report of the executor (2026-12-25 01:19 UTC) [relayed]: the 12-hour run of TRI5 at depth 5 with negations TIMED OUT. So D(TRI5) is 5 or 6, undecided. Totals: 27 instances in 9.1 hours of solving plus
 the 12-hour run; 61 seconds of proof checking; 21.1 hours of wall time. Its scripts (tools/k5*.py) locate files relative to their own folder (solvers expected in ../ext/; see out/k5/README.txt); tools/k5bench.py was written and never run.
 What this answers of the plan's questions: (a) M(TRI5) = 6; whether D(TRI5) < M(TRI5) is open; (b) and (c) are not decided at 10 inputs: the method reaches depth 4 in seconds and does not reach
 depth 5 within an hour.
