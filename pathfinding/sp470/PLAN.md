# SP470 PLAN: the last shot. NP not in P/poly through the monotone complexity of slice functions

2026-12-24 04:01 UTC, Fable (AI model), planner. NOT reviewed. Expectation stated first: this almost surely ends at a named wall. The aim is a chain to P != NP in which every link is either a cited theorem or
one precisely stated new claim, an attack on the weakest new claim with what we can actually compute, and an exact account of where it breaks.
Labels: [cited-mem] = a published theorem quoted from memory, exact statement to be read at the source by the executor's gate BEFORE anything rests on it; [by hand]; [computed]; [NEW] = not known.
No unrefereed or AI-made claim is a premise anywhere below. All implications are one-way as written.

## 1. Why this route
 Of the routes on our map (magnification, meta-complexity, composition of Karchmer-Wigderson games, proof complexity, algebraic), most end below P != NP by their own statements (composition gives
 P != NC1; the same-model magnification frontiers give NQP or parity-P against NC1; resolution over parities is a weak proof system). The slice route is the classical exception: it turns
 "NP has no polynomial circuits" into a statement about MONOTONE circuits, the one model where strong lower bounds exist, and our exact small-case machinery (monotone and De Morgan depth and size for
 all functions of up to 6 inputs, sp465 / sp466) is about exactly the quantity the route depends on: what negations buy for a monotone function.
## 2. The chain
 A k-slice function on n inputs is 0 on inputs with fewer than k ones and 1 on inputs with more than k ones; it is monotone and arbitrary on the inputs with exactly k ones.
 L1 [cited-mem: Berkowitz 1982; Valiant 1986; Wegener, The Complexity of Boolean Functions, 1987, Section 6.13]: for a slice function g, monotone circuit size C_m(g) <= O(C(g)) + O(n log^2 n)
    (the negation of x_i is replaced on the slice by a threshold function of the other inputs, and all those thresholds have small monotone circuits). So monotone and general circuit size of slice
    functions agree up to a polynomial additive term. Formula-depth version [by hand, from the same idea plus monotone logarithmic-depth threshold formulas, to be checked]: M(g) <= D(g) + O(log n).
 L2 [cited-mem: Dunne 1986 (central slices); Wegener 1987, Section 6.14]: for an NP-complete monotone problem such as Clique, a suitable slice (the "central slice") is still NP-complete; in particular
    if NP is not in P/poly then some explicit NP slice function has superpolynomial circuit size, and conversely a superpolynomial circuit bound for that slice function gives NP not in P/poly.
 L3 [NEW; the whole difficulty]: the central slice of Clique has superpolynomial MONOTONE circuit size.
 Conclusion: L1 + L3 give superpolynomial general circuit size for an NP function, so NP is not in P/poly, so P != NP. (One-way: L3 is not known to follow from P != NP.)
 Known neighbours of L3: Razborov 1985 and Alon-Boppana 1987 (superpolynomial monotone size for Clique itself, not its slices); Rossman 2010 (average-case monotone bound n^(k/4) for k-clique on random
 graphs, needing correctness at TWO edge densities) [cited-mem].
## 3. The weakest link, and what is attacked first
 L3 is as hard as the conclusion: by L1 a monotone bound for a slice function IS a general bound. So "prove L3" is not a plan. The plan is to locate the exact point where the known monotone
 arguments stop working on a slice, as one precise statement, and to test the small cases of that statement.
 Observation that organises everything [by hand]: every known monotone lower bound compares inputs of DIFFERENT weights (Razborov: k-cliques against complete (k-1)-partite graphs; Rossman: two edge
 densities; monotone Karchmer-Wigderson bounds: a 1-input and a 0-input with no weight relation). On a slice all relevant inputs have the same weight, and for two inputs of equal weight that differ
 anywhere, a coordinate with x_i = 1, y_i = 0 can be found from any differing coordinate with O(log n) more communication (binary search on prefix weights). So on a slice the monotone game is the
 general game up to O(log n): this is L1 in communication form, and it is the reason L3 cannot be easier than the general problem.
 FIRST TARGET, exact statement S1 (the lab version of L1, in formula depth, where our tables are exact):
   S1(n): for every slice function g of n inputs, monotone formula depth M(g) = formula depth D(g) with negated inputs allowed.
 Why S1: L1 says the loss is O(log n) asymptotically; whether it is ZERO at small n is exactly computable, and a function with M(g) > D(g) is a concrete witness of what a pseudo-complement costs.
 ALREADY DECIDED today [computed, from sp466's certified list]: S1(n) holds for n <= 5 (no monotone function of at most 5 inputs has M > D), and S1(6) is FALSE: of the 26 classes with D = 4 < M = 5,
 two are 3-slice functions on 6 inputs (representatives feeaeae8fc88c000 and feeaece8eee0e000). So negations help the depth of a slice function already at 6 inputs, by one level.
 SECOND TARGET, S2: quantify the loss. For all slice functions of 6 inputs (2, 64, 32768, 1048576, 32768, 64, 2 functions for k = 0..6): the exact distribution of
   (D(g), M(g)), and for the two gap classes the least number of negated inputs and the least monotone size against De Morgan size. All of this is inside the reach of the sp466 closure (gap.c style).
 THIRD TARGET, S3 (the link itself, smallest clique instances): the triangle function on the 6 edges of K4 and on the 10 edges of K5, and their slices at every weight: exact monotone depth and De
   Morgan depth (K4 by tables; K5 by the SAT depth engine with monotone switch, as far as it goes). Question: does slicing reduce the monotone depth of a clique function at the sizes we can reach,
   and is the slice's monotone depth ever above its De Morgan depth?
 FOURTH TARGET, S4 (by hand, no computation): write out exactly which step of Razborov's approximation argument for Clique fails when the negative test graphs are required to have the same number of
   edges as the positive ones, and which step of Rossman's argument needs the second density. One page each, with the cited statements read at the source.
## 4. Barrier analysis
 Natural proofs (Razborov-Rudich): applies in FULL. By L1 a property that is constructive, large among slice functions, and useful against small monotone circuits for slice functions is, composed with
 the map "arbitrary function on the k-th layer -> its slice function", a natural property against general circuits. So any successful proof of L3 must be non-large (use what is special about Clique,
 for example its symmetry or self-reducibility) or non-constructive. Every known monotone method is large and constructive in this sense; that is the wall, and S4 is meant to show it at the level of
 the individual steps.
 Relativization and algebrization: the statement is non-uniform and combinatorial; these barriers constrain diagonalisation and arithmetisation arguments, which this route does not use. Nothing to
 evade, and nothing gained.
 Locality (the magnification barrier): not applicable; no oracle gates and no magnification step.
 Approximation-method limits (Razborov 1989, "On the method of approximations") [cited-mem]: the method cannot give more than about quadratic bounds for general circuits; through L1 this limit applies
 to slice functions. S4 should recover this limit concretely for the Clique slice.
## 5. Stop condition and what a negative result teaches (stated in advance)
 Stop when S2, S3 and S4 are written and reviewed, or at the end of 2026-12-25, whichever comes first. No extension of the search to larger n without a specific question.
 Expected outcome: the route ends at the natural-proofs wall, with (i) exact small-case values of the price of a pseudo-complement in depth (S1 false at 6 inputs is the first), (ii) whether the smallest
 clique slices lose monotone depth, (iii) the precise steps of two classical arguments that need two weight levels. That is a statement of where it breaks, not a step toward P != NP.
 If S3 showed that slices of clique functions keep their monotone depth and equal their De Morgan depth at all reachable sizes, that is consistent with L3 and proves nothing; it would be recorded
 as such. If anything looked like an actual superpolynomial statement, the project's proof protocol applies: verify, tell the coordinator at once, post nothing.
## 6. Work packages (planner: me; executors and reviews arranged by the coordinator; heavy runs to be scheduled by the coordinator after 09:00 UTC on 2026-12-24)
 W0 (executor, literature gate, FIRST): read at the source and quote exactly: Berkowitz's theorem with its overhead term; the formula-depth analogue or its absence; Dunne's central-slice
    NP-completeness statement; Wegener Sections 6.13 and 6.14; Razborov 1989 on the limits of approximations; Rossman 2010's two-density statement. Report anything that contradicts Section 2 or 3.
    Also search for prior small-case results on slice functions and on "negations and slice functions" for formulas.
 W1 (me, light, under fate): S2 by closure for 6 inputs; the two gap classes examined (negation count, sizes).
 W2 (me for K4 from tables; executor for K5 with the SAT engine under fate, drat for any lower bound claimed): S3.
 W3 (me): S4, after W0 has the statements.
 W4: independent review of all four; then the coordinator.

## 7. BRIEF for the executor: S3 on K5 (2026-12-24 04:02 UTC)
 Functions (10 inputs = the edges of K5, in the order 01 02 03 04 12 13 14 23 24 34): TRI5 = "some triangle is present" (10 triangles), and its k-slices for k = 3, 4, 5, 6, 7
 (value 0 below weight k, 1 above, TRI5 on weight k). For k <= 2 the slice is the threshold "at least k + 1" and for k >= 7... check and report at which k the slice becomes a pure threshold
 (every graph with k edges on 5 vertices contains a triangle once k >= 7, by Turan's bound of 6 edges for triangle-free graphs on 5 vertices), and leave those out.
 For each function: the least monotone depth M and the least depth D with negated inputs allowed.
 Engine: the complete-tree SAT encoding of side-project466_workdir/tools/gen_t07_cnf.py and t07_stage.py (function "clauses" / "solve" with the monotone switch), generalised from 6 to 10 inputs in the
 executor's own copy under side-project470_workdir/tools (do not edit sp466). A satisfying assignment must be decoded and re-evaluated on all 1,024 inputs. Run each instance with timeout(1), one job
 at a time, under fate with a 10 GB cap; check MemAvailable first. PySAT through the project's venv python with -I.
 Depths to try: lower bound by the number of essential inputs gives depth >= 4. Try monotone at depth 4, 5, 6 and De Morgan at depth 4, 5, 6, one hour cap each; stop a function when its value is settled.
 Upper bounds that exist by hand: TRI5 has a monotone formula of depth 6 (an OR of 10 triangles, each of depth 2). 
 Report, per function: the depths with SAT (formula printed), UNSAT (CNF sha256; the coordinator runs the proof check before any lower bound is claimed) or TIMEOUT. Do not claim a value from a timeout.
 What the planner wants to learn: (a) M(TRI5) and whether D(TRI5) < M(TRI5); (b) for the genuine slices (k = 3..6): M and D, and whether any has D < M; (c) whether any slice has smaller monotone depth
 than TRI5 itself. Expected: mostly timeouts above depth 5; say so plainly if that is what happens.

## 8. Corrections after the literature gate (2026-12-24 04:12 UTC); these override the text above where they differ
 Sources read by the gate (an AI model's check, relayed to me; I read the passages marked [read] myself in the saved texts): Wegener 1987; Dunne 1988; Alon-Boppana 1987; Rossman, SICOMP 2014;
 Razborov 1989; Jukna's book chapter 9; Brodal-Husfeldt.
 C1 (Section 2, L1). Correct, with the right attribution and form: monotone size <= O(general size) + O(n min{k, n - k, log^2 n}) for a k-slice function (Wegener Theorem 13.1 with Corollary 13.1 and
    Theorem 13.3; the pseudo-complement of x_i is the threshold "at least k of the other n - 1 inputs"; the O(n log^2 n) term for all thresholds together is due to Valiant, Paterson and Wegener,
    not to Berkowitz, whose idea is the pseudo-complement). A constant FACTOR on the general size is part of the statement.
 C2 (Section 2, depth form). The depth form is immediate from Wegener's Theorem 13.1 applied to formulas, and Wegener (Section 8.3) states it in words: M(g) <= D(g) + M("at least k of
    n - 1 inputs") for a k-slice function g, which is D(g) + O(log n) with logarithmic-depth monotone threshold formulas (a very large constant). [RESULTS.md S5; an earlier version of this item
    said no such theorem was found and carried an unnecessary "+ 2": corrected after review]
 C3 (Section 2, L2). Correct; the slice must be named: the central slice (weight ceil(N/2), N = n(n-1)/2 edge variables) of the (n/2)-clique function is NP-complete (Dunne 1986; his book, Theorem
    3.24), and so is every (epsilon N)-slice, 0 < epsilon < 1; the reduction uses both x_e and its negation. Caution from the same sources: the "canonical slice" of a function is easy.
 C4 (Section 3, the communication sentence). WRONG as written: binary search on prefix weights costs O(log^2 n) bits, not O(log n). Correct statement: on inputs of equal weight the monotone game is
    the general game plus the cost of the pseudo-complements, O(log n) through logarithmic-depth monotone threshold formulas (C2), or O(log^2 n) by the elementary binary search.
 C5 (Section 4, last paragraph). WRONG: "through L1 Razborov's 1989 limit applies to slice functions" is not a theorem. His limitation theorems concern models in which all negated literals are
    available, and his own remark says monotone models can give exponential values; Wegener calls the immunity of slice functions to the approximation method "only a hypothesis". It is an OPEN
    hypothesis, and is labelled so from here on.
 C6 (Section 4, addition; a sharper barrier than the one I wrote). Every slice function has a monotone REAL circuit with O(n) gates (Rosenbloom 1997; Jukna, exercises 9.5 and 9.6 [read]). So any
    lower-bound argument that also holds for monotone real circuits, which includes the standard approximation-type criteria, cannot give even a superlinear bound for any slice function.
 C7 (prior work). No exact small-case comparison of monotone and general depth or size for slice functions was found; no nonlinear monotone lower bound for any explicit slice function is known.
    Rossman's single-density statement is his conjecture [read: "we conjecture that the gap is unnecessary"].
