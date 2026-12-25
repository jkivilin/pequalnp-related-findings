# SP470 DONE: the last shot, and exactly where it stops

Written 2026-12-24 08:23 UTC, last updated 2026-12-25 01:19 UTC (final K5 outcome); earlier updated 2026-12-24 12:41 UTC after an independent AI review of this file (eight wording fixes applied), Fable (AI model). Status per line. This project did NOT make progress
toward P != NP and does not claim to. It followed one classical route to its wall and measured the small cases on the way. Details: PLAN.md (with the corrections of Section 8), RESULTS.md.

## The route
 NP is not in P/poly if some explicit NP slice function has superpolynomial MONOTONE circuits: for a slice function, monotone size is at most a constant times general size plus O(n log^2 n)
 [cited, read at the source: Wegener 1987, Section 6.13: Theorem 13.1 (pseudo-complements, after Berkowitz 1982), Corollary 13.1, Theorem 13.3 (threshold circuits of Paterson, Valiant, Wegener)],
 and the central slice of the half-size clique function is NP-complete [cited: Dunne 1984 / 1986; Wegener 1987, Theorem 14.2]. The missing link, a superpolynomial monotone bound for that slice,
 is as hard as the conclusion; the project never expected to prove it.
## What was established
 1. [computed; inherited from sp466's certified list] Negations can help a slice function already at 6 inputs: for at most 5 inputs monotone depth equals depth with negations for every monotone
    function; at 6 inputs exactly two classes of 3-slice functions (720 functions, dual to each other) have depth 4 with one negated input against monotone depth 5.
 2. [computed] All slice functions of 6 inputs by monotone depth and by monotone formula size (RESULTS.md S2, S2b). Except for those 720 functions, negations do not change the depth of any slice
    function of 6 inputs. The 46 monotone 6-input functions of the largest monotone formula size (19) are all 3-slice functions.
 3. [computed; reviewed, with an independent recomputation] The triangle function on 4 vertices: monotone depth 4, also with negations; its k-slices (k = 0..6) have monotone depth
    3, 4, 5, 5, 4, 4, 3, and negations change none. Only k = 3, 4 are genuine (the rest are thresholds; k = 2 is "at least 3 of 6"). The genuine k = 3 slice is deeper than the function
    (5 against 4), as deep as the threshold "at least 4 of 6" it contains; that this is the cause is not shown.
 4. [by hand; corrected after review] The depth form of the transfer: for a k-slice function g of n inputs, monotone depth M(g) <= D(g) + M("at least k of n - 1 inputs"). It is immediate
    from Wegener's Theorem 13.1 applied to formulas (Wegener, Section 8.3, states the depth and formula transfer in words): replacing every negated input by its pseudo-complement in ANY formula
    for g already computes g on all inputs. At 6 inputs, k = 3, this gives 4 + 5 = 9 against the true 5; the bound "depth with one negated input plus 1" from sp466's related work is the tight
    one there. (My first version had an unnecessary correction term, + 2, and said no such statement was found in the literature; both were wrong.)
 5. [by hand; step 1 corrected after review] Where the classical arguments for Clique stop on a slice (RESULTS.md S4): both Razborov / Alon-Boppana and Rossman work by showing that a small monotone
    circuit which accepts LIGHT positive inputs must accept a HEAVIER negative input. On a slice all deciding inputs have the same weight and are never comparable. With the natural equal-weight tests
    the two sides are separated by small monotone circuits (a triangle test, a triangle count), so no bound can come from them.
 6. [computed by an executor; reviewed: encodings read, refutations proof-checked and re-derived independently, the hand formula checked on all 1,024 graphs] The triangle function on 5 vertices
    (10 inputs): monotone depth exactly 6 (depth 5 refuted; a depth-6 formula with 30 leaves by hand). With negations: depth 4 refuted; depth 5 UNDECIDED: one hour was not enough, and a
    further run of 12 hours with a native solver also timed out. So the depth with negations is 5 or 6, and whether a negation saves a level for this function is not decided here. Its four genuine slices: no formula of depth 4 with or without negations; depth 5 undecided for all of them.
    A control shows that the one-hour timeouts at depth 5 carry no information: for the threshold "at least 2 of 10" the depth-5 instances also timed out, although they are unsatisfiable:
    every formula for threshold-2 on n inputs, with or without negations, has at least n log2 n leaves (Krichevskii 1964 / Hansel 1964; Jukna's book, Theorem 6.53), here more than 33, so at
    least 34, against at most 32 leaves at depth 5. [attribution as given by an independent AI review; sources not read by me]
    So depth 5 at 10 inputs is beyond
    one hour of this solver whatever the answer. The run used a native solver with binary proofs; 27 instances, 9.1 hours of solving, every refutation proof-checked.
## The wall, in one statement
 A proof that the central clique slice needs superpolynomial monotone circuits would have to (i) separate two families of inputs of EQUAL weight, (ii) fail for monotone circuits with real-valued
 gates, which compute every slice function in linear size [cited: Rosenbloom 1997, via Jukna's book, exercises 9.5 and 9.6], and (iii) not be natural in the sense of Razborov and Rudich, assuming
 strong pseudorandom functions exist: such a function restricted to the k-th level gives slice functions with small monotone circuits (by the transfer theorem), so a constructive property that is
 large among k-slice functions and useful against them would break it. We know of no technique with all three that gives even a superlinear bound for an explicit function.
 Forms of the approximation method that also hold for monotone real circuits (for example Jukna, Theorem 9.17) give at most linear bounds on any slice function, by (ii); whether every form fails
 is an open hypothesis (Wegener 1987, Section 6.13). (I first wrote this as a consequence of Razborov's 1989 limitation result; that was wrong and is corrected in PLAN.md Section 8.)
## Not done / open
 Whether a negation saves a level for the triangle function on 5 vertices: OPEN (the depth-5 instance with negations timed out after 12 hours; no proof was checked, so nothing is claimed).
 Exact depths of the four genuine slices of that function (each at least 5; the depth-5 runs timed out; the depth-5 runs with negations for the slices k = 5 and 6 were skipped by plan).
 Whether negations reduce the formula SIZE of any slice function of 6 inputs (out of reach of our closure above 10 leaves).
 Review status (updated 2026-12-24 12:41 UTC): all six items and the wall statement have been checked by independent AI reviews; the fixes they asked for are applied. Item 4 was corrected again on 2026-12-25 after the nightly review (Wegener Thm 13.1 applied to formulas); the corrected proof was checked by the coordinator and by a later review. Nothing here is refereed.
