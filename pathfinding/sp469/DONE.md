# SP469: is there a symmetric configuration 47_7 with a non-trivial automorphism? (hub task 110f523f4b10) -- written incrementally

Started 2026-12-24 03:40 UTC, Fable (AI model). Status of each line is given with it; nothing here is refereed. Details and the by-hand arguments: NOTES.md.
Statement of the task: 47 seven-element subsets of a 47-element set, pairwise sharing at most one element (a symmetric configuration 47_7; every point is then on exactly 7 blocks).
## FINAL RESULT (2026-12-25 07:25 UTC; all runs have ended; the sections below are the record of how it was reached, in order of time)
 For a symmetric configuration 47_7 (47 seven-sets on 47 points, pairwise meeting at most once), should one exist:
 - it has NO automorphism of prime order p >= 5
     (p = 47: cyclic, known; 11 <= p <= 43: a counting argument; p = 7: a short proof by hand and two exhaustive searches; p = 5: counting for f = 2, 12, 17, 22 and a reviewed reduction with
     an exhaustive search for f = 7; complete general searches agree wherever they were run);
 - it has NO automorphism of order 3 with 14 or more fixed points (counting, and complete searches for f = 14, 17, 20, 23, 26, 29);
 - it has NO automorphism of order 2 with 17 or more fixed points (counting for f = 23 and f >= 27; complete searches for every odd f from 17 to 45; a second, independent program in quotient form agrees on
     the cases it was run on: f = 17, 19, 21, 25, 27, 35 by me and f = 19 to 33 in review).
 OPEN after this work: an automorphism of order 3 with 2, 5, 8 or 11 fixed points; an automorphism of order 2 with 1, 3, ..., 15 fixed points; and the case of a trivial automorphism group,
 which is the open existence problem itself. For every one of the twelve open symmetric cases a general search ran for 20 hours and TIMED OUT; a timeout is not evidence either way, and the
 controls show that this search can also fail to find configurations that exist (49_7 with an automorphism of order 7, 48_7 with one of order 3) within an hour.
 No witness was found and existence was not refuted. All hand arguments and all three search programs were checked by independent AI reviews (details below); nothing here is refereed.

## What is known [read]
 Open in the standard table (Davydov, Faina, Giulietti, Marcugini, Pambianco, arXiv 1312.3837 v2, 2014, Table 7.1): for block size 7 the sizes 43 and 44 are excluded, 45 and all sizes from 48 exist,
 46 and 47 are in neither list. Still open as far as found [relayed from an independent AI review's search, not read by me]: Abreu, Funk, Labbate, Napolitano (2010) also list 46_7 and 47_7
 as undecided; none of the 14 works citing the two papers of Davydov et al. settles it; no published restriction on the automorphisms of a 47_7 was found. A search, not a proof of absence.
## Method
 A configuration invariant under a permutation s of prime order p (f fixed points, (47 - f) / p cycles) is searched exhaustively by tools/quot.c: take the smallest point on fewer than 7 blocks, try every
 7-set through it that is compatible with the pairs already covered, add it with all its images under s, recurse. Three symmetry reductions are used (the smallest untouched fixed point; the smallest
 untouched cycle, entered at offset 0; the least image of a block orbit); each is a relabelling that fixes everything chosen so far. Every solution is re-checked by plain counting.
 The block size is a parameter, so the same program runs on other sizes as a control.
## Controls
 Positive (solutions must be found; all found and re-checked): the projective planes 7_3 (p = 7, 3), 13_4 (p = 13, 3), 21_5 (p = 7, 5, 3), 31_6 (p = 31, 5, 3).  [computed]
 Negative controls with known answers [computed]: 22_5 with p = 11, 5, 3, 7; 32_6 with p = 31, 5; 33_6 with p = 11: every search complete, 0 solutions, as it must be (these configurations do not
 exist). More controls (33_6 with p = 3; block size 7 on 45, 48, 49, 50 points) are running; results below when they finish.
## Results so far
 - Order 47: excluded (a single orbit, that is a cyclic configuration; known: no cyclic configuration with block size 7 on 43 to 47 points exists [relayed: Buratti and Stinson, arXiv 2007.01908;
   not read by me]). Order 23: excluded [by hand, NOTES.md Section 3, both cases written out].
 - Order 7: excluded, three ways.
   (1) [by hand; reviewed by an independent AI review, which found and fixed one gap] Only 5 fixed points are possible; then 5 fixed blocks, each a 7-cycle of points; five block orbits B_i, each with one
       fixed point and one point in each of the six 7-cycles; one block orbit C with exactly one point in five of the 7-cycles and exactly two in the sixth (by counting the blocks through a point).
       Writing the cycles as Z_7, the seven differences between C and each B_i must be all of Z_7, hence sum to 0; subtracting two such sums gives (d_1 + ... + d_6) + d_6 = 0 for six distinct residues
       d_j missing one value m, so d_6 = m, which is impossible. (NOTES.md Section 4 and its corrections.)
   (2) [computed] the reduced problem exhaustively: tools/order7.py, 1,800 families of rows, no completion; reproduced by the reviewer and by an independent script of the reviewer.
   (3) [computed] the general program, which does not use the reduction: 47 points, p = 7, f = 5, 12, 19, 26, 33, 40: every search complete, 0 solutions (f = 5: 90,673,145 seven-sets tried;
       reproduced exactly by the reviewer; a copy without the symmetry reductions agrees on 154 small cases).
 - Orders 5, 3, 2 (2026-12-24 04:09 UTC): by hand (NOTES.md Section 7; reviewed by an independent AI review: sound, the lists exact at both ends) only these numbers of fixed points are possible: order 5: 2, 7, 12, 17, 22; order 3: 2, 5, ..., 29;
   order 2: 1, 3, ..., 35. The excluded values were also run through the program's second variant (tools/quot2.c, moved points numbered first): every one "search complete, 0 solutions" within a
   few nodes (out/cases.log). The possible values are RUNNING under both variants (a case is settled when either variant completes); results are added here as they finish.
 - A positive control at block size 7: the known configuration 45_7 with a fixed-point-free automorphism of order 5 is found by both variants (31 nodes) and re-checked.

## Review status of the programs (2026-12-24 04:15 UTC)
 An independent AI review found tools/quot.c and tools/quot2.c sound (the renumbering in quot2.c consistent, all three symmetry reductions valid). It reproduced the positive controls (7_3, 13_4,
 21_5, 31_6, and 45_7 with p = 5), the negative controls (22_5, 32_6, 33_6: complete, 0 solutions) and seven of the by-hand-excluded cases; checked with a separate program that all 49 solutions it
 saw are invariant under the prescribed permutation; found a copy without the symmetry reductions in agreement on 23 cases; and on 14 cases verified by full enumeration that every solution of
 the unreduced search is equivalent to one the reduced search finds. So the claims below rest on these two programs.
## Results as of 2026-12-24 05:22 UTC (out/cases.log)
 - Order 5: f = 2, 12, 17, 22: search complete, 0 solutions (f = 22 by both variants; f = 2 in 5 nodes; f = 12: 101,533,430 seven-sets tried; f = 17: 462,236). f = 7: RUNNING (both variants).
 - Controls at block size 7 that pass: 45_7 with p = 5 and with p = 3, 48_7 with p = 2, 50_7 with p = 5: a solution found by both variants and re-checked.
 - Controls that did NOT finish within their one-hour cap, under either variant, and are therefore NOT counted either way: the negative control 33_6 with a fixed-point-free automorphism of
   order 3; the positive controls 49_7 with p = 7 (f = 0), 48_7 with p = 3 (f = 0) and the plane 57_8 with p = 7 (f = 1). This shows the limit of the method: with many cycles and few fixed points
   the search can run for hours without finding even a configuration that exists. A case of the 47-point problem counts as settled ONLY when a search ran to completion; a timeout says nothing.
 - Orders 3 and 2: running; the same caveat will apply to any case that times out.
 - Order 5, f = 7 (2026-12-24 05:53 UTC): excluded by a by-hand reduction to one orbit structure (two shapes of a 2-regular graph on the fixed points) and an exhaustive search of it: no solution (NOTES.md
   Section 8; tools/order5f7.py; NOT reviewed). The general programs are still running on this case; until one completes or the reduction is reviewed, this rests on the reduction alone.
   With it, ORDER 5 IS EXCLUDED: f = 2, 12, 17, 22 by complete general searches, f = 7 by the reduction, all other f by Lemmas A and B.

## State after the reviews of NOTES.md Sections 8 and 9 (2026-12-24 06:07 UTC)
 - ORDER 5 IS EXCLUDED (complete). f = 2, 12, 17, 22: complete general searches. f = 7: the by-hand reduction and its exhaustive search, reviewed by an independent AI review: every step sound;
   the search reproduced (97 and 241 nodes, 0 solutions); an independent check with a different normalisation also gives 0 with identical level-by-level counts; a positive control of the same
   shape exists and is found (the plane 21_5 with an automorphism of order 3 and three fixed points forming a triangle). All other f: Lemmas A and B.
 - Orders 3 and 2, larger numbers of fixed points: excluded by the counting lemma (NOTES.md Section 9; reviewed: all four steps sound, the minimisation matched by the reviewer's own program on
   all 28 rows; a generalisation to other block sizes was run on 29 real configurations with known symmetries and never excluded a real one). Excluded: order 3 with f = 17, 20, 23, 26, 29;
   order 2 with f = 23, 27, 29, 31, 33, 35. Caveat of the review: no real example with block size 7 and many fixed points exists to test the excluded range directly.
 - STILL OPEN HERE: order 3 with f = 2, 5, 8, 11, 14 and order 2 with f = 1, 3, ..., 21 and 25 (general searches running, six-hour cap each; a case counts only if a search completes), and
   of course the case without any symmetry, which is the open problem itself.
 Summary of what is excluded so far: a symmetric configuration 47_7 has no automorphism of order 47, 23, 7 or 5; none of order 3 with 17 or more fixed points; none of order 2 with 23 or with
   27 or more fixed points.
## Second run (2026-12-24 06:28 UTC; out/cases2.log; the first run's log is out/cases_run1.log, see NOTES.md Section 10 for why it was restarted)
 - The eleven cases excluded by the counting lemma, by computation as well: order 3 with f = 17, 20, 23, 26, 29 and order 2 with f = 23, 27, 29, 31, 33, 35: every search complete, 0 solutions
   (moved-points-first variant, between 7 and 109,394 search nodes).
 - NEW, by complete searches: order 2 with f = 25, 21, 19, 17: 0 solutions (f = 17: 2,304,523 seven-sets tried).
 - Therefore, as of now: NO automorphism of order 2 with 17 or more fixed points; none of order 3 with 17 or more fixed points; none of order 5, 7, 23, 47.
 - Running, cap 20 hours each, both variants: order 3 with f = 14, 11, 8, 5, 2; order 2 with f = 15, 13, 11, 9, 7, 5, 3, 1; and order 5 with f = 7 as an independent check of the reduction.
 - 2026-12-24 06:52 UTC: order 3 with f = 14: search complete, 0 solutions (moved-points-first variant, 761,269,233 seven-sets tried, 292 s). Order 3 is now excluded for 14 or more fixed points.

## Correction of an omission (2026-12-24 07:06 UTC)
 The summaries above name the orders 47, 23, 7, 5 and skip the other primes. They are covered by a short argument (NOTES.md Section 11, found by the independent AI review and rechecked by me): for a
 prime p between 11 and 43 there are at most 4 cycles and at most 36 fixed points; a fixed point then lies on no long block (that needs 6 cycles) and its 7 blocks consist of fixed points only,
 which needs 43 fixed points. So: NO automorphism of prime order p >= 5 exists (p = 5 and 7 by the searches and reductions above, 11 <= p <= 43 by this argument, 47 cyclic).
 What remains is orders 3 and 2 with few fixed points, as listed.
 - 2026-12-24 09:34 UTC: an independent third program for order 2 (tools/q2lin.c, quotient form with the point choices as a linear system over the two-element field; NOTES.md Section 13) confirms f = 35, 27,
   25, 21, 19, 17: search complete, 0 solutions, with exactly the node counts of the earlier program; it finds the known 48_7 with a fixed-point-free involution. Reviewed by an independent
   AI review: the model is right; its node counts and the 48_7 control were reproduced.

## Current state of the runs (2026-12-24 12:56 UTC); this replaces the "Running" lines above
 To reduce the load on the machine, runs were stopped (NOTES.md Section 14; "exit 143" lines in the logs are stopped runs and are not results). In particular BOTH general runs for order 5
 with f = 7 were stopped unfinished: that case rests on the reviewed by-hand reduction and its independent check, not on a general search.
 Still running, 16 single runs, 20 hours per run; nine of them end by 02:29 UTC and seven (order 2: f = 9 and 7 moved-first, f = 5 and 3 both variants, f = 1) by 07:24 UTC on 2026-12-25:
   order 3: f = 11 (moved-first), f = 8 (both variants), f = 5 (both), f = 2 (fixed-first);
   order 2: f = 15, 13, 11, 9, 7 (moved-first), f = 5 (both), f = 3 (both), f = 1 (fixed-first).
 These twelve cases are the open ones. An independent AI review of this file confirmed that every excluded case above rests on a completed search line or a reviewed lemma and that no
 stopped run was counted.

## Added 2026-12-25 01:04 UTC after the nightly independent AI review (no error found in any hand argument; NOTES.md Section 15)
 - Order 3 with f = 14 and order 5 with f = 2, 12, 17, 22 are excluded by counting alone, without any search (the searches agree). For order 5 only f = 7 needs the reduction of Section 8.
## Outcome of the 20-hour runs, first group (2026-12-25 02:30 UTC; out/cases2.log)
 TIMED OUT after 20 hours, so NOT settled (a timeout says nothing about the case):
   order 3 with f = 11 (moved-first), f = 8 (both variants), f = 5 (both variants), f = 2 (fixed-first);
   order 2 with f = 15 and f = 13 (moved-first), and f = 11 (moved-first).
 Still running until 07:24 UTC: order 2 with f = 9, 7 (moved-first), f = 5, 3 (both variants), f = 1 (fixed-first).
 So for order 3 the result stands at: excluded for 14 or more fixed points; OPEN for f = 2, 5, 8, 11.

## Outcome of the 20-hour runs, second group (2026-12-25 07:25 UTC; out/cases2.log ends with "all cases finished")
 TIMED OUT after 20 hours, NOT settled: order 2 with f = 9, 7 (moved-first), f = 5, 3 (both variants), f = 1 (fixed-first).
 Totals of the second run: 16 cases completed with 0 solutions, 16 runs timed out, 15 runs were stopped by me (duplicates and load reduction; not results).
