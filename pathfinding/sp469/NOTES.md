# SP469: 47 seven-sets on 47 points meeting pairwise at most once (hub task 110f523f4b10): status in the literature and a search with prescribed symmetry

2026-12-24 02:57 UTC, Fable (AI model). NOT reviewed. Labels: [read] = read by me in the named text; [search] = web search summaries; [by hand]; [computed].
## 1. The statement
 exists B : Fin 47 -> Finset (Fin 47), every B i has 7 elements, and two different B i, B j share at most one element.
 In design-theory terms: a symmetric configuration 47_7 (47 points, 47 blocks, 7 points per block, 7 blocks per point, two points on at most one block). The regularity is forced [by hand, and proved on
 the hub]: a point lies on at most 7 blocks (its blocks are disjoint outside it: 6 r <= 46), and the 329 incidences then force exactly 7.
## 2. Literature gate
 Davydov, Faina, Giulietti, Marcugini, Pambianco, "Tables of parameters of symmetric configurations v_k", arXiv 1312.3837 v2 (23 Sep 2014) [read: papers/dfgmp-1312.3837.txt, Table 7.1, row k = 7]:
 the known parameters for k = 7 are listed as "43br, 44t, 45, 48, 49, 50" with existence bound E(7) = 48 and filling 75%; 43 is excluded by Bruck-Ryser (no projective plane of order 6), 44 by their
 Theorem 6.1 (no (k^2 - k + 2)_k for 5 <= k <= 10), 45 exists, and every v >= 48 exists. The values 46 and 47 are in neither list: OPEN in that table. No cyclic 47_7 exists (cyclic ones start at 48;
 the hub has the single-orbit obstruction too).
 Still open as far as found. Two web searches today [search] found no later paper settling 46_7 or 47_7; that is not proof that none exists (the standard later sources, e.g. Gropp's surveys and the Handbook of Combinatorial
 Designs tables, were not reached).
 So the hub task asks for a classical open case, at least as of 2014. It is not a witness hand-in from a known table.
## 3. Automorphisms of prime order: what can be excluded by hand
 Order 47: a single orbit, excluded (cyclic). Order 23 [by hand]: the fixed-point count is 1 or 24. A block fixed by the automorphism is a union of point orbits, so it consists of fixed points only
 (an orbit of 23 is too long). With one fixed point no fixed block can exist, but 47 blocks cannot split into orbits of 23 only. With 24 fixed points: a block in an orbit of 23 blocks shares its fixed
 points with all its images, so it has at most one fixed point and at least 6 of the 23 moved points; 6 points of one orbit of length 23 need 30 distinct nonzero differences modulo 23: impossible.
 So no 47_7 has an automorphism of order 23 or 47. Orders 2, 3, 5, 7 are left to a computer search (Section 4).

### Order 23, spelled out case by case (2026-12-24 02:58 UTC) [by hand]
 Let s be an automorphism of order 23. Its point orbits have length 23 or 1; the number of fixed points is 1 or 24 (47 is identity). The same holds for the block orbits.
 Fact A: a block fixed by s is a union of point orbits, and 7 < 23, so it consists of 7 fixed points.
 Fact B: a block B in a block orbit of length 23 has at most one fixed point (a fixed point of B lies in all 23 images of B, and two different blocks share at most one point), so at least 6 of its
   points lie in orbits of length 23.
 Fact C: a block B in a block orbit of length 23 cannot have 6 points in ONE point orbit O of length 23. Identify O with the integers modulo 23 so that s adds 1. If x, y in B and O with x - y = d (d not 0),
   then the image of B under s^d contains y + d = x and x + d; so B and its image under s^d (a different block, since the orbit has length 23) share the point x, and they share a second point
   whenever another pair x', y' of B has the same difference d. Six points have 30 ordered differences and there are only 22 nonzero residues, so some d occurs twice: two shared points. Contradiction.
 Case 1 fixed point (point orbits 23 + 23 + 1): by Fact A no block is fixed, since there are not 7 fixed points; so all 47 blocks lie in orbits of length 23, but 23 does not divide 47. Impossible.
 Case 24 fixed points (point orbits 23 + twenty-four of length 1): there is only ONE long point orbit O, so by Fact B a moved block has at least 6 points in O, which Fact C forbids. Hence no block is
   moved: all 47 blocks are fixed, and by Fact A they contain fixed points only. Then the 23 points of O lie on no block, but every point lies on 7 blocks. Impossible.
 So no 47_7 has an automorphism of order 23. (In the first case Fact C is not even needed; in the second it is applied to the single long orbit, which is why 6 points suffice there.)

## 4. Order 7 (2026-12-24 03:35 UTC) [reduction by hand, then an exhaustive computation; NOT reviewed]
 Let s have order 7, with f fixed points and g fixed blocks (both congruent to 5 modulo 7), n = (47 - f) / 7 long point orbits.
 (a) A fixed block is a union of point orbits: one long orbit, or 7 fixed points. A block in a long block orbit has at most one fixed point (shared with all its images).
 (b) If a long block has a fixed point, it has no two points in the same long point orbit (two such points at difference d give a second common point with its image under s^d); so it has one point
     in each of 6 different long point orbits: n >= 6, that is f = 5.
 (c) If f >= 12 then n <= 5, so by (b) no long block contains a fixed point; every fixed point then lies on 7 fixed blocks made of fixed points only. Those blocks form, on the f fixed points, a system
     with 7 blocks of size 7 through a point and pairwise intersections at most 1, which needs at least 1 + 7 * 6 = 43 points; but f <= 40. Impossible. So f = 5 (f = 47 is the identity).
 (d) f = 5: no fixed block can consist of fixed points, so each of the g fixed blocks is a long point orbit: g <= 6, hence g = 5, and there are 6 long block orbits. A fixed point lies on no fixed block, so its
     7 blocks are one long block orbit; two fixed points cannot share a block orbit (their common block and its image would share both). So five block orbits B_i (i = 1..5) carry one fixed point each and,
     by (b), one point in each of the 6 long point orbits. The sixth block orbit C has 7 moved points; it meets each of the five orbits that are fixed blocks at most once, so it has one point in each of
     them and two points in the sixth point orbit.
 (e) With the long point orbits written as copies of Z_7: B_i = {inf_i} + {(j, a_ij)}, C = {(j, c_j) : j <= 5} + {(6, u), (6, v)}. The intersection conditions are exactly: for i != i' the six
     differences a_ij - a_i'j are pairwise distinct; for every i the seven values c_j - a_ij (j <= 5), u - a_i6, v - a_i6 are pairwise distinct. (Blocks against their own images and against the fixed
     blocks are then automatically fine.)
 Computation (tools/order7.py, out/order7.out), normalised by a_1j = 0 and a_i1 = 0: 720 candidate rows; the families of 5 compatible rows and the search nodes are in the output; for every family every
 choice of (c, u, v) was tried: NO solution. So, if the reduction (a) to (e) is right, no 47_7 has an automorphism of order 7.
 Weak points to review: step (d)'s claim that the conditions in (e) are complete; the normalisation; and that the program has no positive control (there is no solution to find; a control would need a
 neighbouring parameter set where the same orbit structure exists).
## 5. What was tried and dropped
 A direct SAT model with a prescribed automorphism (tools/cfg47.py, one variable per orbit of incidences) is too weak: on the CONTROL, 48 points with a fixed-point-free automorphism of order 3, where
 cyclic configurations exist, three solvers did not find a solution in 90 to 120 seconds; the first order-7 case did not finish either (one run of mine went 24 minutes because its internal time limit could
 not fire; I stopped it). No UNSAT claim rests on that tool.
## 6. Status
 Excluded [by hand / computed, unreviewed]: automorphisms of order 47 (known), 23, 7. Not examined: orders 5, 3, 2, and the case without symmetry, which is the open problem.
 Orders 5 and 3 would need the same kind of orbit analysis with more cases, or an orbit-matrix search program; not started.

### Corrections and a short proof for order 7, from an independent AI review (2026-12-24 03:52 UTC); I rechecked both by hand
 Gap in step (d): "C meets each fixed-block orbit at most once" gives only at most one point of C in each of the orbits O_1..O_5 and at least two in O_6; it does not exclude three points in O_6.
 Fix, by counting the blocks through a point: a point of O_j (j <= 5) lies on the fixed block O_j and on exactly one block of each of the five orbits B_i (each B_i has one point in O_j), which is 6
 blocks; so the orbit of C supplies exactly 1, that is C has exactly one point in O_j. A point of O_6 lies on no fixed block and on 5 blocks from the B_i, so C supplies exactly 2: C has exactly two
 points in O_6. This is the shape used in (e).
 Short proof that (e) has no solution, replacing the computation: fix two rows i != i'. For each of them the seven values c_j - a_ij (j <= 5), u - a_i6, v - a_i6 are all of Z_7, so they sum to 0:
   (c_1 + ... + c_5 + u + v) - (a_i1 + ... + a_i5) - 2 a_i6 = 0, and the same for i'.
 Subtracting, with d_j = a_ij - a_i'j:  d_1 + ... + d_5 + 2 d_6 = 0, that is (d_1 + ... + d_6) + d_6 = 0. The six d_j are distinct residues; if m is the one residue they miss, their sum is
 (0 + 1 + ... + 6) - m = -m. Hence d_6 = m, but m is not among the d_j. Contradiction. So already two of the five rows cannot coexist with C: no 47_7 has an automorphism of order 7,
 by hand, given steps (a) to (d). The computations (order7.py; quot.c for all six fixed-point counts) agree.
 The reviewer notes that the same argument excludes this orbit shape for every prime p >= 5 in the family (p^2 - 2)_p, so no positive control of the same shape exists beyond the Fano plane.
 Literature addition from the review [relayed, not read by me]: Abreu, Funk, Labbate, Napolitano (2010) also list 46_7 and 47_7 as undecided.

## 7. Which numbers of fixed points are possible at all, for orders 2, 3, 5 (2026-12-24 04:06 UTC) [by hand; not reviewed]
 Let s have prime order p, with f fixed points and n = (47 - f) / p cycles of length p ("long cycles"). A block is FIXED if s maps it to itself (then it is a union of fixed points and whole cycles),
 otherwise it lies in an orbit of p blocks ("long block").
 Lemma A (shape of a long block B). (1) B has at most one fixed point (a fixed point of B lies in every image of B). (2) For a nonzero residue d, call an ordered pair (x, y) of points of B a d-pair if
 they lie in one cycle and x = s^d(y). Each d-pair gives the common point x of B and s^d(B); a fixed point of B is another common point. So for every d there is at most one d-pair, and none if B has
 a fixed point. A cycle containing m points of B carries m(m - 1) such ordered pairs, spread over the p - 1 nonzero residues.
   p = 2: two points of B in one cycle give two 1-pairs, so every cycle meets B at most once; B has at least 6 moved points, in 6 different cycles.
   p = 3: two points in one cycle use both residues; so at most one cycle meets B twice, none three times; B (7 moved points, or 6 and a fixed point) meets at least 6 cycles.
   p = 5: two points in a cycle use two residues, three points would use six; so at most two cycles meet B twice; B meets at least 5 cycles.
 Lemma B. If some point is moved, a long block exists: otherwise a moved point x lies on 7 fixed blocks, each containing the whole cycle of x, and two of them share at least 2 points.
 Consequence: n >= 6 for p = 2 and p = 3, n >= 5 for p = 5. So the possible numbers of fixed points are
   p = 5: f in {2, 7, 12, 17, 22};   p = 3: f in {2, 5, 8, ..., 29};   p = 2: f in {1, 3, 5, ..., 35}.
 The other values (p = 5: 27 to 42; p = 3: 32 to 44; p = 2: 37 to 45) are excluded by hand and need no search. (For those values the search program would wander through structures on the fixed
 points for a long time before it meets the contradiction at the moved points, because it completes the smallest point first and fixed points are numbered first.)

## 8. Order 5 with 7 fixed points: reduction by hand and exhaustive search (2026-12-24 05:53 UTC) [NOT reviewed]
 p = 5, f = 7, so 8 cycles of length 5. A fixed block has 7 points and is a union of fixed points and whole cycles: either all 7 fixed points (call it Phi), or 2 fixed points and one cycle.
 (a) A fixed point x lies on a long block orbits (5 blocks each) and b fixed blocks, 5a + b = 7: (a, b) = (1, 2) or (0, 7).
 (b) If Phi is a block, every pair of fixed points is covered by it, so no other fixed block contains x (it would contain a second fixed point): b = 1 for every x, which is neither 2 nor 7.
     So Phi is not a block, and every fixed block is {x, y} + a cycle. Such blocks through x have different partners y, so b <= 6: hence (a, b) = (1, 2) for every fixed point.
 (c) Every fixed block has exactly 2 fixed points (7 is not a multiple of 5, and the all-fixed block is excluded). So there are 7 * 2 / 2 = 7 fixed blocks; they use 7 different cycles (two fixed blocks with the same cycle share 5 points), say cycles 0..6, and their pairs {x, y} are the edges of a 2-regular
     graph Gamma on the 7 fixed points without repeated edges: a 7-cycle, or a triangle plus a 4-cycle.
 (d) The long block orbit B_x through x: its blocks contain the fixed point x, so by Lemma A no two of their points share a cycle: one point in each of 6 cycles. It cannot meet the two cycles
     of the fixed blocks through x (it would share x and a second point with that block). So B_x meets exactly the other 6 cycles, cycle 7 among them. Different fixed points have different orbits.
 (e) 47 = 7 + 5 * 8, so there are 8 long block orbits: the seven B_x and one more, E, with no fixed point. Counting the blocks through a moved point: a point of cycle j <= 6 lies on its fixed
     block and on one block from each B_x with x not on edge j (5 of them): E supplies exactly 1. A point of cycle 7 lies on one block from each of the seven B_x: E supplies 0.
     So E has exactly one point in each of the cycles 0..6.
 (f) Conditions, with cycles as Z_5, B_x = {x} + {(j, a_xj)}, E = {(j, e_j)}: for every x the five differences a_xj - e_j (j <= 6 met by B_x) are distinct; for x != y the differences
     a_xj - a_yj over the cycles met by both are distinct. All other pairs of blocks meet at most once automatically (checked case by case: fixed against fixed, fixed against B_x, fixed against E,
     a block against its own images).
 Computation (tools/order5f7.py, out/order5f7.out), normalised by e_j = 0, first entry of each row 0, a_07 = 0: for the 7-cycle 97 search nodes, for the triangle plus 4-cycle 241 nodes: NO solution.
 So, if (a) to (f) are right, no 47_7 has an automorphism of order 5 with 7 fixed points. The general programs are still running on this case as an independent check.

## 9. A counting lemma that removes the larger numbers of fixed points for orders 3 and 2 (2026-12-24 05:54 UTC) [by hand, evaluated by tools/lemmaC.py; NOT reviewed]
 Let p be 2 or 3, f fixed points, n cycles. Fixed blocks are unions of fixed points and whole cycles: for p = 3 of shape (7 fixed), (4 fixed + 1 cycle), (1 fixed + 2 cycles); for p = 2 of shape
 (7), (5 + 1 cycle), (3 + 2 cycles), (1 + 3 cycles).
 (1) Two fixed blocks cannot contain the same cycle (they would share p >= 2 points). So every cycle lies in at most one fixed block, and the number of incidences between fixed points and fixed
     blocks that contain a cycle is at most c n, with c = 4 for p = 3 and c = 5 for p = 2 (the largest number of fixed points per cycle among the shapes).
 (2) A fixed point x lies on a long block orbits and b fixed blocks, p a + b = 7. The fixed blocks through x that consist of fixed points only share nothing but x, so there are at most
     alpha = floor((f - 1) / 6) of them. Hence x lies on at least b - alpha fixed blocks that contain a cycle.
 (3) A long block through a fixed point has exactly one fixed point and 6 moved points; one without a fixed point has 7 moved points. Counting the blocks through the points of all cycles:
     6 u + 7 w + (number of cycles lying in a fixed block) = 7 n, where u and w count the long orbits with and without a fixed point. So u <= 7 n / 6, and u is the sum of the a's.
 (4) Therefore sum over fixed points of max(7 - p a_x - alpha, 0) <= c n, for some choice of the a_x with a_x <= 7 / p and sum a_x <= 7 n / 6.
 tools/lemmaC.py minimises the left side over all such choices (out/lemmaC.out). Result: the inequality FAILS, so no configuration exists, for
   p = 3: f = 17, 20, 23, 26, 29;      p = 2: f = 23, 27, 29, 31, 33, 35.
 It can be satisfied, so nothing is concluded, for p = 3: f = 2, 5, 8, 11, 14, and for p = 2: f = 1, 3, ..., 21 and f = 25.
 So the cases that remain for the search are: order 3 with 2, 5, 8, 11 or 14 fixed points, and order 2 with 1 to 21 or 25 fixed points.

## 10. An operating mistake of mine and the restart (2026-12-24 06:24 UTC)
 While the first parallel job was running I edited its per-case script (tools/run_case.sh) to shorten the cap of the cases excluded by the counting lemma. A shell re-reads a script file while it
 executes it, so the instances that were already running would have continued at a shifted position after their search ended: they would have started the same search again and overwritten the
 output of the finished one. I noticed it when three runs I stopped logged an impossible duration (12 s). No completed result was affected: every line of the first job's log up to that point came
 from an instance that had finished before the edit (kept as out/cases_run1.log; its three "exit 143" lines are runs I stopped and mean nothing).
 I stopped the whole job (about 2 h 20 min of unfinished searches lost) and started a second one from new scripts (tools/run_all2.sh, tools/run_case2.sh, log out/cases2.log), which are not
 edited while it runs. It contains only what is still needed: the eleven lemma-excluded cases as a quick record, order 5 with f = 7 as an independent check, order 3 with f = 14, 11, 8, 5, 2 and
 order 2 with f = 25, 21, ..., 1, both variants, 20 at a time, with a cap of 20 hours each.

## 11. The primes between 11 and 43 (23 included; Section 3 is a second proof for it) (2026-12-24 07:06 UTC) [by hand; the argument is the independent AI review's, which noticed that I had skipped these primes; rechecked by me]
 Let s have prime order p with 11 <= p <= 43. Then f = 47 - p n with n >= 1 cycles, so n <= 4 and 1 <= f <= 36 (f is not 0 because 47 is prime).
 Take a fixed point x. A long block through x has no second fixed point (a second one would lie, with x, in all p images of the block, and two blocks share at most one point), so it has
 6 moved points, and by Lemma A they lie in 6 different cycles; there are at most 4 cycles. So no long block
 contains x. A fixed block is a union of fixed points and whole cycles and has 7 points; a cycle has p >= 11 points, so a fixed block consists of fixed points only. Hence the 7 blocks through x
 are 7 sets of fixed points meeting pairwise only in x: 1 + 7 * 6 = 43 fixed points, but f <= 36. Contradiction.
 (For p = 23 this is a second proof; Section 3 has the first.) So no 47_7 has an automorphism of any prime order p >= 7; orders 7 and 5 are Sections 4 and 8.

## 12. A pruning rule that was tried and does nothing (2026-12-24 07:33 UTC) [computed]
 tools/quot3.c and tools/quot4.c add to the two variants the "leave rule": a point ends with exactly 4 points it is never joined to, so if some unsaturated point already has more than 4
 saturated points it is not joined to, the branch is dead. On every test (the positive and negative controls, and 47 points with p = 2, f = 17) the node counts are IDENTICAL to those of the
 variants without the rule (for example 20,608 nodes in both). So the rule never fires before the search fails anyway; it gives no speed-up and is not used for any claim.

## 13. A third program for order 2, in quotient form (2026-12-24 09:34 UTC) [computed; not reviewed]
 tools/q2lin.c searches for configurations invariant under an involution by choosing only the SETS of two-cycles of each block orbit (and its fixed point, if any); which of the two points of a
 cycle lies in the base block is one bit, and the condition "two blocks share at most one point" becomes linear over the two-element field: two orbits sharing two cycles c, c' must satisfy
 (b_Oc + b_Oc') + (b_O'c + b_O'c') = 1, and three orbits cannot share the same two cycles. The program keeps the equations in echelon form, prunes on inconsistency, and at the end solves the
 system and re-checks the 47 blocks by counting.
 Agreement with the earlier program (moved-points-first variant): on 47 points with f = 35, 27, 25, 21, 19, 17 it completes with 0 solutions and EXACTLY the same numbers of search nodes
 (7, 38, 101, 648, 2,820, 20,608). Positive control: the known 48_7 with a fixed-point-free involution is found (95,963 nodes; the earlier program needed 1,724,151) and re-checked.
 It did not find the known 45_7, 49_7, 50_7 with an involution within 120 seconds (not counted; whether those have an involution with that number of fixed points I do not know).
 Gain for the open cases: none measured (f = 15 not finished in 120 seconds; equal node counts on the settled cases show that the bits are forced early in the other program as well).
 So q2lin.c serves as an independent confirmation of the six order-2 cases named above, not as a faster route.

## 14. Load reduction (2026-12-24 11:24 UTC)
 The machine was heavily loaded, so I reduced my share. A watcher (tools/twin_watch.sh, log out/twin_watch.log) stops the twin of a case once the other variant has settled it. By hand I stopped:
 both general runs for order 5 with f = 7 (a pure check of a reviewed and independently checked reduction; NOT finished, so that case rests on the reduction); the fixed-points-first variant
 for order 3 with f = 11 and order 2 with f = 15, 13, 11, 9, 7; the moved-points-first variant for order 2 with f = 1 and order 3 with f = 2. Reason for the choice: for orders 2, 3 and 5 the
 moved-points-first variant has settled every case with 12 or more fixed points so far, and the fixed-points-first variant the cases with few fixed points (order 5 with f = 2; order 7 with
 f = 5; for order 7 the fixed-points-first variant also settled f = 12 to 40 in the first batch, so the rule of thumb is only about orders 2, 3, 5). Every open case keeps one run, some two.
 Lines with "exit 143" in out/cases2.log are these stopped runs and mean nothing about the cases.

## 15. Two more exclusions by counting, without any search (2026-12-25 01:04 UTC) [by hand; the arguments are the nightly independent AI review's, rechecked by me line by line]
 Notation as in Section 9: f fixed points, n cycles, u long orbits with a fixed point (u <= 7n/6, and u is the sum of the a_x), b_x = 7 - p a_x fixed blocks through the fixed point x.
 The count compares the total number of incidences between fixed points and fixed blocks, which must be the sum of the b_x, with what the fixed blocks can supply.
 (a) Order 3, f = 14 (n = 11): sum of the b_x = 98 - 3u >= 98 - 36 = 62. Supply: at most 2 blocks consist of fixed points only (three such blocks, pairwise sharing at most one point, need at
     least 7 + 6 + 5 = 18 points), giving at most 14 incidences; a block containing a cycle has at most 4 fixed points per cycle and every cycle lies in at most one fixed block, giving at most
     4 * 11 = 44. Total at most 58 < 62. So order 3 with 14 fixed points is excluded by hand as well (the complete search of Section "second run" agrees).
 (b) Order 5 (fixed blocks: 7 fixed points, or 2 fixed points and a cycle; a_x <= 1, so b_x is 7 or 2):
     f = 12 (n = 7, u <= 8): sum of b_x >= 84 - 40 = 44; supply: at most 1 all-fixed block (two need 13 points): 7, plus 2 * 7 = 14 from cycle blocks: 21 < 44.
     f = 17 (n = 6, u <= 7): sum >= 119 - 35 = 84; supply: at most 2 all-fixed blocks: 14, plus 12: 26 < 84.
     f = 22 (n = 5, u <= 5): sum >= 154 - 25 = 129; supply: a fixed point lies on at most 3 all-fixed blocks (they need 6 further points each, of 21): at most 66 incidences, plus 10: 76 < 129.
     f = 2: the only possible fixed block is the two fixed points with a cycle, and there is at most one such block; but a fixed point needs 2 or 7 fixed blocks.
     So for order 5 only f = 7 needs more than counting (Section 8); the complete searches for f = 2, 12, 17, 22 remain as computational confirmation.
