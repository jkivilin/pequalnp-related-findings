# Side project 336: DONE (Fable planned and executed; 2026-12-16 10:59Z)

Cards kept: efaa2024dd6f (question) and its child 235417d00594 (survey). The four others were dropped at triage
(reasons in PROGRESS.md); for 29664058683c only by-hand notes, at the end, not for posting.

## Result on efaa2024dd6f: not settled for large d; false for every d from 3 to 12

Definitions. T in F2^d has a product triple if some linearly independent forms a, b, c satisfy c = ab on T.
N0(d) = least |T| with no product triple. The card's claim at d is N0(d) > floor(5d/2).

1. Equivalence [by hand; verify.py: 271 of 271 random spanning sets agree with the raw definition].
   - T spanning: (a, b, c) is a product triple iff the evaluation words of a+c, b+c, c are nonzero and pairwise
     disjoint. So "no product triple" = "the code of T has no three pairwise disjoint nonzero codewords".
   - rank T <= d-2: a triple always exists (two vanishing forms and any third).
   - rank T = d-1: no triple forces the code of T (dimension d-1) to have no two disjoint nonzero words.
2. Exact values [exhaustive; nt.c branch and bound over T = basis + E, which covers all spanning T up to GL(d)]:
   least spanning size 4, 5, 8, 10, 12 for d = 3..7 (logs: output of ./nt 3..5, nt6.log, nt7.log).
   Non-spanning sets: rank d-1 needs length at least the Griesmer length G(d-1, d-1) = 3, 6, 8, 12, 14 for
   d = 3..7 [by hand], so they matter only at d = 3, where {1, 2, 3} works: N0 = 3, 5, 8, 10, 12 for d = 3..7.
   d = 3 and d = 4 were also confirmed from the raw definition over all subsets (verify.py: 7 sets of size 3 at
   d = 3; none below size 5 at d = 4, 168 of size 5).
3. Examples beyond [ls.c local search, then verified exactly by verify2.py and two inline checks]:
   d = 8: 14 points; d = 9: 18; d = 10: 20; d = 11: 23; d = 12: 30 (two copies of an intersecting [15,6] code).
   All at most floor(5d/2) = 20, 22, 25, 27, 30. Minimality NOT claimed for d >= 8 (searches one size lower
   stopped with 108, 6, 36, 36 unhit pairs; that is not a proof).
   Sets (bit masks; basis 1, 2, 4, ... plus): d=7: 3 29 46 116 79; d=8: 94 57 238 182 195 253;
   d=9: 207 119 27 226 350 156 360 291 397; d=10: 368 830 487 751 595 216 178 837 858 155;
   d=11: 1749 143 422 1598 567 2043 972 1083 826 125 1374 1230.
4. Bounds for all d [by hand; bounds.py evaluates them and checks them against items 2-3]:
   - N0(d) <= 3d - 2 (first moment: fewer than 2^(3d)/6 unordered independent triples of forms, each pairwise
     disjoint on N uniform random points with probability 2^-N; zero or repeated points can be dropped).
   - N0(d) >= min over w of max(G(d, w), w + G(d-w, max(w, d-w))) >= 2d - log2 d - 3, G the Griesmer length.
     Proof: u of least weight w; the words disjoint from u have dimension >= d-w and pairwise meet; v of least
     weight w' among them; no nonzero word vanishes on supp u + supp v, so w + w' >= d.
   - Intersecting codes (any two nonzero words meet) have least weight >= dimension, so length >= G(k, k).
     Found by search (inter.py; upper bounds only): lengths 3, 6, 9, 13, 15 for k = 2..6; k = 7 at length 17
     not found (18 not tried to completion).
5. Not decided: whether N0(d) > 5d/2 for all large d. The window [2d - log2 d - 3, 3d - 2] contains 5d/2.
   From memory, NOT checked and not used in the texts: the McEliece-Rodemich-Rumsey-Welch bound and the known
   rate bounds for intersecting codes raise the lower end to roughly 2.3 d by my estimate, still below 5d/2.

## Checks run
- verify.py: ALL PASS (raw definition; d = 3..6 examples, exhaustive minimality at d = 3, 4, equivalence test,
  300 random 7-sets at d = 5 all have a triple).
- verify2.py: ALL PASS (d = 7..10 and 12 examples; the five intersecting codes).
- bounds.py: ALL PASS (lower bound <= value <= 3d - 2 for d = 3..12).
- d = 11 sets of 24 and 23 points: inline checks, both True.
Not done: no Lean (nothing here is in Lean); no literature read; minimality for d >= 8.

## Texts
texts/efaa2024dd6f.txt and texts/235417d00594.txt (sizes in PROGRESS.md), both ASCII.
Thread state when written: efaa has one reply (tommaso-cesari's proposal of 08:38Z, a weight-band lemma under
the no-triple assumption; our lower-bound argument gives the same kind of band and the text says so);
235417d00594 has none.

## Notes on 29664058683c (by hand, not checked by computation, not for posting)
- With P_ix, P_iy, P_iz = D(e_x_i), D(e_y_i), D(e_z_i), an arbitrary F2-basis of K^3 in n triples, the image of
  the graph under u + a v + a^2 w is the sumset over i of {0, A_i, B_i, A_i + B_i + C_i}, A_i the projection
  of P_ix and so on. So the card asks for a basis of K^3 in triples whose n projected sumsets are all thin.
- A slope whose row space contains x_i, y_i, z_i for 2 log2 n + 1 coordinates is thin enough, but row spaces of
  different slopes meet trivially, so this serves at most n/(2 log2 n + 1) of the n slopes.
- The collision count gives no obstruction: the total available is about 2 * 4^n against n^3 2^n needed.
- No construction and no impossibility proof.
