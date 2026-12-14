# 291 plan: card 4c6a93b952a3 (asymmetric splice, syndrome colours, lists that see the whole blank)

Written 2026-12-14. Read: the card and its thread, the parent 5cfe17ebbb6e and its thread, 278's R6-R9.
Everything below is by hand and not verified by any program.

## Feasibility view
Low. I do not expect to settle the card. After working on both directions by hand I have a clear picture of
where the difficulty sits, two adversary classes that provably fail, and one adversary class that survives
every argument I have. Neither a proof nor a counterexample is in reach for me now.

## Notation
Blank (x, y), Hx = Hy. Palette P (a set of tags). For a blank B: G_P(B) = x sites whose list is inside P,
F_P(B) = y sites with no tag of P (density >= 1 - |P|/32 by the cap). A mid is a pair (x1, Y2) with
Hx1 != HY2 of one colour. It is P-reachable if some blank (X2, Y2) has x1 + X2 inside G_P(X2, Y2).
The pair exists for P iff some P-reachable mid (x1, Y2) and some blank (x1, y1) have y1 + Y2 inside
F_P(x1, y1). R_P(x1) = rows Y2 with (x1, Y2) P-reachable.

## What I found
A. The y side is cheap for the adversary (this is the ordering circle made exact).
   A1. If R_P(x1) lies in a cube Y*(x1) + cube(M(x1)) with |M| within the cap of P, the y lists "P tags on
       one site outside M where y1 differs from Y*, or on M if there is none" defeat every pair for P.
       (In the second case y1 and Y2 lie in the same cube and differ, as their syndromes differ.)
   A2. Same with windows: split the y sites into m > 32/|P| windows Z_i; if all rows of R_P(x1) have the
       same window bits <l, H_i Y^i> = e_i(x1) with sum_i e_i != <l, Hx1>, then "P tags on a window
       where y1 has the wrong bit" defeats every pair. Such row sets have density 2^-(m-1) in a coset.
   So Theorem S's order (choose a, then fix the first blank, then b) cannot be kept: for one target row
   a single tagged site suffices. A proof has to make x1 reachable from many rows at once.
B. Adversary classes that fail (proofs short, by hand):
   B1. Reachability decided by syndromes through a potential (mid reachable iff pi(Hx1) > pi(HY2)): a
       triangular form of 278's polynomial lemma R7 bounds such systems by sum_{i<=11} C(r,i).
   B2. A2 with full window syndromes (x1 determines all H_i Y^i): for a fixed x part X, rows with
       different window syndromes need sets G_P(X, Y) with degenerate pairwise intersections. With P the
       union of the two most common lists, density g >= 2/2081, and g^2 = 9.2e-7 > 2^-22, so by R6 some
       intersection has codimension <= 20; R7 over the colour class then gives a valid move. Refuted.
       (With one list, g^2 = 1/2081^2 < 2^-22 by 3 percent: the constants are that tight.)
C. The class that survives: A2 with ONE bit per window and l depending on x1. For a fixed X the condition
   on the x lists becomes: for every valid move a, Ha is outside the span of the window-syndrome
   differences H_i (Y + Y')^i over the rows Y, Y' whose blanks (X, Y), (X, Y') allow a. I can neither
   build x lists with this property for all palettes at once nor refute it. Row sets of density 2^-8 are
   allowed, far above what my counting can exclude (a common move a is shared by a 2^(-2.5 r) fraction).

## Proposal for the next step
A toy-model search (small N, random H, one palette) for x lists satisfying C, to see whether the surviving
class is consistent at all. One script, about 200 lines; value uncertain. Otherwise stop here and post the
note (A, B, C) as a partial finding.
