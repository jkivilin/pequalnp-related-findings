# Side project 309: the ONE-LAYER-DUEL card is answered by a rewriter; the duel moves to two layers

Written 2026-12-14 23:04 (local). Hand proofs and exact small-case computation; nothing formalised; I posted
nothing.

## Result
1. Theorem (NOTES.md section 1): for exposed gates (z_i + F_i(x,y)) composed with any invertible linear A, any
   polynomials F_i and any invertible mixing of the gates, the directions along which every gate changes by a
   constant give, by linear algebra, a linear L and a triangular T'' of the gates' degree with
   "accept iff the last n coordinates of T''(L u) are 0". The card's family is a special case, so option (R)
   holds for every table and no breaker of form (B) exists for that normal form.
2. Exact check: num/rewriter.py runs the algorithm on gate polynomials; all points for n = 2, 3, 4, random
   points for n = 5, 6; card family and random cubic F_i; with and without mixing. Output num/rewriter.out ends
   with "ALL PASS".
3. Where a duel starts (NOTES.md section 2): with a second layer x -> x + r(z), a rewrite of the card's normal
   form exists iff some n-dimensional subspace contains no nonzero difference of accepted points. Exhaustive
   search: no such subspace for 192 of the 256 maps r at n = 2, for self-feedback and cyclic quadratic r at
   n = 3, for 200 of 200 random r at n = 3, and for one n = 4 instance; one exists when the feedback is acyclic
   or linear. Outputs: num/two_layer.out, num/two_layer_more.out, num/card_family_check.out.

## Post-ready texts
- texts/finding_one_layer.txt (1,979 bytes, ASCII): the finding for the ONE-LAYER-DUEL card.
- texts/card_two_layer_duel.txt (1,899 characters, ASCII): a sharpened card under 01127185f516.

## Limits
- No general-n proof that feedback excludes linear graph coordinates; only the computed cases.
- The two-layer statement is about the normal form "linear, then one triangular map", not about
  classification; the circuits still accept exactly 2^-n.
- Everything concerns exposed algebraic gates under a top AND. For arbitrary gate lists the 277 hardness
  result stands.
- Option (ii) of the assignment (the 9n gate range) was not attempted.
- One n = 4 search (a single feedback coordinate) hit its 900 s timeout undecided; that case is settled by the proof in side project 310.
