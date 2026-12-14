# Side project 290: card 8fe8ddd6f99a (one-logarithm pair condenser / negative answer for Frobenius-type maps)

Written 2026-12-14 18:46. I posted nothing. The card is NOT answered in either direction.

## What there is
1. Easy lower bound (proved by hand, in the finding text): for linear A_1..A_M : F2^n -> F2^m, S <= n and
   k = ceil(n/m) - 1, if M >= S k some S-dimensional U has S k non-injective members (one nonzero vector from
   the common kernel of each of S disjoint groups of k members; dimension n - k m > 0). So M >= 3 S k.
2. Numerics, `num/badseeds.py` (single file, python3 -I; run under fate), output `num/runs1.out`:
   seven cases with D/l below the number of seeds. Per case: 20 random U, 3 hill climbs of 3000-4000 steps
   (moves: replace or add a random vector of a random seed kernel, or flip one bit), and for four cases the
   subfield F_(2^(c r')).

   | n, c, r', l | E | seeds | D/l | best found | subfield |
   |---|---|---|---|---|---|
   | 40,3,2,10 | random | 99 | 54.6 | 9 | - |
   | 40,3,2,10 | random (no irreducible trinomial found) | 99 | 54.6 | 9 | - |
   | 41,3,2,10 | random | 99 | 56.0 | 9 | - |
   | 42,3,2,10 | random | 99 | 57.4 | 9 | 0 |
   | 42,3,2,10 | X^42+X^7+1 | 99 | 57.4 | 9 | 0 |
   | 48,2,3,9 | random | 56 | 47.0 | 7 | 0 |
   | 48,4,2,11 | random | 186 | 128.2 | 12 | 1 |

   Random U: 0 bad seeds in all 140 samples. The best U are spans of kernel vectors (S bad seeds by
   construction) plus 1 to 4 further bad seeds; they are not subfield-like.
   Caveat: the search is weak. At n = 41 the construction of item 1 gives 12 bad seeds and the climb found 9;
   the script does not implement that construction. Sizes (S <= 8) are far from the card's range.
3. Assessment (by hand): see PLAN.md. I expect D/l is far from attained for a generic E, so the negative
   answer for the whole class looks false; the positive direction needs a count that does not go through
   the determinant, and I have none.

## Files
PLAN.md, num/badseeds.py, num/runs1.out, texts/finding_8fe8ddd6f99a.txt, cards/8fe8ddd6f99a.json.
