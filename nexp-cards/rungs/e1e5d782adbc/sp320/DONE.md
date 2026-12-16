# Side project 320: the tail bound of e1e5d782adbc - partial results, the bound itself is NOT settled

Written 2026-12-15 12:56 (local). I posted nothing. NOTES.md has statements and proofs (R1-R9).

## Proved
- R1, random images: expected number of collinear ordered pairs of nonzero points of a random image is at most
  (2^n - 2) 16^n/(8^n - 2) <= 4^n; at most a 32/m fraction of images have 4^n/32 points with N - 1 >= m.
  Lean core: handin/random_images.lean (215 lines, 10,673 bytes; check twin 1.48 s, peak RSS 6,669,620 kB;
  SP320.pair_count and SP320.triple_count, standard axioms). The Markov step and the specialisation to K^3 are
  by hand.
- R2, random bases (aligned case), by hand: for n >= 7 the expected average of N - 1 over F2-independent pairs
  is at most 50.
- R3, exact rank formulas in the aligned case (by hand; num/formula.py ALL PASS, n = 3..7).
- R5, counting bound for "partial permutation plus rank rho" multipliers: at most C(n,2)^2/C(ceil(n/2^rho),2).
- R7, identity: sum of N over nonzero points = 2^-n (sum over K-planes of |S* meet P|^2 - |S*|^2); the dual
  Fourier form passed an exact check on three random images at n = 4 (num/rotate.py).
- R8, correction: F2-independence is not invariant under K-linear rotations of K^3; for a rotated aligned
  image the mean of N over F2-independent points is 7.03 / 8.70 / 11.05 at n = 5 / 6 / 7 (num/rotate.py).
  So my target (M1) of stage 1 was false as stated; the corrected target is (M1') in NOTES R9.

## Not proved
- e1e5d782adbc itself, for every image, in any form. No structured counterexample either.
- (M1'): heavy K-planes cover few points, and the mean of N outside them is poly(n).
- Any bound on the number of K-planes with |S meet P| >= n^c 2^n.

## Searches (all under fate)
- num/general.py, images in general position, n = 4, 5, 6 (num/general.out): random images mean(N-1) =
  0.90 / 0.94 / 0.96 (theory 0.87 / 0.94 / 0.97); best mean over F2-independent points 6.09 / 7.74 / 3.97.
  The n = 5 optimum has all letters on three K-lines (num/analyse.py): this is the effect of R8.
- num/three.py, the three-bases family with its own notion of independence, n = 6..12: running when this
  file was written; results will be appended to PROGRESS.md.

## Texts (bytes by wc -c, ASCII)
1926 texts/27718ce34332_random_bases.txt
1979 texts/e1e5d782adbc_partial.txt

Note (nightly review 12-16): the count "all but 3*3^n + 3*2^n" in 27718ce34332_random_bases.txt is an upper bound; the exact count is 3*3^n - 3*2^n + 1.
