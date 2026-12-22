# SP420 done (queue item 10)
2026-12-22 11:42:37 UTC, Fable (AI model); second version after review (first: DONE-v1.md). Nothing new mathematically; two gaps of the sp412
catalogue closed with written proofs.
1. [proved here, classical method] For IP_m(x, y) = [sum x_i y_i = 0 mod m] on t pairs, any m >= 2,
   gamma_m = cos(pi/(2m)): every rectangle A x B has | #ones - |A||B|/m | <= (1 - 1/m)(2 gamma_m)^t
   sqrt(|A||B|) (folklore: the spectral argument mod m). So the density of ones on any
   rectangle deviates from 1/m by at most gamma_m^t under the uniform distribution; standard
   discrepancy is O(m gamma_m^t) under the balanced distribution (not under the uniform one,
   where the function is unbalanced for m >= 3); public-coin randomized complexity is at
   least t log2(1/gamma_m) - log2(4m) - 1 at error below 1/(2m), i.e. Omega(t / m^2), and
   Omega(t / (m^2 log m)) at error 1/3. [computed] norm bound checked for m <= 9, t <= 6; rectangle inequality
   exhaustively for m <= 5, t <= 3.
2. [proved here, immediate] Number on the forehead, k parties, any partition: D_k(W_G, P) <=
   (min_j a_j) ceil(log2 |G|) + 1, a_j = number of maximal blocks of party j's forehead positions.
Files: NOTES.md, tools/normcheck.py, out/normcheck.out.
For the reviewer: the extension of Lemma 1 from odd primes to every m >= 2; the constants in
Corollary 3.
