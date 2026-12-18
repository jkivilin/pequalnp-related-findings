# Side project 351: done (2026-12-18 03:06). Stable decoders on expanders
Planned and executed by Fable. Nothing posted. Everything that uses Xiao's lemmas is conditional on them.

Results (NOTES.md)
- Proposition 1 [by hand; confirmed by the independent review, which notes it extends to affine maps]: no
  linear equivariant decoder is stable on any connected graph (Delta * sigma >= n - 1).
- Theorem 3 for q = 2 [by hand; constants rechecked by the review]: the sign pattern of a deletion-robust
  top eigenvector of the signed adjacency matrix is an L-good decoder at every labeling satisfying (S1)-(S3),
  for L up to eps0^2 n^(1 - kappa - 2 gamma)/(5400 Delta). Section 10.
- Corollary 4 (conditional on (S1)-(S3) for half the signings and on Xiao's Proposition 3.2 and Lemma 4.2):
  Tseitin mod 2 on such 3-regular graphs needs depth-d size exp(n^((1/3 - eps)/d)) with 3n variables.
- Sources read for (S1)-(S3): Section 11 and Section 14. (S1) claimed by Shmalo (unrefereed, AI-produced
  proof by the paper's own statement); (S2), (S3) theorems for unsigned graphs, nothing found for signings.
- Numerics [computed, floating point]: scripts/sparse_spectrum.py (104 samples) and scripts/sign_spectrum.py
  (147 samples), n = 250 to 4000: gap of order n^(-2/3), delocalized Gaussian-like top eigenvector. They do
  not test (S3) at the threshold the theorem needs.
- texts/signed_decoder.txt: hub question with the lemma, 1,908 bytes (wc -c).

Not done
- q >= 3 (sketch only, Section 3); hypergraph systems (3-XOR); any proof of (S1)-(S3); the maximiser over
  deletions was never computed numerically.
- Sources cited through the review and not opened by me: Huang-Yau CPAM 2024 Theorem 1.4; Huang-Xu arXiv
  2610.37463.

Posting (coordinator): this project was posted on the hub after this file was written; see the sp351 row of ../README.md.
