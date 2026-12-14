# Side project 310: quadratic self-feedback leaves no linear graph coordinates, for every n

Written 2026-12-14 23:09 (local). Hand proof, validated numerically; not formalised; I posted nothing.

## Result (NOTES.md)
For n >= 2, any nonempty set I of feedback coordinates and any table c with c(i) != i, r_j(z) = z_j z_c(j) on I
and 0 elsewhere: the accept set S = {z_j = (x_j + r_j(z)) y_j} is not a graph over any 2n linear coordinates;
every n-dimensional subspace contains a sum of two different points of S. So the one-layer normal form
("linear L, then b -> b + Phi(a)") does not exist for these circuits, for any Phi.
Proof in three steps: such a subspace is a graph {(alpha c, beta c, c)}; membership in S decouples over
coordinates; the choices c = e_i, e_k, e_i + e_k (k = c(i)) force contradictory entries of alpha and beta.

## Checks (num/proof_check.py, num/proof_check.out)
Coordinate lemma against brute force (64 cases); 18,000 random (alpha, beta, table) for n = 2..7 with the pair
found and verified directly; all 768 cases at n = 2.

## Post-ready text
texts/finding_feedback_theorem.txt (1,992 bytes, ASCII).

## Limits
- Feedback without the factor z_i (for example r_1 = z_2 z_3) is not covered; at n = 3 it has linear graph
  coordinates (309 search).
- One normal form only; nothing about classification or other rewrite systems.
- Option (b) (the 9n range) was not attempted.
