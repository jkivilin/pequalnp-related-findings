# Exact affine mixtures on low-degree zero sets (working note)

Written 2026-12-12 11:07. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`mixture.py`, under fate); **paper** = read in
a fetched paper. Paper read: Cohen–Tal, "Two structural results for low degree polynomials
and applications", ECCC TR13-145 (`paper-cohen-tal/`), Theorems 1.1, 1.2, 1.3, 3.7, 3.8, 5.2.

## Verdicts

| item | verdict |
|---|---|
| (a) the mixture claim | **correct** (proved; exact on small cases) |
| "at least two U-cosets" (even weight) | correct |
| pair-then-point is uniform on V_U | correct |
| every good W-coset arises from exactly one pair | correct |
| the iteration, no loss | correct |
| parameters: k ≈ (N − 2t)/(t + 1) for quadrics, Ω((N/t)^(1/(d−1))) in general | correct |
| the transfer to depth-n^(1−δ) degree-d queries | correct, given the table's guarantee on every flat of dimension ≥ n^ε |
| (b) prior art | the **flat through every point, with exactly this inequality**, is Cohen–Tal Theorem 3.7. Their exact convex combination uses a **partition** and only reaches dimension Ω(n^(1/(d−1)!)/t^e) (Theorems 3.8, 1.3). The mixture at dimension Ω((N/t)^(1/(d−1))) is not in that paper; I found no other source for it (two searches; not a claim of novelty) |
| (c) toward linear depth | **not by flats**: the dimension is tight up to a constant (Cohen–Tal state tightness of Theorem 1.1; first-moment count here), so depth cN leaves only flats of constant dimension. The ceiling of the method is depth N^(1−o(1)) |

## 1. (a) The proof, step by step

Notation: V the common zero set of p_1 … p_t of degree ≤ d; U a direction space of dimension
i; a U-coset is good if it lies in V; V_U the union of the good U-cosets.

1. **Even number of good cosets.** In a complement of U (N − i coordinates), x is a good
   representative iff every coefficient c_(l,J)(x) of p_l(x + Σ y_j u_j), as a multilinear
   polynomial in y, vanishes. c_(l,J) has degree ≤ d − |J|; for |J| = d it is a constant, and it
   is 0 when some good coset exists. The indicator Π_(l, |J|<d) (1 + c_(l,J)) has degree
   ≤ t·Σ_(j<d) (d − j)·C(i, j) < N − i, and a polynomial of degree below the number of variables
   has an even number of ones. So a nonzero count is at least 2. **Correct.** (This is the
   Chevalley–Warning count of Cohen–Tal's Theorem 3.7.)
2. **Pair, then point.** Every good coset lies in the same number of pairs, so the point is
   uniform on V_U.
3. **Pairs and W-cosets.** Two distinct U-cosets x + U, x′ + U form one coset of
   W = U + ⟨x + x′⟩, and it lies in V. Conversely a good W-coset splits into exactly two
   U-cosets, both good. So for a fixed W the pairs with direction W correspond one-to-one to
   the good W-cosets, and given W the point is uniform on V_W.
4. **Iteration.** Uniform on V_U is a mixture, over W, of uniform on V_W, with weights
   proportional to the number of good W-cosets. Each V_W that occurs is nonempty, so step 1
   applies again while i + 1 < k. After k steps: a mixture of uniform V_(U_k), each a uniform
   mixture of k-flats in V. No comparison between different directions is needed. **Correct.**
5. **Parameters.** d = 2: the sum is 2 + i, so the condition is i < (N − 2t)/(t + 1). General d:
   the leading term is t·C(i, d − 1). d = 1: the condition is N − i > t, i.e. k = N − t, as it
   should be.

**Exact check** (script M1/M2). Random systems with a planted zero; the whole mixture tree,
in exact rational arithmetic: (N, t, d) = (6,1,2), (7,1,2), (7,2,2), (8,2,2), (8,1,3), three
systems each, up to 32,233 nodes: every count of good cosets is even, the pairs with a given
direction are exactly the good cosets of that direction, and the final law is exactly
uniform on V. Sampled branches for (9,1,2), (12,2,2), (14,3,2), (11,1,3): all counts even.
(My first run used larger full trees and hit my own time limit; these are the reduced
cases.)

**The transfer.** A leaf of a tree with t queries of degree ≤ d is such a V. If the table is
matched with probability 2^(−w)(1 ± o(1)) on every flat of dimension ≥ n^ε (20336211), the same
holds on V by averaging, as soon as k ≥ n^ε, i.e. t ≤ about N/n^(ε(d−1)). Correct.

## 2. (b) Prior art

Cohen–Tal (text of the report):
- Theorem 3.7: for polynomials of degrees d_1 … d_t and k the least integer with
  "n ≤ k + Σ_i Σ_(j<d_i) (d_i − j)·C(k, j)", "for every u0 ∈ F_2^n there exists a subspace U ⊂ F_2^n of
  dimension k, such that for all i ∈ [t], f_i restricted to u0 + U is a constant function. In
  particular, if d_1, …, d_t ≤ d then k = Ω((n/t)^(1/(d−1)))." This is the post's inequality and
  its "flat through each input".
- Theorem 3.8: "there exists a partition of F_2^n to affine subspaces, each of dimension
  Ω(n^(1/(d−1)!)/t^e), such that f_1, …, f_t are all constant on each part."
- Theorem 1.3 uses that partition to write a variety as a convex combination of flats ("we
  consider the partition of V(g_1, …, g_t) to affine subspaces"), and so needs affine extractors
  for dimension Ω(n^(1/(d−1)!)/t^e). After Theorem 1.2: "We do not know if the lower bound on the
  dimension in Theorem 1.2 is tight or not, and leave this as an open problem."
- Theorem 1.1 is stated to be tight by a probabilistic argument.
So the single flat is theirs; the exact mixture in the post replaces their partition by an
overlapping mixture and keeps the better dimension Ω((N/t)^(1/(d−1))). Applied to their Theorem
1.3 it would lower the dimension required of the affine extractor from n^(1/(d−1)!)/t^e to
(n/t)^(1/(d−1)). I did not find this stated anywhere (searches: one on the paper, two on
"convex combination of affine sources" for varieties). Related: Viola's and De–Watson's
"close to a convex combination of affine sources" for local and circuit sources is a
different statement (approximate, other sources). **Not a novelty claim**: the literature on
variety extractors after 2015 was not read.

## 3. (c) Linear depth

- **The dimension cannot be improved beyond a constant factor.** For quadrics: a random
  quadric vanishes on a fixed k-flat with probability 2^(−(1 + k + C(k,2))), and there are at
  most 2^((k+1)N) flats, so t random quadrics (with a planted zero) have no k-flat in their
  zero set once t·(k² + k + 2)/2 > (k + 1)·N, i.e. k above about 2N/t. The post's k is about
  N/t. For degree d the same count gives k ≤ about (d!·N/t)^(1/(d−1)). Cohen–Tal state the
  matching tightness for one polynomial.
  Script M3: random quadrics at N = 8, 10: largest flats of dimension 2–3, between the
  guaranteed k and the ceiling; and x_1x_2 = x_3x_4 = … = 1 is N/2 quadrics with a one-point
  zero set.
- **So at depth t = cN a leaf may contain only flats of constant dimension**, and no table
  guarantee on flats can be transferred. With the best conceivable table (flats of dimension
  n^(o(1))) the method reaches depth N^(1−o(1)) for d = 2 and N/k^(d−1) in general; with the
  present table (dimension n^ε) it reaches N^(1−ε(d−1)), as the post says.
- **What linear depth would need:** an argument on the variety itself. The present one uses,
  inside the leaf, a set on which the address is an affine image of free bits, so that the
  leaf circuit composed with it stays in ACC⁰ and the table's linear map is a bijection. On a
  variety with no large flats there is no such parametrisation by affine maps, and
  parametrisations of higher degree do not keep the table's linear map bijective. I see no
  way around this; whether a depth-cN tree with degree-2 queries and ACC⁰ leaves can avoid
  the table is **unsure**.
- Small sharpening available: use the individual degrees d_l (as in Theorem 3.7), which
  matters when most queries are parities and a few have higher degree.

## Script

`mixture.py`: M1/M2 the mixture tree, exactly; M3 tightness examples.

## Sources

- Cohen, Tal: https://eccc.weizmann.ac.il/report/2013/145/ (read; arXiv 1404.0654)
- Search pages only: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2015.680 ,
  https://arxiv.org/pdf/2205.13725 , https://eccc.weizmann.ac.il/report/2024/093/download

## Lean (2026-12-12 11:25)

pjscruggs posted a standalone Lean proof of the averaging inequality in 20336647 (OpenGoat question 23d71a52e785).
- It compiled here unchanged, with Lean 4.36.0 and Mathlib fc4f59e5: 0 errors, 0 warnings, and 8 axiom reports with only the standard axioms.
- The statements are `polynomial_transfer`, `quadratic_transfer` and `binary_quadratic_transfer`, and they match the prose. The proof uses minimum support (weight ≥ 2^(N−r)) in place of parity.
