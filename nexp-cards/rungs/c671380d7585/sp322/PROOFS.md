# PROOFS 322 (steps S3, S4): statements and proofs written by hand

Status tags: [hand] proved here by hand; [cited: X] taken from source X (see NOTES.md);
[num] numerics; [conj] conjecture.

## 0. Notation and standard facts

V = F_2^m. For a flat (affine subspace) A of dimension D and g: A -> F_2: S_g = supp g, wt(g) = |S_g|,
deg g = degree of the algebraic normal form after any affine identification A = F_2^D (affine maps do not
change the degree). Every flat is identified with F_2^(dim) this way; "codim in A" is D - dim.
For a degree bound k on A put M = 2^(D-k) and ratio(g) = wt(g) / M.

- (F1) [cited: classical, MacWilliams-Sloane Ch. 13] a nonzero g of degree <= k on A has wt(g) >= 2^(D-k).
- (F2) [hand, standard] for e in dir(A), D_e g(x) = g(x) + g(x+e) has degree <= deg g - 1.
- (F3) [hand] restriction to a subflat does not raise the degree.
- (F4) [hand] if S_g lies in a flat B of codim c in A, then g|_B has degree <= deg g - c.
  Proof: choose coordinates with B = {x1 = ... = xc = 1}. For i <= c write g = x_i a + b with a, b free of
  x_i; g = 0 on {x_i = 0} gives b = 0 as a function, so b = 0 in the ANF. Hence every ANF monomial of g
  contains x1...xc, g = x1...xc h with h free of x1..xc, deg h = deg g - c, and g|_B = h.
- (KT) [cited: Kasami-Tokura 1970 via three secondary sources, NOTES.md Sec. 1] a nonzero g of degree <= k
  on A with wt(g) < 2 * 2^(D-k) has degree exactly k (else F1 gives wt >= 2^(D-k+1)) and its support lies
  in a union of at most 2 flats of codim >= k-2 in A.
- (KTA) [cited: Kasami-Tokura-Azumi 1976, Theorem 1, only as quoted in Abbe-Shpilka-Ye arXiv:2002.03317]
  if k >= 3 and g of degree <= k on A has wt(g) < 2.5 * 2^(D-k), then g vanishes on some flat of codim 2
  in A (read "linear" as "affine").

## 1. Reduction lemma (S3) [hand]

Lemma R. Let n >= 1 and f: F_2^(3n) -> F_2 with deg f <= n+2 and 0 < wt f <= 4^n. Put d = deg f,
A = affine hull of S_f, t = codim A, rho = wt f / 2^(3n-d).
(a) d in {n, n+1, n+2} and rho <= 2^(d-n) (so rho <= 1, 2, 4 respectively).
(b) g = f|_A has degree exactly d - t on A (dim 3n - t), wt g = wt f, the same ratio rho with respect to
    (3n - t, d - t), and S_g affinely spans A (g has no affine-linear factor on A).
(c) If t >= n/2, A alone covers S_f. Otherwise a cover of S_g by flats of A of codim (in A) >= n/2 - t is
    a cover of S_f by flats of codim >= n/2 in F_2^(3n).
(d) If d = n, S_f is a single flat of codim n.
Proof. (a) F1: 4^n >= wt f >= 2^(3n-d), so d >= n; rho = wt f / 2^(3n-d) <= 2^(2n-3n+d). (b) F4 gives
deg g <= d - t; conversely f = 1_A * G for any extension G of g with deg G = deg g, and 1_A is a product of t
affine forms, so d <= t + deg g. The ratio: 2^((3n-t)-(d-t)) = 2^(3n-d). If S_g were in a hyperplane of A,
the affine hull of S_f would be smaller than A. (c) codims add. (d) F1 equality case (classical).
Consequence: the card reduces to primitive g of degree k+2 on 2n+k variables with wt <= 4 * 2^(2n-2)
(case d = n+2, k = n - t) and covering flats of codim >= k - n/2 inside; only k > n/2 needs work.

## 2. Split lemma [hand]

Lemma S. Let g: A -> F_2, H0 an affine hyperplane of A, e in dir(A) \ dir(H0), H1 = H0 + e = A \ H0,
g0 = g|_H0, g1 = (D_e g)|_H1. Then
  S_g is contained in S_g0  union  (S_g0 + e)  union  S_g1,
deg g1 <= deg g - 1, wt g1 <= wt g; translating a flat of H0 by e gives a flat of H1 of the same dimension.
Proof. x in S_g cap H0 is in S_g0. For x in S_g cap H1: if g(x+e) = 1 then x+e in S_g0; otherwise
D_e g(x) = 1. Degree: F2, F3. Weight: g1(x) = 1 needs g(x) = 1 or g(x+e) = 1, and x -> x+e maps H1 onto H0,
so wt g1 <= |S_g cap H1| + |S_g cap H0| = wt g.

## 3. Unbalanced hyperplane [hand]

Lemma U. If S is a subset of A with S nonempty and S != A, some affine hyperplane H of A has
|S cap H| < |S| / 2.
Proof. Identify A with F_2^D. If every linear l != 0 split S evenly, then
s(l) = sum_{x in S} (-1)^(l.x) = 0 for all l != 0, and Fourier inversion
1_S(y) = 2^-D sum_l s(l) (-1)^(l.y) = |S| / 2^D is constant, so S is empty or A. Otherwise take the lighter
side of an uneven l.

## 4. Theorem A: ratio <= 2 [hand, using KT]

Theorem A. Let g: A -> F_2 (dim A = D) with deg g <= k, k >= 2, 0 < wt g <= 2 * 2^(D-k), and
0 <= c <= k-2. Then S_g is covered by at most 4c + 2 flats of A, each of codim >= c in A.
Proof. Induction on c. c = 0: A. Let c >= 1 (so k >= 3). If wt g < 2 * 2^(D-k): KT gives <= 2 flats of
codim >= k-2 >= c. Otherwise wt g = 2^(D-k+1) <= 2^(D-2) < 2^D, so Lemma U gives H0 with
|S_g cap H0| < 2^(D-k). Then g0 = g|_H0 (dim D-1, degree <= k) has weight < 2 * 2^((D-1)-k): if g0 != 0,
KT gives <= 2 flats of H0 of codim >= k-2 in H0, i.e. >= k-1 >= c in A; add their translates by e (<= 2 more).
g1 = (D_e g)|_H1 has degree <= k-1 and weight <= 2^(D-k+1) = 2 * 2^((D-1)-(k-1)); c-1 <= (k-1)-2; by
induction g1 (if nonzero) needs <= 4(c-1) + 2 flats of H1 of codim >= c-1 in H1, i.e. >= c in A. By
Lemma S these cover S_g. Total <= 4 + 4(c-1) + 2 = 4c + 2.

Corollary A (card, unconditional apart from KT). For n >= 2, every f: F_2^(3n) -> F_2 with deg f <= n+2,
0 < wt f <= 4^n and wt f <= 2 * 2^(3n - deg f) has its support covered by at most 4*ceil(n/2) + 2 flats of
codim >= n/2. This is every admissible f except those with deg f = n+2 and 2^(2n-1) < wt f <= 2^(2n).
Proof. Lemma R(a),(d): d = n is one flat. For d in {n+1, n+2} with ratio <= 2 apply Theorem A on
A = F_2^(3n), k = d, c = ceil(n/2) <= n - 1 <= d - 2 (n >= 2).

## 5. Theorem A': ratio < 2.5 [hand, using KT and KTA as quoted]

Theorem A'. Same as Theorem A with "wt g < 2.5 * 2^(D-k)" in place of "<= 2 * 2^(D-k)" (k >= 3 at every
node is guaranteed by c <= k-2 and c >= 1).
Proof. As in Theorem A; at a node with 2 * 2^(D-k) <= wt g < 2.5 * 2^(D-k), KTA gives a codim-2 flat F0
of A with g = 0 on F0. The three affine hyperplanes of A containing F0 each meet S_g in exactly one of the
three other cosets of dir(F0), so their intersections with S_g sum to wt g; the smallest is
<= wt g / 3 < 2^(D-k). Continue as in Theorem A (g0 has ratio < 2, g1 has weight <= wt g < 2.5 * 2^(D-1-(k-1))).
Corollary A'. The card holds (<= 4*ceil(n/2) + 2 flats) for every admissible f with
wt f < 2.5 * 2^(3n - deg f). Open after this: deg f = n+2 and (5/8) 4^n <= wt f <= 4^n.

## 6. Theorem B: conditional full answer [hand]

Hypothesis LH(delta, R) [conj]: for every flat A (dim D), every g: A -> F_2 whose support affinely spans A,
with deg g <= k, k >= R and 2 * 2^(D-k) < wt g <= 4 * 2^(D-k), some affine hyperplane H0 of A has
|S_g cap H0| <= wt g / 2 - delta * 2^(D-k-1)
(equivalently |sum_{x in S_g} (-1)^(l(x))| >= delta * 2^(D-k) for some non-constant affine l; equivalently
ratio(g|_H0) <= ratio(g) - delta with respect to (D-1, k)).

Theorem B. Assume LH(delta, R). Let g: A -> F_2 with deg g <= k, 0 < wt g <= 4 * 2^(D-k), and c >= 0 with
k - c >= max(R - 1, 2). Then S_g is covered by at most T(c) = (2c+1)^ceil(2/delta) * (4c+2) flats of codim >= c.
For the card (A = F_2^(3n), k = deg f <= n+2, c = ceil(n/2)), n >= 2R gives a cover by at most
(n+2)^ceil(2/delta) * (2n+6) flats of codim >= n/2, i.e. poly(n) for constant delta.
Proof. Let rho_j = 2 + j*delta and T_j(c) the maximal cover size for ratio <= rho_j. Theorem A gives
T_0(c) <= 4c + 2. For ratio in (rho_{j-1}, rho_j], c >= 1: if S_g lies in a hyperplane H of A, use g|_H
(degree <= k-1 by F4, same ratio, c -> c-1, k -> k-1). Otherwise LH gives H0 with ratio(g0) <= rho_{j-1};
cover g0 inside H0 with codim >= c-1 (T_{j-1}(c-1) flats; degree bound k stays, so k - (c-1) grows), add the
translates (same number), and recurse on g1 = (D_e g)|_H1 (degree <= k-1, ratio <= rho_j, c-1). Lemma S.
So T_j(c) <= T_j(c-1) + 2 T_{j-1}(c-1), T_j(0) = 1, hence T_j(c) <= 1 + 2c T_{j-1}(c) <= (2c+1)^j (4c+2).
Along every branch k - c does not decrease, so LH is only used with k >= c + (k0 - c0) >= R and Theorem A
only with c <= k-2. j <= ceil(2/delta).

## 7. Energy criterion for LH [hand]

Lemma E. Let g on A (dim D) have degree <= k, support S affinely spanning A, w = wt g = rho M with
M = 2^(D-k), rho <= 4, and additive energy E(S) = #{(a,b,c,d) in S^4 : a+b = c+d} >= eta M^3. If
rho^4 2^-k <= eta / 2, then some non-constant affine l has |sum_{x in S} (-1)^(l(x))| >= M sqrt(eta / (2 rho)),
so LH holds at g with delta = sqrt(eta / (2 rho)) >= sqrt(eta / 8).
Proof. With s(l) = sum_{x in S} (-1)^(l.x): sum_l s(l)^4 = 2^D E(S) and sum_l s(l)^2 = 2^D w. Then
sum_{l != 0} s(l)^4 = 2^D E(S) - w^4 >= 2^D M^3 (eta - rho^4 M / 2^D) = 2^D M^3 (eta - rho^4 2^-k) >= 2^D M^3 eta/2,
and sum_{l != 0} s(l)^4 <= max_{l != 0} s(l)^2 * 2^D w. So max s(l)^2 >= M^3 eta / (2w) = M^2 eta / (2 rho).
No l != 0 is constant on S (S spans A), and the lighter side of {l = 0}, {l = 1} has (w - |s(l)|)/2 points.

Dense-flat criterion DF(c, j) [conj]: some flat F of A with dim F <= D - k + j has |S cap F| >= c M.
DF(c, j) gives E(S) >= E(S cap F) >= |S cap F|^4 / |F| >= c^4 2^-j M^3 (Cauchy-Schwarz; B + B lies in dir F
for B in F). Hence DF(c, j) at all nodes with k >= j + 9 + 4 log2(1/c) implies LH with
delta >= c^2 2^(-j/2) / (2 sqrt 2), and Theorem B applies.

## 8. LH fails at degree 4 [hand, values checked numerically]

Example Q. m = 4 mu, q1 = x1x2 + ... + x_{2mu-1}x_{2mu}, q2 the same form on the other 2mu variables,
g = q1 q2, k = 4. |S| = (2^(2mu-1) - 2^(mu-1))^2, M = 2^(4mu-4), ratio = 4 (1 - 2^-mu)^2 (in (2, 4) for
mu >= 3; 2.25 for mu = 2). S = S1 x S2 spans F_2^m. s(l1, l2) = s1(l1) s2(l2) with s_i(0) = |S_i| and
|s_i(l)| = 2^(mu-1) for l != 0 (q_i bent). The largest non-trivial |s| is |S1| 2^(mu-1), so
delta(g) = 2^(2-mu) (1 - 2^-mu) -> 0. [num] mu = 2: delta 0.75; mu = 3: delta 0.4375, ratio 3.0625
(src/s4_lh_search.py A). So LH(delta, 4) is false for every delta > 0: LH can only hold from some degree
R >= 5 on. This does not touch the card: by Lemma R such cores carry n - 2 linear factors.

## 9. Vanishing flats give light hyperplanes [hand]

Lemma V. Let g on A (dim D), support S affinely spanning A, w = wt g = rho M (M = 2^(D-k)), and let g
vanish on a flat F0 of codim a in A (S cap F0 empty; a >= 2 since S spans A). Then some affine hyperplane
H0 of A containing F0 has |S cap H0| <= w (2^(a-1) - 1) / (2^a - 1), i.e. ratio(g|_H0) <= rho (2^a - 2)/(2^a - 1)
with respect to (D-1, k); so LH holds at g with delta = rho / (2^a - 1) > 2 / (2^a - 1) when rho > 2.
Proof. The affine hyperplanes of A containing F0 = p0 + W are H_lam = {x : lam(x - p0) = 0} for the 2^a - 1
nonzero functionals lam on A_dir / W. A coset p0 + u + W with u != 0 lies in H_lam iff lam(u) = 0, which holds
for exactly 2^(a-1) - 1 of them. S misses F0, so sum_lam |S cap H_lam| = (2^(a-1) - 1) w; take the minimum.
The lighter side bound w/2 - |S cap H0| >= w / (2 (2^a - 1)) = (rho/(2^a - 1)) M / 2.

Hypothesis VF(a, R) [conj]: every g as in LH(., R) (support spans A, deg g <= k, k >= R,
2 * 2^(D-k) < wt g <= 4 * 2^(D-k)) vanishes on a flat of codim <= a in A.
Corollary V. VF(a, R) implies LH(2/(2^a - 1), R), hence (Theorem B) the card with at most
(n+2)^(2^a - 1) (2n + 6) flats of codim >= n/2 for n >= 2R. Known instances: KT gives VF(2) for ratio < 2
(k >= 4), KTA Thm 1 is exactly VF(2) for ratio < 2.5 (k >= 3). Conversely, if S lies in a union of p flats
F_1..F_p each of codim >= p, then S misses a flat of codim p: pick greedily linear l_i vanishing on dir F_i
and independent of l_1..l_(i-1) (possible as codim F_i >= i), and take {l_i(x) != l_i(F_i) for all i}.
So VF(a) is what a "few flats" structure theorem for ratio <= 4 would give.
