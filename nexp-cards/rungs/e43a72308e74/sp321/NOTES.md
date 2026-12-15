# 321: heavy K-planes of an image - notes (executor)

Setting as in PLAN.md section 2 and 320 NOTES. Aligned case, letter-line coordinates: B = (b_1..b_n) an F2-basis
of K, e(I) = sum_{k in I} b_k, S = {(e(I1), e(I2), e(I3)) : I1, I2, I3 pairwise disjoint}. Sets and 0/1 vectors
of F2^n are identified; |u| = weight; M_t = matrix of multiplication by t in B (so e(M_t u) = t e(u)).
  R(t) = sum over u with u & M_t u = 0 of 2^(-|u| - |M_t u|),      L(t) = #{u : u & M_t u = 0}.
D = {(u, v) : u & v = 0} (the support patterns of the heavy plane A3 = 0), weight w(u, v) = 2^(-|u|-|v|);
sum over D of w = 2^n (product over coordinates of 1 + 1/2 + 1/2).
Status labels: [hand] proof written here; [Lean] machine-checked; [num] numerics only.
Exhaustive check of L1-L6 and L9: num/s3check.py, n = 3..6, every t, bases polynomial / normal-I (n=4) / two random:
ALL PASS (num/s3check.out).

## L1. Pair planes are weighted line counts of a heavy plane [hand; num L1]
For i != j and t in K: |S meet {A_i = t A_j}| = 2^n R(t). (By the symmetry of the three letter lines all three pair
types give the same function R; t = 0 and t = infinity are the three heavy planes A_i = 0 with 3^n points.)
Proof (i, j = 2, 3): a point lies on the plane iff t e(I3) = e(I2), i.e. I2 = M_t I3. So the points are: u = I3
with u & M_t u = 0, I2 = M_t u, and I1 any subset of the complement of u + M_t u: 2^(n - |u| - |M_t u|) choices.
Reading: the plane A2 = t A3 is spanned by the axis K e_1 and the line l_t = {(0, tX, X)} of the heavy plane A1 = 0;
its points fibre over the L(t) points of S on l_t with fibre 2^(n - |support|). So R(t) is the w-weighted, and L(t)
the plain, number of points of D on the K-line {v = t u} of K^2 (origin included).
Self-duality [hand; num rt.py "dual formula" for all t, n <= 12]: R(t) = sum over lam in K of
[g(lam) & g(lam t) = 0] 2^(-|g(lam)| - |g(lam t)|), g(e) = (Tr(e b_k))_k; this is R for M_t^T (the matrix of t in
the trace-dual basis). Proof: the plan's Fourier formula for the plane (0 : 1 : t).

## L2. Sum rule [hand; num all t, n <= 20]
R(0) = (3/2)^n, R(1) = 1, sum_{t in K} R(t) = 2^(n+1) - (3/2)^n, hence sum_{t != 0} (R(t) - 1) = 2^n - 2 (3/2)^n + 1.
Proof. R(1): u & u = 0 forces u = 0. R(0) = sum_u 2^-|u|. For u != 0, t -> M_t u is a bijection K -> F2^n, so
sum_t [u & M_t u = 0] 2^(-|u|-|M_t u|) = 2^-|u| sum_{v & u = 0} 2^-|v| = 2^-|u| (3/2)^(n-|u|); summing over u != 0
gives 2^n - (3/2)^n; u = 0 gives q.
Also sum_{t != 0} L(t) = 3^n - 2^n (same argument without weights).

## L3. Second moment [hand; num exact for all t, n <= 6]
M2 := sum_{t != 0} R(t)^2 = 3 2^n + 1 - 4 (3/2)^n + sum_{c != 0} Q(c),
Q(c) = sum over u, v != 0 with u & v = 0 and M_c u & M_c v = 0 of 2^(-|u| - |v| - |M_c u| - |M_c v|),
Q(1) = (3/2)^n - 2 (5/4)^n + 1.
Proof. Expand R(t)^2 = sum_{u, u'} f_t(u) f_t(u'). Both zero: q - 1. Exactly one zero: 2 sum_{t != 0}(R(t) - 1).
Both nonzero: put c = e(u')/e(u), so u' = M_c u; as t runs over K*, v = M_t u runs over F2^n \ 0 and
M_t u' = M_c v. Q(1) is the sum over disjoint nonzero u, v of 4^(-|u|-|v|).
Reading: sum_c Q(c) = sum over p in D** of w(p) * sum_{c != 0, cp in D**} w(cp), D** = points of D with both
coordinates nonzero: the w-weighted collinear-pair mass of the heavy plane, i.e. the weighted analogue of the
N-sum of e1e5 one dimension down. Heuristic (random multiplication): Q(c) ~ 1 on average, so M2 ~ 4 2^n.

## L4. The unweighted version is N on the heavy plane [hand; num n <= 6]
sum_{t != 0} L(t)^2 = 2 3^n - 3 2^n + 1 + sum over the points p of S with A3 = 0, A1 != 0, A2 != 0 of N_S(p).
Proof: as L3 without weights; for such p, a p in S iff a p in D**, so the collinear-pair count is N_S.

## L5. Unit columns force heavy pair planes [hand; num n <= 6]
Let t != 0, 1, U = U(t) = {k : column k of M_t is a unit vector}, t b_k = b_sigma(k) for k in U (sigma is injective
because M_t is). Then
  R(t) >= Z(t) := sum over I in U with I & sigma(I) = 0 of 4^-|I|  >=  (1.2)^|U|,
and Z(t) = (5/4)^|U| if sigma(U) & U = 0.
Proof. For I in U, M_t 1_I = 1_sigma(I), weight 4^-|I|; disjointness is I & sigma(I) = 0. Z(t) is the
independence polynomial at x = 1/4 of the graph G on U with edges {k, sigma(k)} (sigma(k) in U); G has maximum
degree 2 and no loops (sigma(k) = k means t = 1), so it is a disjoint union of paths and cycles and Z is the product
over components. Path with m vertices: Z_m = Z_(m-1) + Z_(m-2)/4, Z_0 = 1, Z_1 = 5/4, so Z_m >= lam^m with
lam = (1 + sqrt 2)/2 = 1.2071 (induction, lam^2 = lam + 1/4). Cycle with m >= 3 vertices:
Z = lam^m + lam'^m, lam' = (1 - sqrt 2)/2, so Z >= lam^m (1 - (3 - 2 sqrt 2)^3) >= 0.9949 lam^m; a 2-cycle is one
edge, Z = 3/2 >= lam^2. At most |U|/3 cycles of length >= 3, so Z >= (0.9949^(1/3) lam)^|U| >= 1.2^|U|.
No edges: Z = (1 + 1/4)^|U|.

## L6. Few multipliers have many unit columns [hand; num n <= 6]
sum over t != 0, 1 of |U(t)| = n (n - 1); hence #{t != 1 : |U(t)| >= d} <= n (n - 1)/d.
Proof: t b_k = b_j holds for exactly one t (namely b_j / b_k), and t = 1 iff j = k.
With L5: the unit-column mechanism gives R(t) >= 1.2^d for at most n(n-1)/d multipliers; it explains the top of the
spectrum in the polynomial and normal bases (num/rt.out: LB/R = 0.88-1.0 for the top t).

## L7. Random bases: the pair-plane second moment is O(2^n) [hand]
For B uniform among the F2-bases of K and n >= 10: E_B[M2] <= 5.51 * 2^n.
Proof. By L3 it suffices to bound E_B[sum_{c != 0, 1} Q(c)]. Fix disjoint nonzero u, v (so u != v, independent)
and c not in {0, 1}. Write beta: F2^n -> K for the coordinate isomorphism (uniform), X = beta(u), Y = beta(v),
W = span(X, Y). (A) If cW meets W only in 0, then X, Y, cX, cY are independent and, conditionally on (X, Y),
(M_c u, M_c v) = (beta^-1(cX), beta^-1(cY)) is uniform among the pairs (a, b) with u, v, a, b independent
((2^n - 4)(2^n - 8) of them; GL(F2^n) fixing u, v acts transitively on them). The sum over all (a, b) of
[a & b = 0] 2^(-|a|-|b|) is 2^n, so the conditional expectation of the Q-term is at most 2^n/((2^n-4)(2^n-8)).
(B) Otherwise c = w'/w with w != w' in W \ 0: at most 6 values of c, and the Q-term is at most 1/4 (M_c u, M_c v are
nonzero). Hence E[sum_{c != 0,1} term] <= 6/4 + (2^n - 2) 2^n/((2^n - 4)(2^n - 8)) <= 2.51 for n >= 10, and
E sum_{c != 0, 1} Q(c) <= 2.51 * sum_{(u,v) disjoint nonzero} 2^(-|u|-|v|) <= 2.51 * 2^n. Add Q(1) < (3/2)^n and
3 2^n + 1 - 4 (3/2)^n.
Measured M2/2^n for random bases: 3.59 (n=10), 3.77 (12), 3.87 (14), 3.93 (16), 3.96 (18), 3.98 (20).

## L8. Markov step: the second moment controls heavy pair planes [hand]
For every basis and T > 0: sum over t != 0 with R(t) >= T of R(t) <= M2 / T. Hence the pair planes A_i = t A_j,
t != 0, infinity, with ratio >= T contain together at most 3 * 2^n * M2 / T points of S.
Consequences. (a) If M2 <= C 2^n (conjecture C2 below), the pair planes of ratio >= T hold at most 3C 4^n / T points:
(i) of (M1') holds for the pair planes with any threshold T > 192 C (with the three (3/2)^n planes, 3 * 3^n points,
set aside). (b) With L7 and Markov over bases: for all but a 1/s fraction of bases, the pair planes of ratio >= T
other than the three hold at most 16.6 s 4^n / T points; e.g. T = n, s = sqrt n gives a 16.6/sqrt(n) fraction.

## L9. The low-weight part is polynomial for every basis [hand; num exact n <= 6, every w]
Split R(t) = R_<=w(t) + R_>w(t) by |u| + |M_t u| <= w or > w. The graphs C_t = {(u, M_t u)}, t in K*, together with
F2^n x 0 and 0 x F2^n, partition F2^(2n) \ 0 (the Desarguesian spread in coordinates B). So
sum_{t != 0} (R_<=w(t) - 1) = sum_{2 <= j <= w} C(n, j) (2^j - 2) 2^-j < n^w, and #{t : R_<=w(t) >= T} < n^w/(T - 1).
So a multiplier can be heavy for more than n^w/T values only through pairs of total weight > w; every such pair
contributes at most 2^-w. (This is all that the spread property gives by itself: Markov per weight class.)

## F1. Heavy pair planes without unit columns: the structural conjecture of S3c is false as stated [num]
At n = 18 (polynomial basis, x^18 + x^7 + 1) 138 multipliers have R >= 8; besides x^(+-j) they include
x^a (1 + x^b) (columns of weight 2, no unit column), e.g. R(x (1 + x^9)) = 11.0, R(x^-1 (1 + x^2)) = 11.4, and their
inverses x^-a/(1 + x^b) (dense columns, minimum column weight up to 11; R(t) = R(1/t)). So "R(t) >= T implies M_t is a
partial permutation on all but r(T) columns modulo a small subspace" fails: sums of two shifts are heavy, and M_t for
the inverse is far from any partial permutation plus low rank.
Random k-sparse t in the polynomial basis, median R over 12 samples (num/sparse.out):
  n:    12    14    16    18    20    22    24
  k=2: 3.08  3.66  2.58  7.26  7.16  6.70  6.82
  k=3: 2.08  2.27  2.14  3.06  3.74  4.25  2.62
  k=4: 1.92  2.16  2.08  2.49  2.40  2.34  2.38
Heuristic (not proved): if all columns of M_t have weight <= k and behave randomly otherwise,
R(t) ~ max over a of C(n, an) 2^(-(k+1) a n) (1 - a)^(k a n) = exp(n * h_k), h_k ~ 2^-(k+1); then the C(n, k) k-sparse
multipliers with k up to about log2(n / log n) have R >= n^c, a quasi-polynomial number. (The heuristic
overestimates: for k = 1 it gives e^(1/4) = 1.284 per coordinate against the exact 1.207 of L5; for k = 2 it predicts
about 20 at n = 24 against the measured median 6.8, max 13.) Their total mass is still
tiny: at n = 18 the multipliers with R >= n carry 0.0017 * 2^n of the total 2 * 2^n.
At n = 20 (num/rt_detail20.out) the 26 multipliers with R >= n are all x^(+-j), j <= 13 (unit-column family, count
2(n - 7)); the sparse ones lie between 8 and n (342 multipliers with R >= 8).
So the right target is a mass bound (L8), not a count bound.

## C2. Conjecture (pair planes, aligned case)
There is an absolute constant C such that for every n and every F2-basis B of K = GF(2^n):
  M2(B) = sum over t in K* of R_B(t)^2 <= C 2^n.
Equivalently (L3): the w-weighted collinear-pair mass sum_c Q(c) of the heavy plane is O(2^n). By L8 it implies (i) of
(M1') for all pair planes with a constant threshold. Evidence [num]: M2/2^n for random bases 2.8 .. 3.98 (n = 6..20,
increasing towards about 4, the random-multiplication value); polynomial basis 2.96, 3.40, 3.91, 3.92, 4.00, 4.03,
4.12, 4.09 (n = 6..20); type-I normal 3.87 (10), 4.06 (12), 4.13 (18); subfield tensor bases {gamma^i theta^j} and polynomial bases
of other primitive elements (num/structured.out): 3.88-3.97 (n = 12), 3.98-4.03 (n = 16); hill-climbing over bases
(num/m2climb.c, num/m2climb.out, single-element moves): best 3.43 (n=8), 3.91 (10), 4.06 (12); no t with R >= n.
Proved: for random bases in expectation (L7); the low-weight part for all bases (L9); the unit-column part (L5, L6).
Open: a bound for all bases. The obstacle is the same as in e1e5: excluding exponentially many t with a modest excess
of medium-weight disjoint pairs (u, M_t u) needs more than the spread property and Markov per weight.

## L10. All planes, aligned case: an exact variance identity, and (i) for random bases [hand; num exact n <= 8]
(V) For every image S (|S| = 4^n, 0 in S): sum over all K-planes P of (|S meet P| - q)^2 = q (sum_{s in S*} N(s) - (q-1)^2).
Proof: identity (P) (Lean: SP321.plane_identity) with sum_P |S* meet P| = (4^n - 1)(q + 1) and #planes = q^2 + q + 1;
the constant terms collapse to -q (q-1)^2.
(H) Aligned case, heavy planes A_j = 0 removed (each holds 3^n points):
  E2 := sum over the other planes of (|S meet P| - q)^2
      = q N_off + 3 q V_L + 2q(q-1)^2 + 3q(q-1) - 6q(3^n - q) + 3(3^n - q)^2/(q-1),
  N_off = sum of N(s) over the points with A1, A2, A3 all nonzero (= the F2-independent points of 320),
  V_L = sum_{t != 0} (L(t) - 1 - m)^2, m = (3^n - 2q + 1)/(q - 1) (variance of the line counts in a heavy plane)
      = sum over the points p of a heavy plane with both coordinates nonzero of N_S(p), minus (3^n - 2q + 1)^2/(q - 1).
Proof. Split sum N into N_off and the heavy points. For s in the plane A3 = 0, a s in S iff a s is in that plane,
so N(s) = |S* meet K s|; summing over the three planes (axes counted twice) gives
3 sum_{t != 0} (L(t) - 1)^2 + 3 (q - 1)^2. Insert in (V), subtract 3 (3^n - q)^2, and write
sum (L - 1)^2 = V_L + (3^n - 2q + 1)^2/(q - 1) (L2). The second form of V_L is L4.
num/s4check.py checks (V) and (H) exactly (spectrum from bin/spec, N and L counted directly), n = 4..8, polynomial
and random basis: ALL PASS (num/s4check.out).
Consequence (deterministic, every aligned basis). For T >= 4 the planes other than the three with |S meet P| >= T q
hold at most 2 E2/(T q) points of S (|S meet P| <= (T/(T-1)^2)(|S meet P| - q)^2/q). So (i) of (M1') follows from
N_off <= C 4^n together with V_L <= C 4^n. The first is (ii)-type (mean N off the heavy planes O(1)); the second asks
that the N-sum over the interior of a heavy plane exceed its mean-field value (3^n - 2q + 1)^2/(q - 1) ~ 4.5^n by at
most C 4^n, a weaker demand than a bound on N there.
Random bases. E_B V_L <= 7 * 3^n + 11 (9/4)^n for n >= 7: for p = (e(u), e(v), 0) and c outside the at most 6
degenerate ratios of span(e(u), e(v)) other than 1, (M_c u, M_c v) is uniform among the (q-4)(q-8) pairs completing
u, v to an independent set (as in L7), and at most d = 3^n - 2q + 1 of them are disjoint and nonzero; so
E N_S(p) <= 7 + (q - 2) d/((q-4)(q-8)), and E V_L <= 7d + d^2 [(q-2)/((q-4)(q-8)) - 1/(q-1)]
= 7d + d^2 (9q - 30)/((q-1)(q-4)(q-8)). With 320 R2 (by hand there: E_B N_off <= 51 * 4^n for n >= 7) this gives
E_B E2 <= 53 * 8^n + 21 * 6^n + 37 * 4.5^n + 3 * 4^n <= 54 * 8^n for n >= 12. By Markov over bases, for all but a 1/s fraction
of bases the planes of ratio >= T other than the three hold at most 108 s 4^n / T points: (i) of (M1') holds for
random aligned bases (e.g. T = n^c, s = n^(c/2)). This uses only the aligned structure, R2 of 320 and L7's argument;
it is not a statement about general images, where R1 of 320 already gives the analogue for uniformly random D.
Measured (num/s4check.out, n = 8): E2/8^n = 3.51 (poly), 2.78 (random); N_off/#off = 2.44 (poly), 1.63 (random).

## L11. Three-bases family: the pair-plane reduction carries over [hand; num sum rule]
S = {(e_1(I1), e_2(I2), e_3(I3))} with three bases B_1, B_2, B_3. For the plane A_i = t A_j let M = M^ij_t be the matrix of
x -> t x from B_j-coordinates to B_i-coordinates and R_ij(t) the R-sum of M. The proofs of L1 (|S meet P| = 2^n R_ij(t)),
L2 (R_ij(0) = (3/2)^n, sum_t R_ij(t) = 2^(n+1) - (3/2)^n; but R_ij(1) is no longer 1), L3 (with
Q_ij(c) = sum over disjoint nonzero u, v of [M^jj_c u & M^ii_c v = 0] 2^(-|u|-|v|-|M^jj_c u|-|M^ii_c v|), and without
the closed form for c = 1) and L8 go through verbatim, so (i) for the pair planes of a three-bases image follows from
C2 for the three pairs (B_i, B_j). num/three_m2.py (bin/rt2, out num/three_m2.out; sum rule checked for every pair):
M2_ij/2^n for random pairs 2.79, 3.29, 3.59, 3.77, 3.87, 3.93 (n = 6..16), the same values as one random basis;
(poly, reversed poly) and (poly, x poly) 2.88..4.03; the optimum of 320 num/three.py (n = 6) 2.97.
