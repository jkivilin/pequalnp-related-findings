# 324 notes (executor)

Labels: [Lean] machine-checked in lean/pairplane.lean; [hand] proof written here; [num] numerics only.
Notation as in 321 NOTES: K = GF(2^n), coordinates in a basis B, |u| = weight, u & v = coordinatewise AND,
R(t) = sum_x [x & tx = 0] 2^(-|x| - |tx|), D_j = C(n,j)(2^j - 2) = number of disjoint nonzero pairs (x, y) with
|x| + |y| = j, N_j(t) = #{x != 0 : x & tx = 0, tx != 0, |x| + |tx| = j}, so R(t) = 1 + sum_j 2^-j N_j(t) for t != 0
and sum_(t != 0) N_j(t) = D_j (321 L9, per level).
Sigma := sum_(t != 0) (R(t) - 1)^2.

## Part A
All of A1-A9 are proved in Lean (see DONE.md for names). No statement was changed. The optional chain form of L5 is
proved too (`L5_chain`, bound (6/5)^|U| for t != 1), by induction on |U| instead of the path/cycle decomposition:
Z(V) = Z(V - k) + Z(V - N[k])/4 with the claim Z(V) >= c^|V|, c = 6/5, strengthened to Z(V) >= (26/25) c^|V| when
some vertex k has at most one neighbour (isolated: 5/4 >= (26/25) c; one neighbour m, which keeps at most one neighbour
in V - k: (26/25)/c + 1/(4c^2) = 749/720 >= 26/25). If every vertex has two neighbours, removing k leaves sigma(k)
with one, and (26/25)/c + 1/(4c^3) = 4369/4320 >= 1.

## Part B: C2 for the polynomial basis of F2[x]/(x^n + x^k + 1)

### B0. Sigma = sum_(c != 0) Q(c) exactly [hand from A1, A4; num exact n = 6..23]
Sigma = M2 - 2 sum_(t != 0) R(t) + (2^n - 1); insert A4 and sum_(t != 0) R = 2^(n+1) - 2 (3/2)^n: the constants cancel.
So C2 (M2 <= C 2^n) is equivalent to Sigma <= (C - 3) 2^n + O((3/2)^n).

### B1. Pointwise bound, every basis: R(t) <= (5/4)^n for t != 0 [hand; num n <= 10 every t]
R(t) <= sum_x 2^-|x| 2^-|tx| <= (sum_x 4^-|x|)^(1/2) (sum_x 4^-|tx|)^(1/2) = (5/4)^n (Cauchy-Schwarz; x -> tx is a
bijection). Hence any set S of nonzero multipliers has sum_(t in S) (R(t) - 1)^2 < |S| (25/16)^n.
Measured max_t R(t) (polynomial basis, attained at t = x): 41.2 at n = 20 against (5/4)^20 = 86.7.
Powers of x (the plan's B1): R(x^j) = R(x^-j) for all j (num, n <= 23; R(t) = R(1/t) in general). The chain bound of
321 L5 is close for small j (n = 20: R(x) = 41.24, bound 36.8; j = 2: 39.6 vs 31.4) and weak for large j. No closed
form was derived: by B1 the whole family {x^(+-j)} contributes at most 2n (25/16)^n = o(2^n) to Sigma, so a sharper
formula is not needed for C2. Share of Sigma from x^(+-j): 0.106 (n=14), 0.050 (17), 0.023 (20), see num/out.

### B2. The s-form [hand; num brute force n = 6, 7, 9, 10 every t]
For t != 1 put r = 1/(1 + t). A disjoint pair (x, tx) is determined by s = x + tx = (1 + t) x, and (x, tx) is
disjoint iff supp(x) is inside supp(s) (x & tx = x & ~s). Its weight is 2^-|s|. Hence
  R(t) = sum_s 2^-|s| [supp(r s) inside supp(s)] = 1 + sum_(s != 0) 2^-|s| [r in V_s],   V_s := s^-1 B_supp(s),
where B_J is the span of the basis vectors in J. V_s is an F2-subspace of dimension |s| containing 0 and 1. For
t not in {0, 1} (equivalently r not in {0, 1}): N_j(t) = #{s : |s| = j, r in V_s}. Consequences:
  Sigma = sum over s, s' != 0 of 2^(-|s| - |s'|) (|V_s meet V_s'| - 2),
  sum_(t != 0) N_j(t)^2 = sum over |s| = |s'| = j of (|V_s meet V_s'| - 2).
R(t) = R(1/t) is the symmetry r <-> 1 + r (supp((1+r)s) = supp(s) minus supp(rs) when rs is inside s).
For random j-dimensional subspaces through 1 the mean of |V meet V'| - 2 is about 4^j / 2^n; so the random model
predicts Sigma ~ (sum_s 1)^2 / 2^n = 2^n.

### B3. Low-weight multipliers are negligible in every basis [hand]
S_w := {t != 0 : some disjoint nonzero pair (x, tx) has |x| + |tx| <= w}. Each such pair fixes t, so
|S_w| <= sum_(2 <= j <= w) D_j <= (n + 1) 2^((H(w/n) + w/n) n) for w <= 2n/3 (H binary entropy). For t outside S_w,
R(t) - 1 = R^>w(t) := sum_(j > w) 2^-j N_j(t). With B1:
  Sigma <= |S_w| (25/16)^n + sum_(t != 0) R^>w(t)^2.
For w = floor(0.05 n): H(0.05) + 0.05 + log2(25/16) = 0.2864 + 0.05 + 0.6439 = 0.9803 < 1, so the first term is
O(n 2^(0.981 n)) = o(2^n). Hence, for every basis,
  C2  <=>  sum_(t != 0) R^>0.05n(t)^2 = O(2^n).
This covers the heavy families of 321 F1 at once: S_w is closed under t -> 1/t; x^j (j = 1..n-1) is in S_2 (pair
(1, x^j)); x^a (1 + x^b) with a >= 1, a != b, no wrap, is in S_3 (pair (1, t)); in general every t = y/x with x & y = 0
and |x| + |y| <= w. (Not every sparse t is in S_w: t = 1 + x has no disjoint pair (x', t x') without wrap-around,
and it is not heavy.) B3 says nothing about the pairs of weight > 0.05 n, which carry almost all of Sigma.
[num] For n <= 23 the asymptotic split is not visible (w = 0.05 n is 1); measured shares of Sigma by
wmin(t) = min weight of a disjoint nonzero pair on the line are in num/out/analysis_*.txt.

### B4. Reduction of C2 to a collinearity bound per level [hand]
(LB) There are constants C, c such that for all n, j:  sum_(t != 0) N_j(t)^2 <= C D_j^2 / 2^n + C n^c D_j.
Claim: (LB) implies Sigma <= C 2^n (1 + o(1)), hence M2 <= (3 + C + o(1)) 2^n (C2).
Proof. In l2 over t != 0, R - 1 = sum_j 2^-j N_j. By the triangle inequality, (LB) and sqrt(a + b) <= sqrt a + sqrt b,
  ||R - 1|| <= sum_j 2^-j ||N_j|| <= sum_j (sqrt(C) 2^-j D_j 2^(-n/2) + sqrt(C n^c) 2^-j sqrt(D_j)).
Since D_j < C(n,j) 2^j: 2^-j D_j < C(n,j) and 2^-j sqrt(D_j) < (C(n,j) 2^-j)^(1/2). With sum_j C(n,j) = 2^n and
Cauchy-Schwarz over the n + 1 levels, sum_j (C(n,j) 2^-j)^(1/2) <= ((n + 1) (3/2)^n)^(1/2). So
  ||R - 1|| <= sqrt(C) 2^(n/2) + sqrt(C n^c (n + 1)) (3/2)^(n/2),   Sigma <= C 2^n (1 + n^((c+1)/2) (3/4)^(n/2))^2.
Remarks. (a) The main terms D_j / 2^n of the N_j are constant in t, so the triangle inequality loses nothing on them;
the per-level errors only need to be O(n^c D_j) in mean square, a polynomial loss is harmless.
(b) Conversely C2 gives sum_t N_j(t)^2 <= 4^j Sigma = O(4^j 2^n) (2^-j N_j <= R - 1). At the levels
j = n/2 + O(sqrt n) this is (LB) up to a factor O(n); at other levels it is weaker than (LB). So (LB) is a per-level
strengthening of C2 away from the bulk; the numerics below support it.
(c) Level j = 2 exactly (polynomial basis, if the order of x exceeds 2n - 2): the level-2 points are (x^a, x^b),
on the line t = x^(b-a); N_2(x^d) = n - |d|, so sum_t N_2(t)^2 = n (n - 1)(2n - 1)/3 = D_2 (2n - 1)/3. Measured:
(2n - 1)/3 = 13.0 at n = 20 (agrees with num). This is the shift structure: multiplying x and y by x^m keeps the
weights and the line as long as nothing wraps, so every point of level j has about 2n/j same-level partners on its line.
(d) The extreme levels need nothing [hand]: for every basis, N_j(t) <= #{x : |x| <= j/2} + #{x : |tx| <= j/2}
<= 2 (j/2 + 1) C(n, floor(j/2)) (x -> tx is a bijection), so ||N_j||^2 <= max_t N_j(t) * D_j and
  2^-j ||N_j|| <= (2 (n + 1) C(n, floor(j/2)) C(n, j) 2^-j)^(1/2) <= (2 (n + 1))^(1/2) 2^(F(j/n) n / 2),
F(d) = H(d/2) + H(d) - d. F < 1 on (0, 0.203] and on [0.757, 1) (max 0.9909 on (0, 0.2], 0.9931 on [0.76, 1); F is
increasing on the first and decreasing on the second interval; checked on a 0.001 grid as well). So the levels
j <= 0.2 n and j >= 0.76 n add O(n^1.5 2^(0.4966 n)) = o(2^(n/2)) to ||R - 1||, and in the claim above (LB) is needed
only for 0.2 n < j < 0.76 n.
Equivalent form of the left side of (LB) (by B2): sum over |s| = |s'| = j of (|V_s meet V_s'| - 2), the number of
r not in {0, 1} with supp(r s) inside supp(s) and supp(r s') inside supp(s'), summed over pairs of weight-j vectors.

[num] (num/out/analysis_*.txt, num/out/summary_allk.txt; every irreducible x^n + x^k + 1 with k <= n/2 for
n = 9..21, and k = 1 (n = 22), k = 5 (n = 23)). rho_j = (sum_t N_j^2 - D_j) / (D_j^2/(q - 2)) is 1 in the random model;
E_j = (sum_t N_j^2 - D_j^2/(q - 2)) / D_j is the excess number of same-level partners per point.
  Sigma/2^n: 1.06 (n=9), 1.14 (10), 1.18 (11), 1.22 (12, 14), 1.20-1.21 (15), 1.17 (17), 1.15-1.16 (18), 1.10 (20),
  1.08 (21), 1.06 (22), 1.054 (23); M2/2^n = 3 + Sigma/2^n + O((3/4)^n): 4.049 at n = 23. Different k at the same n
  agree to within 0.014 in Sigma/2^n.
  max |rho_j - 1| over the levels with mass C(n,j)/2^n >= 1% and j >= 0.45 n: 0.28 (n=11), 0.087 (14), 0.078 (17),
  0.033 (18), 0.052 (20), 0.024 (21), 0.031 (22), 0.012 (23); over j >= 0.35 n: 1.9 (n=11), 0.82 (20), 0.14 (23).
  n = 23 levels: rho_7 = 3.59, rho_8 = 1.64, rho_9 = 1.14, rho_10 = 1.04, rho_j <= 1.012 for 11 <= j <= 21.
  max_j E_j <= 0.692 n in every run, attained at j = 2, where E_2 = (2n - 1)/3 - D_2/(q - 2) when ord(x) > 2n - 2
  (0.652 n at n = 23); the run with 0.692 n is x^18 + x^9 + 1, where x has order 27, so shifts wrap onto each other.
  So (LB) holds in this range with c = 1, and with C close to 1 at the levels that carry the mass.

### B5. What remains (the dense part), stated exactly
Any one of the following, for the polynomial basis with an irreducible trinomial, proves C2 there:
  (i)  sum_(t != 0) R^>0.05n(t)^2 <= C 2^n                                (equivalent to C2, B3);
  (ii) (LB) for the levels 0.2 n < j < 0.76 n (the other levels are covered by B4 (d));
  (iii) the subspace form: sum over s, s' with |s|, |s'| > 0.05 n of 2^(-|s|-|s'|) (|V_s meet V_s'| - 2) <= C 2^n.
None is proved. The tools tried and why they stop:
- Fourier over K^2 (trace characters): the weight w(x, y) = prod_i cw(x_i, y_i) is self-dual (its transform is 2^n w
  in the trace-dual coordinates), so the transform of Sigma is the same quantity for the dual basis: it reproves
  R_B(t) = R_B*(t) (321 L1) and gives no main term / error split.
- Per-level Fourier (Krawtchouk): the level indicator is not self-dual; its transform at a dual point of type
  (a zeros, c double ones) is [z^j] (1 + 2z)^a (1 - 2z)^c, which is small for typical dual points only after
  cancellation along dual lines, i.e. the same collinearity problem with signed weights. Not pursued further.
- Low-weight counting (L9, B3) and the trivial level bound (B4 (d)): control the multipliers with a pair of weight
  <= 0.053 n and the levels j <= 0.2 n, j >= 0.76 n; the mass of Sigma sits at total weight about n/2.
- Shift structure (B4 (c)) explains the excess at low and middle levels but gives no upper bound.
So the dense part needs an equidistribution statement for the lines {(x, tx)} against the product measure
(x_i, y_i) in {00 (1/2), 10 (1/4), 01 (1/4)} that is specific to the polynomial basis; L7's argument (uniformity over
GL_n) does not apply to a fixed basis.
