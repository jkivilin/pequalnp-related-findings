# 279: proofs by hand (card 9269dd577818)

Written 2026-12-14. All proofs here are by hand. Numerical confirmation is listed in DONE.md. Nothing here is
formalised in Lean.

Notation. V = F_2^n, Q : V -> F_2^t of degree at most 2, B(u, v) = Q(u+v) + Q(u) + Q(v) + Q(0) (bilinear,
alternating, values in F_2^t). A constant affine k-flat is x + U, dim U = k, with Q constant on it.
A subspace U is isotropic if B(u, v) = 0 for all u, v in U.

## 0. Reduction
For x and u_1..u_j, Q(x + sum_{a in S} u_a) = Q(x) + sum_{a in S} (Q(x + u_a) + Q(x)) + sum_{a<b in S} B(u_a, u_b).
So Q is constant on the cube x + span(u_1..u_j) iff
(i) B(u_a, u_b) = 0 for all a < b, and (ii) Q(x + u_a) = Q(x) for all a.
(ii) reads B(x, u_a) = Q(u_a) + Q(0): for fixed u it is a system of t j affine equations in x, so its solution
set is empty or has at least 2^(n - t j) elements.

## 1. Theorem A (every Q). If 2^(n - t k) > k 2^(k-1), in particular if n >= t k + k + ceil(log2 k), then Q has
a constant affine k-flat.
Proof. Let N_j be the number of (x, u_1..u_j) in V^(j+1) whose cube is constant (dependent u allowed);
N_0 = 2^n. For fixed u = (u_1..u_j) and c let A(c, u) = {x : the cube at x lies in Q^(-1)(c)}. A (j+1)-cube
is two parallel j-cubes, so N_(j+1) = sum_u sum_c |A(c, u)|^2. With a(u) = sum_c |A(c, u)|, Cauchy-Schwarz over
the 2^t values of c gives sum_c |A(c, u)|^2 >= a(u)^2 / 2^t, and by section 0, a(u) = 0 or a(u) >= 2^(n - t j).
Hence N_(j+1) >= 2^(n - t (j+1)) N_j.
If u_1..u_k are dependent, some u_a lies in the span of the others (k choices of a, at most 2^(k-1) values),
and removing it leaves a constant (k-1)-cube. So the number of constant k-cubes with dependent directions is
at most k 2^(k-1) N_(k-1) < N_k. A constant k-cube with independent directions is a constant affine k-flat. QED
Comparison: our posted Chevalley-Warning count needs n >= t k + t + k; this needs n >= t k + k + ceil(log2 k),
and it covers affine flats and maps with linear and constant terms directly.

## 2. Graph maps
Let G : W -> F_2^m be of degree at most 2 on W = F_2^N, and Q(x, y) = y + G(x) on W x F_2^m (n = N + m, t = m).
A constant affine flat of Q cannot contain two points with the same x (then y would differ and Q too), so it
projects injectively to W; its image is a flat x + U on which G is affine, that is, with U isotropic for the
form of G; conversely each such flat lifts. So:
Q has no constant affine k-flat iff the form B_G has no isotropic k-space.

## 3. k = 2 (classical)
G(x) = x^3 on F = F_(2^m): B(u, v) = u^2 v + u v^2 = u v (u + v), zero only for dependent u, v. So
Q(x, y) = y + x^3 has n = 2m, t = m and no constant affine 2-flat. By Theorem A every Q with n >= 2t + 3 has one.

## 4. k = 3, m odd
q = 2^m, m odd, F = F_q inside E = F_(q^2), c in E not a cube. G(x) = Tr_(E/F)(c x^3), N = 2m.
Claim: no isotropic 3-space. So Q(x, y) = y + Tr(c x^3) has n = 3m, t = m, no constant affine 3-flat.
Proof. U is isotropic iff c u v (u + v) lies in ker Tr = F for all u, v in U. Replacing U by g U replaces c by
c g^3, still not a cube. Since m is odd, 3 does not divide q - 1, so every element of F is a cube in F, hence
non-cubes of E are not in F. So we may assume 1 in U and c not in F. Let 1, v, w be a basis of U and put
a = c (v^2 + v), b = c (w^2 + w), both in F (pairs (1, v), (1, w)). Then v^2 = v + a/c, w^2 = w + b/c and
c (v^2 w + v w^2) = c ((v + a/c) w + v (w + b/c)) = a w + b v. So a w + b v = d in F (pair (v, w)).
a != 0 (else v in F_2), so w = alpha + beta v with alpha = d/a, beta = b/a in F. Substituting in
w^2 + w = b/c and using v^2 = v + a/c: (beta^2 + beta) v = (alpha^2 + alpha) + (beta^2 + beta) a/c.
beta is not 0 or 1 (else w is in the span of 1, v), so v = s + a/c with s in F. Then v^2 + v = a/c gives
s^2 + s + a^2/c^2 = 0. If s^2 + s = 0 then a = 0; otherwise c^2 = a^2/(s^2 + s) is in F, so c is in F.
Both are contradictions. QED

## 5. k = 3, m even
F = F_q, q = 2^m, m even, theta in F not a cube. G(x, z) = x^3 + theta z^3 on F^2, N = 2m.
Claim: no isotropic 3-space. So Q(x, z, y) = y + x^3 + theta z^3 has n = 3m, t = m, no constant affine 3-flat.
Proof. With beta(a, b) = a b (a + b): U is isotropic iff beta(u_1, v_1) = theta beta(u_2, v_2) on U.
If some nonzero u in U has u_2 = 0, then beta(u_1, v_1) = 0 for all v in U, so v_1 is 0 or u_1 on U, and the
subspace of U with first coordinate 0 has dimension at least 2 and consists of (0, a) with beta = 0 pairwise,
impossible. The same with the coordinates exchanged. So both projections are injective on U and
U = {(a, phi(a))} with phi linear and injective on a 3-space U_1 of F. Scaling the coordinates by elements of
F changes theta by cubes, so we may take a basis (1, 1), (b, b'), (e, e') of U with theta still not a cube, in
particular theta != 1. Put s = b'^2 + b', r = e'^2 + e'. The three conditions are
b^2 + b = theta s, e^2 + e = theta r, and (as in section 4) theta (s e + r b) = theta (s e' + r b'), that is
s (e + e') = r (b + b'). With D_b = b + b', D_e = e + e': D_b^2 + D_b = (theta + 1) s and
D_e^2 + D_e = (theta + 1) r. If D_b = 0 then s = 0 and b' is in F_2: dependent. So s, r, D_b, D_e are nonzero;
put rho = D_e / D_b = r / s. Then rho^2 D_b^2 + rho D_b = rho (D_b^2 + D_b), so rho^2 = rho, rho = 1, r = s,
e' is b' or b' + 1: dependent. QED
(If theta is a cube the claim fails: after scaling theta = 1 and U = {(a, a)} works.)

## 6. Consequence for k = 2, 3
Let t*(n, k) be the least t for which some Q : F_2^n -> F_2^t of degree at most 2 has no constant affine k-flat.
Restriction to a subspace cannot create constant flats, so sections 3 to 5 give t*(n, k) <= ceil(n/k) for
k = 2, 3 and all n, and Theorem A gives t*(n, k) > (n - k - ceil(log2 k))/k for all k.
So t*(n, 2) = n/2 + O(1) and t*(n, 3) = n/3 + O(1). Random Q needs about 2n/k (our posted first-moment count
and search).

## 7. Why the same families stop at k = 4
Take G with values in F = F_q on an F-space W of F-dimension r = k - 1, of the form
G(x) = sum of terms lambda x_i^2 x_j in F-coordinates (trace-of-cube and diagonal families are of this form).
On an F-line g F: B(f g, f' g) = f f' (f + f') G(g) up to the same form, so if G(g) = 0 for some g != 0, the
whole line g F is isotropic, of dimension m. G is a cubic form in r variables over F; by Chevalley-Warning it
has a nontrivial zero when r >= 4, and for r = 3 it has one unless the cubic is very special (a smooth plane
cubic over a finite field always has a point; from memory). So for k >= 5 these families have isotropic
spaces of dimension m, useless once m >= k; at k = 4 they work for m = 3 only because m < k there.
A construction for k >= 4 at t = n/k, if one exists, has to be of a different kind.

## 8. Addendum: a simpler proof of the floor, now in Lean (lean/Floor.lean, theorem `floor`)
Statement: V, T finite abelian groups, Q : V -> T with second difference independent of the base point. If
2^(k-1) |T|^k < |V| then Q is constant on x + (subset sums of u_1..u_k) with each u_i outside the subset sums
of the earlier ones. For V = F_2^n, T = F_2^t this is a constant affine k-flat whenever n >= t k + k; the
log k of section 1 is gone.
Proof (greedy, no double count). Given directions l (j of them) with a nonempty set A(l) of base points:
A(l) contains a coset of K(l) = {h : B(h, u) = 0 for u in l}, and |K(l)| |T|^j >= |V| (pigeonhole on
h -> B(h, u), one direction at a time). Some fibre of Q on A(l) has more than 2^j elements when
2^j |T|^(j+1) < |V|; fix x in it; the differences x' - x cannot all lie in the at most 2^j subset sums of l;
u = x' - x is a new direction and x is a base point for it.
By hand only: that in a group of exponent 2 the condition on the u_i is linear independence.
