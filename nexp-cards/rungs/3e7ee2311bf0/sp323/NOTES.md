# 323: explicit hitting sets for restricted classes of images of G (toward 3e7ee2311bf0 / ea3b285a9878)

Setting. V = F2^(3n) = triples (x, y, z) of n-bit vectors; G = {(x, y, x&y)} (& = bitwise AND = pointwise
product in F2^n). H hits an image S = D(G) if H meets S outside 0. E = {(0, 0, z)} (the z-axis).
K = GF(2^n); identified with F2^n by an F2-basis B, the bitwise product becomes
beta_B(X, Y) = B(B^-1 X & B^-1 Y), so diag(B, B, B)(G) = S_B = {(X, Y, beta_B(X, Y))} inside K^3.

## R1. The stabiliser of E (contains SH, TR, AL): one coset, 2^n points, optimal (by hand; Lean S5)
Claim A. Let D be F2-linear and surjective on V with D(E) contained in E. For every (x0, y0) != (0, 0) the
coset C(x0, y0) = {(x0, y0, z) : z in F2^n} (2^n points) contains a nonzero point of D(G).
Proof. Take w = (x1, y1, z1) with D w = (x0, y0, 0). If (x1, y1) = 0 then w in E, so D w in E and
x0 = y0 = 0, excluded. Put g = (x1, y1, x1&y1) in G. Then g - w in E, so D g - D w in E, so D g has first two
blocks (x0, y0); it is nonzero since (x0, y0) != 0.
Covers: shears SH (x, y, z + L(x, y)), triangular maps TR (x, y + L1 x, z + L2 x + L3 y), aligned maps
AL diag(B, B, B), and every block lower-triangular D (all of them fix E).
Claim B (optimal already for SH). If |H| < 2^n then some linear L : F2^(2n) -> F2^n gives a shear image
S_L = {(x, y, x&y + L(x, y))} with S_L meeting H only possibly in 0.
Proof. Write L(x, y) = P x + Q y (P, Q n x n). For fixed (x, y) != 0 and fixed c, the pairs (P, Q) with
P x + Q y = c number exactly 2^(2n^2 - n) (if x_j = 1, adding (c' - c) e_j^T to P maps the c-fibre onto
the c'-fibre bijectively, and the 2^n fibres partition all 2^(2n^2) pairs). A point (x, y, z) of H with
(x, y) != 0 lies in S_L iff P x + Q y = z - x&y; a point with (x, y) = 0 lies in S_L only if it is 0. So fewer
than 2^n * 2^(2n^2 - n) = 2^(2n^2) pairs are "hit" and some (P, Q) misses H.
Claim C (AL is trivial). (v, 0, 0) lies in diag(B, B, B)(G) for every B (it is the image of (B^-1 v, 0, 0) in
G). So one point hits all aligned images.
Reading. The plan's hint (a) ("points with y = 0 alone need 4^n points") assumed Z(x, 0) = Lambda x; with
Z(x0, 0) = all of F2^n one fibre suffices. SH, TR, AL carry no information about 3e7ee.

Claim F (outside quadrics, the ea3b285a9878 form; by hand; Lean: quadric_hits in lean/sp323_quadric.lean). Let D(E) = E and let q be a polynomial of degree
<= 2 on V with q(0) = 0 that does not vanish identically on D(G). Then some u = (x0, y0) of Hamming weight
1..4 has q(s(u)) != 0, where s(u) is the unique point of D(G) in the coset u + E. So the
sum_{i=1..4} C(2n, i) = O(n^4) explicit affine n-spaces u + E (equivalently the linear (n+1)-spaces
span(u, E)) meet every such image outside every such quadric.
Proof. D^-1 is block lower-triangular, so s(u) = D(g(u)) with g(u) = (w1, w2, w1 & w2), (w1, w2) = first
blocks of D^-1(u, 0), linear in u; hence every coordinate of s(u) is a polynomial of degree <= 2 in u and
f(u) = q(s(u)) has degree <= 4 (x_i^2 = x_i). f is not identically 0 (every point of D(G) is some s(u)).
Take a monomial x_T of f (multilinear form) with |T| minimal; then f(1_T) = c_T = 1, |T| <= 4, and T is
nonempty because f(0) = q(0) = 0.

## R2. Class K3 = {phi o diag(B, B, B) : phi in GL_3(K), B in GL_n(F2)}
Facts (by hand):
- lambda S_B = S_(lambda B) (scalar absorbed into the basis), and S_B contains the three full K-lines
  K(1, 0, 0), K(0, 1, 0), K(1, 1, 1) for every B; K(0, 0, 1) meets S_B only in 0.
- Claim D (affine K-plane). The affine K-plane {(1, s, t)} (4^n points) hits every K3 image: the three
  vectors phi(1,0,0), phi(0,1,0), phi(1,1,1) form a K-basis, so one of them, w, has first coordinate c != 0,
  and c^-1 w is in phi(S_B) with first coordinate 1. Only beta(X, 0) = beta(0, Y) = 0 and beta(X, X) = X are
  used.
- Union bound: for uniform phi a fixed nonzero point lies in phi(S_B) with probability (4^n - 1)/(8^n - 1),
  so every K3 hitting set has more than 2^n points (>= 2^n + 1).
- No K-plane hits all K3 images: S_B meets the K-plane {Z = X + Y} only in 0 (x&y = x + y forces x = y = 0).
- Claim E (the affine plane is tight). For every (1, s, t) the K3 image phi(S_B) with
  phi(X, Y, Z) = (Z/g, X - Z + s Z/g, Y - Z + t Z/g), g = B(1, ..., 1), meets {(1, *, *)} only in (1, s, t):
  the first coordinate is 1 iff beta_B(X, Y) = g iff x & y = 1..1 iff x = y = 1..1. So no proper subset of
  the affine plane hits all K3 images. (Lean: k3_affine_plane_tight.)
- A union of K-lines through T in PG(2, K) hits phi(S_B) iff T meets phi(Q_B), where
  Q_B = {[a : b : c] : beta_B(l a, l b) = l c for some l != 0}. Q_B contains the three vertices above and
  misses the whole line {Z = X + Y}.

## R3. Numerics (see PROGRESS.md and DONE.md for the tables)
S1 exact minima (n = 2, 3), S3/S4 hill-climbs over K3 and over all images for structured candidates.
