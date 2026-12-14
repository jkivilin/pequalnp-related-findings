# 309: the one-layer duel has a rewriter; a real duel starts with feedback

Written 2026-12-14. Hand proofs plus exact small-case computation (scripts in num/, outputs next to them).
Nothing is formalised. Setting: u in F_2^(3n), A invertible linear, w = A u = (x, y, z); D_v G(u) = G(u+v) + G(u).

## 1. Theorem (rewriter for any exposed graph system)

Let F_1..F_n be arbitrary polynomials in (x, y), g_i(w) = z_i + F_i(x, y), M an invertible n x n matrix over
F_2, and let the gates be G_t(u) = sum_i M_ti g_i(A u), exposed under a top AND: C(u) = 1 iff all G_t(u) = 0.
(The card ONE-LAYER-DUEL is F_i = x_i y_i + x_i x_j(i) x_k(i), M = identity.)

(a) Let Z' be the set of v such that D_v G_t is a constant function for every t. Z' is a subspace, the map
    lam: Z' -> F_2^n, lam_t(v) = D_v G_t (the constant), is linear, and lam is onto.
(b) Take any subspace Zs of Z' on which lam is a bijection, v_1..v_n in Zs with lam_t(v_j) = [t = j], and any
    complement H of Zs. Write u = h + sum_j b_j v_j with h in H. Then
        C(u) = 1  iff  b_t = Phi_t(h) for all t,   where Phi_t(h) = G_t(h).
    So with L u = (coordinates of h, b) and T''(a, b) = (a, b + Phi(a)): C(u) = 1 iff the last n coordinates of
    T''(L u) are 0. T'' is triangular and has the degree of the gates.

Proof. (a) D_(v+v') G(u) = D_v G(u + v') + D_v' G(u), so Z' is a subspace and lam is additive. For
v = A^-1 (0, 0, c): g_i(A(u+v)) = g_i(A u) + c_i, so D_v G_t = (M c)_t is constant; these v form an
n-dimensional subspace of Z' on which lam is the bijection c -> M c. (b) For v in Zs and any h:
G_t(h + v) = G_t(h) + lam_t(v). With v = sum_j b_j v_j this is G_t(h) + b_t. QED

Cost. For gates of degree at most 3, given as coefficient lists: Z' is computed by two linear systems.
First R = the common radical of the trilinear forms (v with D_e D_e' D_v G_t = 0 for all e, e', t; the form is
read off the cubic monomials). On R the second difference beta_t(e, v) = G_t(e+v) + G_t(e) + G_t(v) + G_t(0) is
additive in v and in e, and v is in Z' iff beta_t(e_q, v) = 0 for all unit vectors e_q and all t. The rest is
Gaussian elimination. For degree d the same filtration has d - 1 linear steps. Everything is polynomial in the
number of monomials.

What it does not need: the polar forms, the block structure, the table (j, k), or the n visible forms z_i + x_i y_i.
It does not recover x and y separately; the card's normal form does not ask for that.

Checked exactly (num/rewriter.py, output num/rewriter.out, "ALL PASS"): the algorithm on gate polynomials for
the card family and for random cubic F_i, with and without mixing M; every point of F_2^(3n) for n = 2 (40
instances per family), n = 3 (20), n = 4 (6); 4,000 random points for n = 5 (3 instances), 2,000 for n = 6 (2).
In all runs dim Z' = n.

Consequence for the card. ONE-LAYER-DUEL, as written, is answered by the rewriter (R); no breaker of the form
(B) exists for this normal form, for any table. The layer y -> y + s(x) is invisible to the method because the
accept set is still the graph of a function z = F(x, y) in the hidden coordinates. The same holds for every
triangular layer that does not feed z back.

## 2. Where a duel starts: z fed back

Second layer in the opposite direction: N_r(x, y, z) = (x + r(z), y, z), a bijection for every map r.
Accept set S_r = {z_i = (x_i + r_i(z)) y_i for all i} = N_r^-1(product graph), |S_r| = 4^n, so C still accepts
exactly 2^-n. A rewrite "linear L, then b -> b + Phi(a), accept iff b = 0" with ANY function Phi exists iff
S_r meets every coset of some n-dimensional subspace exactly once, i.e. iff some n-dimensional subspace
contains no nonzero difference of two points of S_r. This is a finite test.

Exact results (num/two_layer.py, num/two_layer_more.py; exhaustive backtracking over subspaces):
- n = 2, all 256 maps r: 192 have NO such subspace. Smallest in description: r_1 = z_1 z_2, r_2 = 0, i.e.
  the constraints z_1 = (x_1 + z_1 z_2) y_1, z_2 = x_2 y_2 (52 of the 63 nonzero vectors are differences).
- n = 2, r linear (r_1 = z_2, r_2 = z_1): a subspace exists (as it must: N_r is then linear and joins A).
- n = 3: r_1 = z_2 z_3 (no self-feedback, r_2 = r_3 = 0): exists. r_1 = z_1 z_2: NONE. r_1 = (1+z_1)(1+z_2):
  NONE. r_i = z_i z_(i+1) cyclic: NONE. 200 random r: none of the 200 has one.
- n = 4, two copies of r_1 = (1+z_1)(1+z_2): NONE (2,808 of 4,095 nonzero vectors are differences).
  (One more n = 4 case, a single feedback coordinate, was still searching when this was written; see
  num/two_layer_more.out.)
Reading: when the dependency of z on z is acyclic the system z = (x + r(z)) y solves coordinate by coordinate
and S_r is again a graph (one triangular layer in disguise). With a cycle, in every case computed, no linear
coordinates make S_r a graph, so NO rewrite of the card's normal form exists, of any degree. That is a statement
about the normal form, not about classification: these circuits still accept exactly 2^-n, and two triangular
maps in opposite directions undo them by construction.

Not proved: a general-n statement. I have no proof that cyclic feedback excludes linear graph coordinates for
all n; the product of bad blocks is not obviously bad (checked only at n = 4, one instance).

## 3. What this says about the route

- K1 of the dichotomy can be widened for free: "gates expose, up to invertible mixing, polynomials whose
  constant-derivative directions carry a bijective lam" is a polynomial-time checkable predicate (compute Z',
  check rank lam = n, then VERIFY the identity G_t(h + v) = G_t(h) + lam_t(v), which holds by construction), and
  it certifies acceptance exactly 2^-n. It contains every exposed graph system z = F(x, y) under any linear
  scrambling, of any degree; the scrambled product graph and its one-layer variants are special cases.
- The first structure this does not reach is two triangular layers in opposite directions (a two-round
  Feistel shape, the decomposition problem of two-round schemes in multivariate cryptography; from memory:
  Patarin-Goubin "2R", decomposition attacks by Ye-Lam-Dai and Faugere-Perret). The sharpened duel is: given
  the exposed gates of q_i(N_r(M_s(A u))) with r of degree 2 and cyclic feedback, find the two layers, or show
  that a stated decomposition method fails.
- Caveat on scope: all of this is about exposed algebraic gates under a top AND. For arbitrary gate lists the
  recovery problem is as hard as unique-SAT search (the 277 result on 78bdd03348b7); nothing here changes that.
