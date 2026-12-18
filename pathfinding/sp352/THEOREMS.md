# 352: T1 and T2 in full (signed and q-phase decoders on bounded-degree graphs)

Status. Everything below is a deterministic or probabilistic statement about a decoder on a fixed graph,
proved by hand here. It becomes a proof-complexity statement only through Xiao, arXiv 2612.22450 v1
(unrefereed): his Proposition 3.2 and Lemma 4.2. Every corollary that uses them is conditional on them, and
on spectral hypotheses about random signings or random q-phase labelings that nobody has proved
((S1) for q = 2 is claimed by Shmalo, Zenodo 24782993, unrefereed, proof produced by AI agents by the
paper's own statement). Labels: [by hand] argument written here; [Xiao] his statement; [349], [350], [351]
earlier projects (351 = Theorem 3 there, reviewed once); [computed] scripts/ and out/, floating point.
Notation as Xiao: d proof depth, D degree of the local evaluation, Delta graph degree.

## 0. Setting and the common lemma

G = (V, E) connected, Delta-regular, n vertices, m = Delta n / 2 edges, every edge given an orientation
e = (tail -> head); B the incidence matrix with (B^T g)_e = g_tail - g_head (Xiao's convention).
q >= 2, zeta = exp(2 pi i / q). For c in (Z/q)^E let A(c) be the n x n Hermitian matrix with
A(c)_{tail,head} = zeta^(c_e), A(c)_{head,tail} = conj(zeta^(c_e)), all other entries 0. For q = 2 this is
the signed adjacency matrix ((-1)^(c_e) on edge e), real symmetric.
Facts [by hand]:
 (F1) ||A(c)|| <= Delta (each row has Delta entries of modulus 1), so x^* A(c) x >= -Delta ||x||^2.
 (F2) Gauge: A(c + B^T g) = D_g A(c) D_g^* with D_g = diag(zeta^(g_v)). (Entry (t,h): zeta^(c_e + g_t - g_h).)
 (F3) B^T g = B^T g' iff g - g' is constant (G connected); then D_g = zeta^k D_g' for that constant k.
 (F4) If a in (Z/q)^E has support of size at most L and I is the set of endpoints of supp(a), then |I| <= 2L
      and A(c + a), A(c) differ only in entries (u, v) with u, v in I.
 (F5) For uniform c the entries zeta^(c_e), e in E, are independent and uniform on the q-th roots of unity.
Deletions. For w in C^n and J a set of coordinates, w_{-J} is w with the coordinates in J set to 0 (not
renormalised), w_J = w - w_{-J}. For M = 2L and a Hermitian matrix A' put
   Phi_{A'}(w) = min over |J| <= M of w_{-J}^* A' w_{-J}         (Xiao (5.4) with M deletions).
Phi_{A'} is continuous on the unit sphere, so it has maximisers; Phi_{A'}(omega w) = Phi_{A'}(w) for
|omega| = 1, and Phi_{D A' D^*}(D w) = Phi_{A'}(w) for every diagonal unitary D.
Goodness (Xiao (4.2)): c is L-good for s if s(c + a) - s(c) has a representative of support at most n/20
for every a with |supp a| <= L. Equivariance (Xiao (4.1)): s(c + B^T g) = s(c) + [g].

Lemma 0 (deletion-robust maximisers are close to the top eigenvector) [by hand; Xiao's Lemma 5.1 with
||A|| <= Delta, the deletion mass as a parameter, and the two error terms kept apart].
Let A be Hermitian with ||A|| <= Delta, eigenvalues lam1 > lam2 >= ..., lam1 > 0, g = lam1 - lam2, v a unit
top eigenvector. Let L >= 1, M = 2L, and let mu >= max over |K| <= 4L of ||v_K||^2. Put
E0 = (2 lam1 + Delta) mu and suppose E0 < lam1. Let I be a set of at most 2L coordinates and A' Hermitian
with A'_{uv} = A_{uv} unless u, v are both in I. Let w be a unit maximiser of Phi_{A'}. Then there is a unit
scalar omega such that, with w~ = omega w, x = w~_{-I}, a = ||w_I||^2, t = |v^* x|^2, b = ||x||^2 - t:
 (i)   v^* x = sqrt(t) >= 0 and lam1 a + g b <= E0;
 (ii)  ||x - v||^2 <= a + 2b <= rho E0, where rho = max(1/lam1, 2/g);
 (iii) ||w~ - v||^2 <= 2(a + b) + 2 sqrt(mu a) <= 2 E0 max(1/lam1, 1/g) + 2 sqrt(mu E0 / lam1).
The case I = empty, A' = A is included.
Proof. Step 1 (a candidate). For |K| <= 4L, using A v = lam1 v and v^* v_K = ||v_K||^2,
   v_{-K}^* A v_{-K} = lam1 - 2 lam1 ||v_K||^2 + v_K^* A v_K >= lam1 - (2 lam1 + Delta) ||v_K||^2 >= lam1 - E0 > 0.
 Let u = v_{-I} / ||v_{-I}||; here ||v_{-I}||^2 >= 1 - mu > 0, because E0 < lam1 forces
 mu < lam1 / (2 lam1 + Delta) < 1/2. For |J| <= M the vector u_{-J} vanishes on I, so A' and A agree on it, and
 u_{-J}^* A' u_{-J} = v_{-(I u J)}^* A v_{-(I u J)} / ||v_{-I}||^2 >= lam1 - E0, since |I u J| <= 4L and a
 positive numerator only grows when divided by ||v_{-I}||^2 <= 1. Hence Phi_{A'}(u) >= lam1 - E0.
 Step 2. Choose omega with v^* (omega w)_{-I} real and >= 0. With J = I (allowed, |I| <= M):
   lam1 - E0 <= Phi_{A'}(w~) <= x^* A' x = x^* A x <= lam1 t + lam2 (||x||^2 - t) = lam1 (1 - a) - g b,
 by the spectral decomposition (x = (v^* x) v + x_perp, x_perp^* A x_perp <= lam2 ||x_perp||^2). This is (i).
 (ii): ||x - v||^2 = ||x||^2 + 1 - 2 sqrt(t) <= ||x||^2 + 1 - 2t = a + 2b (as sqrt(t) >= t, t <= 1); the
 maximum of a + 2b under lam1 a + g b <= E0, a, b >= 0 is max(E0/lam1, 2E0/g).
 (iii): w~ = x + w_I with x supported off I, so v^* w~ = sqrt(t) + v_I^* w_I and
 ||w~ - v||^2 = 2 - 2 Re(v^* w~) <= 2 - 2 sqrt(t) + 2 ||v_I|| ||w_I|| <= 2(1 - t) + 2 sqrt(mu a), with
 1 - t = a + b; then use (i) again. QED.
Remark. No condition on A' is used (as in Xiao). Compared with 351 Section 10 the label count below avoids
the triangle inequality: coordinates in I are counted directly (at most 2L of them), which gives
||x - v||^2 <= 2 E0 n^kappa (when g >= n^(-kappa)) instead of 351's ||w - v||^2 <= 9 E0 n^kappa.

## 1. T1: Theorem A (q = 2) with the weaker hypotheses

Decoder s (351 Section 10, unchanged) [351; by hand]. On each gauge class of labelings pick a
representative c0 and one unit maximiser w(c0) of Phi_{A(c0)} (real; Phi on the real sphere); for
c = c0 + B^T g put w(c) = D_g w(c0) (well defined up to sign by (F3)). Labels: a_v = 1 if w(c0)_v < 0,
a_v = 0 if w(c0)_v > 0, a_v = 0 if w(c0)_v = 0; s(c0 + B^T g) = [a + g]. Equivariant on every input by
construction; w(c) is a maximiser of Phi_{A(c)} by the gauge invariance of Phi.
Hypotheses on a labeling c, v a unit top eigenvector of A(c), lam1 >= lam2 its two top eigenvalues:
 (S1)  lam1 >= 1 and g = lam1 - lam2 > 0;
 (S2') the 4L largest values of v_i^2 sum to at most mu;
 (S3)  #{i : |v_i| < eps0 n^(-1/2)} <= tau n.
Theorem A [by hand]. If c satisfies (S1), (S2'), (S3) and
   tau + 2L/n + 2 rho (2 lam1 + Delta) mu / eps0^2 <= 1/20,     rho = max(1/lam1, 2/g),          (A)
then c is L-good for s.
Special form: if lam1 >= 1 and g >= n^(-kappa) with kappa >= 0, then rho <= 2 n^kappa and 2 lam1 + Delta <= 3 Delta,
so (A) follows from
   tau + 2L/n + 12 Delta mu n^kappa / eps0^2 <= 1/20.                                          (A')
Proof. (A) gives 2 rho E0 / eps0^2 <= 1/20 with E0 = (2 lam1 + Delta) mu; since rho >= 1/lam1 this gives
E0 <= lam1 eps0^2 / 40, and eps0^2 <= 20/19 (otherwise more than n/20 coordinates are below
eps0 n^(-1/2), contradicting (S3) with tau <= 1/20), so E0 < lam1 and Lemma 0 applies.
Fix a with |supp a| <= L, I its endpoint set, A' = A(c + a). w(c + a) is a maximiser of Phi_{A'}; choose its
sign as in Lemma 0 (a global label flip, invisible modulo constants). Let Small = {i : |v_i| < eps0 n^(-1/2)}.
For i not in Small u I: if the sign of x_i = w(c + a)_i differs from that of v_i, or x_i = 0, then
|x_i - v_i| >= |v_i| >= eps0 n^(-1/2); by Lemma 0 (ii) there are at most rho E0 n / eps0^2 such i. So the label
vector of w(c + a) agrees with the sign pattern of v, after a global flip, outside a set of size at most
|Small| + |I| + rho E0 n / eps0^2. The same holds for a = 0 with I = empty (w(c) maximises Phi_{A(c)}). The
two sets together have size at most tau n + 2L + 2 rho E0 n / eps0^2 <= n/20 by (A), and outside them
s(c + a) and s(c) agree up to a constant. Zero coordinates of w and the gauge rule for them are covered:
such i lie in Small or in the counted set. QED.
Comparison with 351 Theorem 3 [by hand]: with the sup-norm bound mu = 4L n^(-1 + 2 gamma) and tau = 1/200,
(A') reads L <= (0.045 - 2L/n) eps0^2 n^(1 - kappa - 2 gamma) / (48 Delta), against eps0^2 n^(...)/(5400 Delta).
Best constants for Gaussian-like coordinates [computed from the formulas, out/constants.txt]. Ignoring
2L/n, (A) with g = gamma0 n^(-2/3) and mu = (4L/n) r where r is the mean of the 4L largest values of n v_i^2
gives L <= f gamma0 n^(1/3) / (16 (2 lam1 + Delta) r) with f = (1/20 - tau(eps0)) eps0^2.
   coordinates            tau(eps0)               best eps0   tau     f          L-constant (Delta=3, lam1=2.83)
   real Gaussian (q=2)    P(|Z| < eps0)           0.0418      0.0333  2.911e-5   2.10e-7 gamma0 n^(1/3)/r
   complex Gaussian       1 - exp(-eps0^2)        0.1596      0.0252  6.330e-4   4.57e-6 gamma0 n^(1/3)/r
   351 Theorem 3          tau = 1/200, eps0=0.00627, sup-norm: 2.42e-9 gamma0 n^(1/3)/(2 ln n)
For a real Gaussian vector r is about 2 ln(n/(4L)) + 1. The improvement over 351 is a factor of about 90 in
the L-constant (table in Section 2.4). Floating-point numerics (NOTES.md, T3) show that for random signings of
random 3-regular graphs at n <= 2*10^5 the mass of the 4L largest coordinates and the small-coordinate
fractions match the real Gaussian values; they are evidence, not proof.

## 2. T2: Theorem B (q >= 3)

### 2.1 The decoder
Fixed once, independent of the labeling: alpha_1..alpha_n i.i.d. standard complex Gaussian (E|alpha_i|^2 = 1)
and theta_1..theta_n i.i.d. uniform on [0, 2 pi). J_q(0) = 0, J_q(z) = |z| exp(i q arg z);
H(w) = sum_i alpha_i J_q(w_i) (Xiao Section 5.4).
 (B1) On each gauge class pick a representative c0 and a maximising line l(c0) of Phi_{A(c0)} (over the
      complex unit sphere); for c = c0 + B^T g the line is D_g l(c0) (well defined by (F3): zeta^k I keeps
      every line). It is a maximising line of Phi_{A(c)}.
 (B2) Phase: for a unit w on the line with H(w) != 0 let gamma(w) be a unit scalar with gamma^q H(w) > 0
      and w^ = gamma(w) w. By H(omega w) = omega^q H(w) and H(D_g w) = H(w) (J_q(zeta^k z) = J_q(z)), w^ depends
      only on the line, up to a factor zeta^j. If H = 0 on l(c0), use gamma = 1 (any fixed rule).
 (B3) Rounding at the representative: label_i = the k in Z/q with zeta^k nearest in angle to
      exp(i theta_i) w^_i; for w^_i = 0 or a tie, label_i = 0 (any fixed rule). Call this a(c0).
 (B4) s(c0 + B^T g) = [a(c0) + g].
Equivariance [by hand]: well defined, since c0 + B^T g = c0 + B^T g' forces g' = g + k 1 and
[a + g'] = [a + g]; and s(c + B^T h) = [a(c0) + g + h] = s(c) + [h] on every input, including zero
coordinates, ties, H = 0 and non-unique maximisers. Consistency with direct rounding [by hand]: the line
of c is D_g l(c0), its phase-fixed vector is zeta^j D_g w^(c0), and exp(i theta_i) zeta^(j + g_i) w^(c0)_i is
nearest to zeta^(a_i + g_i + j); so at every coordinate that is nonzero and not a tie, direct rounding of
the phase-fixed vector of c gives the label of s(c) plus one global constant j.

### 2.2 Hypotheses, probability space, statement
Hypotheses on a labeling c, v a unit top eigenvector of A(c) (complex):
 (C1) lam1 >= 1 and g = lam1 - lam2 > 0;
 (C2) the 4L largest values of |v_i|^2 sum to at most mu;
 (C3) #{i : |v_i| < eps0 n^(-1/2)} <= tau n.
What (C3) must say: only small MODULUS. Closeness to a rounding boundary is a property of the fixed
offsets theta, handled by their randomness (Step 4), not a condition on c. (Without random offsets it would
have to be a condition on the arguments of v, which is not gauge invariant.)
Parameters: beta in (0, pi/q], t0 > 0, h0 in (0, 1]. Put E0 = (2 lam1 + Delta) mu, rho = max(1/lam1, 2/g),
eta_H^2 = 2 E0 max(1/lam1, 1/g) + 2 sqrt(mu E0 / lam1), Lambda = ln(1 + (q - 1) m).
Probability space: (alpha, theta) as above; c is not random in the theorem. The labeling enters only
through the averaging corollary.
Theorem B [by hand]. Let q >= 3 and c satisfy (C1)-(C3). If
   tau + q beta / pi + t0 + 2L/n + 2 rho E0 / (eps0^2 sin^2(beta/2)) <= 1/20,                    (D)
then
   P_(alpha,theta)[c is not L-good for s] <= h0^2 + exp(L Lambda - h0^2 sin^2(q beta/2) / ((1+2q)^2 eta_H^2))
                                            + exp(-2 n t0^2).                                     (P)
Special form: under lam1 >= 1, g >= n^(-kappa): rho <= 2 n^kappa, E0 <= 3 Delta mu, and
eta_H^2 <= 2 E0 (n^kappa + 1/2) (since sqrt(mu E0) = E0 / sqrt(2 lam1 + Delta) <= E0 / sqrt(5)).

### 2.3 Proof
Let P_L = {a : |supp a| <= L}; |P_L| = sum_{k<=L} C(m,k)(q-1)^k <= (1 + (q-1) m)^L = exp(L Lambda) (it contains
a = 0). As in Theorem A, (D) gives E0 < lam1, so Lemma 0 applies to every a in P_L (with I = I_a, the
endpoint set; I_0 = empty). For each a let w~_a be the unit vector on the decoder's line for c + a, aligned
as in Lemma 0, and x_a = (w~_a)_{-I_a}. These vectors are determined by c and the choices in (B1); they do
not depend on (alpha, theta).
Step 1 (H is Gaussian along each line). For fixed y in C^n, sum_i alpha_i y_i is circular complex Gaussian
with E|.|^2 = ||y||^2, so P(|sum alpha_i y_i| > s) = exp(-s^2/||y||^2). J_q is (1 + 2q)-Lipschitz [by hand,
Xiao's argument: for |z'| <= |z|, |J_q(z) - J_q(z')| <= ||z| - |z'|| + |z'| q |e^(i arg z) - e^(i arg z')|, and
|z'| |e^(i arg z) - e^(i arg z')| <= ||z'| - |z|| + |z - z'| <= 2 |z - z'|]. So
Var(H(w~_a) - H(v)) = ||J_q(w~_a) - J_q(v)||^2 <= (1 + 2q)^2 ||w~_a - v||^2 <= (1 + 2q)^2 eta_H^2 by Lemma 0 (iii).
Step 2 (events). With s = h0 sin(q beta/2) (< h0):
   E_H = {|H(v)| >= h0}: |H(v)|^2 is Exp(1) since ||J_q(v)|| = ||v|| = 1, so P(not E_H) = 1 - e^(-h0^2) <= h0^2.
   E_U = {|H(w~_a) - H(v)| <= s for all a in P_L}: union bound, P(not E_U) <= exp(L Lambda - s^2/((1+2q)^2 eta_H^2)).
   E_B = {#Bnd <= (q beta/pi + t0) n}, where Bnd = {i : v_i != 0 and arg(exp(i theta_i) v^_i) is within
         beta of a rounding boundary (2k+1) pi/q}, v^ = gamma(v) v. Given alpha (which fixes v^), the
         arguments exp(i theta_i) v^_i are independent and uniform, each in Bnd with probability
         q beta/pi (q arcs of length 2 beta; beta <= pi/q so they do not overlap). Hoeffding:
         P(not E_B) <= exp(-2 n t0^2).
 The right side of (P) bounds the probability that one of the three fails. Assume all three hold.
Step 3 (global phase). For a in P_L: |H(w~_a)/H(v) - 1| <= s/h0 = sin(q beta/2) < 1, so H(w~_a) != 0
and psi_a = arg(H(w~_a)/H(v)) satisfies |psi_a| <= q beta/2. The decoder's phase-fixed vector for c + a is
w^_a = gamma_a w~_a (times some zeta^j, a global label shift); (gamma_a/gamma_v)^q = exp(-i psi_a), so after
absorbing a power of zeta, gamma_a/gamma_v = exp(-i psi_a/q) and |arg(gamma_a/gamma_v)| <= beta/2.
Step 4 (coordinates). Let Small = {i : |v_i| < eps0 n^(-1/2)} and, for a in P_L,
Bad_a = {i not in I_a : |(x_a)_i - v_i| >= |v_i| sin(beta/2)} minus Small. By Lemma 0 (ii) and
|v_i| >= eps0 n^(-1/2) outside Small, #Bad_a <= rho E0 n / (eps0^2 sin^2(beta/2)). Take i outside
Small u Bnd u I_a u Bad_a. Then (x_a)_i != 0 and |arg((x_a)_i / v_i)| < beta/2 (a point within distance
r < |z| of z has argument within arcsin(r/|z|) of arg z). Since (w^_a)_i = gamma_a (x_a)_i and v^_i = gamma_v v_i,
   arg(exp(i theta_i) (w^_a)_i) = arg(exp(i theta_i) v^_i) + arg(gamma_a/gamma_v) + arg((x_a)_i / v_i),
which differs from arg(exp(i theta_i) v^_i) by less than beta; as the latter is at least beta from every
boundary, both lie strictly inside the same sector: (w^_a)_i is nonzero, not a tie, and rounds to the same
label as v^_i (up to the global shift of Step 3). By the consistency remark in 2.1 this label is the label
of s(c + a) at i, up to a global constant.
Step 5 (count). Hence s(c + a) and s(c) (the case a = 0, I_0 = empty) agree up to a constant outside
Small u Bnd u I_a u Bad_a u Bad_0, of size at most
   tau n + (q beta/pi + t0) n + 2L + 2 rho E0 n / (eps0^2 sin^2(beta/2)) <= n/20     by (D).
So c is L-good. QED.
Ties and zeros: a tie or a zero coordinate can occur only inside Small u Bnd u I_a u Bad_a (Step 4); the
fixed rules (B2)-(B3) act only there and on the representatives, so they cost nothing beyond the count.
H(w~_a) = 0 is excluded on E_H n E_U.

### 2.4 Averaging and the largest L
Corollary B1 [by hand]. Let Omega be a set of labelings, |Omega| >= (1 - delta_S) q^m, on which (C1)-(C3) and (D)
hold with common parameters, and let delta_F bound the right side of (P) uniformly on Omega. Then some fixed
(alpha, theta) makes at least (1 - delta_S - delta_F) q^m labelings L-good: E_(alpha,theta)[#not good] <=
delta_S q^m + delta_F q^m. With delta_S + delta_F <= 1/2 this is the fraction Lemma 4.2 needs.
Largest L. (D) needs E0 rho = O(L r n^(-1) / g) small, i.e. L << g n / r (the q = 2 condition). (P) needs
   (1 + 2q)^2 eta_H^2 (L Lambda + ln(1/delta_U)) <= h0^2 sin^2(q beta/2),   eta_H^2 ~ 8 (2 lam1 + Delta) L r / (g n),
i.e. L^2 Lambda r <= c g n with c = h0^2 sin^2(q beta/2) / (8 (2 lam1 + Delta) (1+2q)^2); with q beta/pi < 1/20,
h0^2 < 1/2: c < 4.5e-5/(1+2q)^2 for Delta = 3. With g = gamma0 n^(-2/3) and Gaussian-like coordinates
(r ~ ln n): L = Theta(sqrt(gamma0) n^(1/6) / ln n). In exponent form: g >= n^(-kappa), mu <= 4L n^(-1 + eps)
give L = n^((1 - kappa)/2 - eps - o(1)); for kappa = 2/3 + eps this is n^(1/6 - O(eps)), as 351's sketch said.
Which step costs the factor [by hand]. Only Step 2's union bound over the exp(L Lambda) perturbations: the
Gaussian tail must beat exp(L Lambda), so the phase error of each line is controlled only when
eta_H^2 L Lambda is small, while every other step needs only eta_H^2 (equivalently E0/g) small, as for q = 2.
For q = 2 the top eigenvector is real, its sign ambiguity is a global label flip, and Steps 1-3 are not
needed, which is why Theorem A allows L up to order n^(1 - kappa) / r and Theorem B only its square root.
With an extra rigidity hypothesis on the top K eigenvalues, part of the union bound can be replaced by
chaining over the top eigenspace, which raises the exponent from 1/6 to 1/4 (Proposition B', Section 2.5,
sketch only).
Constants [computed from the formulas, out/constants.txt; gamma0 = 0.25, Delta = 3, lam1 = 2 sqrt 2,
Gaussian-like coordinates, h0^2 = 0.2, delta_U = 0.04, t0 = n^(-1/3), eps0 and beta optimised on a grid]:
      n       q=2 (Thm A)   q=2 (351 Thm 3)   q=3 (Thm B)   q=5 (Thm B)
    1e30              4                0              0             0
    1e36            355                3              0             0
    1e42          31580              313             24            13
    1e48        2841601            27415            260           158
    1e60    23674582762        219327773          22203         14069
(L >= 1 needs n of order 1e40 for q >= 3; Xiao's own statement starts at b >= 10^6000.)
Check of the stop condition [by hand]: no step of Xiao's Lemma 5.2 needs a property that sparse
root-of-unity matrices lack. Unitary invariance of the GUE enters Xiao's proof only through (5.3)
(sup-norm and small coordinates), which (C2)-(C3) replace; the facts used about H(v) need only that
alpha is independent of v and ||J_q(v)|| = 1; the boundary count needs only the uniform offsets.

### 2.5 Beyond n^(1/6): chaining on the top eigenspace (Proposition B', sketch)
The union bound of Step 2 treats the exp(L Lambda) vectors w~_a - v as unrelated. Lemma 0 says more: with
u_1 = v, u_2, ... orthonormal eigenvectors of A and x = x_a,
   sum_k (lam1 - lam_k) |<u_k, x>|^2 = lam1 ||x||^2 - x^* A x <= E0                                 (*)
(Step 2 of Lemma 0 and ||x|| <= 1). So most of w~_a - v lies in the span of the few top eigenvectors, a
set that does not depend on a.
Extra hypothesis (C4) (rigidity at the top edge): for some K >= 1 and 0 < g_2 <= ... <= g_(K+1),
lam1 - lam_k >= g_k for 2 <= k <= K+1.
Decomposition [by hand]. P = projector onto span(u_1..u_K). For a in P_L put Z_a = P(x_a - v) and
R_a = (I - P) x_a + (w~_a)_(I_a), so w~_a - v = Z_a + R_a. By (*): ||(I - P) x_a||^2 <= E0/g_(K+1), hence
||R_a|| <= r_R := sqrt(E0/g_(K+1)) + sqrt(E0/lam1); and Z_a lies in the fixed ellipsoid
   Ell = {z in range P : sum_(k=2..K) g_k |<u_k, z>|^2 <= E0, <u_1, z> in [-E0 max(1/lam1, 1/g), 0]}
(<u_1, Z_a> = sqrt(t) - 1 lies in [-(a + b), 0], and a + b <= E0 max(1/lam1, 1/g) by Lemma 0 (i)).
Then H(w~_a) - H(v) = <alpha, J_q(v + Z_a + R_a) - J_q(v + Z_a)> + F(Z_a), F(z) = sum_i alpha_i (J_q(v_i + z_i) - J_q(v_i)).
The first term is, for each a, complex Gaussian with E|.|^2 <= (1+2q)^2 r_R^2: union bound as before, with r_R^2
in place of eta_H^2. The second is one Gaussian process on Ell with F(0) = 0 and
E|F(z) - F(z')|^2 <= (1+2q)^2 |z - z'|^2; Dudley's entropy bound [cited from memory: Dudley's inequality,
universal constant C_D] gives E sup_Ell |F| <= C_D (1+2q) int_0^diam sqrt(ln N(Ell, e)) de, and for an
ellipsoid with semi-axes s_k = sqrt(E0/g_k) the integral is at most O((log K)^(3/2)) times
Sig = sqrt(sum_k s_k^2) [by hand: the coordinates with s_k <= e/2 contribute at most e/2 to |z|, so
ln N(Ell, e) <= 2 #{k : s_k > e/2} ln(1 + 4 s_max/e), and #{k : s_k > x} <= min(K, Sig^2/x^2); split the
integral at e = 2 Sig/sqrt(K)]. Markov's inequality then bounds P(sup_Ell |F| > s/2).
Proposition B' [by hand, sketch; Dudley cited from memory; not reviewed]. Under (C1)-(C4) and (D), (P) holds
with its middle term replaced by
   2 C_D (1+2q) J(Ell) / s + exp(L Lambda - s^2 / (4 (1+2q)^2 r_R^2)),   J(Ell) = O((log n)^(3/2)) sqrt(E0 sum_(k=2..K) 1/g_k + E0^2 max(1/lam1, 1/g)^2),
with s = h0 sin(q beta/2) as before (each of the two pieces is held to s/2; Steps 3-5 are unchanged).
Exponent [by hand]. With mu ~ 4 L r/n and Kesten-McKay rigidity g_k >= c (k/n)^(2/3) n^(-o(1)) (the unsigned
analogue is [HMY] Theorem 1.1 as restated by [HHY] Theorem 2.14; for signings it is not known):
chaining needs E0 n^(2/3) K^(1/3) << 1, i.e. K << n/(L r)^3; the union bound needs E0 (n/K)^(2/3) L Lambda << 1,
i.e. K >> L^3 (r Lambda)^(3/2) n^(-1/2). Both hold for some K iff L << n^(1/4) / (r^(3/4) Lambda^(1/4)). So
the phase step allows L = n^(1/4 - o(1)) under (C4), between Theorem B's n^(1/6) and the q = 2 value n^(1/3).
The remaining loss comes from the bulk directions (lam1 - lam_k > g_(K+1)), where the union bound is kept.

## 3. Corollaries for Tseitin formulas (conditional)

Corollary A (q = 2; 351 Corollary 4 with Theorem A). Conditional on Xiao's Proposition 3.2 and Lemma 4.2
(the latter's proof uses only (4.1), (4.2), connectivity and the fraction 1/2 of good labelings [349, 351]).
Let p be an odd prime, G_n connected 3-regular, and suppose at least half of all signings c satisfy (S1)-(S3)
and (A) with some L. Then every depth-d refutation of size S of Tseitin mod 2 on G_n (any charge of odd total)
in Xiao's calculus satisfies L < 100(p+1)((p-1) ceil(4 log(4S+4)))^d. Number of variables N = 2m = 3n.
Corollary C (q >= 3 prime, q != p) [by hand from Theorem B and Corollary B1; conditional on Xiao's
Proposition 3.2, used through its constant-width form for the width-q edge clauses ([350] Section 2 and
its review: Xiao's own (A.2) handles constant width; the bound is unchanged for q <= 2682 since
a = ((p-1)t)^d >= 9), and on Lemma 4.2, whose proof needs only p != q, an element of order q in an extension of
F_p, and the fraction 1/2 [349, 350]]. Let G_n be connected 3-regular. Suppose a set Omega of at least
(1 - delta_S) q^m labelings satisfies (C1)-(C3) and (D) with common parameters, and (P) is at most delta_F on
Omega, delta_S + delta_F <= 1/2. Then every depth-d refutation of size S of Tseitin mod q on G_n (charge with
nonzero total) satisfies L < 100(p+1)((p-1) ceil(4 log(4S+4)))^d, with N = qm = 3qn/2 variables.
Asymptotic form: if for every eps > 0 and n >= n0(eps) at least 3/4 of the labelings satisfy (C1) with
g >= n^(-2/3 - eps), (C2) with mu <= 4L n^(-1 + eps) for all L <= n, and (C3) with fixed eps0, tau
(tau <= 1/100 say), then L = n^(1/6 - O(eps)) is admissible and
   S >= exp(Omega_(p,q,eps)(n^((1/6 - O(eps))/d))).
With (C4) at the Kesten-McKay scale for the same labelings, Proposition B' (sketch) would give 1/4 in place
of 1/6.
Implication direction. (hypotheses on most labelings) AND (Xiao's Prop. 3.2 and Lemma 4.2) IMPLIES (the
size bound). Contrapositive: depth-d refutations of size below the bound would refute either the spectral
hypotheses on G_n or one of Xiao's two statements. Nothing here shows the hypotheses.

## 4. What an independent reviewer should check first
1. Lemma 0 (ii)-(iii): the LP step max(a + 2b) and the bound on ||w~ - v||^2 (Re v^*w~ >= sqrt(t) - ||v_I|| ||w_I||).
2. Theorem A: the count tau n + 2L + 2 rho E0 n/eps0^2 (two Bad sets, one I), and E0 < lam1 from (A).
3. Theorem B Step 3: the global rotation error is beta/2 at most, so the per-coordinate test is
   |x_i - v_i| < |v_i| sin(beta/2), not a bound in terms of the phase error (this is where the constants
   differ from a direct transcription of Xiao's (5.6)).
4. Theorem B Step 2: the union bound is over P_L, which includes a = 0; the vectors w~_a do not depend on
   (alpha, theta) because the lines are fixed in (B1) before the random choices.
5. Proposition B' (sketch): the decomposition w~_a - v = Z_a + R_a, the bound (*), and the exponent count
   K << n/(L r)^3, K >> L^3 (r Lambda)^(3/2) n^(-1/2); the Dudley step is cited from memory.
6. Corollary C: the edge clauses of Tseitin mod q have width q; for q >= 5 the width-3 statement of
   Proposition 3.2 does not apply as printed, and the constant-width extension from 350 is used.
