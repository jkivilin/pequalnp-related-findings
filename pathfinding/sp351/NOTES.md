# 351, stage 1: can a stable equivariant decoder exist on bounded-degree expanders?

Everything that uses Xiao's lemmas (arXiv 2612.22450 v1, unrefereed) is conditional on them.
Labels: [Xiao] = his statement; [349] = re-derived by me in project 349; [by hand] = argument written here;
[computed] = scripts/, floating point unless said; [mem] = from memory, source to be checked; [heur] = heuristic.

## 0. The object
G = (V, E) connected, n vertices, maximum degree Delta, incidence matrix B. A decoder is a map
s : (Z/q)^E -> (Z/q)^V / <1> with s(c + B^T g) = s(c) + [g] (equivariance). A labeling c is L-good if
s(c + a) - s(c) has a representative of support at most n/20 for every a with at most L nonzero entries.
Xiao's Lemma 4.2 [349] needs a constant fraction of good labelings; a fraction 1/2 gives growth factor 2 in his
Section 3.1, a fraction delta gives 1/delta and changes constants only [by hand].
Equivalent form [by hand]: rho(c) = c - B^T s(c) depends only on the class of c modulo gradients and is a
representative of that class. So a decoder is a choice of one representative per class, and stability says
rho(class + a) = rho(class) + a - B^T g with g of small support.

## 1. Linear decoders do not exist, on any graph [by hand]
Proposition 1. Let s be additive (a homomorphism) and equivariant, and suppose every s(e), e an edge, has a
representative g_e of support at most sigma. Then Delta * sigma >= n - 1.
Proof. Equivariance at g = 1_w gives sum_{e at w} B_{w,e} [g_e] = [1_w]. The left side has the
representative sum_{e at w} B_{w,e} g_e of support at most Delta sigma. If Delta sigma < n - 1 it is not
1_w + k 1 for any k != 0 (support n - 1 or n), so it equals 1_w exactly, for every w. Let S be the matrix
with columns g_e; then S B^T = I. But B^T 1 = 0, so 0 = S B^T 1 = 1. Contradiction. QED.
So with L >= 1 and all labelings good one needs sigma >= (n-1)/Delta > n/20 for Delta < 20: a linear decoder
has no good labeling at all (for an additive s goodness does not depend on c). Any working decoder is
non-linear and fails on some labelings. This holds for Xiao's graph too; his decoder is non-linear.

## 2. The minimum-weight decoder is the ground state of a spin glass [by hand; heur]
For q = 2 let s(c) = [g] for a g minimising |c + delta g| (delta g = the cut of g), ties broken equivariantly.
This is the ground state of the +-J Ising model on G with couplings given by c.
Lemma 2 [by hand]. If s(c + a) - s(c) = [1_S] then |delta(S)| - 2 |rho(c) cap delta(S)| <= 2 |a cap delta(S)|.
Proof. Optimality of g for c gives |rho cap delta S| <= |delta S| / 2; optimality of g + 1_S for c + a gives
|(rho + a) cap delta S| >= |delta S| / 2; the two sets differ in at most |a cap delta S| edges. QED.
So this decoder is L-good at c as soon as every set S with n/20 < |S| <= n/2 has excitation energy
|delta S| - 2 |rho cap delta S| above 2L. For spin glasses on sparse random graphs the lowest excitations that
flip a constant fraction of the spins are expected to cost O(1) energy (replica symmetry breaking) [mem;
heur]. If so, the minimum-weight decoder is not L-good for growing L on typical c. I did not test this.

## 3. A design: Xiao's spectral decoder applied directly to the graph [by hand, conditional]
Xiao uses his paths only to turn the complete graph on b centres into a graph of degree 3; the decoder
itself lives on the complete graph. The same decoder can be run on any graph G:
- fix independent unit complex numbers theta_e, uniform on the circle, one per edge, and put
  A(c)_{uv} = theta_e zeta^(c_e) for e = (u -> v), A(c)_{vu} = its conjugate, zeta = exp(2 pi i / q);
- for fixed c the law of A(c) does not depend on c (each theta_e zeta^(c_e) is uniform);
- c -> c + B^T g conjugates A by D_g = diag(zeta^(g_v)) [by hand, as in 349];
- changing at most L entries of c changes A only in the rows and columns of at most 2L vertices;
- choose the line w maximising the minimum over deletions of at most 2L coordinates of the Rayleigh
  numerator (Xiao (5.4)), equivariantly; fix its phase by H(w) = sum alpha_i J_q(w_i); round the phases with
  random offsets; s(c) = [labels]. No path integration is needed.
Hypotheses on the ensemble A = A(0) (n by n, Hermitian, at most Delta entries of modulus 1 per row), with
exponents kappa, gamma, gamma' and probability 1 - o(1):
 H1 (edge gap): lambda_1 - lambda_2 >= n^(-kappa), and lambda_1 >= 1. (||A|| <= Delta always.)
 H2 (delocalization): the top eigenvector has ||v||_inf <= n^(-1/2 + gamma).
 H3 (few small coordinates): #{i : |v_i| < n^(-1/2 - gamma')} = o(n).
Theorem 3 (conditional) [by hand: Xiao's Lemmas 5.1 and 5.2 with the exponents redone; 349 for the
originals]. If H1-H3 hold with kappa + 2 gamma < 1, then for q >= 2 the decoder above is L-good on a 1 - o(1)
fraction of labelings for every L with L^2 log n <= n^(1 - kappa - 2 gamma - 2 delta), where delta > gamma' is
any fixed exponent (all exponent inequalities with a fixed positive margin).
Proof sketch, following Xiao step by step.
 (a) Deleting a set K of at most 4L coordinates from v lowers the Rayleigh numerator by at most
     3 Delta ||v_K||^2 <= E_0 := 12 Delta L n^(-1 + 2 gamma) (his computation with ||A|| <= Delta).
 (b) Lemma 5.1: a maximiser w for any matrix agreeing with A off 2L rows and columns satisfies
     ||w - v||^2 <= C Delta L n^(kappa + 2 gamma - 1) =: eta^2 after a phase choice. Deterministic.
 (c) Lemma 5.2: E |H(w) - H(v)|^2 <= (1+2q)^2 eta^2; the tail at threshold n^(-delta) is
     exp(-n^(-2 delta) / ((1+2q)^2 eta^2)); a union bound over (1 + qm)^L = exp(O(L log n)) perturbations
     needs L log n << n^(-2 delta) / eta^2, which is the condition on L. Then all lines are within
     O(n^(-delta + delta_0)) of v after the q-th root rotation, where |H(v)| >= n^(-delta_0), delta_0 small.
 (d) Rounding: coordinates with |v_i| < n^(-1/2 - gamma') are o(n) by H3; the others agree for all
     perturbations except O(n^(1 - 2(delta - delta_0) + 2 gamma' + 2 eps)) = o(n) of them.
 (e) Changed labels are o(n) <= n/20 vertices. No paths, so there is no "L b" term.
Consequence (conditional on Xiao's Proposition 3.2 and Lemma 4.2 as well): Tseitin mod q on G_n in
characteristic p not dividing q needs depth-d size exp(Omega(L^(1/d))) with N = q m = O(n) variables.
With the Tracy-Widom scale kappa = 2/3 + o(1) and gamma, gamma' = o(1) this gives L = n^(1/6 - o(1)).
For comparison: Xiao has n = b^2 and L = b^(1/100) = n^(1/200); the same accounting on his complete graph
allows L up to about b^(1/6) = n^(1/12) [by hand: his constraints are E_0 b^(3/4) small and L log b small
against b^(1/10); with the gap b^(-2/3) and thresholds chosen as above].
The method cannot exceed L of the order of the treewidth times log q, by the resolution upper bound [350].

## 4. Which spectral facts are needed, and what I know of sources [mem: all to be checked]
The ensemble: adjacency matrix of a bounded-degree graph with independent uniform unit phases on the edges
(a random U(1) connection, also called a random magnetic adjacency matrix or a random 1-lift with complex
phases).
- H1 with kappa < 1: an edge gap of polynomial size. For adjacency matrices of random d-regular graphs,
  edge universality with the n^(-2/3) scale: growing degree n^eps <= d <= n^(2/3 - eps)
  (Bauerschmidt-Huang-Knowles-Yau) and fixed d >= 3 (Huang-McKenzie-Yau 2024) [mem]. Those are for the real
  adjacency matrix without phases; I know no statement for the random-phase matrix. A gap of any polynomial
  size n^(-kappa), kappa < 1, would do; Tracy-Widom is not needed.
- H2: sup-norm delocalization of the top eigenvector. For random regular graphs: Bauerschmidt-Huang-Yau
  (local Kesten-McKay law, fixed d) and Huang-Yau [mem], again without phases.
- H3: a lower-tail bound on eigenvector entries; follows from Gaussianity of eigenvector entries
  (Bourgade-Yau type results for Wigner and sparse matrices) [mem]; not known to me for this ensemble.
- Gaussian edge weights would NOT work on bounded degree: unbounded weights localize the top eigenvector
  on the heaviest neighbourhood [heur; computed below].
- With phases the local structure is trivial: on a tree every phase pattern is a gradient, so on a
  locally tree-like graph the randomness acts only through cycles of length about log n [by hand]. This is
  why delocalization is plausible, and why existing proofs for random regular graphs might adapt.
The intermediate target (regular expander of degree b^eps on the centres, Gaussian weights as in Xiao): the
matrix is a generalized Wigner matrix with a sparse variance profile. Needed: the same H1-H3 for it. Local
laws for general variance profiles (Erdos-Knowles-Yau-Yin 2013) give eigenvector bounds in terms of the
sparsity only, which is too weak for H2 here [mem]; I know no edge-gap statement for a fixed sparse profile.
So the intermediate target needs the same kind of missing input as the direct design and gains less.

## 5. Numerical look at H1-H3 [computed, floating point; scripts/sparse_spectrum.py, out/sparse_spectrum.txt]
Random 3-regular graphs (configuration model, simple), uniform unit phases on the edges; medians over samples.
   n     samples  lambda_1   n^(2/3) gap (min)   sqrt(n) max|v_i| (max)   frac |v_i| < 0.25/sqrt(n)   PR
   250     40      2.806       0.88 (0.27)          2.0 (2.9)                 0.060                  0.554
   500     30      2.814       0.86 (0.21)          2.2 (2.7)                 0.063                  0.529
  1000     20      2.819       0.72 (0.26)          2.5 (2.8)                 0.054                  0.494
  2000     10      2.823       0.83 (0.28)          2.5 (3.0)                 0.062                  0.509
(The n = 4000 row is appended at the end of this file when the run finishes.)
Reading: lambda_1 approaches 2 sqrt(2) = 2.828, the edge of the Kesten-McKay law for degree 3; the gap scales
like n^(-2/3) with a stable constant; the largest coordinate is a small multiple of n^(-1/2); the
participation ratio 1/(n sum |v_i|^4) is near 1/2, the value for a complex Gaussian vector; the fraction of
coordinates below 0.25/sqrt(n) is near 1 - exp(-1/16) = 0.061, again the Gaussian value. So at these sizes
H1 (kappa = 2/3), H2 and H3 all look true for the random-phase matrix. This is evidence at n <= 4000, not a
proof, and says nothing about a rate.
Control: the same graphs with complex Gaussian weights have a localized top eigenvector (participation
ratio 0.02 at n = 250 falling to 0.002 at n = 2000; sqrt(n) max|v_i| growing from 9 to 26), as expected.
Stability probe (plain top eigenvector, not Xiao's maximiser over deletions): after changing the phases of
L = round(n^0.15) random edges, 1 - |<v, v'>|^2 has median 0.02 to 0.06 but maxima up to 0.6 at n <= 500.
The plain eigenvector is therefore not uniformly stable at these sizes, consistent with first-order
perturbation theory (a change of size about sqrt(L/n) against a gap n^(-2/3)); the maximiser over deletions
is what Lemma 5.1 controls, and I did not compute it.

## 6. Sparse linear systems beyond graphs (toward 3-XOR): not reached
For a system A y = beta with three variables per equation the operator side generalizes [350 proposal], but
the decoder has to choose, equivariantly, a potential on the equations modulo the certificate. The
spectral step above uses that a graph edge joins two vertices, so that phases zeta^(c_e) form a Hermitian
matrix whose conjugation by diagonal matrices is the gauge action. For hyperedges of size three I have no
analogue (a tensor, not a matrix). Stage 1 says nothing on this.

## 7. Verdict of stage 1
- No obstruction found for non-linear decoders on bounded-degree expanders. The one obstruction proved
  (Proposition 1) is for linear decoders and holds on every graph.
- A concrete design exists: Xiao's decoder run directly on the graph with random unit phases. Its
  stability proof is his, verbatim up to exponents (Theorem 3), GIVEN three spectral hypotheses H1-H3 on the
  random-phase adjacency matrix. Numerically they hold at n <= 4000 on random 3-regular graphs with the
  Tracy-Widom scale. I know no proof of any of them for this ensemble.
- If H1-H3 hold with the Tracy-Widom scale, and Xiao's Proposition 3.2 and Lemma 4.2 hold, then Tseitin mod q
  on random 3-regular graphs needs depth-d AC0[p]-Frege size exp(n^((1/6 - o(1))/d)), with a number of
  variables linear in n. That would be a natural family and a better exponent than 1/200.
- What stage 1 does not give: anything unconditional; anything for hypergraph systems (3-XOR, random
  3-CNF); a check that the three hypotheses are in the literature in some form (my sources are from memory).
- The intermediate target (expander of degree b^eps on the centres) needs the same kind of missing spectral
  input and gains less, so I would drop it in favour of the direct design.
Recommended next step, if any: a literature search by someone who can read the random-matrix sources, for
edge gap and eigenvector delocalization of random-phase (U(1)-lifted) adjacency matrices of regular graphs;
and an exact-arithmetic-free but larger numerical study (n up to 10^5 with sparse eigensolvers) of H1-H3 and
of the maximiser over deletions.

## 8. Appended: the n = 4000 rows of the run (4 samples)
n= 4000 phase samples  4: lambda1 2.825  n^(2/3)*gap 0.68 (min 0.21)  sqrt(n)*max|v| 2.9 (max 3.0)  frac small 0.067  PR 0.495  1-overlap^2 after L=3 edge changes: median 0.017, max 0.081
n= 4000 gauss samples  4: lambda1 3.913  n^(2/3)*gap 33.03 (min 10.45)  sqrt(n)*max|v| 37.6 (max 38.4)  frac small 0.988  PR 0.001  1-overlap^2 after L=3 edge changes: median 0.000, max 0.000

# Stage 2 (18 Dec): sources read, Theorem 3 in full, novelty

Sources read today (PDF text in papers/; statements quoted are as printed):
[HMY] Huang, McKenzie, Yau, "Ramanujan property and edge universality of random regular graphs",
      arXiv 2412.20263 v2 (abstract, Theorem 1.2 and the paragraphs after it, the paragraph on lifts and
      eigenvectors in Section 1).
[HHY] He, Huang, Yau, "Gaussian waves and edge eigenvectors of random regular graphs", arXiv 2502.08897
      (abstract, Theorem 1.1, Remarks 1.2, 1.3).
[Sh]  Shmalo, "The spectral edge of signed random regular graphs of fixed degree", Zenodo record 24782993,
      dated December 2026, unrefereed (abstract, Theorem 1.1, introduction, start of Section 9).
[LZ]  Liu, Zou, "Edge universality for inhomogeneous random matrices", arXiv 2508.17838 (abstract,
      Theorem 7.8 and the lines before it, open question (iv)).
Downloaded but not read beyond a search for keywords: arXiv 1910.10121, 1311.3268, 2602.00975.

## 9. A simplification found while reading: for q = 2 no auxiliary randomness is needed [by hand]
For q = 2 the matrix A(c)_{uv} = (-1)^(c_e) is the SIGNED ADJACENCY MATRIX of G with signs given by the
labeling. A uniform labeling is a uniform signing. So H1-H3 "for most labelings" is a statement about
random signings of G, the model of [Sh] and of the 2-lift literature; the phases theta_e of Section 3 are
not needed. The matrix is real symmetric, the top eigenvector is real and defined up to a sign, which is a
constant shift of the labels. So Xiao's phase fixing H(w), his random rounding offsets and his union bound
over perturbations all disappear. What remains is his Lemma 5.1, which is deterministic.

## 10. Theorem 3 for q = 2, in full [by hand; conditional on (S1)-(S3) below]
Setting. G connected, Delta-regular, n vertices, Delta >= 3 fixed. (Notation as in Xiao from here on: d is the
proof depth and D the degree of a local evaluation; the graph degree is Delta.) For c in F_2^E let A(c) be the symmetric matrix
with A(c)_{uv} = (-1)^(c_e) for an edge e = uv and 0 otherwise. Then ||A(c)|| <= Delta, and
A(c + B^T g) = D_g A(c) D_g with D_g = diag((-1)^(g_v)).
Decoder. Fix L and put M = 2L. For a unit vector w and a set J of at most M coordinates let w_{-J} be w with
the coordinates in J set to 0 (not renormalized), and Phi_c(w) = min over |J| <= M of w_{-J}^T A(c) w_{-J}.
Phi_c is continuous on the sphere, so it has maximisers; Phi_{c + B^T g}(D_g w) = Phi_c(w). On each class of
labelings modulo gradients pick a representative c0 and one maximiser w(c0), and put
w(c0 + B^T g) = D_g w(c0). This is well defined up to sign: B^T g = B^T g' forces g - g' constant, so
D_g = +-D_g'. Labels: a_v(c) = 1 if w(c)_v < 0, 0 if w(c)_v > 0; where w(c0)_v = 0 put a_v(c0) = 0 and
a_v(c0 + B^T g) = g_v. Then s(c) = [a(c)] is well defined modulo constants and s(c + B^T g) = s(c) + [g].
Conditions on a labeling c, with exponents kappa, gamma >= 0 and a constant eps0 > 0; v is a unit top
eigenvector of A(c):
 (S1) lambda_1(A(c)) >= 1 and lambda_1(A(c)) - lambda_2(A(c)) >= n^(-kappa);
 (S2) max_i |v_i| <= n^(-1/2 + gamma);
 (S3) #{i : |v_i| < eps0 n^(-1/2)} <= n/200. (More generally <= theta n; the proof needs
      2 (theta + eta^2 / eps0^2) <= 1/20 with eta^2 = 108 Delta L n^(kappa + 2 gamma - 1); theta = 1/200 and
      eta^2 <= eps0^2 / 50 is one choice.)
Theorem 3 (q = 2). If c satisfies (S1)-(S3) and
      L <= eps0^2 n^(1 - kappa - 2 gamma) / (5400 Delta),
then c is L-good for s: for every a with at most L nonzero entries, s(c + a) - s(c) has a representative of
support at most n/20.
Proof. Put E0 = 12 Delta L n^(-1 + 2 gamma). The hypothesis gives E0 n^kappa <= eps0^2 / 450 < 1/2 <= lambda_1 / 2.
Fix a and let I be the set of endpoints of the edges of a, |I| <= 2L. A(c + a) and A = A(c) agree outside
the rows and columns in I.
 Step 1 (a good candidate). Let K be any set of at most 4L coordinates. Since A v = lambda_1 v,
   v_{-K}^T A v_{-K} = lambda_1 - 2 lambda_1 ||v_K||^2 + v_K^T A v_K >= lambda_1 - 3 Delta ||v_K||^2
   >= lambda_1 - 3 Delta * 4L * n^(-1 + 2 gamma) = lambda_1 - E0 > 0,
   using lambda_1 <= Delta, ||A|| <= Delta and (S2). Let u = v_{-I} / ||v_{-I}||. For |J| <= M the vector u_{-J}
   vanishes on I, so u_{-J}^T A(c+a) u_{-J} = v_{-K}^T A v_{-K} / ||v_{-I}||^2 with K = I u J, |K| <= 4L.
   Hence Phi_{c+a}(u) >= lambda_1 - E0.
 Step 2 (every maximiser is close to v). Let w maximise Phi_{c+a} and x = w_{-I} (take J = I, allowed since
   |I| <= M). Then lambda_1 - E0 <= Phi_{c+a}(w) <= x^T A(c+a) x = x^T A x. With t = (v . x)^2 and
   ||x||^2 = 1 - ||w_I||^2 <= 1, the spectral decomposition gives
   x^T A x <= lambda_1 t + lambda_2 (||x||^2 - t) = lambda_1 ||x||^2 - (lambda_1 - lambda_2)(||x||^2 - t).
   Both corrections are nonnegative, so lambda_1 (1 - ||x||^2) <= E0 and
   (lambda_1 - lambda_2)(||x||^2 - t) <= E0. By (S1): ||w_I||^2 <= E0 and t >= 1 - E0 - E0 n^kappa.
   Choose the sign of w with v . x >= 0; then v . x >= t and
   ||x - v||^2 = ||x||^2 - 2 v . x + 1 <= 2 - 2t <= 2 E0 (1 + n^kappa) <= 4 E0 n^kappa.
   So ||w - v|| <= ||w_I|| + ||x - v|| <= 3 sqrt(E0 n^kappa), i.e. ||w - v||^2 <= eta^2 := 9 E0 n^kappa =
   108 Delta L n^(kappa + 2 gamma - 1) <= eps0^2 / 50.
 Step 3 (labels). If the signs of w_i and v_i differ, or w_i = 0, then |w_i - v_i| >= |v_i|. So the number
   of i with |v_i| >= eps0 n^(-1/2) at which the label of w differs from the sign label of v is at most
   eta^2 n / eps0^2 <= n/50; with (S3) the labels of w differ from those of v in at most n/50 + n/200
   places. This holds for a = 0 and for the given a (with the sign choices of Step 2, which shift all
   labels by a constant). Hence s(c + a) - s(c) has a representative of support at most
   2 (n/50 + n/200) = n/20. QED.
Remarks. (i) Steps 1 and 2 are Xiao's Lemma 5.1 with ||A|| <= Delta in place of 4 and general exponents.
(ii) No condition is put on A(c + a). (iii) No union bound over a is used, which is why L can be as
large as n^(1 - kappa - 2 gamma); in Xiao's complex setting the union bound over perturbations limits L
further.
Corollary 4 (conditional on (S1)-(S3) for at least half of the labelings of G_n, and on Xiao's
Proposition 3.2 and Lemma 4.2 for q = 2). For odd primes p, Tseitin mod 2 on G_n (Delta = 3, any charge of odd
total) needs, at depth d and size S in Xiao's calculus,
   eps0^2 n^(1 - kappa - 2 gamma) / 16200 < 100 (p+1) ((p-1) ceil(4 log(4S+4)))^d.
With kappa = 2/3 + o(1) and gamma = o(1): S >= exp(n^((1/3 - o(1))/d)), with N = 2m = 3n variables.
(For Delta > 3 the vertex clauses have width Delta; Xiao's (A.2) handles constant width [350].)
For q >= 3 the matrix A(c)_{uv} = zeta^(c_e) is complex Hermitian with entries q-th roots of unity; the
decoder then needs Xiao's phase fixing and rounding, and the accounting of Section 3 gives L up to about
n^(1/6). I have not written that case out beyond Section 3.

## 11. What is known about (S1)-(S3), source by source
Model needed: uniform random signs on the edges of a d-regular graph, d fixed (q = 2); statements may be
for a random graph, since [Sh] says "The conditional distribution given G converges in probability", which
gives fixed graph sequences.
(S1) edge gap.
 - [Sh] Theorem 1.1 (fixed d >= 3, uniform simple d-regular G, independent fair signs): the largest
   eigenvalue of the signed matrix divided by sqrt(d-1) "has GOE Tracy-Widom fluctuations at 2 on the scale
   (AN)^(-2/3)"; "The same conclusion holds for -lambda_N. The upper-edge counts above any fixed finite
   list of scaled thresholds converge jointly to the corresponding GOE counts, also conditionally in
   probability." Joint counts give the joint limit of (lambda_1, lambda_2), so (AN)^(2/3)(lambda_1 -
   lambda_2) has an almost surely positive limit and (S1) holds with kappa = 2/3 + eps [by hand]. STATUS:
   claimed in an unrefereed preprint dated this month; I did not check its proof. Its introduction says
   that Sodin's earlier statement of this result "was later withdrawn, and the erratum ... records that
   its graph probability estimate ... cannot hold as stated". So (S1) for signed graphs has one claimed
   proof and one withdrawn one.
 - [HMY] Theorem 1.2: for the UNSIGNED adjacency matrix, fixed d >= 3, the joint law of
   (AN)^(2/3)(lambda_{i+1} - 2), 1 <= i <= k, agrees with the GOE up to O(N^(-a)). That gives the gap for
   the unsigned graph, not for signings. [HMY] also write, about random lifts of a base graph with two vertices
   and d edges, "It would be interesting to explore if the approach in this paper can be applied to analyze
   extremal eigenvalues in this setting"; that sentence is about those lifts, not about signings.
 - [LZ] Theorem 7.8: random 2-lifts of a uniform d-regular graph with d >> N^(2/3 + tau): the rescaled
   second eigenvalue of the lift converges to TW_1. Dense degrees only, and one eigenvalue.
(S2) sup-norm delocalization.
 - Unsigned: [HMY] states "The complete delocalization of eigenvectors in sup norm was proven in previous
   works [14, 58]", i.e. Bauerschmidt-Huang-Yau (CMP 2019) and Huang-Yau (CPAM 2024); I did not open those.
 - Signed: nothing found. [LZ] lists it as open: "(iv) Delocalization of edge eigenvectors. This paper
   focuses solely on eigenvalue statistics. A natural further question is whether the eigenvectors
   associated with the edge eigenvalues are delocalized".
(S3) few small coordinates.
 - Unsigned: [HHY] Theorem 1.1: the edge eigenvectors, rescaled by sqrt(N) and restricted to a ball around
   a fixed vertex, "jointly converge to the Airy_1 point process and independent Gaussian waves". At radius
   0 this gives sqrt(N) u(o) -> N(0,1); with exchangeability of the vertices and Markov's inequality the
   expected fraction of coordinates below eps0 N^(-1/2) tends to P(|Z| < eps0), which is (S3) for small
   eps0 with probability close to 1 [by hand].
 - Signed: nothing found.
Summary: for signed regular graphs of fixed degree, (S1) is claimed (unrefereed, this month), (S2) and (S3)
are not in the sources I found; all three are theorems for the unsigned graph. Whether the methods of
[HMY], [HHY] extend to signings I cannot judge. For q >= 3 (entries q-th
roots of unity, the new spectrum of a cyclic q-lift) I found nothing.
Numerics for the signed ensemble [computed, floating point, scripts/sign_spectrum.py, 147 samples,
n = 250 to 4000, random 3-regular graphs]: lambda_1 from 2.812 to 2.827; n^(2/3) times the gap has median
0.72 to 0.90 at every n (smallest value seen 0.047); sqrt(n) max|v_i| has median 2.4 to 3.5 (largest 6.2);
the fraction of |v_i| < 0.1/sqrt(n) is 0.072 to 0.082 (a real Gaussian gives 0.080); participation ratio
0.30 to 0.41 (a real Gaussian vector gives 1/3). Consistent with (S1)-(S3) at kappa = 2/3.

## 12. Novelty of the consequence (one extended web search, 18 Dec)
No result found on AC0[p]-Frege lower bounds for Tseitin formulas on random regular graphs or with linearly
many variables, apart from Xiao's paper itself. The search returned earlier bounded-depth Frege results
WITHOUT modular gates for Tseitin on all graphs (size 2^(tw^(Omega(1/d))), search summary only) and a
polynomial-calculus space bound on random regular graphs. So the consequence of Corollary 4 appears not to
be in print; the search was one query and its summaries, not exhaustive.

## 13. Verdict of stage 2
- q = 2 turns out simpler than stage 1 said: the decoder is the sign pattern of a deletion-robust top
  eigenvector of the signed adjacency matrix, the proof is one deterministic lemma (Theorem 3 above, written
  in full), and L can reach n^(1/3 - o(1)).
- The spectral input is exactly three statements about random signings of a 3-regular graph. One is claimed
  in a preprint from this month; two are open in what I read, though proved for unsigned graphs.
- So Corollary 4 rests on: Xiao (unrefereed), [Sh] (unrefereed), and two statements nobody has claimed.
  It is a programme, not a theorem.

## 14. Outcome of the independent review (Opus, 18 Dec) and corrections
Confirmed by the reviewer: Theorem 3 with every constant; "L-good" matches Xiao's (4.2) and equivariance his
(4.1); ties are harmless; no union bound is needed because Theorem 3 is deterministic in c; Proposition 1
(it extends to affine maps); Corollary 4 as a plug-in.
Corrections and additions, with the basis of each:
- Notation: Section 10 now uses Xiao's letters (d depth, D degree of the local evaluation, Delta graph
  degree). Sections 0 to 8 still use d for the graph degree in places.
- The hypothesis, quantified: for every eps > 0 there are eps0 > 0 and n0 such that for n >= n0 at least
  half of all signings of G_n satisfy (S1) lambda_1 >= 1 and gap >= n^(-2/3 - eps), (S2) sup-norm at most
  n^(-1/2 + eps), (S3) #{|v_i| < eps0 n^(-1/2)} <= n/200. Then L = floor(eps0^2 n^(1/3 - 3 eps) / 16200).
- (S3) with n/200 is demanding: the reviewer's own script needs eps0 of about 0.003 per sample
  [reviewer's computation, not mine]. The parametrised form is in Section 10.
- My runs in Section 11 use the threshold 0.1 n^(-1/2); they show Gaussian-like coordinate statistics but do
  NOT test (S3) as stated (a fraction 0.08 is far above 1/200).
- [Sh]: the paper states "The work was done by multiple AI agents, Codex and Claude ... No proof assistant
  was used" [read by me today in papers/zenodo_signed.txt, final section]. Theorem 1.1 itself is the
  conditional Tracy-Widom statement; the phrase "(AN)^(-2/3)" is from the abstract. (S1) at
  kappa = 2/3 + eps follows from the joint-count sentence by taking a grid of thresholds [by hand].
- Unsigned delocalization, the right citation [per the reviewer; I did not open it]: Huang-Yau, CPAM 2024,
  Theorem 1.4: fixed degree >= 3, all eigenvectors, sup-norm at most (log N)^O(1) / sqrt(N).
  Bauerschmidt-Huang-Yau Theorem 1.2 covers the bulk and large degree only.
- Closest result for lifts [per the reviewer; not read by me]: Huang-Xu, arXiv 2610.37463, delocalization
  for random N-lifts of a fixed base graph away from singular energies. It does not cover a 2-lift of a
  growing graph, which is what a signing is.
- Not to be posted: the remark on Delta > 3 and the sketch for q >= 3.
