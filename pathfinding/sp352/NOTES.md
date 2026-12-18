# 352: notes (T3 numerics, T4 reading). T1 and T2 are in THEOREMS.md.

Labels: [by hand]; [computed] = scripts/ and out/, floating point, evidence only; [cited: source, statement]
with the sentence quoted; [read] = what a paper says about its own method, read by me from the text in
papers/ (no third-party code opened). Xiao-dependent statements are conditional (THEOREMS.md, status).

## T3. Numerics (floating point; every number below is read from out/)
Review note (G3 in REVIEW.md): several table entries below do not match out/summary_edge.txt as regenerated at 04:14 local; the file is authoritative. No conclusion depends on the differing entries.

Common setup [computed]: uniform simple random 3-regular graphs (configuration model with rejection), labels
uniform in Z/q; q = 2: real signed adjacency matrix; q = 3, 5: complex Hermitian with q-th roots of unity.
Top eigenpairs by scipy ARPACK (eigsh 'LA' for q = 2, eigs 'LR' for q >= 3), tol 1e-13. Solver check
(out/check_solver.txt): at n = 4000 the sparse top two eigenvalues agree with dense LAPACK to 1e-12 and the
eigenvector overlap is 1.00000000000000 (q = 2, 3, 5, 3 samples each); at n = 2*10^4 a larger Krylov space
(k = 12, ncv = 200) gives the same top two eigenvalues. Residuals ||Av - lam v|| are at most 6e-13 in all rows.
No run was stopped by the 40-minute limit except where noted.

### (i)+(ii) Edge statistics (scripts/edge_stats.py, summary scripts/summarise_edge.py -> out/summary_edge.txt)
n^(2/3) times the gap lam1 - lam2: median, 10th percentile, minimum, fraction below 0.25:
   q  n        samples  median  p10    min     P(<0.25)   sqrt(n) max|v_i| median   PR median
   2  2000      200     0.861   0.364  0.176   0.040      3.08                      0.350
   2  20000    1150     0.823   0.300  0.018   0.072      3.82                      0.335
   2  100000     30     0.903   0.306  0.100   0.067      4.31                      0.336
   2  200000     10     0.643   0.292  0.285   0.000      4.37                      0.330
   2  500000     32     0.849   0.304  0.146   0.094      4.68                      0.333
   3  2000      200     0.804   0.365  0.132   0.025      2.57                      0.509
   3  20000     750     0.777   0.396  0.103   0.024      3.03                      0.502
   3  200000     18     0.670   0.422  0.357   0.000      3.35                      0.500
   5  2000      200     0.775   0.415  0.135   0.035      2.52                      0.514
   5  20000     750     0.786   0.396  0.088   0.020      3.01                      0.501
   5  200000     18     0.664   0.537  0.467   0.000      3.40                      0.500
(full table with n = 5000, 50000, 100000 in out/summary_edge.txt.)
Mass of the 4L largest |v_i|^2, median over samples, against a same-size Gaussian vector (real for q = 2,
standard complex for q >= 3):
   q  n        L = n^(1/3): data / Gaussian     L = n^(1/4): data / Gaussian
   2  20000    27: 0.0507 / 0.0516              12: 0.0257 / 0.0265
   2  200000   58: 0.0144 / 0.0143              21: 0.0059 / 0.0060
   2  500000   79: 0.0086 / 0.0086              27: 0.0034 / 0.0034
   3  20000    27: 0.0334 / 0.0335              12: 0.0166 / 0.0168
   3  200000   58: 0.0092 / 0.0090              21: 0.0037 / 0.0037
   5  200000   58: 0.0088 / 0.0092              21: 0.0035 / 0.0037
Fraction of coordinates with |v_i| < eps0 n^(-1/2), mean over samples, against the exact Gaussian value
(real: P(|Z| < eps0); complex: 1 - exp(-eps0^2)):
   q  n        eps0 = 0.003       0.0125             0.05               0.1
   2  20000    2.39e-3 / 2.39e-3  9.99e-3 / 9.97e-3  3.99e-2 / 3.99e-2  7.97e-2 / 7.97e-2
   2  500000   2.40e-3 / 2.39e-3  9.99e-3 / 9.97e-3  3.99e-2 / 3.99e-2  7.97e-2 / 7.97e-2
   3  20000    8.5e-6 / 9.0e-6    1.58e-4 / 1.56e-4  2.52e-3 / 2.50e-3  9.98e-3 / 9.95e-3
   5  20000    1.0e-5 / 9.0e-6    1.48e-4 / 1.56e-4  2.46e-3 / 2.50e-3  9.88e-3 / 9.95e-3
(all six eps0 values and all n in out/summary_edge.txt; the per-sample maxima there are within a factor 2 of
the mean at n >= 20000.)
Top of the spectrum, for (C4) (scripts/top_k.py, out/top_k.txt): median n^(2/3)(lam1 - lam_k)/(k-1)^(2/3) for
k = 2..12 lies in [0.80, 1.18] for q = 2 and [0.82, 1.13] for q = 3 at n = 2*10^4 (100 samples) and 10^5 (20).
What this tests: the scale of the gap (n^(-2/3), stable median 0.6-0.9 for all n and q), and that the
quantities entering (S2'), (S3), (C2), (C3) have their Gaussian values, at n <= 5*10^5. What it does not test:
any rate, the tails over labelings that the hypotheses quantify (the "at least 3/4 of labelings" form), or
anything about n of the size where the theorems give L >= 1 (about 1e30 to 1e40).
The q = 2 n^(2/3)-gap lower tail: 3 of the first 8 samples at n = 5*10^5 fell below 0.25 against 7% at
n = 2*10^4 (1150 samples). 24 further samples (3 more seeds) gave none below 0.25, so 3 of 32 (9%) in all;
the first 8 were a fluctuation. Sorted n^(2/3) gaps of all 32: 0.146 0.166 0.220 0.303 0.316 0.409 ... 1.618
(out/summary_edge.txt, out/edge_q2_n500k_s*.tsv).

### (iii) Stability experiment, q = 2 (scripts/stability.py, summary out/summary_stability.txt)
24 graphs at n = 2000, 10 at n = 5000; for each graph and each L in {n^(1/4), n^(1/3), n^(1/2)} one random,
one top-|v| and one greedy attack. Decoders: plain top eigenvector, and an APPROXIMATE maximiser of Phi
(greedy inner minimum, 2000 supergradient steps from each of the top 6 eigenvectors). Fraction of labels
changed modulo a global flip (mean over graphs; the theorem's threshold is 0.05):
   n     L   attack   plain   approx. max-min   optimiser noise (same input, 2000 vs 3000 steps)
   2000  7   random   0.124   0.182             0.030
   2000  7   greedy   0.325   0.302
   2000  13  random   0.152   0.219             0.010
   2000  13  greedy   0.367   0.309
   2000  45  random   0.273   0.344             0.004
   5000  8   random   0.100   0.149             0.009
   5000  8   greedy   0.293   0.317
   5000  17  random   0.135   0.192             0.009
   5000  17  greedy   0.343   0.337
   5000  71  random   0.296   0.334             0.053
(top-|v| attacks and maxima in out/summary_stability.txt. Of the 306 (graph, L, attack) cases the plain
decoder changes more than 5% of the labels in 304, the approximate max-min decoder in 303.) The approximate
maximiser reaches Phi/lam1 between 0.849 and 0.982 (median 0.946). What this tests: at n <= 5000 neither decoder is stable for L >= 7; the approximate max-min
decoder is not better than the plain one there. What it does not test: the theorem's regime. Theorem A gives
L >= 1 only from n of order 1e30 (THEOREMS.md, Section 2.4), and at n = 5000 the deletion loss E0 (of order
1) is far above the gap (about 0.003), so Lemma 0 says nothing at these sizes. The maximiser is approximate
(its own label noise is 0.4% to 5%).
Supplement: the plain decoder at larger n (scripts/plain_scaling.py; L in {1, 4, 16}; mean fraction changed):
   L   attack  n = 2000  5000   20000  50000
   1   random  0.043     0.028  0.025  0.013
   4   random  0.092     0.069  0.046  0.029
   16  random  0.177     0.129  0.103  0.063
   4   greedy  0.268     0.242  0.250  0.206
   16  greedy  0.352     0.350  0.329  0.326
(rows: 120 to 45 per cell for random, 40 to 15 for greedy. The n = 2*10^5 run hit the 40-minute limit
after one full graph and part of a second; its rows (random L = 1: mean 0.008; greedy L = 16: 0.421, one graph) are in
out/summary_stability.txt and too few to read anything from.)
Reading [computed; the explanation is heur]: under random flips the change decays roughly like n^(-0.35) and
grows like sqrt(L), as first-order perturbation theory suggests (a change of size about sqrt(L) n^(-1/3) in
the eigenvector against coordinates of size n^(-1/2)); under greedy flips with L = 16 about a third of the
labels change at every n up to 5*10^4: the attack pushes lam1 across the gap. A first-order count suggests the
plain decoder survives greedy attacks only for L below about n^(1/3)/log n [heur]; this is the same scale as
Theorem A, but no theorem of that kind for the plain eigenvector is known to me (Davis-Kahan gives nothing
here because ||(A' - A) v|| is of order sqrt(L log n / n), far above the gap).

## T4. Where would signs (or q-phases) enter the known proofs?

Sources read (text in papers/): [HY] Huang, Yau, "Spectrum of random d-regular graphs up to the edge",
arXiv 2102.00963 (CPAM 2024), fetched today into papers/hy/: Sections 1.2-1.4, 2, 3, 4.1-4.2 statements,
7.1 statements, Appendix A.2; Sections 5-6 only through their statements and a keyword search.
[HHY] He, Huang, Yau, arXiv 2502.08897: Section 1, Section 2.5 (inputs from HMY). [Sh] Shmalo, Zenodo
24782993 (unrefereed; AI-produced proof by its own statement): Sections 1-2. [HMY] (arXiv 2412.20263) only
through HHY's restatement.

### The unsigned delocalization proof [HY] step by step
Marks: (A) unchanged under signs; (B) changed, with an obvious analogue; (C) uses the unsigned structure.
 1. Tree-like event. [HY Prop. 2.1] "All radius-R neighborhoods have excess at most omega" and "Most
    radius-R neighborhoods are trees". A property of the unsigned graph G. (A)
 2. Green's function on trees and tree extensions [HY Prop. 2.2, Def. 2.9, Props. 2.10-2.14]. On a tree every
    signing is a gradient, G_sigma = D A D with D diagonal +-1, so the signed Green's function is D G D:
    diagonal entries and moduli of off-diagonal entries are identical [by hand]. This covers every estimate
    stated in absolute value ((2.9), (2.17)-(2.22)) and the fixed-point identities Y_l(m_sc) = m_sc. (A) on tree
    neighbourhoods. For q-phases the same with D unitary. (A)
 3. Neighbourhoods with cycles: omega_d [HY Def. 2.6, Prop. A.2]. Prop. A.2's proof writes the Green's function
    of a unicyclic extension as a sum over non-backtracking paths ("Each vertex y with pi(y) = j corresponds to
    a non-backtracking path from i to j"). With signs each path carries the product of its signs, so the
    upper bound (2.9) is unchanged; the lower bound (2.10) |G_ii| >= c needs a check because the cycle sign
    (or q-phase holonomy w) now enters. For d = 3, i at distance h from a cycle C, t = -m_sc/sqrt(d-1)
    (|t| <= 2^(-1/2)), x = t^|C|: G_ii = m_d [1 + t^(2h)(w x/(1 - w x) + conj(w) x/(1 - conj(w) x))] [by hand,
    from (A.8) with path weights; |C| >= 3]. For h = 0 this is m_d (1 - x^2)/((1 - w x)(1 - conj(w) x)), of modulus
    >= |m_d| (1 - |x|)/(1 + |x|) >= 0.47 |m_d| for every unit w (w = 1 is HY's case, w = -1 a negative cycle);
    for h >= 1 the correction has modulus <= 2 |t|^(2h+3)/(1 - |t|^3) <= 0.55. So omega_3 >= 1 holds
    for signed and q-phase graphs [by hand, sketch; the omega_d + 1 cases of Remark 2.8 and d > 3 not checked].
    (B), checked here in sketch.
 4. Local resampling [HY Section 3]. Switchings act on the unsigned graph; "it is critical in our application
    that this restriction preserves the reversibility of the switching, i.e., the law for the graphs and their
    switched graphs is exchangeable." With signs, let a switched edge carry the sign of the edge it replaces
    (or record fresh signs in the resampling data): the map is still an involution on (graph, signing,
    resampling data) and preserves the product of uniform measures, the proofs of Props. 3.3 and 3.5 go through
    (bijection argument) [by hand]. (B), bookkeeping.
 5. Self-consistent equation for Q(G,z) = (1/Nd) sum_{i~j} G^(i)_jj [HY (1.6), Sections 5-6]. Q is an average of
    diagonal entries, so gauge invariant. The tools named in the text are the Schur complement formula (A.2)
    and the Ward identity (A.5), stated "For any symmetric N x N matrix H"; both hold for Hermitian matrices.
    Off-diagonal entries enter through absolute bounds. Concentration of boundary weights (Section 6.1) uses
    the randomness of the resampled endpoints; signs only add randomness. (A) at the level of the outline;
    I did not read Sections 5-6 line by line.
 6. Local law => delocalization [HY: "The delocalization of eigenvectors Theorem 1.4 follows from Theorem 4.2
    by a standard argument [27, Section 18.5]"]. |u_k(i)|^2 <= eta Im G_ii(lambda_k + i eta) holds for every
    Hermitian matrix. (A)
 7. Trivial eigenvalue [HY 1.4: "there is an outlier eigenvalue at d/sqrt(d-1) for d-regular graphs. We need to
    remove the contribution of the outlier eigenvalue from the self-consistent equation (1.8)"; (7.6): delta_Q
    "is the correction corresponding to the trivial eigenvalue"]. A keyword search finds d/sqrt(d-1) and the
    trivial eigenvector only in Sections 1 and 7 (before Appendix A), i.e. in the fluctuation averaging for
    extremal EIGENVALUES, not in the delocalization proof (Sections 2-6). Its use in Section 7: "Since 1 is an
    eigenvector of G with eigenvalue (d/sqrt(d-1) - z)^(-1), we have sum_i G_ij = sum_j G_ij = (d/sqrt(d-1) - z)^(-1).
    We recall that (b_alpha, c_alpha), (b_beta, c_beta) are uniform randomly picked directed edges", giving the
    explicit expectations (7.26). A signed matrix has no such identity. If the switched edges receive fresh
    independent signs, terms carrying one such sign have mean zero and the correction should disappear;
    otherwise a non-explicit term of order (1/N^2) 1^T G 1 takes its place [by hand, not worked out]. (B), to be
    checked; it matters for (S1), not for (S2).
 8. The 2-lift [Sh: "The matrix sqrt(q) H is the signed adjacency matrix of G. Its spectrum is the new
    spectrum of the 2-lift of G determined by sigma"]. The lift is a d-regular graph on 2N vertices whose
    antisymmetric eigenvectors are the signed eigenvectors, so a delocalization theorem for the lift would
    give (S2). But [HY]'s theorems hold "with respect to the uniform measure on Omega-bar", and a random signing
    of a uniform graph does not give a uniform d-regular graph on 2N vertices; HY's own remark on lifts ("It is
    interesting to see if the approach in this paper can be used to analyze extremal eigenvalues in this
    setting") is about lifts of a 2-vertex base graph. No shortcut through the lift. (C) for that route only.
For (S1) and (S3) at the edge:
 9. Edge gap (S1). [Sh] proves it (if correct) by a moment method in which signs are essential: "A product of
    their signs has expectation one when every edge of the union occurs an even number of times, and zero
    otherwise", conditioning on "an event involving only the underlying unsigned graph". The unsigned route
    ([HMY], loop equations) I did not read. A moment method gives eigenvalue statistics, not eigenvectors.
10. Gaussian edge eigenvectors (S3) [HHY]. Method: "By randomizing the boundary edges of large neighborhoods
    around a vertex o, we express the values of edge eigenvectors near o as a Poisson kernel-type integral
    over these randomized boundary values." The local part is steps 2-5 (A/B); the Gaussian wave covariance
    on the tree changes by the gauge D (A for |u(o)|, which is all (S3) needs). But HHY take as black boxes
    three results of [HMY] for the unsigned graph: optimal rigidity "|lambda_i - gamma_i| <= N^(-2/3+a)
    (min{i, N-i+1})^(-1/3)" (their Theorem 2.14), edge universality (Theorem 2.15) and the loop-equation
    estimates (2.28)-(2.30) (Proposition 2.16). Signed versions of these are not in [Sh] (which gives the TW
    law of lambda_1 and joint counts, not rigidity of all eigenvalues or Green's function bounds). (C) as
    far as available inputs go: this is where new work is needed.

### Verdict
- (S2), sup-norm delocalization of the top eigenvector of a random signing: "no obstacle found at the level of the outline" at the
  level of the outline of [HY] Sections 2-6 (tree gauge, signed omega_3 checked here in sketch, resampling with
  signs carried along, gauge-invariant self-consistent equation); the trivial eigenvalue enters only the
  eigenvalue part. I did not read Sections 5-6 line by line, so a hidden use of unsignedness there cannot be
  excluded.
- (S1) and (S3): "needs a new idea or a long adaptation at step 10": signed (and q-phase) versions of
  [HMY]'s optimal rigidity and loop-equation estimates. [Sh] supplies (S1) by a different method (unrefereed);
  it does not supply the Green's function bounds HHY need.
- q >= 3: steps 2, 5, 6 unchanged (unitary gauge), step 3 checked above for any holonomy, step 4 bookkeeping;
  the moment method of [Sh] would need new combinatorics (expectation of a product of phases is 1 iff the
  winding on every edge is 0 mod q), and the GOE comparison becomes GUE. Cannot tell more.
