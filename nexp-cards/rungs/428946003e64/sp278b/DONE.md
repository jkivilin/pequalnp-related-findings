# Side project 278: pair rank dispersers (428946003e64) and the collision lemma (de14fbdbef58)

Status: final (2026-12-14). "Proved" means a complete proof on paper below; numerics and heuristics are
labelled as such. Neither card is settled.

Ranked results (strongest first)
1. Theorem S (R8, card 5cfe17ebbb6e): the asymmetric splice holds when x lists depend arbitrarily on the
   x part and the colour is any function of (Hx, Lx), rank L = O(r/log r); y lists arbitrary; q >= 2^23.
   Proved via R6 (rank lemma) + R7 (polynomial lemma). Files: part2check.py (sanity checks).
2. Lemma T1 (R1, card 428946003e64): Moore-determinant bound on bad seeds of the Frobenius condenser
   over F2[X]. Proved; divisibility and counting steps in Lean (T1Core.lean); t1check.py numerics.
3. Lemma C + audit (R2): the condense-and-dualize recursion costs (3/8) A(alpha)/log2(1/alpha) L^2;
   T1 gives 1.867 (audit 1.85 at L = 1024), one log less gives 0.933. Precise open target stated.
   Files: recursion.py, recursion.out.
4. Lemma D (R10, both cards): dense palettes (g phi > 2^-3/4) give the pair for arbitrary schedules.
5. Lemma F (R3): row-wise trace field reduction needs >= (2 - 2/Q)^r multipliers.
6. Lemma X (R9): x-only schedules reduce to a question on one input space; Example W (R8).
7. R5: parent-need remarks (m+1 lower bound; field multiplications need all 2^m).
8. R4: literature check (Goyal-Guruswami FSTTCS 2026 read in full where relevant; GRSZ26, CDG26).

Ready-to-post texts (all <= 2000 bytes, measured with wc -c): findings/finding_428946003e64.txt,
findings/finding_5cfe17ebbb6e.txt, findings/finding_de14fbdbef58.txt; proposals:
findings/proposal_extends_428946003e64.txt, findings/proposal_extends_5cfe17ebbb6e.txt.
They are reproduced at the end of this file.

## Part (1): explicit pair rank dispersers (card 428946003e64)

Verdict: no construction with coefficient < 1 found. The obstruction is reduced to one quantitative
gap (Lemma C + Lemma T1): every known F2-linear condenser pays two logarithms per seed, which gives
coefficient 1.867; one logarithm less would give 0.934 < 1.

### R1. Lemma T1 (Moore determinant bound for the PV-type condenser over F2[X]) -- proved

Setting. n >= 2, E in F2[X] irreducible of degree n, so F2^n = F2[X]/(E) (polynomials of degree < n).
Fix c >= 1, h = 2^c, r' >= 1. For f of degree < n put f_i = f^(h^i) mod E (degree < n), i < r'.
Seeds: monic irreducible p in F2[X] of degree l. Output C_p(f) = (f_i mod p)_{i<r'}: r'*l bits,
F2-linear in f (Frobenius powers are F2-linear).

Lemma T1. Let U <= F2^n have dimension S <= c*r'. Call p bad for U if C_p is not injective on U.
Put D = (n-1) * sum_{e<S} 2^(e mod c)  (<= r'(2^c - 1)(n - 1)). Then
  (a) #bad p of degree l <= D/l;
  (b) more strongly sum_p l * dim ker(C_p|U) <= D.

Proof. Take a basis u_1..u_S of U. For e < S write e = c*i_e + t_e with 0 <= t_e < c; then i_e < r'.
Let N' be the S x S matrix over F2[X] with N'[e][j] = ((u_j)_{i_e})^(2^t_e), computed WITHOUT reduction
mod E. Each entry has degree <= (n-1)2^(t_e), so deg det N' <= D (one entry per row).
Modulo E, N'[e][j] = u_j^(2^(c i_e + t_e)) = u_j^(2^e): N' mod E is the Moore matrix of u_1..u_S
over F_(2^n). Since the u_j are F2-independent, the Moore determinant is nonzero, so det N' is not
divisible by E; in particular det N' != 0.
Let p be bad and 0 != a in F2^S with g = sum_j a_j u_j satisfying g_i = 0 mod p for all i < r'.
Because each g_i and (u_j)_i has degree < n and both sides agree mod E, g_i = sum_j a_j (u_j)_i
exactly. For row e: sum_j a_j N'[e][j] = (sum_j a_j (u_j)_{i_e})^(2^t_e) = (g_{i_e})^(2^t_e)
(Frobenius is additive and a_j in {0,1}), which is 0 mod p. So N' mod p has the nonzero kernel vector a,
hence p | det N'. A nonzero polynomial of degree <= D has at most D/l distinct irreducible factors of
degree l: (a). For (b): F2-independent 0/1 vectors stay independent over F2[X]/(p), so the nullity of
N' mod p is >= k_p = dim ker(C_p|U); by Smith normal form over the local ring at p, p^(k_p) | det N'. QED.

Use for pairs. A seed is bad for (U,V) if bad for U or for V: at most 2D/l bad seeds. With I(l) monic
irreducibles of degree l, any l with I(l) > 2D/l leaves a good seed; seed length log2 I(l) ~ l - log2 l.
Output r'l bits for S = c r' input dimensions, so output (1+alpha)S means l = (1+alpha)c, and
l - c ~ log2(2 r' n) gives seed ~ (1 + 1/alpha) * log2(2 S n / c), i.e. a(alpha) = 2(1 + 1/alpha) when
S = Theta(n) (both logs, of S and of n, are paid).

Lean: T1Core.lean (Mathlib only; axioms propext, Classical.choice, Quot.sound; no sorry) proves the
divisibility step (bad_prime_dvd_det: a 0/1 kernel vector mod p gives p | det N', via Frobenius on
sums in characteristic 2) and the counting step (card_bad_mul_le: card * l <= sum_e d 2^(t_e) for any
finset of bad monic irreducibles of degree l, from det N' != 0 and deg w <= d). The Moore input
det N' != 0 (Moore determinant of F2-independent elements is nonzero) is a hypothesis there; it is the
classical Moore determinant formula (cited from memory: Lidl-Niederreiter, Finite Fields, Lemma 3.51).

Check (numerics, not proof): t1check.py computes det N' by fraction-free elimination over F2[X] and
lists bad primes for 300 random subspaces plus hill climbing for 9 small cases (n = 9..14): det N' != 0
always, every bad prime divides it, #bad <= D/l always. These cases have fewer primes than D/l, so they
do not test tightness of D.

### R2. Lemma C (cost of condense-and-dualize) and audit -- proved (calculus) + exact numerics

Scheme (pjscruggs's recursion, 222676): to handle (n; s) with s <= n/2, pick a pair condenser
C: F2^n -> F2^((1+alpha)s) injective on both U and V, then solve (n'; s) with n' = (1+alpha)s by duality:
P is injective on C(U), C(V) iff ker P is a common complement, iff rowspace(D) for a D solving
(n'; n' - s) = (n'; alpha s). Output W = P C. Stop when s(n - s) <= C0*m: there a greedy cover over all
s x n matrices (time 2^O(C0 m)) gives O(s(n - s)) members, since a uniform W is injective on both
members of any pair with probability >= 0.2888^3 (condition on the intersection, then the two
complements are independent).

Lemma C. If the condenser seed costs a(alpha) * log2(n) bits at ambient n, the ambient shrinks by the
factor alpha per level, from m to about sqrt(m) (L = log2 m down to L/2), so
  log2 |family(m, m/2)| = (3/8) * a(alpha) / log2(1/alpha) * L^2 + O(L log L).
Target (size m^(L - O(1)), coefficient <= 1) needs a(alpha) < (8/3) log2(1/alpha) for some alpha.
- T1/PV/GUV-type (R1): a = 2(1 + 1/alpha); min over alpha of (3/4)(1+x)/log2(x), x = 1/alpha, is
  1.8669 at alpha = 0.278.
- One logarithm less, a = 1 + 1/alpha: 0.9334 at alpha = 0.278.
- With a = kappa(1 + 1/alpha) the target holds iff kappa < 1.0714.

Audit (recursion.py, exact I(l) by Moebius; greedy alpha policy per level, c chosen from a geometric
grid; base when s(n-s) <= 4m; log2 of family size / L^2):
  L          32     64     128    256    512    1024
  T1         1.619  1.722  1.784  1.832  1.839  1.854   (slope 1.859 at L=1024; limit 1.867)
  one log    1.003  0.967  0.952  0.947  0.937  0.936   (limit 0.933)
So with T1 the recursion lands near m^(1.87 log m), and the precise missing tool is:

  Open target. An explicit F2-linear pair condenser (n; s) -> ((1+alpha)s) whose bad-seed count for
  each subspace is 2^c * n^(1+o(1)) (T1 has 2^c * (s/c) * n), listable in time 2^O(n).

T1 bound versus truth: for S <= c (r' = 1) the bound D/l is attained only if every nonzero element of U
is a product of degree-l irreducibles up to the Moore structure; a direct adversarial construction gives
only about S n / l bad primes. Whether the extra S/c factor is real for some U (subfield-type
subspaces) is unresolved; small exhaustive cases (t1check.py) are uninformative.

### R3. Row-wise field reduction needs exponentially many multipliers -- proved

Lemma F. Let Q = 2^t and let G be a family of diagonal matrices Gamma over F_Q such that for every
M in GL_r(F_Q) some Gamma in G has Tr(Gamma M) (entrywise absolute trace) in GL_r(F2). Then
|G| >= (2 - 2/Q)^r.
Proof. Restrict to diagonal M = diag(mu_1..mu_r). Then Tr(Gamma M) is invertible iff
Tr(gamma_i mu_i) = 1 for all i. For gamma != 0, exactly Q/2 of the Q - 1 values mu in F_Q^* give
Tr(gamma mu) = 1 (gamma = 0 gives none). Choose mu_1 to minimise the survivors: at most a
Q/(2(Q-1)) fraction survives; repeat for each i. Some M leaves no survivor unless
|G| (Q/(2(Q-1)))^r >= 1. QED.
So reducing an F_Q-linear pair disperser to F2 by row-wise trace multipliers costs about r seed bits,
far over budget. The field reduction that does work (Goyal-Guruswami FSTTCS 2026, Lemma 14: read an
F_(q^d)-linear map as F_q-linear) multiplies the output length by d, (k, s, r) -> (kd, sd, r); it is
useful only before an inner brute-force step, see R4.

### R4. Literature checked (read, not from memory) and why it does not reach r ~ m/2

- Goyal-Guruswami, FSTTCS 2026 (LIPIcs vol. 400, paper 34; dl/drops/gg.pdf). Single-subspace lossless
  rank dispersers over every fixed F_q with O(r^2 k)-O(r^3 k) maps (Thms 16, 18, 20, 21), built from:
  composition of condensers (Lemma 13), field reduction (Lemma 14, output length times d), and an inner
  disperser found by brute force / conditional expectations (Thm 9: q^O(kr) time for size O(r(k-r))).
  Theorem 20 runs in time (q r log k)^O(r^2) poly(k). At r ~ m/2 this is 2^O(m^2 log m), outside the
  2^O(m) budget; inside the budget it applies for r <= c sqrt(m / log m) only. Also, all four theorems
  guarantee SOME good map per subspace, while a pair needs a common good map (bad fraction < 1/2 per
  subspace), which their composition does not track. Effect here: better base cases, same leading
  coefficient (the recursion still spends ~L/2 levels between ambient m and sqrt(m)).
- arXiv 2604.13431 (GRSZ26): F2 dispersers of size (c log r)^r r(k-r): exponential in r.
- arXiv 2609.32834 (CDG26): lossy condensers over F2 (expected loss below (1/q + gamma) dim W);
  lossy, so not injective, and the loss is in expectation.
- Guruswami-Kopparty folded RS / subspace designs: bad count ~ K/alpha per subspace (a(alpha) about
  1 + 1/alpha, the shaved form of Lemma C) but only over fields with q > K; bringing them to F2 by
  row-wise trace runs into Lemma F, and by Lemma 14 loses a factor d in output length.
- Cheraghchi-Iacono TR15-076 Cor. 38 / Forbes-Shpilka / GUV-type condensers: a = 2(1 + 1/alpha) as in R1.
Searched 2026 arXiv/ECCC (titles/abstracts with "rank disperser", "rank condenser", "subspace evasive",
"linear disperser"); nothing beyond the above for F2 at r = Theta(m).

### R5. Notes on the parent need (49508f66dc63) -- proved, small

- Any family {B_j} with A + B_j invertible for every A in M_m(F2) needs >= m + 1 members: for
  B_1..B_m take a basis v_1..v_m and define A by A v_j = B_j v_j; then every A + B_j is singular.
- A family of field multiplications {M_beta} (F2^m = F_(2^m)) must contain all 2^m of them:
  for A(z) = z^2/t + cz (t != 0), (A + M_beta)(z) = z(z/t + c + beta) vanishes at z = t(c + beta),
  so only beta = c works.
- The Schur-complement recursion B = C^T B' C reduces the need to a subspace K on which A is
  nondegenerate; at k = rank A this is exactly the pair disperser, so the slack on the kernel side is
  paid back inside Im A: no saving over 428946003e64.

## Part (2): collision / splice with adaptive schedules (de14fbdbef58, child 5cfe17ebbb6e)

Verdict: not settled. One new theorem for input-dependent x lists (S), two reductions (X, D), and a
diagnosis of what blocks the general case.

Notation (5cfe17ebbb6e): q = 2^b, N = q^2, d = floor(q/2^22), r = bd, blanks (x,y) with Hx = Hy,
colour of floor(r/4) bits, <= 2 of 64 tags per position, each tag on <= N/32 y sites per blank.
Need same-colour blanks beta1 = (x1,y1) (FIRST), beta2 = (X2,Y2) (SECOND), Hx1 != HX2, with tags of
beta1 on changed y sites disjoint from tags of beta2 on changed x sites.

### R6. Rank lemma -- proved
For a set G of positions (u,v), let W = {P : Tr(v P(u)) = 0 on G}; the columns of H on G span a space of
codimension dim W. Then |G|/N < 2^(-dim W) + (d-1)/q.
Proof: sum over P in W of #zeros of the row of P equals |G||W| + (N - |G|)|W|/2 exactly (outside G the
functional P -> Tr(vP(u)) is nonzero on W). A nonzero P has N/2 + q z_P/2 <= N/2 + q(d-1)/2 zeros
(z_P = roots in F_q), P = 0 has N. Rearranging: |G| < N/|W| + q(d-1). QED
Consequences: a list used on >= N/2081 x sites (the most common of the 2081 lists of size <= 2) gives
codim <= 11 (as 2^-12 + 2^-22 < 1/2081); any y set of density >= 15/16 has full rank r.

Check (numerics): part2check.py, q = 8, 16, d = 2, 3, 300 site sets each (random and common zero
sets of polynomial subspaces): largest ratio |G|/N over the bound is 0.969, never >= 1.

### R7. Polynomial lemma -- proved (standard argument)
Let S be a subset of F2^r and V_s (s in S) subspaces of codimension <= k with s' - s not in V_s for all
s != s' in S. Then |S| <= sum_{i<=k} C(r,i).
Proof: write V_s = intersection of ker l_{s,j}, j <= k, and f_s(z) = prod_j (1 + l_{s,j}(z - s)).
f_s(s) = 1 and f_s(s') = 0 for s' != s, so the f_s are linearly independent functions of degree <= k. QED
Check: exhaustive search for k = 1, r = 2, 3, 4 (part2check.py) finds largest systems 3, 4, 5 = 1 + r,
so the bound is attained there.

### R8. Theorem S (asymmetric splice for input-dependent x lists, syndrome colours) -- proved
Assume each blank's x lists are an arbitrary function of its x part only, the colour is an arbitrary
function of the syndrome Hx, and y lists are arbitrary (any dependence, cap N/32). Then for every
q >= 2^23 the required pair exists.
Proof. Take the largest colour class S of syndromes, |S| >= 2^(r - floor(r/4)). For s in S fix any X(s)
with H X(s) = s; let l(s) be its most common x list, G_s the x sites whose list is inside l(s), V_s the span
of their columns: codim <= 11 by R6. Since 2^(r - floor(r/4)) > sum_{i<=11} C(r,i) for r >= 45 (r >= 46
when q >= 2^23), R7 gives s != s' in S with s' - s in V_s. Pick a inside G_s with Ha = s' - s and put
x1 = X(s) + a. Now fix the FIRST blank: any y1 with H y1 = s'. Its y sites carrying a tag of l(s)
number <= N/16, so the rest F has full rank (R6) and contains b with Hb = s' - s. Put Y2 = y1 + b and
beta2 = (X(s), Y2); its x lists are those of X(s), so the changed x sites (a) carry only tags of l(s),
while the changed y sites (b) of beta1 carry none. Colours agree (both syndromes in S). QED
Robustness: the same proof allows up to r - 11 log2 r - O(1) colour bits, any constant number of tags per
position, and colours that are arbitrary functions of (Hx, Lx) for a linear L of rank t, as long as
2^(3r/4) > sum_{i<=11+t} C(r+t, i) (t up to about 0.75 r / log2 r): apply R7 in F2^(r+t) to one
representative per syndrome.

What it does not cover. If x lists may depend on y, the argument becomes circular: the x side needs the
SECOND blank fixed before the move a is chosen, the y side needs the FIRST blank fixed before b is chosen.
Theorem S breaks the circle because x lists ignore y. Colours that are not functions of (Hx, Lx) are the
other gap: R7 needs the reachable set to be a subspace, and an arbitrary colour sees the x part itself.
Example W: colour |x| (weight) and x lists {1} on zeros, {2} on ones. The most-common-list palette
{1} or {2} allows only monotone moves, which change the weight; a proof must use palettes mixing both
(here {1,2} and a swap). So the palette has to be chosen per pair, not per blank.

### R9. Lemma X (x-only schedules reduce to one input space) -- proved
If x lists and colour depend only on the x part (y lists arbitrary), then:
(a) the splice holds as soon as some X and a satisfy c(X + a) = c(X), Ha != 0 and the x lists of X on a
    use <= 15 tags in total (y sites free of those tags have density >= 17/32, hence full rank by R6:
    take any y1 for x1 = X + a, then b inside the free set with Hb = Ha, Y2 = y1 + b);
(b) the splice fails for static y lists "group j of N/32 y sites carries {j, j+32}" as soon as every
    colour-preserving a with Ha != 0 has x tags meeting each of the 32 pairs {j, j+32}.
So for x-only schedules the card is a question about a colouring of {0,1}^N with adaptive lists; Theorem S
answers it for colours of the form f(Hx, Lx).

### R10. Lemma D (dense palettes, arbitrary schedules) -- proved
If at least a 2^(-o(r)) fraction of blanks beta have a palette Q with g_beta(Q) * phi_beta(Q) >=
2^(-3/4) + eps, where g = density of x sites whose lists lie in Q and phi = density of y sites whose lists
avoid Q, then the splice of 5cfe17ebbb6e holds for large q, with no other condition on the schedule. The
same holds for de14fbdbef58 with the BOTH-schedule unions (labels split S / complement, 2^1024 classes).
Proof: random subcube (random f-sets A, B with f = r + 20, random base blank); conditioned on containing
beta, (A,B) is uniform, so beta is good (A inside its x set, B inside its y set) with probability
>= (g phi)^f(1 - o(1)). The subcube has 2^(2f-r) blanks, 2^(2f-2r) per syndrome; pigeonhole over colour
and palette finds two good blanks of one class with different syndromes once
(g phi)^f > 2^(-3r/4 + O(1)). QED
The y cap gives phi(Q) >= 1 - |Q|/32, so e.g. x lists inside one tag on > 61.4% of x sites suffice.
Heuristic (not proof): x lists that are random per blank are far from a counterexample (a pair at
distance ~r per side survives with probability about g^r while there are about (N/r)^r partners).

## Files (all in /home/jussi/sources/pequalnp/side-project278_workdir)
- DONE.md (this file), PROGRESS.md (log).
- T1Core.lean: Lean core of T1 (compile: cd ~/sources/pequalnp/pequalnp-proofs/lean &&
  lake env lean <path>; standard axioms only, no sorry, no native_decide).
- t1check.py: numerical check of T1 (det N', bad primes, D/l) on small cases.
- recursion.py, recursion.out: exact audit of the condense-and-dualize recursion (Lemma C).
- part2check.py: checks of R6 (q = 8, 16) and R7 (k = 1, r <= 4, exhaustive).
- findings/: the five ready-to-post texts.
- dl/drops/gg.pdf, gg.txt: Goyal-Guruswami FSTTCS 2026 (LIPIcs vol. 400, paper 34); dl/grsz, dl/cdg.
- cards/: card JSONs incl. 5cfe17ebbb6e thread.

## Appendix: ready-to-post texts

### findings/finding_428946003e64.txt (1944 bytes)

For 428946003e64 (pair rank dispersers): no construction below coefficient 1 found; the gap reduces to one missing condenser. Proofs in DONE.md (side project 278), scripts t1check.py and recursion.py.

1. Cost of the condense-and-dualize recursion. If a pair condenser (n; s) -> ((1+a)s) costs A(a) log2 n seed bits, the ambient shrinks by the factor a per level from m to about sqrt(m), so log2 |family| = (3/8) A(a)/log2(1/a) L^2 + O(L log L), L = log2 m. Size m^(L - O(1)) needs A(a) < (8/3) log2(1/a).

2. Lemma (Moore bound). E irreducible of degree n over F2, h = 2^c, f_i = f^(h^i) mod E for i < r', seed an irreducible p of degree l, output (f_i mod p). For U of dimension S <= c r', the seeds p that are not injective on U number at most D/l with D = (n-1) * sum_{e<S} 2^(e mod c); more strongly sum_p l dim ker <= D. Proof: the unreduced matrix N'[e][j] = ((u_j)_{floor(e/c)})^(2^(e mod c)) is the Moore matrix mod E, so det N' != 0 has degree <= D, and every bad p divides it (Frobenius is additive on 0/1 combinations). Lean (Mathlib, standard axioms) checks the divisibility and counting steps; the Moore nonvanishing is the input.
For pairs this gives A(a) = 2(1 + 1/a): one log of n and one of S. Minimum of (3/4)(1+x)/log2(x), x = 1/a: 1.867 at a = 0.278.

3. Exact audit (Moebius count of irreducibles, alpha chosen per level, brute force once s(n-s) <= 4m), log2 size / L^2 for L = 32, 64, 128, 256, 512, 1024: Moore condenser 1.62, 1.72, 1.78, 1.83, 1.84, 1.85 (limit 1.867); with one log removed 1.00, 0.97, 0.95, 0.95, 0.94, 0.94 (limit 0.933).

4. So the card follows from an explicit F2-linear pair condenser with bad-seed count 2^c n^(1+o(1)) per subspace (kappa < 1.0714 in A = kappa(1+1/a)). Known tools do not give it: Goyal-Guruswami FSTTCS 2026 (Thm 20) runs in time (q r log k)^O(r^2), outside 2^O(m) at r ~ m/2; folded RS needs q > n; row-wise trace multipliers need >= (2 - 2/Q)^r members (diagonal M argument).

### findings/finding_5cfe17ebbb6e.txt (1951 bytes)

For 5cfe17ebbb6e: the asymmetric splice holds for input-dependent x lists when the colour is a function of the syndrome. Not a full answer; proofs in DONE.md (side project 278).

Theorem. Suppose each blank's x lists are an arbitrary function of its x part, the colour is an arbitrary function of Hx, and y lists are arbitrary (cap N/32). Then for every q >= 2^23 there are same-colour blanks (x1,y1), (X2,Y2), Hx1 != HX2, whose changed y tags in the first avoid the changed x tags in the second.

Two lemmas.
(R) If the columns of H on a site set G span codimension k, then |G|/N < 2^-k + (d-1)/q. (Sum the zero counts of the rows over the annihilator; a nonzero P has N/2 + q z_P/2 zeros.) So the most common x list, on >= N/2081 sites, spans codimension <= 11, and any y set of density 15/16 has full rank.
(P) If s' - s is outside V_s for all s != s' in S, with codim V_s <= k, then |S| <= sum_{i<=k} C(r,i). (f_s = prod_j (1 + l_{s,j}(z - s)) are independent of degree <= k.)

Proof. In the largest colour class S (>= 2^(3r/4) syndromes) fix X(s) with HX(s) = s and let V_s be spanned by the sites of its most common list l(s). By (P), some s' - s lies in V_s; take a there and x1 = X(s) + a. Now fix the first blank (x1, y1) with any y1, pick b with Hb = Ha on y sites without tags of l(s) (full rank by R), and set the second blank (X(s), y1 + b). Its x lists are those of X(s).

The proof also allows colours f(Hx, Lx) with L linear of rank up to about 0.75 r/log2 r, and up to r - 11 log2 r colour bits.

What is left. (1) If x lists may depend on y, the order breaks: the x side wants the second blank fixed first, the y side the first. (2) Colours that see the x part itself: then the card reduces to a pure x question (does some colour-preserving a with Ha != 0 use <= 15 x tags), and the palette must be chosen per pair: colour |x| with lists {1} on zeros, {2} on ones defeats every single-list palette, though the swap with {1,2} works.

### findings/finding_de14fbdbef58.txt (1568 bytes)

For de14fbdbef58 and 5cfe17ebbb6e: a density condition that gives the pair for arbitrary adaptive schedules. Partial; proof in DONE.md (side project 278), section R10.

Lemma. Suppose at least a 2^(-o(r)) fraction of blanks z have a label split S with g_z(S) * phi_z(S) >= 2^(-3/4) + eps, where g_z is the density of x positions whose labels under z's schedule lie in S and phi_z the density of y positions whose labels avoid S. Then for large q there are same-colour blanks with different syndromes whose label unions (both schedules) on changed x and on changed y positions are disjoint. For 5cfe17ebbb6e the same holds with x lists of the second blank and y lists of the first.

Proof. Take random sets A, B of f = r + 20 positions and a random base blank; the blanks agreeing with the base off A (x) and off B (y) form a subcube with 2^(2f-r) blanks, 2^(2f-2r) per syndrome. Given that a blank lies in it, (A,B) is nearly uniform, so the blank has A inside its x set and B inside its y set with probability about (g phi)^f. Two such blanks of one colour and split with different syndromes exist once (g phi)^f exceeds 2^(-3r/4 + O(1)), since splits are a constant number of classes. All their changes lie in A and B. QED

With caps, phi >= 1 - |S|/32 in 5cfe17ebbb6e, so e.g. x lists inside one tag on more than 61.4% of x sites suffice, whatever the dependence on the blank. The condition fails for spread lists, which is the open case; random spread lists are not a counterexample heuristically (about (N/r)^r partners at distance r against survival about g^r).

### findings/proposal_extends_428946003e64.txt (1664 bytes)

Extends 428946003e64. Is there an explicit F2-linear pair condenser with only one logarithm in its seed?

For n, s <= n/2 and a constant alpha in (0,1), we ask for a family of F2-linear maps F2^n -> F2^((1+alpha)s), listable in time 2^O(n), such that for every s-dimensional U the maps that are not injective on U form at most a 1/3 fraction, and the family size is 2^(kappa (1 + 1/alpha) log2 n + o(log n)) with kappa < 1.0714 (for one alpha near 0.28 this suffices).

Why it matters. Condense both subspaces with one common map, then solve the condensed (n'; s) instance by duality (kernel = row space of an (n'; n' - s) solution), as in the recursion of discussion 222676. The ambient shrinks by alpha per level from m to sqrt(m), so the family has size m^((3/8) A(alpha) L / log2(1/alpha)), L = log2 m, when the seed costs A(alpha) log2 n bits. The card needs coefficient < 1, i.e. A(alpha) < (8/3) log2(1/alpha).

What is known. The Moore-determinant condenser over F2[X] (f -> (f^(2^(ci)) mod E mod p), seed p) has at most D/l bad seeds per subspace with D = (n-1) sum_{e<S} 2^(e mod c), giving A = 2(1 + 1/alpha) and coefficient 1.867; an exact audit of the recursion gives 1.85 at L = 1024. Removing either logarithm (of n or of S) gives 0.933 < 1. Folded Reed-Solomon has the right count but needs fields larger than n; row-wise trace reduction to F2 needs >= (2 - 2/Q)^r multipliers; Goyal-Guruswami (FSTTCS 2026) handle one subspace and run in time (q r log k)^O(r^2).

A negative answer for a natural class (for instance, a proof that the Moore bound D/l is attained by subfield-type subspaces for every Frobenius-type condenser) would also be useful.

### findings/proposal_extends_5cfe17ebbb6e.txt (1401 bytes)

Extends 5cfe17ebbb6e. Asymmetric splice with syndrome colours and x lists that may depend on the whole blank.

Same setting as 5cfe17ebbb6e (q = 2^b, N = q^2, d = floor(q/2^22), r = bd, blanks (x,y) with Hx = Hy, <= 2 of 64 tags per position, each tag on <= N/32 y sites per blank). Restrict the colour to be an arbitrary function of the syndrome Hx with floor(r/4) bits, but let x lists and y lists depend arbitrarily on the whole blank. Prove for all large q, or refute for unbounded q, that there are blanks (x1,y1), (X2,Y2) of one colour with Hx1 != HX2 such that the tags on changed y sites in the first avoid the tags on changed x sites in the second.

Known. If x lists depend only on the x part, the answer is yes for q >= 2^23 (finding on 5cfe17ebbb6e from side project 278): the most common x list spans codimension <= 11, and a polynomial-method bound (codimension-k separated syndrome systems have <= sum_{i<=k} C(r,i) members) yields syndromes s, s' of one colour with s' - s reachable inside that list; the first blank is then fixed before b is chosen.

What this isolates. With y-dependent x lists the x side needs the second blank fixed before the x move is chosen, and the y side needs the first blank fixed before the y move is chosen. A proof here would show that this ordering problem alone is not an obstruction; a counterexample would have to use x lists that encode the y part.
