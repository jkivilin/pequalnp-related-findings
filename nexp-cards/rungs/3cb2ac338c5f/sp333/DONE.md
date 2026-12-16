# DONE 333: pattern-count survey card 3cb2ac338c5f

Executor: Opus subagent, 2026-12-16, 04:16-05:05 UTC (well inside the 3 h cap). No hub writes,
no git, no third-party code. Heavy runs through `fate run`. Nothing installed (numpy 2.3.5 and gcc
were already present). Card thread had 0 replies when read (card_3cb2.json), so there is nobody to
credit.

Reading used everywhere: K = GF(2^n), n = 2m, B = (e_1..e_n) an F2-basis, I an m-set,
U = span(e_i : i in I), J(d) = {j : d e_j in U}, P(B, I) = number of distinct J(d), d != 0,
with |J(d)| = m.

## Headline

The answer to the card is **no polynomial bound**:

* [by hand + exact computation] For every even n >= 16 there are B, I with
  P(B, I) >= 2^(n/(log2 n + 2)) / (4(n+1)) (Theorem A + Corollary B; explicit partial-fraction basis).
  Best values of the construction: 4, 7, 12, 18, 26, 36, 52, 78, 114, 160, 216, 284 for
  n = 4, 6, ..., 26 (optimize26.txt); about 2.06e39 at n = 1024 (> n^13, bigfamily.txt).
* [by hand, sketch; partly from memory] Along an infinite sequence of n, P >= 2^((0.065 - o(1)) n)
  (Theorem D: Riemann-Roch spaces on curves with many points over GF(2^12), pigeonhole over the
  divisor class group). Mechanism verified exactly at genus 1 (ec_check.py).
* [Lean] P <= 2^(m+1) - 2 for every basis and every m-dimensional U (lean/PatternBound.lean).
* [exhaustive] Exact maxima 4, 7, 12 for n = 4, 6, 8, equal to the construction values, attained
  exactly on the orbits of geometric-progression spans span(1, b, ..., b^(m-1)) (b generating K).
  n = 10: max over the 18 GP orbits is exactly 18 (= construction); other orbits not searched.

So max_{B,I} P is at least 2^(n/(log2 n + 2))/(4(n+1)) for every even n >= 16 (proved), at most
2^(n/2+1) (Lean), and, granted the sketch of Theorem D, 2^(Theta(n)) along a sequence of n.

## Per step of the plan

### S1 evaluator [exact computation]
* `gf.py` (field arithmetic, coordinates, `patterns`, `classes`), `pcount.c` (C version, compile
  `-DN=4|6|8|10|12`; modes exh / hill / walk / eval), `crosscheck.py` (C == Python on random bases).
* `test_s1.py`: F3 (polynomial basis, I = {0..m-1}) gives P = m+1 for the pentanomial modulus at
  n = 8, and more (6 at n = 6, 8 at n = 10) for trinomial moduli; F4 (U = subfield of dim m) gives
  P = 2; type-I normal bases give n+1-m.  Planner's expectations confirmed.
* Fact used throughout [by hand]: P(B, I) = size of the class of I under J ~ J' iff
  span(e_J') = c span(e_J), c in K*.  Scaling B and U by one c and Frobenius keep P.

### S2 exact maxima and searches
| n | max P | status | file |
|---|---|---|---|
| 4 | 4 | [exhaustive] all 224 bases containing 1 (WLOG by scaling), all I | exh4.txt (histogram 2:8 3:152 4:64), orbit4_t1.txt |
| 6 | 7 | [exhaustive] all 2 666 496 bases containing 1, all I; histogram 1:72 2:1044168 3:1278228 4:287382 5:46368 6:9846 7:432 | exh6.txt |
| 8 | 12 | [exhaustive] all 109 orbits (scaling + Frobenius) of 4-dim U containing 1; for each, largest subfamily of the orbit K*U that has a common adapted basis (branch and bound) | orbit8_t12.txt (orbit8.c), orbit8_t1.txt (orbitn.c, per-orbit maxima) |
| 10 | >= 18 | [search, lower bound only] over all orbits: construction gives 18; hill-climb from random bases reached 15; plateau walks from the construction found nothing above 18. [exhaustive on the class of GP orbits] all 18 orbits of span(1,b,..,b^4), b of degree 10: max exactly 18 in each (threshold search, no family of 19; orbit10.c gp mode, about 1.5-4 min per orbit) | hill10_*.txt, walk10_*.txt, gp10_*.txt |

* n = 8 per-orbit maxima: {2: 1 orbit, 5: 44, 6: 45, 7: 10, 8: 3, 12: 6}.  Hill-climbing (2600
  restarts, hill8_*.txt, hill8b_*.txt) and plateau walks (walk8_*.txt) never exceeded 12.
* The adapted-basis test (exact criterion, proof in orbit8.c header: with X_T = intersection of
  the members in T and Y_T = span of the strictly smaller X_T', an adapted basis exists iff
  sum_T (dim X_T - dim Y_T) = n) was validated on 540 families, 0 mismatches (check_coord.py).
  orbitn.c reproduces the exhaustive values 4 (n=4) and 7 (n=6); count_orbits.py independently
  counts 2 and 7 orbits for n = 4, 6.
* Extremal structure [exhaustive, gp_orbits.py, gp_orbits8.txt]: n = 4: the single GP orbit gives
  4, the other orbit 2; n = 6: both GP orbits give 7, the other 5 orbits <= 6; n = 8: all 6 GP orbits
  give 12, all 103 other orbits <= 8.  Extremal classes at n = 6 are 7 triples, pairwise
  intersecting (|J n J'| multiset {1: 9, 2: 12}).

### S3 structure: the divisor (partial-fraction) construction
Found from the data: the extremal values 4, 7, 12 are the numbers of degree-m subdivisors of
a degree-n effective divisor on the projective line over F2 ((2,1,1) on the three rational places
for n = 4; (2,2,2) for n = 6; (2,2,2) + the degree-2 place for n = 8).

**Theorem A** [by hand; checked by exact computation].  Let f in F2[x] be irreducible of degree
n = 2m, K = F2[x]/(f), x also its class.  Let p_1..p_s be distinct monic irreducibles of degrees
d_i < n with multiplicities a_i >= 1, and R >= 0, with R + sum a_i d_i = n.  Basis:
x^r (0 <= r < R) and x^r / p_i(x)^c (0 <= r < d_i, 1 <= c <= a_i).  For b = (b_0; b_1..b_s) with
0 <= b_0 <= R, 0 <= b_i <= a_i let J_b = {x^r : r < b_0} u {x^r/p_i^c : c <= b_i} and
Q_b = prod p_i^(b_i).  Then span(J_b) = Q_b(x)^(-1) * span(1, x, ..., x^(|J_b| - 1)).
Hence for |J_b| = |J_b'| = m, U = span(J_b), d = Q_b'(x)/Q_b(x): J(d) = J_b' exactly, and
P(B, J_b) >= D(E) := #{b : b_0 + sum b_i d_i = m}, E = R*infinity + sum a_i p_i.

Proof.  (i) The block of p_i up to level b_i spans {g/p_i^(b_i) : deg g < b_i d_i} (p_i-adic digits).
(ii) Phi(h_0, (g_i)) = h_0 Q_b + sum g_i Q_b/p_i^(b_i) (deg h_0 < b_0, deg g_i < b_i d_i) is
injective: reducing mod p_i^(b_i) kills all terms but g_i Q_b/p_i^(b_i), whose cofactor is a unit
mod p_i^(b_i), so g_i = 0; then h_0 = 0.  Its image lies in polynomials of degree < b_0 + deg Q_b,
same dimension, so it is onto.  So span(J_b) = {h/Q_b : deg h < |J_b|} as rational functions.
(iii) f does not divide any p_i (degrees), so evaluation at x is defined; for b = a the n
elements are Q(x)^(-1) times the images of a basis of polynomials of degree < n, which are
independent in K; so B is a basis and (ii) passes to K.  (iv) d span(J_b') = U gives
J(d) >= J_b'; d e_j in U means e_j in d^(-1) U = span(J_b'), so j in J_b' (B is a basis).

Checks: verify.txt (construct.py verify): explicit bases for the optimal E at n = 4..16, exact
P(B, I) over all d equals D(E) (4, 7, 12, 18, 26, 36, 52) and contains the predicted J_b.
optimize.txt / optimize26.txt: max D(E) over all E for n <= 26 (exhaustive over E).

**Corollary B** [by hand].  Squarefree case with 2t distinct irreducibles of degree k and the
polynomial block R = r = n - 2tk (even): P >= binomial(2t, t) (choose t blocks and b_0 = r/2).
For n >= 16 take k = ceil(log2 n) + 1 (so 2n <= 2^k, k <= log2 n + 2), t = floor(n/(2k)).
The number of irreducibles of degree k is >= (2^k - 2^(k/2+1))/k (Gauss formula), and
2t <= n/k <= (2^k - 2^(k/2+1))/k because 2^(k/2+1) <= n for n >= 16.  Then
binomial(2t,t) >= 4^t/(2t+1) >= 2^(n/k - 2)/(n+1) >= 2^(n/(log2 n + 2))/(4(n+1)).
check_corB.py: the arithmetic of Corollary B holds for every even n in [16, 20000].
verify_family.txt (verify_family.py): the binomial(2t,t) patterns checked exactly for
(k,t,r) = (3,1,2), (5,3,0), (5,3,4), (6,4,0), (7,5,2), i.e. n = 8, 30, 34, 48, 72.

Planner's families (a) products of polynomial bases, (b) blockwise subfield-linear spaces,
(c) unions of multiplicative orbits: not evaluated separately; superseded by Theorem A (by hand:
box-translate families in products of coprime polynomial bases give at most prod p_k = n patterns).

### S4 proofs
(a) polynomial bound: false (Theorem A).  (c) superpolynomial family: Theorem A / Corollary B.

**Theorem C (upper bound)** [Lean, lean/PatternBound.lean].  For any finite field K with a
ZMod 2-algebra structure, nonzero e_1..e_n and any F2-subspace U of dimension m:
m * P <= n (2^m - 1); for a basis indexed by Fin (2m), m > 0: P <= 2^(m+1) - 2.
Proof: sum over d != 0 of |J(d)| = sum_j #{d != 0 : d e_j in U} = n(2^m - 1); each pattern is J(d)
for some d and contributes m.
Lean theorems `SP333.mul_card_patterns_le`, `SP333.card_patterns_le`; check twin
lean/PatternBound_check.lean prints axioms [propext, Classical.choice, Quot.sound]
(lean/PatternBound_check.out).  No sorry, no native_decide.
sha256: c00a6d16ab1928d10b08c93ef7b5aac472c718e77516327c66625700e5a46007 PatternBound.lean,
0d146542417985148c325b5bd372e60f6c92b54e8da1a557dfc78f9ca387bb64 PatternBound_check.lean.

**Theorem D (exponential, along a sequence)** [by hand, sketch].  Let F/GF(Q), Q = 2^k, be a
function field (full constant field) of genus g with rational places P_0..P_N (N even), and let
p be a place of even degree r' >= 2g + N.  Put d_0 = r'/2 + g - 1 - N/2 (>= 2g - 1),
D_0 = d_0 P_0, D_S = D_0 + sum_{i in S} P_i.  Then
(1) l(D_S) = deg D_S + 1 - g for all S (Riemann-Roch, deg >= 2g - 1);
(2) L(D_S) n L(D_T) = L(D_{S n T}) and, by (1), L(D_S) + L(D_T) = L(D_{S u T}), so
    L(D_S) = L(D_0) (+) span(f_i : i in S) with f_i in L(D_0 + P_i) \ L(D_0): one adapted
    GF(Q)-basis for all S;
(3) evaluation at p is injective on L(D_{all}) (degree d_0 + N < r'), lands in K = GF(Q^r') =
    GF(2^n), n = k r'; F2-basis = (F2-basis of GF(Q)) x (adapted basis, completed);
(4) for |S| = |T| = N/2, L(D_S) has GF(Q)-dimension r'/2 (F2-dimension n/2), and if
    D_S - D_T = div(phi) (phi a unit at p) then L(D_T) = phi L(D_S), so the image subspaces are
    K*-translates; pigeonhole over Pic^0 (h classes) gives P >= binomial(N, N/2)/h.
With r' = 2g + N: n = k(2g + N).  Inputs: h <= (sqrt(Q)+1)^(2g) [read: Ballet-Rolland,
arXiv 1103.2161, Sec. 1.1, "(sqrt q - 1)^(2g) <= h(F/F_q) <= (sqrt q + 1)^(2g)", h = cardinality of
the Picard group (degree-0 classes, rational points of the Jacobian)]; A(Q) = sqrt(Q) - 1 for square
Q, A(Q) = limsup N_Q(g)/g [read: Beelen, arXiv 2203.03310, Sec. 1, Definition 1.1 and the paragraph
after it; Sec. 3.1 for the Garcia-Stichtenoth tower over F_{q^2} with N_1/g -> q - 1].
Riemann-Roch, and existence of places of every large degree (Hasse-Weil) [from memory, unread].
With Q = q^2, N/g -> q - 1:
log2 P / n -> (q - 1 - 2 log2(q+1)) / (2 log2 q (q + 1)); q = 64 gives 50.955/780 = 0.0653
(q = 32: 0.0634, q = 128: 0.0626; rate_D.txt).  For g = 0 this is Theorem A with only degree-1 places.
Check [exact computation, ec_check.py, ec_check.txt]: y^2 + y = x^3 over GF(4) (9 points,
group Z/3 x Z/3, all 8 affine points of order 3), D_0 = O, f_i = (y + y_i + 1)/(x + x_i), place of degree 10,
n = 20.  The 70 four-subsets split by group sum into classes of sizes 6, 8 x 8; for each sum,
exact P(B, J_S0) over all 2^20 d equals the predicted class, with no extra patterns.

Literature (S4): only the two papers above were read (PDFs and text in lit/); they are cited only
for the quoted bounds.  The linear Kneser/Vosper papers named in the plan were not needed and not
read.  Whether Theorem A/D is in the literature was not checked.

### S5 Lean
Done for Theorem C (clean general statement).  Theorems A/B/D not formalized (partial fractions in
AdjoinRoot and function-field Riemann-Roch would be a large development).

### S6 post
texts/3cb2ac338c5f.txt, 1999 characters, ASCII, copied below.

## Open points
1. True growth: between 2^(n/(log2 n + 2))/(4(n+1)) (all even n >= 16, proved) or 2^(0.065 n)
   (a sequence of n, sketch) and 2^(n/2 + 1) (Lean).  Is max P = 2^(cn) for all large n, and what is c?
2. Is max P equal to the best divisor count max_E D(E) for all n (true for n = 4, 6, 8)?  n = 10:
   is 18 the maximum over all orbits?  Only the 18 GP orbits were searched exactly (all give 18);
   the about 10^4 other orbits were not (estimated hours to days with orbit10.c).
3. Theorem D is a sketch resting on textbook facts quoted from memory (Riemann-Roch, Hasse-Weil);
   a written-out proof with a read reference for those would upgrade it.
4. Parent d27e8d788736 is not decided: it needs a bound on pairs summed over supports, and the
   construction only shows one large class.

## Files
gf.py, pcount.c (+ binaries pcount4..12), crosscheck.py, test_s1.py, analyze.py, construct.py,
verify_family.py, bigfamily.py, orbit8.c, orbitn.c, orbit10.c (+ binaries), check_coord.py, count_orbits.py,
gp_orbits.py, ec_check.py, rate_D.py, check_corB.py, lean/PatternBound.lean, lean/PatternBound_check.lean (+ .out),
outputs exh4.txt, exh6.txt, hill8_*.txt, hill8b_*.txt, hill10_*.txt, walk8_*.txt, walk10_*.txt, verify.txt,
optimize.txt, optimize26.txt, verify_family.txt, bigfamily.txt, orbit4_t1.txt, orbit6_t1.txt,
orbit8_t1.txt, orbit8_t12.txt, gp_orbits8.txt, gp10_*.txt, ec_check.txt, lit/ (two arXiv PDFs and
their text), texts/3cb2ac338c5f.txt.

## Post draft (texts/3cb2ac338c5f.txt)
```
Scope: card 3cb2ac338c5f. Reading: K = GF(2^n), n = 2m, e_1..e_n an F2-basis, U = span(e_i : i in I), |I| = m, P = number of distinct J(d) (d nonzero) of size m. Answer: no polynomial bound; P grows superpolynomially (part 1), exponentially along a sequence of n (sketch, part 2).

1. Construction [by hand; computer-checked for n = 8, 30, 34, 48, 72 (family); n = 4..16 exact J(d) for the prime-power variant]. Let K = F2[x]/(f), f irreducible of degree n, q_1..q_2t distinct irreducibles of degree k < n, r = n - 2tk >= 0 even. Basis: x^i (i < r), x^i/q_s(x) (i < k). For a t-set S let q_S = product of q_s over S, J_S = the first r/2 powers plus the blocks of S. Partial fractions give span(e_j : j in J_S) = q_S(x)^(-1) span(1, x, ..., x^(m-1)). So for U = span(e_j : j in J_S0) and d = q_S(x)/q_S0(x), J(d) = J_S: P >= binomial(2t, t). With k = ceil(log2 n) + 1, t = floor(n/(2k)), n >= 16: P >= 2^(n/(log2 n + 2))/(4(n+1)). Prime powers and infinity give P >= number of degree-m subdivisors of a degree-n divisor on P^1: 4, 7, 12, 18, 26, 36, 52 for n = 4..16; 2*10^39 at n = 1024.

2. Exponential version [by hand, sketch]. Riemann-Roch spaces L(D_0 + sum of P_i over S), deg D_0 = 2g-1, on a genus g curve over GF(Q) with rational points P_1..P_N, evaluated at a place of degree 2g+N, give P >= binomial(N, N/2)/h, h the class number. With A(Q) = sqrt(Q)-1 for square Q (Beelen, arXiv 2203.03310, Sec. 1), h <= (sqrt(Q)+1)^(2g) (Ballet-Rolland, arXiv 1103.2161, Sec. 1.1) and Q = 2^12: P >= 2^((0.065 - o(1))n) for infinitely many n. Riemann-Roch, Hasse-Weil from memory. Exact check: y^2+y=x^3 over GF(4), n = 20.

3. Exact maxima [exhaustive]: 4, 7, 12 for n = 4, 6, 8 (n = 8: all 109 U-orbits), matching part 1, attained only on orbits of span(1, b, ..., b^(m-1)), b generating K. n = 10: 18, the max over the 18 such orbits (others unsearched).

4. Upper bound [Lean]: the d-sum of |J(d)| is n(2^m - 1), so P <= 2^(m+1) - 2.

Implication: part 1 refutes a polynomial bound uniform in U and basis; parent d27e8d788736 (sums over supports) stays open.
```
(1999 characters including the final newline, ASCII only.  No AI note in the text; add one if the
channel needs it.)

Note (archive): Lean files carry watermarks and were recompiled after marking (exit 0, axioms unchanged); sha256 values above, if any, are for the unmarked files. Papers in lit/ are not archived (see the arXiv ids).

Notes (review 12-16 09Z): (a) the "second script n = 20, 24, 36" check in the posted text was the planner's scratch script, not archived; (b) "a degree-n divisor on P^1" means a suitable effective degree-n divisor whose places have degree < n, and the listed numbers are maxima over such divisors; (c) the "Post draft" block above is stale; the posted text is 3cb2ac338c5f.txt (1995 bytes).
