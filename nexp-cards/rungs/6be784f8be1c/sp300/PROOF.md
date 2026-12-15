# Card 6be784f8be1c: a paired-shift test exists for every k >= 5 (and none for k = 4, by a floating-point LP)

Side project 300, 2026-12-14. Hand proof; the formulas of sections 2-3 are confirmed by brute force from the
definition for k = 7..12 (num/simple.py --brute), the moment identities for k = 4..10 (num/moments.py).
One input is not proved here: the character-sum bound (W) below.

## 1. Setting
K = GF(q), q = 2^k, tr the absolute trace, chi(y) = (-1)^tr(y). In the form of the card's child 972ad8f4b09a
a test is a set S of pairs (x, v) in K x K with
 (I) invariance under x -> x + h and under v -> v + d,
 (D) 3 |S| <= q^2,
 (L) for every a in K, more than q/2 values x have (x, (a^2 + a) x) in S.
(The card's line is (x, a x, a^2 x + b) and the test reads x mod {0,h} and y + z + b mod {0,d}; on the line
y + z + b = (a^2 + a) x. The slopes c = a^2 + a are exactly the c with tr c = 0.)
d is given and nonzero; h is ours to choose and does not depend on b. Only lam = d/h matters: replacing
(x, v) by (x/h, v/h) turns (h, d) into (1, lam) and keeps the slopes. So take h = 1, d = lam.

## 2. The vote test
vote(s, v) = 1 if tr(v/s) = 0, else 0. For x not in {0, 1}:
   test(x, v)  iff  vote(x, v) + vote(x, v + lam) + vote(x + 1, v) + vote(x + 1, v + lam) >= 3,
and test is false for x in {0, 1}. (I) is clear: both translations permute the four votes.
Notation: t1 = tr(lam/x), t2 = tr(lam/(x+1)), N_ab = #{x not in {0,1} : (t1, t2) = (a, b)},
kap = kap(lam) = sum over x not in {0,1} of chi(lam/(x^2 + x)), sig = 1 + chi(lam) (2 if tr lam = 0, else 0),
eps = 1 if tr lam = 0, else 0.

Lemma 1 (counts). N00 = (q - 2 - 2 sig + kap)/4, N01 = N10 = (q - 2 - kap)/4, N11 = (q - 2 + 2 sig + kap)/4.
Proof. N_ab = (1/4) sum_x (1 + (-1)^a chi(lam/x)) (1 + (-1)^b chi(lam/(x+1))). The sum of chi(lam/x) over
x not in {0,1} is the sum of chi(lam y) over y not in {0,1}, that is -1 - chi(lam) = -sig; the same for
chi(lam/(x+1)); and 1/x + 1/(x+1) = 1/(x^2+x) gives kap for the product. []

Lemma 2 (density). |S| = q (N00/4 + N01).
Proof. Fix x not in {0,1} and put al = tr(v/x), be = tr(v/(x+1)). As 1/x and 1/(x+1) are distinct and
nonzero, v -> (al, be) is onto F_2^2 with all fibres of size q/4. The four votes are [al = 0], [al = t1],
[be = 0], [be = t2]. If (t1,t2) = (0,0) the sum is 2[al=0] + 2[be=0], which is >= 3 for one pattern of four.
If (0,1) it is 2[al=0] + 1: two patterns. (1,0): two patterns. (1,1): the sum is always 2: none.
So x contributes q/4, q/2, q/2, 0 respectively. []

Lemma 3 (lines). Let tr c = 0. The number of x with test(x, c x) is
   N01 + q/4 - 1 - eps   if c is not in {0, lam},     and   N01 + q/2 - 1 - eps   if c is in {0, lam}.
Proof. For v = c x: tr(v/x) = tr c = 0, tr((v+lam)/x) = t1, tr(v/(x+1)) = tr(c) + tr(c/(x+1)) = tr(c u) with
u = 1/(x+1), and tr((v+lam)/(x+1)) = tr(c u) + t2. So the vote sum is 1 + [t1 = 0] + [tr(cu) = 0] +
[tr(cu) = t2], which is >= 3 iff (t1 = 0 and t2 = 1) or (t2 = 0 and tr(c u) = 0) (four cases). As x runs over
K \ {0,1} so does u, and t2 = tr(lam u). So the count is N01 + #{u not in {0,1} : tr(lam u) = 0, tr(c u) = 0}.
If c is not in {0, lam} the two functionals are independent: q/4 solutions u, minus u = 0, minus u = 1 when
tr lam = 0 (tr c = 0 always). If c is in {0, lam} there is one condition: q/2 solutions, minus the same. []

Corollary 4. The vote test satisfies (D) iff 9 kap >= -(q + 30 + 6 sig), and (L) iff kap < -6 - 4 eps.
Proof. (D): 3q(5(q-2) - 2 sig - 3 kap)/16 <= q^2. (L): (q - 2 - kap)/4 + q/4 - 1 - eps > q/2. []

## 3. A good lam exists for every k >= 11
Lemma 5 (moments). Over lam != 0: sum kap(lam) = -(q - 2) and sum kap(lam)^2 = q^2 - 4.
Proof. sum over lam != 0 of chi(lam w) is -1 for w != 0 and q - 1 for w = 0. First: w = 1/(x^2+x) != 0, q - 2
terms. Second: w = 1/(x^2+x) + 1/(x'^2+x'), zero iff x' in {x, x+1}: 2(q-2) pairs give q - 1, the other
(q-2)^2 - 2(q-2) give -1; total (q-2)(q+2). []
(W) |kap(lam)| <= 2 sqrt(q) + 1. This is the Weil bound for Kloosterman sums (kap = Kloosterman sum - 1). It is
also the case A = lam, B = X^2 + X of hub statement d98ada269fa2, which our 284 file proves in Lean (bound
(2 deg B - 2) sqrt q + 1); that hand-in is queued on the hub, not yet accepted.
Proposition 6. If k >= 11 some lam has kap(lam) <= -12, and it satisfies both conditions of Corollary 4.
Proof. By (W) and Lemma 5, sum |kap| >= (q^2 - 4)/(2 sqrt q + 1). The negative values sum to
-(sum|kap| - sum kap)/2, so the least value is at most -m with
m = ((q^2 - 4)/(2 sqrt q + 1) + q - 2)/(2(q - 1)); m is increasing and m = 11.69 at q = 2048. So some
kap <= -12 < -6 - 4 eps. By (W) again 9 kap >= -(18 sqrt q + 9) >= -(q + 30) as soon as q >= 324. []

## 4. Small k
- k = 7, 8, 9, 10 (and 11, 12): simple.py lists the valid lam (15, 74, 174, 408 of them) and checks the
  smallest one by brute force from the definition, all three requirements, every a. Field polynomials and
  values of d (integers in the polynomial basis): k = 7: x^7+x^3+1, d = 1; k = 8: x^8+x^4+x^3+x^2+1, d = 2;
  k = 9: x^9+x^4+1, d = 8; k = 10: x^10+x^3+1, d = 1. Output: num/simple_4_12.out.
- k = 6: no lam is valid for the vote test, but a test exists: num/witness_k6_mu1.txt (329 cells), found
  by integer programming (num/cover.py) and re-checked from the definition by an independent pure-Python
  script (num/verify_witness.py; num/verify.out). Such witnesses also exist for k = 7..10.
- k = 5: tests exist for 10 of the 31 ratios (witness for ratio 10 verified the same way).
- k = 4: no test exists for any ratio: the linear relaxation needs at least 21.75 cells for every one of
  the 15 ratios, and (D) allows at most 21 (256/12 = 21.33). (LP by HiGHS in floating point; the instances
  have 64 variables and 8 constraints. num/cover_k4_allmu_detail.out.)

## 5. Theorem
For every k >= 5 and every nonzero d in GF(2^k) there is h (independent of b) and a test with (I), (D), (L).
For k >= 7 it is the vote test of section 2 with h = d/lam, lam as in sections 3-4. For k = 4 there is none (floating-point LP, not an exact certificate).
In particular the card's "k >= 8" holds. Dependencies: (W) for k >= 11; brute force for 7 <= k <= 10;
verified witnesses for k = 5, 6.
Relation to 972ad8f4b09a: that statement fixes h = d = 1 and adds an exception set; at k = 8, 9, 10 that test
fails (282). With the ratio free no exception set is needed. For lam = 1 the vote test alone is valid
exactly when kap(1) < -6 - 4 eps, e.g. at k = 7, 10, 13, 16 (simple.py), not at k = 8, 9.

## 6. Gates (hand count, not machine-checked)
Inputs: the two cosets, as k - 1 bits each. Representatives by two fixed linear maps: at most 2k^2 XOR gates.
Needed: y1 = 1/x and y2 = 1/(x+1), then al = tr(v y1), be = tr(v y2) (bilinear forms: at most 2k^2 gates
each), t1 = tr(lam y1), t2 = tr(lam y2) (linear: at most k gates each), the test x not in {0,1} (k gates) and
a function of four bits (at most 20 gates). Multiplication in a polynomial basis: at most 3k^2 gates. A
Frobenius power is a linear map: at most k^2 gates. Inversion by the Itoh-Tsujii chain uses at most 2 log2 k
multiplications and 2 log2 k + 1 Frobenius powers (from memory): at most (8 log2 k + 1) k^2 gates.
Total at most (16 log2 k + 9) k^2 + 3k + 20, which is O(k^2 log k), below 8 k^3 for all k >= 7 and below
5 k^3 for k >= 15. So the cubic bound holds for the vote test. For k = 5, 6 the witnesses are tables.
