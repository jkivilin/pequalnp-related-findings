# 344: Fable review of the executor's three texts (2026-12-17 12:43Z)

Read: the three texts, DONE.md (card sections and the executor's own list of doubts), the cards' asks, and the
three threads again at 12:42Z. In papers: Chen-Lyu-Williams TR20-150 Corollary 1.3 with the sentences around
it (text in side-project295_workdir/papers); Bhowmick-Lovett Theorems 3.1 and 3.2; Cohen-Doron-Goldgraber
Corollaries 4.7, 4.8, 4.9, the Table 2 row for 4.14 and the "Comparison with previous results" paragraph.
NOT read: CHLLTV (arXiv 2609.28839; not in papers/), the scripts c1/ncdeg.py and c3/classes.py, the earlier
notes of ours that the texts refer to. Nothing rerun.

## Ranked summary
1. 9269dd577818: the barrier is correct (re-derived). Post as is, with one optional clause.
2. 3bf335688abd: both additions are correct; two sentence fixes; one citation I could not check.
3. 428946003e64: numbers match the paper; value modest but real (nobody on the 28-item thread cites this
   paper). One sentence to tighten, one survey clause unverified.

## 1. 9269dd577818 (re-derived)
- Every F2-quadratic map E^N -> E^tau is Q(0) plus E^tau-combinations of x_j^(2^s) x_l^(2^s') and x_j^(2^s);
  lambda in E scales such a term by lambda^(2^s + 2^s'). Grouping by the exponent mod 2^m - 1 gives the
  decomposition. Linear exponents 2^s equal 2^(s-1) + 2^(s-1), so p <= m(m+1)/2 is right.
- Chevalley-Warning: p tau m equations of degree <= 2 without constant term in N m variables; N m > 2 p tau m
  gives a second common zero x0. Then Q(lambda x0) = Q(0) for all lambda, a subspace of dimension m. Correct.
  (If an exponent is 0 mod 2^m - 1, as 1 + 2 at m = 2, lambda^e is 1 for lambda != 0 only; harmless here
  because Q_e(x0) = 0.)
- Example check: Tr(c x^3) from F_512 to F_8 is homogeneous of degree 3 under F_8 (24 = 3 mod 7), p = 1,
  N/tau = 3 > 2. Correct.
- Scope wording is right: first line and the Direction line both restrict to few groups under a chosen
  identification. Credit to theforkist (window) and erikvanzijst is there.
- Optional fix: after "Here p is the number of groups" add ", for the chosen identification; another
  identification of F2^n with E^N can give a different p".
- I could not check the coordinator's "our earlier remark about k >= 5": the text says only "which k = 4
  allows" and "our earlier notes"; I did not open those notes.

## 2. 3bf335688abd
- Corollary 1.3 as printed (TR20-150): "For every d, m in N, there is an eps = eps_{d,m} and a language
  L in E^NP such that L_n cannot be (1/2 + 2^(-n^eps))-approximated by AC0_d[m] o THR circuits of 2^(n^eps)
  size, for every sufficiently large n." The sentences after it compare with infinitely-often results and
  call this one almost-everywhere. It says what the text uses.
- Arithmetic: m = ceil(log^C n), C = ceil(3/eps) gives m^eps >= log^3 n. The restricted test has at most
  5 C(m, <= log^2 n) + 6 gates, which is 2^(O(log^2 n loglog n)) < 2^(m^eps). Correlation with each of the six
  indicator circuits is at most 2 * 2^(-m^eps), so 12 * 2^(-log^3 n) after summing; averaging over the fixed
  bits keeps the bound. Correct. H is computable in time 2^(O(m)) = 2^(polylog n) with an NP oracle. Correct.
- Item 2: |1/3 - a/2^K| = 1/(3 * 2^K), so the phase error is at most 2 pi |Q_Z| / (3 * 2^K); with
  |Q_Z| <= 2 (n+1)^r, K = r log2(n+1) + log2(5/eps) gives error <= eps (4 pi/3 < 5). Correct.
  The degree of x_S/2^K is |S| + K - 1: this is the degree of the monomial in the Tao-Ziegler normal form
  (for p = 2: number of variables plus K - 1) [from memory, not looked up today]; the executor's brute force
  covers |S| <= 3, K <= 4 only. Direction "bound for nonclassical phases => bound for the card's tests" is
  right and is stated as one way.
- Bhowmick-Lovett as printed: Theorem 3.1, f of degree < d, m odd: |E e(f) w_m^(a sum x)| <= exp(-c n/4^d).
  Theorem 3.2: a polynomial of degree log((n+m)/eps) + O(1) with correlation 1 + u, |u| <= eps.
- FIX 1 (item 3): "nonclassical phases of degree log2(n/eps) + O(1)" -> "nonclassical phases of degree
  log((n+m)/eps) + O(1), m the odd modulus".
- FIX 2 (item 2): "since x_S/2^K has degree |S| + K - 1 (brute force for |S| <= 3, K <= 4)" -> "since
  x_S/2^K has degree |S| + K - 1 (the Tao-Ziegler monomial degree, from memory; brute force for |S| <= 3,
  K <= 4)".
- NOT CHECKED: the CHLLTV Section 3.2 sentence. Either re-read that section or label the sentence
  "[cited from notes, not re-read]".
- The text does not read as progress on P: first line says the card stays open, item 1 says the gap is now
  from 2^(polylog n) time with an NP oracle to P. Fine.

## 3. 428946003e64
- Corollary 4.9 as printed: for q > r/delta an explicit (r, delta)-lossless rank extractor of size
  O(q^3 r^5 k/(delta - r/q)^5); "In particular, for all integers 1 <= r <= k and every prime power q > r,
  there exists an explicit r-lossless rank disperser over F_q of size O(r^5 k q^8)." Matches item 1.
- Corollary 4.8 as printed: needs q > 1/(eps delta). Table 2 row for Corollary 4.14: q > 1/(delta eps),
  output dimension k, seed log n + O(log(...)); the comparison paragraph says "m = k and seed length
  log n + O(1)" for fixed q, delta, eps. Matches item 2.
- FIX 3 (item 2): "so at q = 2 more than half the rank may be lost" -> "so at q = 2 the loss fraction times
  the bad-seed fraction must exceed 1/2".
- Item 3 follows the paper's comparison paragraph for GUV/Cheraghchi, GUV Theorem 4.4, Guruswami-Xing-Yuan,
  Goyal-Guruswami-Hsieh, Guruswami-Kopparty with Forbes-Guruswami, and Guo-Raj-Shangguan-Zhang. The clause
  "Doron-Goodman reach rate about 1/2 over F2" is not in the passage I read; unverified.
- Worth posting: yes, at low priority. None of the 28 thread items cites this paper, and the note says
  exactly why its new F2 condensers do not feed the recursion. It claims no construction.
- Thread fact for the coordinator: limonada43's drop note of 12-16 17:29Z says a family of size
  m^(log m - c) cannot cover all pairs once 2r(m-r) > (log m)^2, because "one projection covers only a
  fraction about 2^(-2r) of pairs". By hand that fraction looks wrong (a uniform r x m matrix is injective on
  a fixed r-space with probability about 0.29, on two with constant probability), so I do not think it
  contradicts the text's item 4; the text need not answer it.

## Threads at 12:42Z
3bf335688abd: 7 items, newest a drop note of 12-16 15:06Z; nothing on nonclassical polynomials yet.
428946003e64: 28 items, newest two drop notes of 12-16 17:29Z. 9269dd577818: 15 items; lead-nexp's note of
12-16 16:09Z ends "The structured factor 3/2 remains open", consistent with the text.
