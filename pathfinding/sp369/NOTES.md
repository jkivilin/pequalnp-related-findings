# Project 369 notes: negation-limited circuits, the whole curve

Labels: [cited K] = Kardes arXiv 2612.00464 v1, copy in side-project347_workdir/papers
(arxiv_2612.00464.txt, file lines given); [348], [358] = our earlier projects (348 by hand,
358 Lean); [by hand] = my argument today, not checked by anyone else; [computed] =
tools/curve.py; [mem] = from memory. L_{<=r}(f) = minimum size of a circuit for f with at most
r NOT gates. Fisch(n) = ceil(log2(n+1)).

## 1. Quotes [cited K]
- Thm 1.2(i), lines 124-126: "There is an explicit single-output monotone Boolean function
  family defining an NP-complete language such that every polynomial-size circuit family
  computing it uses at least log n - (2 + o(1)) log log n NOT gates for all sufficiently large n."
- Thm 1.3, lines 141-142: "For every fixed integer c >= 1, every monotone Boolean function
  family in P/poly has polynomial-size circuits using at most ceil(log n) - c NOT gates for all
  sufficiently large input lengths n." Lines 144-145: "Hence a superpolynomial size lower bound
  for a monotone function family in NP at any fixed additive distance below Fischer's bound
  would imply NP not in P/poly."
- Lemma 5.1, lines 497-505: f monotone with a circuit of size s, d = b - a + 1; the function
  F_{a,b} (0 below weight a, f on a..b, 1 above b) "has a monotone circuit of size
  n^(d+O(1)) (s + 1)."
- Thm 5.2 proof, lines 532-547: "Set D = 2^c and r = ceil(log2 n) - c ... Partition the positive
  Hamming weights into K = ceil(n/D) consecutive blocks of at most D layers ... f(x) =
  OR_{j=1..K} (H_j(x) AND NOT Thr_{a_{j+1}}(x)) ... Fischer's inverter [Fis75] computes the
  complements of m input bits jointly in polynomial size using at most ceil(log2(m + 1)) NOT
  gates. We apply it with m = K - 1 ... The K <= n block circuits have total size
  n^(d+O(1)) (s + 1) ... As D is fixed and s is polynomial in n, the resulting circuit is
  polynomial size."
- Lemma 2.1, lines 212-214: "Let h be a nonconstant monotone function and define T_j by
  Equation (1). Then, for every j >= 0, L_{<=j}(T_j) >= L_{<=0}(h)."
- Thm 3.2 proof, lines 337-361: m the least prime at least L^2 (log L)^(2+eps), L = log n;
  Q = Theta(n), j = log(Q/m); "L_{<=0}(h_m) >= 2^(Omega(sqrt m / log m))".
- Cor 6.4, lines 771-772: "NP not in P/poly if and only if there is a single-output family in
  NP for which L_{<=Fisch(n)-1}(f_n) is finite at every input length but is not polynomially
  bounded."
Searched the whole text for a statement with growing D or c, for "quasi", and for a remark
that the method cannot reach the threshold: none found. D is "fixed" in Thm 5.2, m is chosen
as polylog in Thm 3.2. So S1 and S2 below are not in the paper's text; both are immediate from
it and from 348.

## 2. S1: the threshold at every width [by hand from the quotes; constants from 358]
Let f be monotone on n bits with a circuit of size s (any NOT gates), 1 <= D <= n,
K = ceil(n/D), r(D) = ceil(log2 K). The proof of Thm 5.2 does not use that D is constant
except in its last sentence. So f has a circuit with at most r(D) NOT gates and size at most
    U(D) = K (n+1)^D (2s + 4n^2 + 2nD + 6) + poly(n),
the first term from 358's bandSize_le [Lean 358: Budget (band f a w) 0 of size at most
(n+1)^w (2s + 2n(a+w) + 2na + 6), with a + w <= n + 1], the poly(n) for K thresholds,
Fischer's inverter on K - 1 bits [cited K, size "polynomial", not made explicit] and the
final gates.
(ceil(log2(K-1+1)) = ceil(log2 K) NOT gates: matches r(D).)
Direction. For a monotone family (f_n) in NP and any D = D(n):
    L_{<=r(D)}(f_n) > U(D) with s any polynomial   ==>   f not in P/poly   ==>   NP not in P/poly.
Converse: only for constant D, where U(D) is polynomial (then it is Cor. 6.4-type: under
NP not in P/poly the NP-complete monotone family has superpolynomial size with any number of
NOT gates). For growing D the converse fails as stated: NP not in P/poly gives superpolynomial
size, not size above n^D.
Readings:
- D = 2^c: Kardes Thm 1.3 / 5.2.
- D = log2 n / C: r = log n - log log n + log C + O(1), threshold n^(log n / C + O(1)):
  quasi-polynomial. So a lower bound n^(omega(log n)) for a monotone NP family with
  log n - log log n + O(1) NOT gates would give NP not in P/poly.
- D = (log n)^gamma: r = log n - gamma log log n, threshold 2^((log n)^(1+gamma)).
- The statement is empty when U(D) exceeds the trivial size bound 2^n/n, i.e. for D above
  about n / log n.
Known lower bounds on the same axis [by hand from Lemma 2.1 and the proof of Thm 3.2 with m
free; inherits the unrefereed status of the seed bound]: with seed size m and j = log(Q/m),
Q = Theta(n), the explicit monotone NP-complete family built for that m has
L_{<=j} >= 2^(Omega(sqrt m / log m)). In width terms (m of order D): at about log(n/D) NOT gates
the size is at least 2^(Omega(sqrt D / log D)). This exceeds polynomial for D above
(log n)^2 (log log n)^2, which is Thm 1.2(i); it exceeds quasi-polynomial 2^(log^2 n) for D
above about (log n)^4. It never exceeds n^D.

## 3. S2: subcube-fibre arguments are below the threshold at every width [by hand from 348 6a]
348 6a: for r with 2^r <= n + 1 and D' = ceil((n+1)/2^r), no subcube-fibre argument proves
more than L_{<=r}(f) >= D' 2^(D'), for any monotone f.
With r = r(D): 2^r >= n/D, so D' <= ceil((n+1) D / n) <= D + 1 for D <= n. Hence the ceiling is
at most (D+1) 2^(D+1), and
    (D+1) 2^(D+1) = 2 (D+1) 2^D <= 4 n^2 (n+1)^D < U(D)      for all n >= 1, 1 <= D <= n.
[computed] tools/curve.py asserts ceiling < threshold for all 3 <= n < 400 and all D, with
s = 1, and at n = 2^10, 2^20, 2^40 for nine widths each; ALL OK.
So: no subcube-fibre argument can verify the hypothesis of S1 at any width. The ratio is about
(n/2)^D; it is the gap between n^(D+O(1)) and 2^(O(D)) for the monotone cost of a band, i.e.
thin interpolation [348 section 4]. Two consequences:
- If bands of width D cost 2^(O(D)) poly(n, s), the threshold drops to 2^(O(D)) poly and has
  the same shape as the ceiling; then the constant in the exponent, and a monotone seed bound
  of the form 2^(eps m), would decide whether a subcube-fibre argument can reach it.
- If bands really cost n^(Omega(D)) for some monotone f in P/poly, the threshold of S1 is the
  truth for the weight-chain construction and only an argument outside the subcube-fibre class
  can meet it.
Scope: "subcube-fibre argument" as defined in 348 6a (the argument uses only restrictions to
subcubes on which all NOT outputs are constant). Kardes Lemma 2.1 is of this kind [348, proof
read there]. Amano-Maruoka's approximation argument is not [mem, not read] and reaches
(1/6) log log m NOT gates [cited K, Table 1 and line 473], far from the range above.

## 4. The table [computed]
tools/curve.out. s = n^2; log2 of the threshold and of the ceiling:
  n = 2^20:  D = 1: r = 20, U = 2^83, ceiling 2^3
             D = 2: r = 19, U = 2^102, ceiling 2^5
             D = 16: r = 16, U = 2^379, ceiling 2^21
             D = 20 (= log n): r = 16, U = 2^458, ceiling 2^21
             D = 400 (= log^2 n): r = 12, U = 2^8054, ceiling 2^265
             D = 8000 (= log^3 n): r = 8, U = 2^160050, ceiling 2^4109
  n = 2^40:  D = 40: r = 35, U = 2^1717, ceiling 2^38
             D = 1600: r = 30, U = 2^64112, ceiling 2^1035
(At D = 1000, n = 2^10 the threshold is above 2^n: empty, as noted in section 2.)

## 5. Lean: none, as planned
The merged hub library has no statement of Fischer's inverter for several bits (grep for
"Fischer" and "inverter" in pequalnp-proofs/lean/PEqualNP: only the single-NOT helpers of
NotProfileFirstDrop and unrelated files). The plan said to stop and report in that case.
What a Lean version of S1 would need: (i) the inverter on K - 1 threshold bits with
ceil(log2 K) NOT gates as a Budget statement; (ii) the block identity
f = OR_j (band_j AND NOT Thr_{a_{j+1}}) on Rule n; (iii) 358's kardes_band for the bands.
(ii) and (iii) are small; (i) is the real work.

## 6. Corrected paragraph for PATHFINDING 5e (for the coordinator)
- 5e. Negation-limited circuits. Fischer: Fisch(n) = ceil(log2(n+1)) NOT gates suffice for
  P/poly. Kardes, arXiv 2612.00464 [P]: NP not in P/poly iff some single-output NP family has
  size with Fisch(n) - 1 NOT gates that is finite at every length and superpolynomial
  (Cor. 6.4); for monotone NP families the same at any CONSTANT distance c below ceil(log n)
  (Thm 1.3). At a growing distance the implication needs a size threshold: with block width D,
  a monotone NP family whose size with ceil(log2(ceil(n/D))) NOT gates exceeds
  n^(D+O(1)) poly(n) is outside P/poly (369, by hand from her Lemma 5.1 and Thm 5.2; one-way
  for growing D). At log n - log log n + O(1) NOT gates that threshold is quasi-polynomial.
  Known: superpolynomial size up to log n - (2+o(1)) log log n NOT gates (Thm 1.2), of the form
  2^(Omega(sqrt D / log D)) at width D, never above n^D. Barrier for the known method (348
  Prop. B, 369 S2): subcube-fibre arguments prove at most (D+1) 2^(D+1), below the threshold at
  every width. The gap is the monotone cost of a band of D weight layers, between
  2^(D^(1/2-o(1))) and n^(D+O(1)) s (thin interpolation, undecided even at D = 2; 348, 358).
  Value per effort: LOW until thin interpolation moves.
