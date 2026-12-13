# Sparse Walsh lists against sparse exceptions, and low-weight frequencies (working note)

Written 2026-12-13 02:53. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `walsh.py`, `block.py` (each self-contained,
`python3 -I` under fate); **from memory** = literature not looked up;
"mine" marks my own remarks. No ETH/SETH premise.

## Verdict

- **20352485 is correct**: both transforms, the correction rule, the cost
  bound and the integrality criterion. Implemented; equal to brute force.
- **Pushing it to s = log² n: not possible with this method** (the trade-off is
  tight for it), and I found no other method for unrestricted lists. No
  obstruction either.
- **20352572 is correct**: with frequencies of weight ≤ pn the block algorithm
  gives 2^(n − Ω_p(s)) for every s = ω(log n). Implemented; equal to brute force.
- **The approximation question** (degree ≤ pn, p < 1/2, agreement off 2^(n−s) points) is open;
  my assessment is in section 4. Degree n/2 + O(√(ns)) always works, so the question is
  exactly about going below n/2.

| item | verdict |
|---|---|
| (1) complementing heavy masks | **correct** (signs (−1)^|y|, (−1)^|x|, (−1)^(n+|x|+|y|)) |
| (2) truncated kernel; corrections only at distance ≤ 2r − 2 | **correct** (exact) |
| (3) star sums: restricted transform; per-level D-subsets with exact division by C(i−j, D−j) | **correct** (exact) |
| cost Σ_(j≤D) C(n, j) + 2^(n−s)·Σ_(j≤2r) C(n, j) | **correct** |
| (4) dyadic integrality criterion, heavy masks through complements | **correct** (exact, 800 lists) |
| (5) parameter regimes | **correct** asymptotically; the example s = n^(2/3) only works for astronomically large n |
| (6) saving at s = log² n for unrestricted lists | **open**; excluded for this method |
| (8) block-assignment algorithm | **correct** (exact) |
| (9) the approximation question | **open** |

## 1. The pair sum (20352485)

- (−1)^|x∩y| = (−1)^|y|·(−1)^|x̄∩y| = (−1)^(n+|x|+|y|)·(−1)^|x̄∩ȳ|: four class pairs, each with its own reweighted lists, all sizes ≤ h. ✓
- (−1)^k = Σ_(j≤k)(−2)^j·C(k, j); truncation at D is exact for k ≤ D; |x∩y| > D with |x|, |y| ≤ h gives |x △ y| ≤ 2h − 2(D+1) = 2r − 2. ✓
- Main term Σ_(|S|≤D)(−2)^|S|·a*(S)·b*(S). For |x| ≤ D the superset sum never leaves the downset. For |x| = i > D: sending a_x
  to every D-subset and transforming counts x exactly C(i−j, D−j) times at a set of size j;
  each x sends C(i, D) = C(i, i−D) ≤ C(h, r) records. ✓
- **Implementation** (`walsh.py`, n = 8, 10, 12, 13; r = 1, 2, 3; random lists, A = B, subcubes,
  Hamming balls, all-heavy lists; 60 runs): the result equals brute force
  in every run; every correction is at distance ≤ 2r − 2 (the bound is attained);
  all divisions are exact; the per-mask record count is ≤ C(h, r) (attained).
- **Integrality.** Σ_x a_x·(−1)^|x∩z| = Σ_J (−2)^|J|·a*(J)·z^J as a multilinear polynomial; a multilinear
  polynomial is divisible by 2^q at every Boolean point iff all its
  coefficients are; so the condition is 2^(q−|J|) | a*(J) for |J| < q. ✓ For heavy masks, a*(J) = Σ_(T⊆J)(−1)^|T|·c(T) with c the
  star sums of the complements. ✓ **Exact**: the criterion agrees with
  brute-force integrality on 800 lists (n = 6, 7; 462 of them integral).
- **Parameters.** Linear s: fixed small r/n. Otherwise r = s/(8·log₂ n): the first term is 2^n·e^(−Θ(r²/n)), which
  beats every polynomial iff s = ω(√n·log^(3/2) n). ✓ Numerically (W4), with the best r: at n = 4096 the
  saving exceeds n³ only from s ≈ 2060; at n = 16384 from s ≈ 5370, and s = n^(2/3) = 645 saves a
  factor 2^1.7. n^(2/3) passes √n·log^(3/2) n only for n above about 2^45 (natural log) to 2^52 (log₂), i.e. 10^13–10^15.

## 2. Can it reach s = log² n? (mine)

- **Not with this method.** The corrections must be pairs one can
  enumerate from the lists, which means near pairs; so the exact window
  must be an initial segment [0, D], and (−1)^k on D + 1 points needs degree D. Then the
  main term has C(n, ≤ h − r) star sums and the corrections cost |A|·C(n, ≤ 2r) in the worst case
  (for A = B a subcube almost all those neighbours are present). Balancing
  forces r ≳ √(n·log n) and s ≳ r·log n.
- **A reformulation.** What is needed is a splitting of the ±1 Hadamard
  matrix as (structured low rank) + (sparse), with rank 2^n/n^(ω(1)) and at most 2^s/n^(ω(1)) nonzeros per
  row. The known rigidity lower bound (from memory, Kashin–Razborov: ≥ 4^n/(4·rank) changes) asks
  only for n^c/4 changes per row at rank 2^n/n^c, so it does not forbid this. The one
  explicit splitting I know in that regime, H − 2^(n/2)·I of rank 2^(n−1) (from memory), gains only
  a factor 2. So: no construction, no obstruction. Prior art (added in the 2026-12-13 review, from memory): this is essentially the Alman–Williams non-rigidity construction for the Walsh–Hadamard matrix (STOC 2017, "Probabilistic rank and matrix rigidity"), a middle-layer polynomial plus near-pair corrections, giving rank 2^(n(1 − Θ(ε²/log(1/ε)))) with 2^(εn) changes per row; at s = log² n it gives no saving either.
- Easy remarks: the cheaper of the two lists can be used for the
  neighbour enumeration, so the second term is min(|A|, |B|)·C(n, ≤ 2r); and direct pairing costs |A|·|B|,
  which wins when the two savings add up to more than n.
- No hardness conjecture I know speaks about this regime (inner
  products of N vectors in dimension (1 + o(1))·log₂ N). Stated as context only.

## 3. Low-weight frequencies (20352572)

- Averaging: Σ_B |w ∩ B| ≤ pn = p·Σ_B |B|, so some block has |w ∩ B| ≤ p|B|. ✓
- Per block and local mask, one full transform on the other n − |B| bits: ≤ 2^(H₂(p)|B|)·2^(n−|B|) per block,
  times O(n/s) blocks: 2^(n − (1−H₂(p))·s/4)·poly. Each point reads ≤ Σ_B 2^|B| table entries: M·2^(s/2)·poly ≤ 2^(n − s/2)·poly. ✓ So 2^(n − Ω_p(s)) for
  every s = ω(log n), and all values are produced, not only the sum. ✓
- Monomials: the same with the subset-sum transform and the test S_B ⊆ z_B. ✓
- **Implementation** (`block.py`; n = 12, 14; block sizes 3–7; p = 1/4, 1/3, 2/5; characters
  and monomials): all 150 requested values equal brute force in each of
  the 10 runs; every frequency found an admissible block.

## 4. The approximation question (mine)

"Every polynomial-size circuit agrees with an integer polynomial of
degree ≤ pn (p < 1/2) off at most 2^(n−s) points."
- **The verifier use is fine.** Guessing 2^(H₂(p)n) integer coefficients, converting
  monomials to characters inside the downset, and the three kinds of pair
  moments fit in 2^(H₂(p)n) + 2^(n−Ω(s)) time; integer-valuedness is automatic.
- **Degree just above n/2 is free.** For any f, the multilinear polynomial of
  degree ≤ r that interpolates f on the Hamming ball of radius r has integer
  coefficients (Möbius inversion; exact check in K4). With r = n/2 + √(ns) it errs on ≤ 2^(n−s)
  points. So the hypothesis is precisely about p < 1/2.
- **It fails for almost all functions**: a degree-pn polynomial has 2^(H₂(p)n) coefficients
  and a 0/1 vector in a K-dimensional space is determined by K coordinates,
  so at most 2^(2^(H₂(p)n) + n·2^(n−s)) functions qualify.
- **Where it holds.** Symmetric functions and parity (central
  interpolation, degree O(√(ns))); AC⁰ (from memory: Tarui, Beigel–Reingold–Spielman give integer
  polynomials of polylogarithmic degree with error 2^(−polylog)); functions of low real
  degree composed that way; inner product in the given coordinates
  (degree O(√(ns)) through T = Σ x_i·y_i).
- **Where I cannot decide.** Already binary quadratics in general
  position, f(x) = IP(Mx): the triangular masking of project 237 gives few
  *characters*, but its bits are parities of many variables, of high
  real degree. Stacking two layers of parity gates defeats the naive
  composition (degree √(ns) per layer multiplies to ns).
- **What a refutation would be.** A proof that some explicit polynomial-size
  function has no such polynomial is a lower bound of a kind I do not
  know for any explicit function at degree Θ(n): L² methods only show the
  polynomial must be huge on the exceptional set (‖q‖₂ ≥ about 2^(s/2) whenever f has little
  low-degree weight), which is allowed, and anticoncentration bounds are
  vacuous at degree Θ(n).
- **What it would imply if true.** All of P/poly would share a property
  that almost no function has. If that property could be recognised
  from a truth table in time 2^(O(n)), this would contradict the existence of
  strong pseudorandom functions (Razborov–Rudich; from memory, and only
  as context). Recognition is not obviously easy, since the polynomial
  is far from unique (2^(n−s) ≫ 2^(n−pn)).
- **My expectation (speculative):** false for general circuits, true for
  the low-depth classes above; no known technique settles it.

## Script notes

`walsh.py` passed on its second run. The first hit my own 10-minute
timeout (object arrays, and a cost table with large binomial sums
recomputed for every r); it was not stopped by fate. I vectorised it,
dropped n = 14 to n = 13, and cached the binomial prefix sums. `block.py`
passed on the first run.
