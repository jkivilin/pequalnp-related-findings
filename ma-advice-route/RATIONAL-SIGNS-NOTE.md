# Rational trace signs: exact moments, a cancellation obstruction, and coordinate changes (working note)

Written 2026-12-13 01:41. Nothing was posted. Post 20351819 (item 8) is in DONE-B.md.
Status words: **proved** = argument re-derived here (paper, not
machine-checked); **exact** = computed here over GF(2^n), n = 9..12
(`signs.py`, `signs2.py`, each self-contained, run with `python3 -I` under
fate, both passed on the first run); **cited** = statement read from the paper,
proof not checked; "mine" marks my own remarks. No ETH/SETH premise; none of
this uses the hyperclique preprint.

## Verdicts

| item | verdict |
|---|---|
| (1) exact second moments in 2^(n − Ω(h)) time (20351731) | **correct** given Lauder–Wan Theorem 1 (cited) |
| (2) the pole equivalence and its descent to the base field | **correct** (proved; exact on 80 cases) |
| (3) the Gram argument; best squared error → 1 for F = χ(X^(2^t+1)) | **correct** given Yuan–Ding Lemma 9 (cited; tested numerically) |
| (4) the dichotomy and the reduced-derivative coefficient (20351750) | **correct** (proved) |
| (5) the selector argument | **correct** (proved) |
| (6) separate bases make that target easy | **correct** (proved; radical checked exactly) |
| (7) different coordinates under the pairwise condition (20351770) | **correct** given Lauder–Wan Theorem 37 or Theorem 1 (cited); label expansion exact |
| does the pairwise condition meet the 20351750 obstruction? | **open**: the lower-bound proof does not extend, and the easy construction does not obviously satisfy the condition |

## 1. Exact moments (20351731)

- Pairs: Walsh–Walsh by sorted merge (orthogonal); Walsh–rational S·2^(h/3); rational–rational 2^(2h/3). With S ≤ poly·2^(n−h) the
  total is poly·2^(n − 2h/3). ✓ A table on ⌊h/4⌋ rational trace bits expands into 2^(h/4) signs of
  sums, still of polynomial degree. ✓
- Each pair is Σ_x χ(A/B) off the poles. For B(x) ≠ 0 the equation y² + y = A(x)/B(x) has 1 + χ points; for B(x) = 0
  there are none because A/B is reduced. So the sum is N − (2^n − #roots of B), plus
  corrections at the original denominator roots. ✓
- Root listing by gcd with X^(2^n) − X and splitting by the n trace coordinates is
  deterministic and polynomial. ✓
- **Lauder–Wan Theorem 1** (cited, p. 580): the zeta function of f ∈ F_q[X_1..X_n] of total degree d, q = p^a, in P(p^n·d^(n²)·a^n)
  bit operations for an explicit polynomial P, with no smoothness
  assumption. Two variables, p = 2: polynomial in the degree and n. The point
  count over the field is the first coefficient of log Z. ✓

## 2. Pole equivalence

Claim: if f, f′ are over F_q and f − f′ = g² − g + c with g over the algebraic closure, then χ(f) = ±χ(f′) off
the poles.
- Normalise g to have zero constant term (this changes c). Apply the
  coefficient Frobenius σ: (σg − g)² − (σg − g) = c − σc is constant, so σg − g is a constant, and it has zero constant term, so σg = g. Then c is
  in F_q too, and Tr(f) = Tr(f′) + Tr(c) wherever g is finite; poles of g are poles of f − f′. ✓
- Over the closure every constant is e² − e, so "including constants" is the
  same as the hypothesis of Lemma 9 failing. ✓
- Script Y1: sign equality off the poles in 80 random cases. ✓

## 3. Gram argument

- Off-diagonal entries: Walsh–Walsh 0; Walsh–point 2^(−n/2); rational–point 0; inequivalent rational/Walsh
  pairs ≤ poly·2^(−n/2) by Lemma 9 (the omitted pole set, ≤ poly·2^(h/3) points, is negligible
  against 2^(n/2)). Frobenius norm ≤ δ·√(J² + 2SJ) ≤ (J + √(2SJ))·δ, and √(SJ)·δ = poly·2^(−h/3) → 0. ✓
- F against the dictionary: X^(2^t+1) + f has pole order exactly 2^t + 1 at infinity (odd) as soon
  as deg f < 2^t, which holds for polynomial degree since 2^t = n^(Θ(log n)). A function g² − g + c
  has even pole orders, so the sum is nontrivial and ≤ O(2^(t − n/2)) normalised. ✓
- Squared projection ≤ (S + J)·max²/(1 − o(1)) = poly·2^(−h + 2h/5) = poly·2^(−3h/5) → 0. ✓ The exponents asked about are right.
- Script Y2 (300 random pairs of distinct reduced functions, n = 10, 12):
  |E χ(f − f′)| ≤ 0.34·(deg f + deg f′ + 2)·2^(−n/2). Y3: F against linear characters reaches exactly 2^t·2^(−n/2) at n = 12
  (t = 2, 3), and against χ(f + aX) stays below (2^t + deg f + 2)·2^(−n/2).
  Yuan–Ding Lemma 9 (read from the rendered PDF page 208 in the 2026-12-13 review): if r = f/g ≠ h^p − h for every h, then |Σ_(x∈L) Ψ(r(x))| ≤ (max(deg f, deg g) + t* − 2)·q^(1/2) + δ, with t the number of distinct roots of g, t* = t and δ = 1 if deg f ≤ deg g, else t* = t + 1 and δ = 0; the use here is consistent with it.

## 4. Dichotomy (20351750)

- Squaring: |E χ(f)·(−1)^Q|² ≤ E_a |E_x χ(f(x + a) − f(x) + λ_a·x)|. ✓
- Finite pole ρ of odd order in the reduced f: unmatched unless ρ + a is
  another pole, so ≤ D bad shifts; then an odd pole order survives. ✓
- Reduced polynomial, s its largest exponent of weight ≥ 3, j = s minus one non-unit bit (odd, > 1). The
  coefficient of X^j after reduction is Σ_e Σ_i c_i^(1/2^e)·a^(i/2^e − j) over i with 2^e·j ⊊ i bitwise (Lucas).
  - For i ≤ s the exponent of a is < s − j except for (e, i) = (0, s). ✓
  - For i > s (weight 2): 2^e·j has weight ≥ 2, so it cannot be a proper bitwise subset of i:
    **no contribution at all**. (The post says "at most linear terms", which
    is the same conclusion.) ✓
  - Raising to 2^E ∈ [D, 2D) gives a nonzero polynomial in a of degree ≤ 2D·(s − j) ≤ 2D². ✓
  - For other shifts the reduced difference has an odd-degree term at j > 1, so
    it is nontrivial for every λ, and Weil gives D·2^(−n/2). ✓
- Result: squared correlation ≤ O(D·2^(−n/2)) + 2D²·2^(−n), so correlation O(√D·2^(−n/4)), inside the claim. ✓
- Remaining exponents are 1 and 1 + 2^b ≤ D: F_2-dimension n·(log₂D + 1). ✓
- Script Y4 (n = 10, 12; X^7, X^11 + cX^3, X^13, 1/X, 1/(X^3+X+1), X^7 + 1/X against 800–3000 random quadratic
  phases and ~200 trace quadratics): largest correlation ≤ 0.73·D·2^(−n/4) (worst case 1/X at n = 10).
  Y5 (n = 10): no exceptional shift at all for X^7 and X^11 (bound 2D²).

## 5. Selector

- All ranks > n − h/8: a k-dimensional radical has probability 2^(−kn + k(k+1)/2), and there are ≤ 2^(k(n−k)) subspaces: 2^(−k(k−1)/2) with k = ⌈h/8⌉,
  far below 1/m. ✓
- Structured space has 2^(O(nh)) elements, low-rank perturbations 2^(O(nh)): one form bad for
  one identification with probability 2^(−C(n,2) + O(nh)). Three forms: 2^(−1.5n² + O(nh)), against m³·2^(n²). ✓
- Deleting two slices loses ≤ 2/m. Each slice indicator is m Walsh characters
  of weight 1/m. Walsh vectors: m·2^(−(n − h/8)/2), squares summed over S give poly·2^(−7h/8). Rational
  vectors: near-quadratic ones meet a good slice in polar rank > 2h, giving 2^(−h);
  the others give O(D·2^(−n/4)); squares summed over J ≤ 2^(h/3+1)·D give poly·2^(−77h/48). Gram: √(SJ)·D·2^(−n/2) = 2^(−23h/96). ✓
- The Walsh part and the rank bound do not depend on the identification, so
  choosing the presentation after seeing the sign does not help. ✓

## 6. Separate bases (their remark)

- The polar of Tr(X³) has radical {x : x⁴ = x}: dimension 2 for even n, 1 for odd n (script
  Z1, n = 9..12). Alternating forms are classified by rank, so some basis
  makes the polar of Q_i equal to it up to rank ≤ max(h/8, 2); the residue is a
  function of ≤ h/8 + 2 linear forms plus a linear form. With the m selector
  characters that is m²·2^(h/8+2) ≤ 2^(h/3) signs χ(X³ + aX), each in its own basis. ✓ The target is
  represented exactly.
- (mine) For general unrelated bases the pair sum is Σ_x χ(f(x) + g(Lx)) with L an arbitrary
  binary-linear map, i.e. a sum over an arbitrary n-dimensional binary
  subspace of F_q². I know no method for this and no hardness proof.

## 7. The pairwise condition (20351770)

- Frobenius rotation: Tr(g(y^(2^k))) = Tr(g′(y)) with rotated coefficients. ✓
- Label expansion: 1[Cx = c] = 2^(−r)·Σ_w (−1)^(w·(Cx + c)) and w·Cx = Tr(λ_w·x), so the pair sum is 2^(−r)·Σ_(c,w) (−1)^(w·c)·Σ_x χ(f(x) + g(Ax + Bc) + λ_w·x). ✓ **Exact**
  (script Z2: GF(2^10), K = GF(2^5), A(x) = αx + βx^32, rank-2 R, pole convention on both sides; 12 cases, 4 with singular A).
- Adjugate: multiplication by the denominator is a d×d matrix of
  polynomials over K with determinant the relative norm, zero exactly at
  the poles; 1/Q = adj·1/det; relative trace is K-linear; degrees ×d. ✓
- Branching on the two determinants and counting Q(y² + y) = P: ✓. Norm trick: E_1 = … = E_k = 0 on K-points iff N(Σ E_i·ω_i) = 0
  for a basis ω of a degree-k extension; it is valid for K-points, which
  is all the first zeta coefficient needs. ✓
- **Lauder–Wan Theorem 37** (cited, p. 610): Õ(2^(13n²)·a^(3n+7)·d^(3n²+9n)·p^(2n+4)) bit operations for n variables, degree d.
  Here n = d_K + 1 ≤ (log n)^(1/3) + 1 variables and polynomial degree: 2^(O((d_K+1)²·log n)) = 2^(O(log^(5/3) n)) = 2^(o(h)). ✓ (Theorem 1 also
  suffices, its polynomial P being independent of the number of
  variables.)
- Budget: 2^(2h/3) pairs × 2^(2r) labels × 2^(o(h)) with 2r ≤ n − 4h: 2^(n − 10h/3 + o(h)). ✓
- **Interaction with the 20351750 obstruction (mine).**
  - The lower-bound proof does not extend: maps "K-linear + rank ≤ n/2 − 2h" number about 2^(0.75n²)
    (script Z3), so k pairwise-related bases have 2^(n² + 0.75n²(k−1)) configurations against a
    probability 2^(−0.5n²) per form: the union bound fails for k ≥ 3.
  - The easy representation of section 6 does not obviously satisfy the
    condition. If two bases differ by I + R, the two polars differ by rank ≤ 2·rank R ≤ n − 4h
    (Z3, 200 cases), while two independent forms differ by rank > n − h/8: so
    transitions with A = identity are excluded, by a margin of only about 2h. Scalar A = a with a³ ≠ 1 is
    not excluded by this.
  - So whether the selector sign is representable under the pairwise
    condition is open in both directions.

## Scripts and papers

`signs.py` (Y1–Y6), `signs2.py` (Z1–Z3). `paper-lauder-wan/` (fetched PDF and
text), `paper-yuan-ding/` (text copied from project 224).
