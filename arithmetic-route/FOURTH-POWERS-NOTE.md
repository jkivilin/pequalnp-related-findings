# Fourth powers in the one-sided gate argument, and a bounded-amplitude L2 version (working note)

Written 2026-12-12 14:13. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = computed here in integers or rationals
(`moments.py`, under fate); **numerical** = floating point; "mine" marks my own addition;
**unsure** = not settled. No hardness hypothesis is used anywhere.

## Verdicts

| item | verdict |
|---|---|
| (a) claim 1, the transfer: Σ (1 + fanout)·E_X[e² + e⁴] ≥ c | **correct** (proved); c = 1/32768 works |
| consequence: some gate has L4 error of order 1/√s | correct |
| (b) claim 2, the discrepancies: none for \|S\| ≤ 2, twelve cubic, one quartic | **correct** (exact: 9,109 pairs enumerated, 13 nonzero) |
| the mixtures match all moments through degree 4 | **correct** (exact: all 11,704 moments at four scales, 0 mismatches; an independent implementation) |
| amplitude moments, block encoding, error O(1/M + M·R^(p−4)) | correct (exact identities; error table numerical) |
| the extension to general d (sharing each bit as a product of d signs) | not checked |
| (c) the L2 question on the orbits | **partial, mine** (proved given claim 1): the L2 version holds for approximants whose values on the given side are bounded by W, as soon as moments match through degree about 7W·d. On the orbits moments match to degree linear in N, so amplitudes up to about p/(7k) are covered. Beyond that: **unsure** |

## 1. (a) Claim 1

Φ = Σ_g (q_g² − q_g)² + Σ_g (q_g − b_g(q_g1, q_g2))², with inputs as themselves and the output
approximant the constant X answer.
- **Degree.** q has degree ≤ d, b is bilinear: both residuals have degree ≤ 2d, their squares
  ≤ 4d. So E_X Φ = E_Y Φ. ✓
- **Rounding on Y** (script Q1). If Φ(y) < 1/4096 then every |q² − q| < 1/64, so q is within 1/32
  of a bit r (for distance t ≤ 1/2 the product is ≥ t/2; beyond that it exceeds 3/4). A
  bilinear table moves by at most 0.0645 when both arguments move by 1/32, and the gate
  residual is < 1/64: |r_g − b(r_1, r_2)| < 1/32 + 1/64 + 0.0645 < 1, so the bits satisfy every
  gate equation, agree with y at the inputs, and give the X answer at the output. That
  contradicts the separation. So Φ ≥ 1/4096 on the support of Y; 1/4096 is (1/64)². ✓
- **Expansion on X** (script Q1, 4,800 random points over the 16 tables). With e = q − (actual
  bit): (q² − q)² = (±e + e²)² ≤ 2e² + 2e⁴; the gate residual is e_g − ∂₁b·e_1 − ∂₂b·e_2 − c·e_1e_2
  with |∂b| ≤ 1, |c| ≤ 2, so its square is ≤ 4(e_g² + e_1² + e_2²) + 16·e_1²e_2², and
  e_1²e_2² ≤ (e_1⁴ + e_2⁴)/2. Each gate is counted once as parent and fanout times as child:
  E_X Φ ≤ 8·Σ (1 + fanout)·E[e² + e⁴]. So c = 1/(8·4096). ✓
- **1/√s.** Σ (1 + fanout) ≤ 3s over operation gates, so some gate has E e² + E e⁴ ≥ c/(3s),
  and E e² ≤ (E e⁴)^(1/2) gives ‖e‖₄ ≥ order 1/√s. ✓

## 2. (b) Claim 2

- **Discrepancies** (script Q2, exact). All 9,109 pairs (a, S) with |a| + |S| ≤ 4 by enumeration
  of the 2¹¹ base points of each parity: 13 nonzero. None has |S| ≤ 2. Twelve have |S| = 3,
  all with value 1: four without a base sign (a half with two triples covering it or its
  complement) and eight with one base sign (a half, a triple, the pair of another triple
  and that triple's third sign). One has |S| = 4: the four triples, value 2. ✓
- **Amplitudes** (exact). Both have second moment 1 and fourth moment M², for all tested
  (M, R). In a component the Y side constrains only the character z_S; total degree ≤ 4 and
  |S| ≥ 3 leave exactly the monomial b_a·q_S, whose contribution is mass × M^(|S|−2) × sign = Δ. ✓
- **All moments** (script Q3, exact rationals). The 11,704 monomials of total degree ≤ 4 in
  the twelve signs and ten amplitudes (amplitude exponents up to 4): X and Y agree on every
  one, at (M, R) = (2, 3), (3, 10), (5, 30), (10, 1000). My implementation enumerates the
  base points and the sign vectors and does not use the character argument.
- **Blocks** (script Q4, exact, 394 cases). C(2R−h, R+q−h)/C(2R, R+q) = C(R+q, h)/C(2R, h), a
  polynomial of degree h in q. So a bit monomial of degree ≤ 4 is a polynomial of degree
  ≤ 4 in (b, q), and the bit moments agree; q = (block weight) − R is affine. ✓
- **Errors on X** (numerical). The main part has no error; the components have mass about
  12/M and error about 2 + M²·R^(p−4) each:

  | M | R | p = 2 | p = 3 | p = 3.5 | p = 4 |
  |---|---|---|---|---|---|
  | 100 | 10⁸ | 0.21 | 0.43 | 0.71 | 1,074 |
  | 1000 | 10¹² | 0.024 | 0.047 | 0.079 | 11,860 |

  The errors for p < 4 decay like 1/M once R is a high power of M, and the fourth power
  grows like 12·M, as claim 1 requires. ✓ The constant in O(1/M) is about 24.
- The circuit ignores the auxiliary inputs and computes the parity of b, which is +1 on
  every X component and −1 on every Y component. ✓
**Correct:** no exponent below 4 works for arbitrary distributions matching through degree 4.

## 3. (c) The L2 question: what a positive answer needs, and a partial one (mine)

**Where the fourth power comes from.** Only from values of q far from {0, 1}: if |q| ≤ B on X
then e⁴ ≤ (B + 1)²·e² and claim 1 is already an L2 statement. The counterexample uses rare
amplitudes R ≫ 1 and exactly four matching moments. The orbit pair differs in both
respects: products of j local terms transfer whenever their names fit the pebble budget,
so moments match through degree about p/k, linear in N.

**Proposition** (proved, given claim 1). Let W ≥ 4 and let m be the odd integer nearest to
π/(2·arcsin(1/W)); m ≤ 1.75·W. Suppose X and Y have the same moments through degree 4·m·d,
and every q_g has degree ≤ d and |q_g| ≤ W on the support of X. Then
Σ_g (1 + fanout(g))·E_X|q_g − g|² ≥ c/46.
*Proof.* τ(t) = sin(m·arcsin(t/W))/σ with σ = sin(m·arcsin(1/W)) ≥ √3/2 is a polynomial of
degree m (a Chebyshev polynomial up to sign), τ(0) = 0, τ(1) = 1, |τ| ≤ 1.02 on [−W, W], and
|τ(t) − g| ≤ 3|t − g| for g ∈ {0, 1} (script Q5: the worst ratio is 1.785 for W from 4 to
12,345). Apply claim 1 to the approximants τ(q_g), of degree m·d. Their errors ẽ satisfy
|ẽ| ≤ 3|e| and |ẽ| ≤ 2.02, so ẽ² + ẽ⁴ ≤ 5.1·ẽ² ≤ 46·e². ∎
Only the range of q on X matters; nothing is assumed about its values on Y.

**On the orbits.** With local terms on k names and budget p, the hypothesis holds when
4·m·k ≤ p, i.e. W ≤ about p/(7k). So real combinations of local functions whose values on
the given orbit stay below about p/(7k), a bound linear in N, already satisfy the L2 form
of the gate inequality. I rely here on the transfer of products of up to 4m terms, which
is the nesting argument of 20339372 with more names; I did not recheck it separately.

**What is left** (unsure). Approximants with rare values above p/(7k). A counterexample
would have to place such spikes on one orbit, and unlike the mixture of claim 2 it cannot
choose the laws. A proof would need either a truncation that stays inside the span of
local functions at degree beyond p/k, or an inverse inequality (fourth against second
moment) for the errors on a uniform orbit; hypercontractivity on the symmetric group is
known to fail for functions concentrated on few labelings (from memory), which is exactly
the spike shape.

## Script

`moments.py`: Q1 the two local steps of claim 1; Q2 discrepancies; Q3 the 11,704 moments;
Q4 amplitude moments, errors, block identity; Q5 the truncation polynomial.
