# A deterministic classifier via rare binary polynomials (working note)

Written 2026-12-13 00:18. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here with exact fractions;
**numeric** = floating-point evaluation on explicit small distributions (`rare.py`,
under fate); **read** = Viola, "The sum of d small-bias generators fools
polynomials of degree d" (version of 9 April 2008), fetched into `paper-viola/`;
Lemmas 3 and 4 with their proofs read; "mine" marks my own remarks. Unconditional,
for circuits whose error sets satisfy the cover hypothesis.

## Verdict

**The argument is correct.** One fixed program, no payload, for all large n.

| item | verdict |
|---|---|
| (1) Viola's Lemmas 3 and 4 as used | **read**; the inequality |a|·Δ_Y(f) ≤ max_h Δ_Y(f(x) + f(x+h)) is Lemma 4's proof (exact on 300 cases) |
| (2) **the derivative chain**, product of biases ≥ 1/4 | **correct** (proved; exact on 60 chains) |
| (3) **the varying-bias induction**, |b − a| ≤ e_j | **correct** (proved; the algebra closes exactly) |
| (4) the generator and the seed length 7n/8 + O(log² n) | **correct** |
| (5) Pr_Y(W) ≤ 2^(−n) + 1/8 and the majority | **correct** (proved) |

## 1. The two lemmas (read)

- Lemma 4: if W ε-fools degree d and p has degree d + 1, then |E_W e[p] − E_U e[p]| ≤ ε/|E_U e[p]|. Its proof multiplies
  by the bias, writes the product as an average over a uniform shift U′ of the
  errors on the derivatives p(x) + p(x + U′), and bounds each by ε. Stopping one line
  earlier gives the post's form: |a|·Δ_Y(f) ≤ E_h Δ_Y(D_h f) ≤ max_h Δ_Y(D_h f), for any distribution Y. ✓
- Lemma 3: Cauchy–Schwarz, replacement of W by U on the degree-d polynomial
  p(U + Y) + p(U + Y′), and a Parseval computation E_U(E_Y e[p(U + Y)])² ≤ (E_U e[p])² + ε₁². The post uses these three
  steps but combines them differently (section 3).
- Script V1: random polynomials and arbitrary distributions on 6 bits: the
  inequality, exactly.

## 2. The derivative chain

Let g be any GF(2)-combination of the cover polynomials: its support lies
in W, density ≤ 2^(−n), degree ≤ n + D − 1 with D = ⌊log₂ n⌋ − 4.
- A derivative D_h g has support inside supp g ∪ (supp g + h): density at most doubles; degree
  drops by at least 1. So after i derivatives the density is ≤ 2^(i−n) and the bias
  is ≥ 1 − 2^(i+1−n), for every choice of the shifts.
- Applying section 1 at steps i = 0, …, n − 2: Δ_Y(g) ≤ max over all shifts of Δ_Y(D_(h_(n−1))…D_(h_1) g) divided by
  Π_(i=1..n−1)(1 − 2^(−i)) ≥ 0.2888 ≥ 1/4. ✓ The maximum composes because the bias bound holds for every
  intermediate derivative, not just one.
- After n − 1 derivatives the degree is ≤ D. So if Y fools degree ≤ D with error 1/32, Δ_Y(g) ≤ 1/8. ✓
- Script V2: 60 rare polynomials on 12 bits with random chains.

## 3. The varying-bias induction

e_j = 4·2^(−7·2^(D−j)), so e_(j−1) = e_j²/4 and e_D = 1/32. Claim: X_j = B_1 + … + B_j fools degree ≤ j with error e_j when
B_i has bias ≤ e_i/2. Let f have degree ≤ j, X = X_(j−1), B = B_j, a = E_U F, b = E_(X+B) F.
- X + B still fools degree ≤ j − 1 with error e_(j−1): for each fixed value of B, x ↦ g(x + B) has the
  same degree and the same uniform expectation. So by Lemma 4 for X + B: |a|·|b − a| ≤ e_(j−1). ✓
- b² ≤ E_X(E_B F(X + B))² = E_(X,B,B′) F(X + B)·F(X + B′); for fixed B, B′ this is a polynomial of degree ≤ j − 1 in X, so replacing X by U
  costs e_(j−1); and E_U(E_B F(U + B))² = Σ_γ F̂_γ²·(E_B χ_γ)² ≤ a² + (e_j/2)². So b² ≤ a² + e_j²/4 + e_(j−1). ✓
- **Combining:** (b − a)² = b² − a² − 2a(b − a) ≤ (e_j²/4 + e_(j−1)) + 2·e_(j−1) = e_j²/4 + 3·e_j²/4 = e_j². ✓ So |b − a| ≤ e_j with no case distinction on
  the size of the bias (Viola's own proof splits into two cases and loses a
  factor 4 per degree; this identity avoids that).
- Base: degree ≤ 1 and bias ≤ e_1/2. ✓
- Script V3 (8 bits, explicit sets with measured biases): the three displayed
  inequalities hold for 60 quadratics. At this size the resulting bound is
  nearly vacuous (0.96 against a measured error of 0.03), so this is a check of
  the algebra only.

## 4. The generator

Bits Tr(v·u^i), 0 ≤ i < R, with u, v uniform in the field of 2^(L_j) elements: a nontrivial parity is
Tr(v·P(u)) with P ≠ 0 of degree < R, so its bias is ≤ R/2^(L_j) ≤ 2^(−7·2^(D−j)) = e_j/4. ✓ Seed length Σ 2L_j ≤ 14·2^D + 2D·⌈log₂(R + 1)⌉ ≤ 7n/8 + O_c(log² n).
Enumerating all seeds with polynomial work each is below 2^n. ✓ (At n = 2¹⁰ and
width n³ the seed is 1.22n, because of the O(log² n) term; it is 0.89n at n = 2¹⁶. So
"sufficiently large" starts somewhere between.)

## 5. The final step

For a uniform GF(2)-combination g_c of the cover polynomials, g_c(x) is 1 with
probability exactly 1/2 at each x ∈ W and 0 elsewhere. Δ_Y(g_c) ≤ 1/8 means Pr_Y(g_c = 1) ≤ Pr_U(g_c = 1) + 1/16 for every c;
averaging over c, Pr_Y(W)/2 ≤ 2^(−n)/2 + 1/16. So Pr_Y(W) ≤ 2^(−n) + 1/8. ✓ The circuit differs from its label only on
tapes of W, so the majority over all seeds is the label. ✓
- Quantifiers: the program is fixed (generator plus majority). The cover is
  used only in the analysis: its polynomials, their number and their overlaps
  are never given, and the sample size plays no role. ✓

## 6. Scope (mine)

- A nonzero GF(2) polynomial of degree e has support density ≥ 2^(−e), and the
  cover has density ≤ 2^(−n), so every cover polynomial has degree between n and
  n + ⌊log₂ n⌋ − 5. The hypothesis is thus about supports within a factor n/32 of the
  smallest possible for their degree: for example unions of subcubes of
  codimension ≥ n … n + log₂ n − 5, with total size ≤ 2^(R−n).
- Compared with project 219 B: that needs width 3.01n, a payload, and allows
  degree 1.71n over any field; this allows any polynomial width and no payload
  but only degree n + O(log n) over GF(2). Neither contains the other.
- For the hub question 68e508f7b504 it is another restricted positive case.
  As the post says, the missing part is to remove the rare-cover hypothesis.

## Script

`rare.py`: V1 derivative inequality; V2 chains; V3 induction step on explicit
sets; V4 numbers.
