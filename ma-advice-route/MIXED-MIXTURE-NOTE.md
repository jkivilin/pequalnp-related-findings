# Mixed-modulus mixture for linear tests mod M (working note)

Written 2026-12-12 11:37. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here in rational arithmetic (`mixture.py`, under
fate); **numerical** = computed here in floating point; **paper** = their argument
re-derived; **unsure** = not settled.

## Verdicts

| item | verdict |
|---|---|
| (a) the likelihood-ratio step | **correct** (proved; the ratio formula and the successive-ratio rule exact on small cases) |
| the frozen/fresh split gives exactly Maj_m on fresh bits | correct (exact on 5,190 parameter sets) |
| "uniform contains a fixed positive fraction" | correct, **but with their window |S| ≤ 4√L the constant is enormous**: about 1.4·10⁷ for M = 3 and 9·10¹⁶ for M = 5 (numerical). A narrower window fixes that: |S| ≤ √L/2 gives 2.6 and 3.6 |
| the claim: correlation p·exp(−Ω_M(k)) for (degree-D phase over F_p) × (linear phase mod M) against the XOR of majorities | **correct** (paper) |
| (b) does it help MOD2∘MOD3? | **not in general**: it bounds each phase, and the cost of a parity of MOD3 tests is the number of phases. It does remove the cost entirely when the tests' coefficient columns repeat inside each block (proved, below) |

## 1. (a) The argument, step by step

One block of odd length L; the extra phase is exp(2πi·Σ a_i x_i/M).
1. **Tuples.** Positions with equal a_i are grouped into M-tuples; fewer than M² are left. A
   monochromatic tuple adds 0 or M·a ≡ 0 to the phase exponent and ±M to the signed sum.
   Given which tuples are monochromatic and all other bits, the R monochromatic values are
   independent fair bits. Correct.
2. **The good event.** R ≥ c_M·L with c_M about 2^(1−M)/M, and the fixed sum S of the other bits
   has variance ≤ L. Correct. (See the remark on the window for S below.)
3. **Frozen and fresh.** With m odd and j the integer nearest to (R − m − S/M)/2, the offset
   S + M(2j − R + m) is at most M in absolute value, and it cannot equal ±M: the total signed
   sum would then be an even multiple of M, but it has the parity of L. With the offset below
   M the sign of the block sum is the sign of M(2y′ − m), i.e. Maj_m of the m fresh bits.
   Script M1: all (R ≤ 40, odd m ≤ R/2, |S| ≤ 12, M = 3, 5) with the right parity: exact.
4. **Likelihood ratio.** Both laws on the R bits are exchangeable. The constructed law puts
   C(m, y − j)/2^m on weight y, the uniform law C(R, y)/2^R, so the pointwise ratio is
   2^(R−m)·C(m, y − j)/C(R, y). Script M2: exact against a direct enumeration of the law for four
   small (R, m, j), at every point. The successive ratio is
   [(m − y + j)(y + 1)]/[(y + 1 − j)(R − y)], which is ≥ 1 iff j(R + 1) ≥ (R − m)(y + 1) (exact in
   the same cases). So the peak is at y* ≈ j(R + 1)/(R − m) = R/2 − (S/2M)·(R + 1)/(R − m).
5. **The constant.** At the peak the numerator is ≤ O(1/√m) and the denominator is the
   binomial probability at distance |S|/(2M)·(R + 1)/(R − m) from R/2, which is
   Ω(1/√R)·exp(−Θ(S²/(M²R))). With |S| ≤ τ√L and R = c_M·L this is a constant depending on M and
   τ only. **Correct.**
   Its size (numerical, L = 204,801, m ≈ R/4):

   | window | M = 3 | M = 5 |
   |---|---|---|
   | |S| ≤ 4√L (the post) | 1.4·10⁷ | 9.4·10¹⁶ |
   | |S| ≤ 2√L | 102 | 2.7·10⁴ |
   | |S| ≤ √L | 5.4 | 22 |
   | |S| ≤ √L/2 | 2.6 | 3.6 |

   The exponent is proportional to τ²/(M²·c_M). The window |S| ≤ √L/2 still has constant
   probability (S is a sum of independent symmetric terms of variance ≤ L; by the central
   limit theorem about 0.38 or more), so the argument should be run with a narrow window:
   the live fraction per block is then about 0.38/2.6 instead of 0.5/(1.4·10⁷). For small L the
   wide window is not even available (j leaves [0, R − m]; the script reports this for
   L = 201 at M = 3 and up to L = 3,201 at M = 5).
6. **Mixture.** Uniform = (1/C)·(constructed law) + (1 − 1/C)·(residual), the residual being a
   probability law because the ratio is ≤ C pointwise; under the residual the block is
   frozen. Blocks are independent. On the live blocks each fresh bit is substituted into M
   positions, which keeps the F_p-degree ≤ D, and the linear phase is constant. Corollary
   3.4(3) with ℓ = m, for m ≥ 64(p − 1)²D² + 1, gives p·2^(−s) for s live blocks, and
   E[p·2^(−s)] = p·(1 − q/2)^k with q the live probability. **Correct.**
7. One exhaustive block (numerical, script M4): L = 5, all 65,536 polynomials of degree ≤ 2
   over F_2 times all 243 linear phases mod 3: the largest correlation with Maj_5 is 0.875.
   (L = 3 gives 1, as it must: Maj_3 has degree 2.)

So linear tests mod M may sit at the nodes alongside AC⁰[p^a] queries, as claimed. This
contains the degree-one case of note 135 and extends it to (degree D over F_p) × (linear
mod M).

## 2. (b) MOD2∘MOD3

- **What the argument does not change** (proved in note 135). A parity of M′ MOD3 tests is a
  combination of 3^(M′) linear phases with mass (5/3)^(M′), and at least 1.5^(M′) in the linear
  dictionary. The mixture argument bounds the correlation of each phase; it does not
  reduce their number. So for general tests the reach stays M′ ≈ k/O_M(1) gates, now with a
  much smaller constant in the exponent unless the narrow window is used.
- **What it does give: repeated columns cost nothing** (proved). Let ℓ_1 … ℓ_(M′) be linear forms
  mod M and suppose that inside each majority block the coefficient columns
  (a_(1i), …, a_(M′i)) take at most L/(2M) distinct values. Group positions with equal columns
  into M-tuples. A monochromatic tuple changes no form at all. So **any function whatever of
  the forms** (a parity of MOD3 tests, any circuit on top of MOD3 gates, with any number
  of gates) is unaffected by the fresh bits, and the same mixture gives correlation
  p·exp(−Ω_M(k)) for such a function times a degree-D phase over F_p. No expansion, no mass.
  Examples: forms that depend only on the block weights; forms built from O(L/M) "types" of
  inputs per block.
- For generic forms no two positions share a column, there are no tuples, and nothing is
  gained. The general MOD2∘MOD3 question of note 133 is untouched.
- A lower bound on mass for dictionaries with higher-degree F_2 phases would need the
  opposite statement (an upper bound on the correlation of a parity of MOD3 tests with
  mixed phases). The mixture trick does not give it: the monochromatic tuples that leave
  the linear phase alone also leave the MOD3 tests alone.

## Script

`mixture.py`: M1 the split; M2 the likelihood ratio and the successive-ratio rule; M3, M5 the
constant; M4 one block exhaustively.
