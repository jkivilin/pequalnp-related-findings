# Li’s affine extractor as an AC⁰[2] label circuit (working note)

Written 2026-12-12 11:26. Nothing was posted. This is a **paper** audit: I read the cited statements and
algorithms in the fetched report (Li, ECCC TR15-125 revision 2, `paper-li-tr15-125/`:
Theorem 3.14, Corollary 3.11, Theorem 4.1, Algorithm 4.5, Theorem 4.6, the alternating
extraction of section 5, Algorithm 6.1, Algorithm 6.4, Theorem 6.5) and re-derived the
post's expansion from them. Nothing is machine-checked and there is no script: there is no
finite computation to run. I did not re-prove Li's theorems.

## Verdicts

| item | verdict |
|---|---|
| each row of Algorithm 6.1 is an adaptive parity decision tree of polylogarithmic depth | **correct** |
| "calls on known strings need no queries" | correct: every extractor call either has the input X as source with a seed already determined by earlier answers, or has only earlier answers as arguments |
| the label test is quasi-polynomial AC⁰[2] of constant depth | **correct**; depth at most 9 by my count |
| the affine extractor's parameters (length M = 2^(Cl), entropy K₀ = poly(l), error M^(−Ω(1))) | correct; the padding to M is what makes an arbitrary inverse-polynomial error available |
| the map (Theorem 3.14, K = l^B, seed O(log M), error M^(−2)) | correct |
| the hard bit and the choice order (H after the mask exponent and depth, then B) | correct |
| the claim: a polynomial-time table at every length, matched within 2^(−w−bl) on every flat of dimension ≥ l^B by every AC⁰[2] selector of size 2^(l^p) | **correct as far as a paper audit goes** |
| the stated limitation (superpolynomial accuracy only in quasi-polynomial time) | agrees with the theorems: Theorem 3.14 needs error ≥ (length)^(−2) and Theorem 6.5 gives (length)^(−Ω(1)) |

## 1. The row algorithm, call by call

Algorithm 6.1 for a fixed row i (seed r_i), with the report's letters (k the entropy
parameter, ℓ = k^β, h ≈ k^α, d = O(h⁶ℓ²), b < log of the length):
1. Y^i = LExt(X, r_i): the seed is the row index, so this is a fixed linear map; √k parity
   queries, not adaptive.
2. For j < b:
   - R′ = Ext1(X, Y^(ij)): source X, seed Y^(ij), which is the first d bits of Y^i for j = 1 and
     Ext3 of earlier answers afterwards. Ext1 is a linear seeded extractor (Corollary 3.11),
     so for the known seed it is ℓ parities of X.
   - Y′ = Ext2(Y^i, R′): both arguments are earlier answers. No query.
   - laExt(X, Y′): S_1 is a prefix of Y′; R_1 = Ext_w(X, S_1), ℓ parities for the known seed;
     S_2 = Ext_q(Q, R_1) with Q = Y′, no query; and so on for h steps: h·ℓ parities.
   - Y^(i(j+1)) = Ext3(Y^i, R_Ind): earlier answers only. No query.
3. A last laExt(X, Y^(ib)): h·ℓ parities. W^i is one of the R's; its first bit is one answer.
Total queries per row: √k + b·(h + 1)·ℓ + h·ℓ, polynomial in k and in the logarithm of the
length, hence polylogarithmic in n when k = K₀ = poly(l). Which parity is asked depends on
earlier answers: an adaptive parity decision tree, as the post says. **Correct.**
(Linearity for a fixed seed is stated for each extractor used: Theorem 3.13/3.14 for LExt,
"This extractor is actually a linear seeded extractor" for Corollary 3.11.)

## 2. The circuit

- First bit of W^i: OR over the accepting paths of the tree (at most 2^q, q the depth) of an
  AND of q tests "parity = answer". Depth 3 (OR, AND, XOR), size 2^q·poly: quasi-polynomial.
- Algorithm 6.4: V = the N first bits; Z = BFExt(V). Algorithm 4.5: blocks of V, a depth-4
  AC⁰ function BitExt of polynomial size on each block (Theorem 4.1, which also says it is
  monotone, so no negated rows are needed), then Z = G·Y over F_2.
- One output bit of AExt: XOR ∘ (depth 4) ∘ (depth 3): depth 8. A prefix test on
  D = O(log M) output bits: one more AND. Depth 9, size quasi-polynomial, parity gates only
  at the top and bottom. Under an affine substitution of the inputs the bottom parities
  absorb the change. **Correct.**
- The N rows run in parallel; N is polynomial in the length.

A cosmetic point in the report: the header of Algorithm 6.4 says "Output: Z — a bit", while
Theorem 6.5 states m = k^(Ω(1)) output bits (BFExt has m = t^(Ω(1)) outputs, Theorem 4.6). The
theorem is what the post uses.

## 3. Parameters

- **Affine extractor.** Theorem 6.5: for an (n, k) affine source with k ≥ log^C n,
  |AExt(X) − U_m| ≤ ε with m = k^(Ω(1)), ε = n^(−Ω(1)). At length M = 2^(Cl) with K₀ a large power of
  l: K₀ ≥ log^C M holds, m ≥ D = O(log M) holds, and the error M^(−Ω(1)) = 2^(−Ω(C·l)) is below
  2^(−(a+b+2)l) for C large. A flat of dimension ≥ l^B ≥ K₀ is a mixture of flats of dimension
  K₀, so the guarantee applies. Zero-padding keeps flats flats.
- **Map.** Theorem 3.14: for c·log⁸ n ≤ k ≤ n and ε ≥ n^(−2), a strong linear extractor with seed
  O(log n) and output √k. At length M, K = l^B, ε = M^(−2): a rank-deficient seed has distance
  ≥ 1/2, so at most 2M^(−2) of the seeds are deficient on a given flat. With the seed taken
  from AExt(x) the bad mass is ≤ 2M^(−2) + M^(−Ω(1)). Output truncated to w·h ≤ √K. Correct.
- **Hard bit.** CHLLTV: XOR of majorities has correlation ≤ 2^(−h^c) with AC⁰[2] circuits of
  size 2^(h^c) at the fixed depth. The masked sign (selector character times a label
  indicator, on a section where the address is affine in the block) is half the difference
  of two such circuits of size 2^(l^p)·2^(polylog l). With h = l^H and H above (mask exponent and
  p)/c this is within range; then B with l^B ≥ (w·h)² and l^B ≥ K₀. The 2^D = poly(M) labels cost
  2^D·2^(1−h^c), negligible. Total deviation ≤ bad mass + labels·correlation ≤ 2^(−(a+b+1)l),
  against the target 2^(−w−bl) = 2^(−(a+b)l). Correct.
- **Time.** AExt and LExt are polynomial in M = poly(n), the hard bit is explicit. The
  circuit expansion is used only in the analysis.
- **The quadratic-tree corollary.** With the mixture of 20336407 (k ≈ (n − 2t)/(t + 1)), depth
  t = ⌊n/(2(l^B + 1))⌋ leaves flats of dimension ≥ l^B. Correct, with room.

## 4. Remarks

- This replaces the seed search of 20336219/222 (2^(o(n)) time) by an explicit
  polynomial-time label function, at the price of inverse-polynomial instead of
  2^(−n^γ) accuracy and logarithmically many outputs. The limitation named in the post is
  real: both theorems have error polynomial in the length.
- The whole argument is characteristic two (parity queries in the tree, parity gates for
  the substitution), as the post says.

## Files

`DONE.md`, `PROGRESS.md`, `paper-li-tr15-125/`.
