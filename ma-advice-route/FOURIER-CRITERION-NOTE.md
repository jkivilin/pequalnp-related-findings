# The Fourier criterion and its linear-relation form (working note)

Written 2026-12-12 17:41. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`fourier.py`, under
fate); **memory** = from memory; "mine" marks my own remarks. Both criteria are
equivalences with NEXP ⊄ P/poly, so reformulations; the separation appears only as one
side of the equivalence, and no hardness hypothesis is used as a premise. The paired
priority language and the hard-witness generator are taken from 20341878 as checked
in our note 165; I did not re-derive them here.

## Verdicts

| item | verdict |
|---|---|
| (B1) the conditioning | **correct** (proved; exact): the density changes by exactly the Walsh coefficient at (1, τ, 0…0); loss < 1/(8W²) per round; total ≤ π²/48 < 1/4 |
| (B2) geometric decay | **correct** (proved; exact at scaled parameters) |
| (B3) the uniform clock | **no circularity** (proved): the cutoff 2^(n^(2A+2)) depends on A only; d enters the cost 2^(O_d(n^(2A)·log n)) only through the constant |
| (B4) the converse | **correct** (proved; exact): a forbidden child among 0^k, 1^k beats the other by ≥ μ(p)/2 for k ≥ 2 |
| (B5) the fixed-prefix variant | **correct** (proved; exact): shearing moves p to (1, 0, …, 0), keeps child masses; unused variables keep them |
| 20343921, reduction | **correct** (proved; exact): the angle bound is ≥ 0.2929 ≥ 1/5; residual ≥ ‖b‖²·μ(p)/25 |
| 20343921, converse | **correct** (proved): it is zero-testing D on a half-cube with the generator |
| 20343921, protocols | **correct** (proved; exact on 80 protocols): communication ≤ \|I\| − 1 gives an exact relation |
| (B6) a class where masses are hard but selection is unconditional | answered by their own 20343929 (checked in part B2). A simpler instance of mine is in section 6 |

## 1. Definitions used

For D: {0,1}^W → {0,1} and a frequency prefix p: μ(p) = Σ over extensions α of p of D̂(α)²
= E[D(x)·D(x ⊕ (z, 0))·(−1)^(p·z)] (z uniform on the prefix positions) = E over the suffix of the
square of the prefix-p coefficient. So μ(p) = Σ_t μ(pt) and μ(1) ≤ density ≤ 1. (Script H1: both
identities on 60 functions.)

## 2. (B2), (B1) The forward reduction

- **Decay.** On a good tag every named t has μ(p) < θ = 1/(64W⁴) or μ(pt) < (1 − 1/(2k))·μ(p). After s
  outputs the mass is < max(θ, e^(−s/(2k))) = θ for s = ⌈2k·ln(64W⁴)⌉ + 1, using monotonicity once it
  drops below θ. ✓
- **Conditioning.** With q = (1, τ) the final prefix, setting x₁ := τ·(next sk bits) gives
  density′ = E[D(x)·(1 + (−1)^(x₁ + τ·x))] = density + D̂(q, 0…0). And D̂(q, 0…0)² ≤ μ(q) < θ, so the loss is
  below 1/(8W²). ✓ The function now has one variable fewer.
- **Sum.** Widths decrease by one per round, so the total loss is below
  Σ 1/(8W′²) ≤ π²/48 = 0.2056 < 1/4. Density ≥ 2/3 stays positive, so the final exhaustive
  check (fewer than 1 + sk variables) fails; a blank D stays blank and passes. ✓
  This is why the threshold is of order W⁻⁴: its square root must be summable.
- Script H2 (scaled: k = 1, share 3/4, θ = 1/16, s = 11, W = 13 and 12; the selector replaced by
  an adversary naming the largest legal child): 24 rounds, final mass < θ every time,
  density change equal to the coefficient. My first scaling (k = 1 with share 1/2) was
  wrong as a test: two children with exactly half each are both forbidden. That does
  not affect the post, which needs no legal child on nonzero D.

## 3. (B3) The clock

Order of choices: A (so k = n^A) → paired priority language with cutoff 2^(n^(2A+2)) → its
circuit exponent d under containment → c. The composed predictor makes ≤ W·s selector
calls of 2^(O(n)) each and one enumeration of 2^(sk) = 2^(O_d(n^(2A)·log n)) points, which is below
2^(n^(2A+2)) for large n whatever d is. So the cutoff does not depend on d, and the selector
itself keeps its 2^(O(n)) clock. This is the same pattern as 169/173 (cutoff fixed before
the exponent that depends on it), not the circularity of note 131. ✓
The rewritten circuits are D composed with one binary matrix: size ≤ n^d + W², inside n^c. ✓

## 4. (B4), (B5)

- **Converse.** μ(p0^k) and μ(p1^k) are differences of two acceptance probabilities of circuits
  of size about 2·|D| (the sign cases p·z = 0, 1), so the tagged generator estimates them
  within 1/(10000W⁴). If one of the two is forbidden, it has ≥ (1 − 1/(2k))·μ(p) and the other
  ≤ μ(p)/(2k), a gap ≥ μ(p)/2 ≥ 1/(128W⁴) for k ≥ 2, so the smaller estimate is the legal one. ✓
  (Script H3: 1,156 prefixes, 206 with a dominant child.)
  Remark (mine): with randomness this selector is trivial sampling. The criterion is
  nondeterministic derandomization of that one estimate.
- **Shearing.** D′(y) = D(L·y) with x₁ = y₁ + Σ p_j·y_j has D̂′(Lᵀα) = D̂(α); Lᵀ sends prefix p to (1, 0, …, 0)
  and fixes the later coordinates. Unused variables carry no Fourier mass. A larger W
  only lowers the threshold, which the forward argument tolerates (it uses the W of
  the instance). n^(2A+1) is a multiple of k, and exceeds sk for large n. ✓ (Script H4.)

## 5. 20343921

- **Reduction to 20343815.** Let g be D with the prefix-p coefficient taken (‖g‖² = μ(p)). By
  Cauchy–Schwarz over the prefix, the residual of b on D is ≥ the residual on g. Split
  g(·, rest) = (part along χ on I) + g⊥. With unit B = b/‖b‖ and c² = ⟨χ, B⟩² ≥ 1/N:
  ‖⟨B, g⟩‖ ≥ √N·‖g‖·(c·√(1 − ε) − √((1 − c²)·ε)), where 1 − ε is the chosen child's share. For ε ≤ 1/(2n),
  N ≤ n the bracket times √N is ≥ √(1 − 1/(2n)) − √((N − 1)/(2n)) ≥ 0.2929 (script H5, n < 5000; the
  limit is 1 − 1/√2). So the residual is ≥ ‖b‖²·μ(p)/25 ≥ ‖b‖²/(1600W⁴) > ‖b‖²/(10000W⁴). ✓
  (Script H5: the inequality with the actual share on 809 cases, 326 non-vacuous.)
- **Converse.** I = {x₁}, b = (1, 0): the residual is the density of D(0, ·). Abstain if the
  generator shows a 1. ✓ So this criterion is approximate zero-testing on a half-cube.
- **Protocols.** D(z, rest) = Σ over leaves of 1[z reaches the leaf on Alice's side]·(Bob's
  part). With fewer than N leaves the consistency vectors have a common normal b, and
  Σ_z b_z·D(z, rest) = 0 for every rest. Communication ≤ |I| − 1 gives ≤ N/2 leaves. ✓ (Script H5:
  80 random interactive protocols with arbitrary Bob functions.)
  Caveat (mine): this is an unconditional case of a single call. The forward chain
  calls the machine on linear restrictions with moving blocks, and a small cut at the
  current block is not preserved by those restrictions in general.

## 6. (B6) (mine)

- Their 20343929 answers the question with a quadratic layer (part B2).
- A simpler exact instance: if D depends on the block b only through h < k linear forms,
  D = H(a, λ₁·b + ℓ₁(a), …, λ_h·b + ℓ_h(a)) with H arbitrary, then every b-frequency of D lies in the
  span of the λ_j. Any t outside that span has μ(pt) = 0 for every p, found by linear
  algebra. (Script H6, last line: 60 cases.) Estimating the masses in this class is
  general acceptance-probability estimation: their comparison example has
  μ(1s) = density(P)/4 exactly (script H6, 40 cases).
- For AC⁰ the constant answer t = 1^k should also work, since AC⁰ has exponentially small
  Fourier weight above polylogarithmic degree (memory: Linial–Mansour–Nisan, Håstad).
  But there the masses are not hard at this clock (memory: AC⁰ generators), so it does
  not answer the question.

## Script

`fourier.py`: H1 identities; H2 scaled chain; H3 converse margin; H4 shearing; H5 20343921;
H6 20343929 and the linear layer (reported in part B2).
