# Direct sums for parity, internal-gate and fixed-degree probes (working note)

Written 2026-12-12 18:56. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = enumerated or simulated here (`direct.py`,
`hialt.py`, under fate); **light** = read through and found consistent; "mine" marks my
own remarks. Both results are barriers conditional on NEXP ⊆ P/poly; the containment
is the hypothesis of the statements checked, not a premise of ours. They build on
20345388, 20345448 and 20344834 as checked in projects 180 to 182; Williams's Theorem
3.1 as read in 169.

## Verdicts

| item | verdict |
|---|---|
| (C1) block deletion under correlated parity constraints | **correct** (proved; exact simulation, 24 runs) |
| (C2) uniformity of the short programs | **no circularity** (proved): verifier → e → one EXP membership problem → B → then a |
| C, the list bound and the front-end cost | **correct** (proved for the list bound, with the root count exact at small size; cost light) |
| (D1) bias ≤ 2^(−cNj), c = 3/(8r·2^r) | **correct** (proved; exact at M = 3, N = 6, r = 2, 3) |
| (D2) F(∅) ≥ 2^(−σ−rpM) | **correct** (proved; exact) |
| (D3) the alternating-sum identity | **correct** (proved; exact for every s) |
| (D4) the bound on each inner sum | **correct** (proved; exact). It even holds without the factor 2^(M−\|T\|) |
| (D5) the contradiction | **correct** (proved): needs c·N/4 > r·p + log₂ 3, true since N = Θ(p¹⁰) |
| "does the step check out?" | **yes** |

## 1. (C1) Block deletion

- **Exactness.** Let U be the constraint space on the live blocks and J a set of blocks.
  The subspace of U vanishing on J has dimension dim U − dim proj_J(U). So after fixing J to
  zero and dropping its N·|J| coordinates, the codimension falls by N·|J| − dim proj_J(U), the
  projection codimension. ✓
- **Count.** Each deletion of J removes more than N·|J|/16 from a codimension that starts
  below N·Q/128, so fewer than Q/8 blocks are deleted; with fewer than Q/4 marked, more
  than Q/2 survive. ✓
- **Rank.** At the end every nonempty set J of survivors has projection codimension
  ≤ N·|J|/16. A character on j blocks is a quadratic form in those blocks only, of polar
  rank ≥ 3N·j/8; on proj_J(U) it keeps rank ≥ 3N·j/8 − 2·N·j/16 = N·j/4; and the projection of the
  uniform distribution on U is uniform on proj_J(U). So bias ≤ 2^(−N·j/8). ✓
- **Sum.** Σ_j C(Q, j)·2^(pj)·2^(−Nj/8) = (1 + 2^(p−N/8))^Q − 1 < 1 because N = Θ(p¹⁰) exceeds 8(p + log Q). So every
  joint configuration of the survivors occurs in U, with deleted and marked blocks
  at zero. ✓
- Script D1 (8 blocks of 16 bits, one configuration bit per block; constraint sets
  random, inside one block, inside two blocks, parities spread over all blocks, and
  mixed; 3 to 12 constraints; all subsets J enumerated): every deletion lowers the
  codimension by exactly the projection codimension; no surviving J violates the
  threshold; restricted ranks ≥ N·|J| − 2·codimension; all joint configurations of the
  survivors are reached with every constraint satisfied. (At this size some runs
  delete all blocks, because the scaled-down probe budget is not respected; the
  invariants still hold.)

## 2. (C2) Uniformity

- One verifier takes n, the tag, the selector code and all sizes in binary, rebuilds
  the template, checks the transcript with cutoff 2^(n²) and exposes y and S. Its input
  length does not depend on a or B, so the lookup exponent e is fixed first. ✓
- "z ∈ H_α(S)" is one exponential-time problem on (lookup description, n, sizes, α, z): loop
  over at most 2^(n²) slots, rebuild each tape with the lookup, compute its m symbols
  modulo E, compare. Input length n^e + O(n³); under containment, circuits of size
  n^(B₀) with B₀ depending on e only. ✓
- B ≥ B₀ is chosen next (p = n^B bits per block, universal circuit O(p³)), then Q = L/p¹⁰, then
  a. Nothing chosen later feeds back. Same pattern as 169, 173, 180, 181. ✓
- The block's program reads only z = H_α(x) (at most 2n³ bits) and i; the R-bit tape is
  read once, by the shared front end. ✓

## 3. C, light checks

- **List bound** (proved). There is a nonzero multilinear P in m variables vanishing on
  all H_α(S), α ∈ A (2^m unknowns, at most Q·2^(n²) < 2^m conditions). If x is missed by every
  test, P(f₀(α), …, f_(m−1)(α)) vanishes at more than m·R points and has degree ≤ m(R − 1), so it
  is zero; modulo E it is a nonzero polynomial of degree ≤ 2^m − 1 in f₀. Fewer than
  2^m ≤ 2^k tapes are missed. ✓ (Script D2: GF(16), R = 3, m = 2, 7 seeds, all 4,096
  polynomials f, 300 choices of P: at most 3 = 2^m − 1 missed, attained.)
- Front-end cost Q·poly(n, log Q) as in 180 with m = 2n² stages (light).
- Marked blocks, the OR and probed gate values on tapes of S are unchanged because
  every programmed block outputs 0 on S (proved).

## 4. D, the alternating sum

- **(D1)** 1_E is an average of signed phases of polynomials of degree < r, which vanish
  after r differences. A character on j blocks is a sum of ≥ 3N·j/(8r) disjoint
  r-products; the r-fold derivative of one product is the determinant of a random
  r × r binary matrix, independently per product; its expected sign is 1 − 2·Pr[invertible]
  ∈ [0, 1/2) (script H4: probabilities 0.5, 0.375, 0.328, … → 0.289). The Gowers–Cauchy–Schwarz
  inequality gives |bias|^(2^r) ≤ 2^(−number of products). ✓
- **(D2)** The indicator of "E and all configurations zero" is a polynomial of degree
  ≤ σ + r·p·M over F₂ that equals 1 at zero, so it has density ≥ 2^(−σ−rpM). ✓
- **(D3)** Σ_(|T|<s) Σ_(Z⊇T) (−1)^(|Z|−|T|)·F(Z) = Σ_Z F(Z)·κ(Z) with κ(Z) = [Z = ∅] for |Z| < s. If F vanishes for |Z| ≥ s the
  sum is F(∅). ✓
- **(D4)** Expanding the exact-configuration indicators, the sum over Z ⊇ T of the signs
  factorises: a block outside T contributes 1 − (−1)^(χ_b·π_b), which is 0 unless the character
  is nonzero there. Surviving characters live on ≥ M − |T| blocks. With the normalisation
  2^(−pM) and at most 2^(pM) characters, |inner sum| ≤ 2^(M−|T|)·2^(−cN(M−|T|)). ✓ (Counting more
  carefully the factor 2^(M−|T|) is not needed.)
- **(D5)** Σ_T 2^(M−|T|) = 3^M, so 2^(−σ−rpM) ≤ 3^M·2^(−cN(M−s+1)). With s = ⌈M/2⌉ and σ ≤ c·N·M/4 this would need
  r·p + log₂ 3 ≥ c·N/4, false for large n. Hence some configuration programs at least M/2
  blocks, the rest disabled, and agrees with every probe answer; M/2 > m·R, so the list
  bound applies. The probe count: σ ≤ (r − 1)·(number of probes), so Ω_r(N·Q) = Ω_r(L). ✓
- Script `hialt.py` (3 blocks of 6 bits, all 2¹⁸ assignments, r = 2 with affine probes and
  r = 3 with quadratic probes, 12 random probe sets each, σ up to 8): H1 the bias bound
  for all 7 characters; H2 the lower bound on F(∅); H3 the general alternating-sum
  identity for every s and the bound on every inner sum.
- Adaptivity is handled by defining E along the transcript at zero: any x in E gives
  the same answers and therefore the same later probes. ✓

## 5. Scope (mine)

- D subsumes C1 (parity probes are degree 1, r = 2) with a worse constant, and avoids
  the deletion procedure. C's deletion argument remains of interest because its
  constant 1/128 does not depend on r.
- Both bounds are about access models (parities or bounded-degree polynomials of the
  description, plus few internal gate values). As the posts say, nothing is claimed
  against an algorithm that reads the whole description.

## Scripts

`direct.py`: D1 block deletion, D2 list-bound root count. `hialt.py`: H1–H4.
`lemma_core.py`: field arithmetic (from project 174).
