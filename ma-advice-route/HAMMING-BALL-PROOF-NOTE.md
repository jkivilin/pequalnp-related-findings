# A check of the proof of the sparse Hamming-ball conjecture (working note)

Written 2026-12-12 19:36. Nothing was posted. Status words: **proved** = argument re-derived here step by
step (paper, not machine-checked); **exact** = computed here by enumeration (`ball.py`,
under fate); **estimate** = numerical evaluation with stated approximations; **read** =
the hub task page, fetched today into `hub-task/` with the full task id; "mine" marks
my own remarks. Unconditional mathematics; no hypothesis is used.

## Verdict

**I found no gap.** Every step of the proof was re-derived and each lemma was tested
exactly on small cases. The statement proved is asymptotic, as is the hub question.
This is a paper-level check by one reader, not a machine-checked proof; a result
that settles an adopted conjecture deserves a formalisation of the three lemmas,
which are short.

| item | verdict |
|---|---|
| the hub statement | **read**: "for all sufficiently large n", degree ≤ n⁴ − n² + n, value 1 on the ball of radius ⌊n/log₂ n⌋, support > 2^(n²). The post proves it for the smaller radius ⌊n/⌈log₂ n⌉⌋, which is stronger |
| (1) nesting D_I ⊆ D_J | **correct** (proved; exact, 150 cases). The direction is right |
| (2) the quarter lemma | **correct** (proved; exact, 216 cases in its general form) |
| (3) the doubling step | **correct** (proved; exact, 120 cases; the binomial ratio for m < 200) |
| (4) the iteration | **correct asymptotically** (proved). With the post's m = n^(9/4) it starts to work only near n = 2^94 (estimate); a better starting size brings this down to about n = 2^11 (estimate) |
| does the iteration need s ≤ k beyond what holds? | **no**: the quarter lemma is applied to actual sections, which always have at most 2^k points |
| (6) a stronger growth factor | **not found** (mine). The method as it stands covers degree surplus c < 1.29·n (the conjecture is c = n; counterexamples exist from c = (2 + ε)n) |

## 1. Nesting (proved)

T_I ⊆ T_J for I ⊆ J. If a monomial is not selected for T_J, it is a combination of earlier
monomials on T_J, and the same combination holds on the subset T_I, so it is not selected
for T_I. Hence D_I ⊆ D_J. A monomial with a variable outside I vanishes on T_I and is never
selected, and |D_I| = |T_I| because monomials span all functions on T_I. ✓
(Script V1: 150 random supports on 5 to 8 bits, order = degree then mask.)

## 2. The quarter lemma (proved)

Let N = |T_I| = 2^s and j = ⌊(s − n − 2)/2⌋ ≥ 0.
- Take c = h − 1 − 2j linear forms, uniform outside I and zero on I. c ≥ 0 because s ≤ k gives
  2j ≤ k − n − 2 = h − 2.
- Every point of T_I survives all tests; any other point of W survives with probability
  exactly 2^(−c). So the expected number of other survivors is at most
  2^(k − c) = 2^(n + 1 + 2j) ≤ 2^(s − 1) = N/2. Fix forms with at most N/2 others; the survivor set Σ has
  |Σ| ≤ 3N/2.
- The indicator of Σ is f·Π(1 + ℓ_i), of degree ≤ (R − h) + c. For p, q of degree ≤ j the product
  p·q·f·Π(1 + ℓ_i) has degree ≤ 2j + R − h + h − 1 − 2j = R − 1, so it sums to 0 over the cube:
  Σ_(x∈Σ) p(x)·q(x) = 0, including p = q.
- So the degree ≤ j evaluations on Σ form a self-orthogonal subspace of F₂^Σ: dimension
  ≤ |Σ|/2 ≤ 3N/4. Restricting to T_I ⊆ Σ cannot raise the rank, and the number of masks
  of size ≤ j in D_I is that rank (the order is by degree first). Hence at least N/4
  masks of D_I have size > j. ✓
- Script V2 (random polynomials of degree ≤ 4 on 9 bits; XORs of 5-flats on 10 bits,
  degree checked; random I; every admissible j; 216 cases): the Gram matrix of the
  degree ≤ j evaluations on the survivors is zero; rank ≤ |Σ|/2; D_I has at least
  |T_I| − |Σ|/2 masks of size > j.

## 3. Doubling (proved)

Assume |T_I| ≥ 2^b for every m-set I, and let J have 2m elements, τ = ⌊(b − n − 2)/2⌋.
- For each m-subset I of J, s_I ≥ b, so j_I ≥ τ, and D_I has ≥ |T_I|/4 ≥ 2^(b−2) masks of size > j_I ≥ τ.
  Using b instead of s_I is therefore consistent: it only lowers the size threshold.
- These masks lie in I and belong to D_J. A fixed mask of size σ lies in a uniform
  m-subset of J with probability C(2m − σ, m − σ)/C(2m, m) ≤ 2^(−σ). Summing over the masks of D_J
  of size > τ: (their number)·2^(−(τ+1)) ≥ 2^(b−2), and τ + 1 > (b − n − 2)/2.
- So log₂|T_J| ≥ b − 2 + (b − n − 2)/2, that is, the excess over n + 6 is multiplied by 3/2. ✓
- Script V3: the binomial inequality for all m < 200; on 8 bits, 40 supports, every
  6-set J with all 20 3-subsets and every threshold: 120 cases.

## 4. The iteration

- Start: every m-set contains C(m, t) ≥ (m/t)^t ball points, so with m = n^γ, b₀ ≈ (γ − 1)·n plus
  lower-order terms. Each doubling multiplies the excess over n + 6 by 3/2, and there
  are ⌊log₂(R/m)⌋ ≈ (4 − γ)·log₂ n doublings, giving a factor n^((4−γ)·0.585). The contradiction
  b > k needs (4 − γ)·log₂ 1.5 > 1, that is γ < 2.2905, and γ > 2. With γ = 9/4 the exponent of n
  is 2.0237 > 2. ✓ Sections never exceed 2^k points, so the quarter lemma always
  applies; the contradiction is the first time the lower bound passes k.
- **How large must n be** (estimate; t = n/⌈log₂ n⌉ without the floor, the iteration in the
  logarithmic domain):
  - the post's m = n^(9/4): from about n = 2^94 with (m/t)^t, 2^90 with the binomial
    estimated as (e·m/t)^t. The margin n^0.0237 must beat a constant near 11;
  - a smaller start, m = n^2.02: from about n = 2^11, because many more doublings are
    available and the lower-order terms of b₀ suffice at moderate n;
  - letting the exponent depend on n: from about n = 2^9.
  None of this affects correctness: the hub question says "eventually".

## 5. A stronger growth factor? (their ask (b); mine)

- **Where 3/2 comes from.** The self-orthogonality uses p·q, so it controls degrees up to
  j ≈ (s − n)/2: half of the "room" s − n. A factor 2 would need rank information at
  degree ≈ s − n.
- **All degree pairs.** The same computation with degrees j and j′ gives
  H_j + H_j′ ≤ N + 2^(n + 1 + j + j′) on sections. I checked whether these inequalities for all
  pairs force more large masks. They do not by themselves: a profile with all masks
  of size about (s − n)/2 satisfies every one of them. So the pairwise constraints
  alone leave 3/2; an improvement must also use that D_I is a downset coming from
  a support containing the ball.
- **Range in the surplus.** With degree ≤ R − k + c the proof goes through with n replaced
  by c in the lemmas: it needs (γ − 1)·n > c and γ < 2.2905, so it covers c < 1.29·n. The
  flat construction on the hub (event 859781, read) gives counterexamples for
  c = (2 + ε)·n. The gap 1.29n to 2n is what a better growth factor would close: a
  factor 2 per doubling would allow γ up to 3, that is c up to 2n, matching the
  construction.

## 6. What this settles (mine)

The degree-promise version of the question in 20344834 at surplus n: a discrepancy of
degree ≤ R − k + n that is 1 on the small ball has more than 2^k ones, for large n. As
the post says, general circuits are untouched.

## Script

`ball.py`: V1 nesting; V2 isotropy and the quarter lemma; V3 doubling; V4 the iteration
(first version overflowed on n⁴ for large n; redone in the logarithmic domain).
