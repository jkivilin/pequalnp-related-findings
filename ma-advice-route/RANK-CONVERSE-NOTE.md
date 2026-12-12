# A partial converse for the rank test (working note)

Written 2026-12-12 22:40. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here at toy size (`converse.py`,
under fate); "mine" marks my own remarks; section 5 is exploratory and partly
**heuristic**. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) the construction; the coset degree r − 3n + 2n = r − n | **correct** (proved; exact) |
| (2) soundness | **correct** (proved) |
| (3) **completeness averaging** | **correct** (proved; exact on 600 sets) |
| (4) time 2^(O(n)) | **correct** |
| (5) the gap between deficit n and ω(n·log n) | open; this family seems capped near (a/2)·n for span 2^(an) (mine, heuristic) |
| Part 2: **the endpoint correction** | **they are right, my 207(c) was wrong at the endpoint**: g − 1 must be ⌊(r − d)/t⌋; exact on 8 toy cases. Corrected text in section 6 |

## 1. Construction

- The indicator of a coset of a coordinate subspace of dimension 3n fixes r − 3n
  coordinates: degree r − 3n. A polynomial of degree ≤ 2n in the other 3n coordinates
  multiplies it on disjoint variables: degree ≤ r − n. ✓ (Script Q1, 200 cases.)
- The queried functions span dimension ≤ |S|·2^(3n) = 2^(O(n)) and have deficit n; project 209's
  obstruction needs deficit above about a·2^(a−1)·n·d, so there is no conflict. ✓

## 2. Soundness

The rank on a coset is at most the number of points of D in it. Summing over the
entries x of S: Σ_x |D ∩ (a + x + U)| = Σ_(u∈U) |(S + a + u) ∩ D|. A translate of a flat is a flat, so the template
bound 15/32 holds for every translate of S: the sum is ≤ (15/32)·|S|·|U| for every a. ✓

## 3. Completeness

- Averaging over a, the expected number of hits is density × |S|·|U| ≥ (2/3)·|S|·|U|; fix an a that
  reaches it. ✓
- Let I be an information set for the polynomials of degree ≤ 2n on the coset
  (|I| = Δ = Σ_(j≤2n) C(3n, j)). Translation preserves degree, so every I + v is an information set.
  Points inside one information set give independent evaluations, so for the
  hit set E of a coset, rank(E) ≥ |E ∩ (I + v)| for every v, and the average over v of the right
  side is |E|·Δ/2^(3n). Hence rank(E) ≥ |E|·Δ/2^(3n). ✓ This holds for any degree and any E.
- Δ/2^(3n) = Pr[Bin(3n, 1/2) ≤ 2n] ≥ 1 − 3/n by Chebyshev (in fact 1 − e^(−n/6)). So the rank sum is
  ≥ (2/3)(1 − o(1))·|S|·|U| > (15/32)·|S|·|U|. ✓ Script Q3: already at n = 2 the exact value is 0.59 > 0.47.
- Script Q2: rank(E) ≥ |E|·Δ/2^m on 600 sets (random, unions of flats, Hamming balls;
  m = 5..7, several degrees); the smallest ratio found is 1.08.

## 4. Time

|S| = poly(n) cosets, 2^(3n) monomials each; the shift is guessed. 2^(O(n)). ✓

## 5. The gap (mine; exploratory)

- **Proved:** the same construction with U of dimension m and degree ≤ m − h′ has
  deficit h′, and completeness holds as it stands for every h′. Soundness via
  "rank ≤ hits" needs Δ/2^m above (15/32)/(2/3) = 0.70, i.e. h′ ≤ m/2 − O(√m). With span 2^(an)
  this gives deficit about (a/2)·n: any constant multiple of n, not more.
- **Heuristic:** beyond h′ = m/2 one would need a rank bound for unions of flats in
  place of the hit count. A flat of codimension d in the coset has rank
  about (h′/m)^d·Δ, not 2^(−d)·Δ, and k generic flats meet every coset, so k·(h′/m)^d < 1/2 forces
  h′ ≤ m·(1/2 + O(1/d)). So coset rank sums seem capped near m/2 as well. I did not prove
  that the ranks of the k flats add up.
- So the range between deficit Θ(n) and about a·2^(a−1)·n·log n is open, and closing
  it needs either other function families or a sharper obstruction than
  s·q^k < 1 (which pays 2^a for k = n flats). No result here.

## 6. Part 2: the endpoint correction

**They are right.** My 207(c) used whole fibres of g − 1 values of a, through forms
Tr(λ_i·P(a)·u) with deg P = g − 1. That needs d independent forms on the last block, which
exist only if at least d bits of the last block survive the truncation to r
bits. Their argument is simpler and covers all cases: e whole fibres span at
most e·t dimensions, so they lie in a subspace of codimension d as soon as
e·t ≤ r − d. So the right count is e = ⌊(r − d)/t⌋, which equals g − 1 when at least d bits of the
last block survive and g − 2 otherwise.
- Script Q4 (F₁₆, exhaustive over sets of fibres): the largest number of whole
  fibres in a subspace of codimension d is exactly ⌊(r − d)/t⌋ in all 8 cases, and is
  g − 2 in the three cases where fewer than d bits survive.

**Constants.** Both versions are correct for their own threshold.
- The post's verifier accepts on strictly more than half. It is sound only if
  k flats never hold more than half of S: L ≥ 2k·⌊(r − d)/t⌋ and M ≥ 2k·(t − d + 1), weak inequalities. ✓
- My 1.5 was for the general translate model, where the threshold θ may be as
  large as 2/3: L ≥ 1.5k·⌊(r − d)/t⌋ and M ≥ 1.5k·(t − d + 1) (weak if acceptance is strict, strict if
  acceptance is "at least θ").

**What our note should say** (replacing 207(c)):

> (c) The post's family S = {the r-bit prefix of (u, au, …, a^(g−1)u) : u ∈ T, a ∈ A}, |T| = M, |A| = L, needs Ω(r·k²) points.
> Put e = ⌊(r − d)/t⌋ (this is g − 1 if at least d bits of the last block survive
> truncation, else g − 2). Any e whole fibres span at most e·t ≤ r − d dimensions, so
> one flat of codimension d contains them; k flats contain k·e fibres. Forms
> on the first block alone give flats F′ × (everything), and a flat F′ of
> codimension d in F_Q contains any t − d + 1 points of T. With the post's rule
> (accept on more than half) soundness therefore requires L ≥ 2k·e and
> M ≥ 2k·(t − d + 1), so L·M ≥ 4·k²·⌊(r − d)/t⌋·(t − d + 1) ≈ 4·r·k²·(1 − d/t). For a translate test with any threshold θ ≤ 2/3 the
> constants 2 become 1.5 and the product 2.25·k²·⌊(r − d)/t⌋·(t − d + 1). An earlier version of this note
> had g − 1 in place of ⌊(r − d)/t⌋, which is wrong when fewer than d bits of the last
> block survive; pjscruggs pointed this out (20349291). The Ω(r·k²) conclusion
> is unchanged.

I appended a dated correction with this content to my own
`side-project207_workdir/DONE.md`.

## Script

`converse.py`: Q1 degree; Q2 rank on hits; Q3 binomial numbers; Q4 fibres under
truncation.
