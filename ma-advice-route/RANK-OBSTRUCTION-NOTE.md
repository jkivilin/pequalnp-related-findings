# An obstruction to adaptive rank tests near full degree (working note)

Written 2026-12-12 22:36. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here over all affine forms on
5 to 8 bits (`loss.py`, under fate); "mine" marks my own remarks. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) **the dimension-loss induction**, 2h·F(V) ≤ s(log₂ s + C_h), C_h < 2.42 | **correct** (proved; exact on 259 spaces) |
| subadditivity F(V) ≤ F(U) + F(W) and uniformity of the second form | **correct** (proved; exact on 1,098 cuts, pointwise in the second form) |
| (2) the averaging step and the 2^(−h/2) term | **correct** (proved; exact) |
| (3) the consequence: k flats preserving full rank when s·q^k < 1 | **correct** (proved) |
| parameters "s = 2^(O(n)), h = ω(n·log n)" | **correct**; for h = c·n·log n the constant c must grow like a·2^(a−1) when s = 2^(an) (mine) |
| conflict with the 207 verifier | **none**: point membership is a degree-r test, deficit 0 |

## 1. The induction

Statement P(h): for every r and every space V of functions of degree ≤ r − h on an
r-dimensional affine space, 2h·F(V) ≤ s(log₂ s + C_h), with C_h = Σ_(j=1..h) 2^(−j/2) and C_0 = 0. P(0) is 0 ≤ s·log₂ s.

Fix a first cut m, with zero side Z₀ and one side Z₁.
- U = {f ∈ V : f = 0 on Z₀}, read on Z₁, of dimension t; W = V restricted to Z₀, of dimension s − t.
- **Deficits.** For nonconstant m: f ∈ U is m·g with deg g ≤ r − h − 1 on the r − 1 coordinates of Z₁ (deficit
  h), and a restriction to Z₀ has degree ≤ r − h = (r − 1) − (h − 1) (deficit h − 1). For m = 0: U = 0, W = V. For m = 1:
  U = V, W = 0. So both have deficit ≥ h − 1. ✓
- **Subadditivity.** For a second form ℓ, restriction to Z₀ maps {f ∈ V : f = 0 on ℓ = 0} into
  {w ∈ W : w = 0 on Z₀ ∩ {ℓ = 0}}, with kernel inside {u ∈ U : u = 0 on Z₁ ∩ {ℓ = 0}}. So loss_V(ℓ) ≤ loss_U(ℓ|Z₁) + loss_W(ℓ|Z₀) for every ℓ. ✓
- **Uniformity.** Restricting affine forms to an affine hyperplane is a linear
  surjection, so a uniform ℓ (constants included) restricts to a uniform
  affine form of the side, constants included. For a constant cut one side is
  the whole space and the other carries the zero space. Hence F(V) ≤ F(U) + F(W). ✓ The two
  restrictions are dependent, which does not matter for expectations.
- P(h − 1) on U and W: 2(h − 1)·F(V) ≤ t·log₂ t + (s − t)·log₂(s − t) + s·C_(h−1) = s·log₂ s − s·H₂(t/s) + s·C_(h−1).
- Average over m. The key identity is E_m[t] = F(V): t is the loss of the first cut.
  So 2h·F(V) = 2(h − 1)·F(V) + 2·E t ≤ s·log₂ s + s·C_(h−1) + (2·E t − s·E H₂(t/s)), and it suffices that 2·E t − s·E H₂(t/s) ≤ s·2^(−h/2). ✓

## 2. The averaging step

- H₂(x) ≥ 2x − 4(x − 1/2)₊ on [0, 1] (chords of a concave function), so 2t − s·H₂(t/s) ≤ 4(t − s/2)₊. ✓
- **Packing.** Take disjoint sets of s points on each of which V is injective,
  until V is no longer injective on the complement of their union D. Then a
  nonzero f ∈ V vanishes off D, so M = |D| ≥ 2^h by minimum distance. ✓ (At least one
  such set exists.)
- A function of U vanishes on the part of each basis in Z₀ and is determined by
  the basis, so t ≤ the number of basis points in Z₁, for every basis; averaging,
  t/s ≤ Z, the fraction of D in Z₁. ✓
- For a uniform affine m, the bits m(x) are uniform and pairwise independent
  over distinct points: E Z = 1/2, Var Z = 1/(4M). Since E(Z − 1/2) = 0, E(Z − 1/2)₊ = E|Z − 1/2|/2 ≤ 1/(4√M) ≤ 2^(−h/2)/4. ✓
- So 4·s·E(t/s − 1/2)₊ ≤ s·2^(−h/2): exactly the new term, and C_h = C_(h−1) + 2^(−h/2). The limit is 1/(√2 − 1) = 2.414 < 3. ✓
- Script L1–L3: 259 spaces (random polynomials of degree ≤ r − h, indicators of
  h-flats, all polynomials of degree ≤ r − h, mixtures; r = 5..8, s up to 29 and
  more): the bound holds with largest ratio 0.41; 2·E t ≤ s·E H₂(t/s) + s·2^(−h/2) always; E(t/s − 1/2)₊ reaches half its
  bound. L2: on 1,098 (space, first cut) pairs the subadditivity holds for
  every second form.

## 3. The consequence

- **Nonconstant cuts.** The two constants lose 0 and s, mean s/2. For a
  nonconstant ℓ the kernels for ℓ and ℓ + 1 intersect trivially, so their losses
  sum to ≤ s: mean ≤ s/2 over nonconstant cuts. F(V) is a weighted mean of the two
  groups, so the nonconstant mean is ≤ F(V), and some hyperplane loses ≤ s(log₂ s + 3)/(2h). ✓ (L4.)
- **A flat.** After i cuts the image has deficit ≥ h − i and dimension ≤ s; d cuts
  lose at most Σ_(i<d) s(log₂ s + 3)/(2(h − i)) ≤ q·s with q = d(log₂ s + 3)/(2(h − d + 1)). ✓
- **k flats.** Apply the same to the subspace of V vanishing on the flats
  chosen so far (same deficit, smaller dimension, so no larger q). After k
  flats its dimension is ≤ s·q^k < 1: restriction to the union is injective on V. ✓
- **Parameters.** d = ⌈log₂ 4n⌉, s = 2^(an): q ≈ a·n·d/(2h), and s·q^k < 1 needs q < 2^(−a), i.e. h > a·2^(a−1)·n·d. So h = ω(n·log n)
  suffices for every fixed a, as stated; at h = c·n·log₂ n the constant must exceed about
  a·2^(a−1) (for a = 4, c = 16 is not enough: q = 0.14 > 1/16). (mine)
- **What is excluded.** A nondeterministic path that only asks which linear
  combinations of listed functions vanish on the rejection set, all of degree
  ≤ r − h, spanning dimension s in total. On the full cube (a NO instance) and on
  the union of k flats found above (a YES instance, density ≤ 1/4) every answer
  is the same, because restriction is injective on V. The path is fixed on the
  full cube, so adaptivity does not help. ✓
- **No conflict with project 207.** That verifier tests membership of points,
  i.e. functions of degree r (deficit 0), where the bound is vacuous.

## Script

`loss.py`: L1 the bound; L2 subadditivity; L3 the averaging step; L4 nonconstant
cuts; parameter lines.
