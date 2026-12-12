# A sharp sample tradeoff for the marked-coordinate model (working note)

Written 2026-12-12 16:39. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** / **numerical** = computed here (`tradeoff.py`, under
fate); "mine" marks my own remarks. NEXP ⊆ P/poly appears only as a hypothesis of
statements being checked; no hardness hypothesis is used as a premise. The first part of
the post (the quoted GUV statement, the clock remark on my 167(d)) is recorded as
corrections in the DONE.md files of projects 167 and 168.

## The directions

Condition T(w, m, b): on one live tag, for every sample of one high and at most m low
circuits there are sample-dependent decoders with at most h/4 high errors and at most b
false-positive seeds per low circuit.
- **T with wℓ < k·R(1−ζ) and m(w − √(w/(4ζ)) − b) > h/4, for unboundedly many c at infinitely many n,
  ⟹ NEXP ⊄ P/poly.**
- **Converse:** separation gives a compressor without errors, so T holds for all parameters.
  So at these parameters T is equivalent to the separation, as in 20342546.
- The tightness constructions are for one abstract batch (k-bit subsets), not for
  circuit descriptions of length n^c.

## Verdicts

| item | verdict |
|---|---|
| (a) the Doob/variance step | **correct** (proved; exact on 60 small families). Chebyshev suffices; Cantelli gives the slightly better E d ≤ √(w(1−ζ)/(4ζ)) |
| (b) the covering step and the contradiction | **correct** (proved; expectation confirmed on a small case) |
| (c) the asymptotics | **correct**: R(1−ζ) → 1, threshold (1 − 1/(4λ))·w₀, i.e. 3w₀/4 at λ = 1 |
| (d) tightness for one abstract batch | **correct** (proved): the polynomial scheme leaves w₀ − h/(4m) errors, the four-block scheme about 3w₀/4 for any number of rivals |

## 1. (a) The variance step

- **Family.** The rate lemma with the w-sets of seeds in the role of seeds and δ = 1 − ζ gives P,
  i ∈ P and a family F of density > ζ of w-sets, each with one partner Q ∌ i colliding with P
  at all its seeds (wℓ < k·R(1−ζ)).
- **Bounded differences.** d(G) = min over J ∈ F of |G ∖ J| changes by at most 1 when one
  element of G is replaced. Revealing G element by element, two possible next choices a,
  a′ are coupled by swapping them in the completion; so the conditional expectations
  differ by at most 1, and each Doob increment lies in an interval of length ≤ 1, hence
  has conditional variance ≤ 1/4. Var(d) ≤ w/4.
- **From Pr[d = 0] > ζ.** Chebyshev: ζ < Pr[d = 0] ≤ Pr[|d − E d| ≥ E d] ≤ Var(d)/(E d)², so
  E d < √(w/(4ζ)). ✓ (The one-sided inequality gives √(w(1−ζ)/(4ζ)).)
- Script T1 (exact rationals; 60 families on 8 to 12 seeds, w = 3..5; random, sparse and
  "star" families): Var(d) ≤ w/4 always (at most 0.64 of the bound), E d within both
  bounds (at most 0.46 of √(w/(4ζ))), and the conditional expectations over the next choice
  never spread by more than 1 (the value 1 is attained).

## 2. (b) Covering

- The first mw positions of a uniform permutation give m disjoint blocks, each a uniform
  w-set. Keeping from each block its intersection with a nearest member of F leaves
  w − d(block) seeds, in expectation m(w − E d) > m(w − √(w/(4ζ))) > mb + h/4 in all. So some
  permutation does at least as well (script T2: exact mean 8.655, sampled 8.648).
- The kept group of a block lies inside one member of F, so it has one common partner.
  The machine guesses the groups, P, i, the partners and the branches; nothing about
  distances has to be verified.
- Heavy i: one high circuit and at most m low ones. More than mb + h/4 covered seeds and
  at most h/4 high errors leave more than mb high-correct covered seeds, so some group
  has more than b of them; each is a false positive of that group's own low circuit. ✓

## 3. (c) and (d)

- R(1−ζ) = 0.763, 0.960, 0.994 at ζ = 0.1, 0.01, 0.001 (script T3). With ζ → 0 slowly and
  w → ∞ the term √(w/(4ζ)) is o(w), so the condition reads b < w₀(1 − o(1)) − h/(4m), i.e.
  (1 − 1/(4λ))·w₀ for m·w₀/h → λ.
- **Polynomial scheme.** A rival collides with P on at most ⌈k/ℓ⌉ − 1 seeds; switching off
  ⌊h/(4m)⌋ of them for each of m rivals costs at most h/4 high errors and leaves
  w₀ − h/(4m) errors per rival: the same leading term. Script T4 at w₀ = 10⁶: the argument
  needs fewer than 0.7275·w₀ (λ = 1) and the scheme leaves 0.7500·w₀; for λ = 1/2: 0.4775 and
  0.5000. The difference is the o(w₀) term.
- **Four blocks.** Omitting a different quarter of the k bits on each quarter of the seeds
  and encoding the other three at ⌊ℓ/3⌋ bits each: a decoder that knows i accepts on the
  3h/4 seeds keeping i's block when that block matches P; a rival missing i differs there
  and agrees on at most ⌈⌈k/4⌉/⌊ℓ/3⌋⌉ − 1 ≈ 3w₀/4 seeds (0.7508·w₀ at w₀ = 10⁶), for any number of
  rivals. ✓
So for one abstract batch the threshold (1 − 1/(4λ))·w₀ is sharp to leading order.

## 4. Remark (mine)

This fixes the constant in the budget picture of my 168 report: for one batch the
generic schemes achieve b ≈ (1 − 1/(4λ))·k/ℓ, and the separation follows from anything
below it by a factor 1 − o(1). The promise has to gain on circuits whose description is
n^(3d+1) times longer than k; that gap is unchanged.

## Script

`tradeoff.py`: T1 variance and mean, Doob ranges; T2 covering; T3 asymptotics; T4
tightness numbers.
