# Counting legal comparison vectors suffices (working note)

Written 2026-12-12 22:00. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here (`compare.py`, under fate);
**simulated** = Monte Carlo; **light** = read through, found consistent; "mine" marks my
own remarks, and section 6 is exploratory and **unproved**. **Conditional** on
NEXP ⊆ P/poly, through the stream model, affine fingerprint and tape check of
project 185 and Williams' Theorem 3.1, reused as checked there. The post proves an
upper bound on a count for one decoder; it states that the matching lower bound
is missing, so no contradiction is claimed.

## Verdicts

| item | verdict |
|---|---|
| (1) legal splices, up-sets, the count ≤ (2J + 1)^w | **correct** (proved; exact on 400 systems) |
| (2) the antichain step: row weight ≤ 2, nonzero columns, rank ≥ 8u | **correct** (proved; exact) |
| (3) existence of H; **the union bound recomputed** | **correct**: exponent ≤ −6·J·log₂(2J + 1) |
| (4) the decoder z = π(ab): affine sections | **correct** (proved; exact on every affine hyperplane over GF(2⁵) and GF(2⁶) and 8,000 sampled subspaces of codimension 2) |
| (5) **the quantifier order around H and the easy witness** | **correct**, given that the tag requirement quantifies over all gate lists (it does, in the stream-model post); see section 5 |
| (6) does a shared cut record force high width? | **open**; observations only (mine, unproved) |

## 1. Legal splices

- A read by path 0 of a differing position of region R in segment S is consistent
  unless S runs path 0 and R holds path 1's contents: region bit ≤ segment bit. For
  path 1 the reverse. So the constraints are implications between single bits,
  and the legal assignments are the upward-closed sets of the implication
  preorder. ✓
- c_j is the XOR of the two region bits of pair j when the original syndromes differ
  (mixed sources have different syndromes; equal sources are blank), else 0. ✓
- After contracting strongly connected components, c is linear in the component
  bits, at most 2J components have a nonzero column, and distinct c are at most
  the up-sets of the induced order on those. An up-set is determined by its
  minimal elements, an antichain of size ≤ w among ≤ 2J elements: at most (2J + 1)^w. ✓

## 2. Antichain

- More than (2J + 1)^(16u) vectors forces width > 16u. Take an antichain of 16u influential
  components; strict successors 1, everything else outside it 0. No antichain
  element is a successor of another, so every assignment of the antichain bits
  is upward closed. ✓
- A row of A holds the two components of pair j (they cancel if equal): weight ≤ 2. A
  column stays nonzero: an influential component separates some differing pair,
  whose other region lies in a different component. A row basis must cover
  every nonzero column, with ≤ 2 per row: rank ≥ 8u. ✓
- Script V2: 400 random implication systems, exhaustive: the count bound, the
  legality of every antichain assignment, and the three properties of A. The
  ratio columns/rank reaches 2, so "rank ≥ half" is tight.

## 3. Existence of H

- Only the image of A matters (dimension ρ ≥ 8u), on which a random H is a uniform
  linear map to F₂^(2m). Codimension ≥ u means u independent functionals annihilate the
  image: at most 2^(2mu) choices, each with probability 2^(−ρu) ≤ 2^(−8u²). Failure ≤ 2^(2mu − 8u²). ✓ (The affine
  constant does not affect the dimension.)
- Number of A: two slots per row among 16u columns or none, (16u + 1)^(2J) ≤ (2J + 1)^(2J) when 16u ≤ 2J; if
  16u > 2J there is no such antichain. ✓
- Union bound: 2J·log₂(2J + 1) + 2mu − 8u² ≤ 2J·log₂(2J + 1) − 2u² ≤ −6J·log₂(2J + 1), using m = M + 2u ≤ 3u and u² ≥ 4J·log₂(2J + 1). ✓ Script V3:
  with J = 64M² the exponent is about −14·J·log₂(2J + 1) (m is close to 2u, not 3u). Toy Monte Carlo
  (u = 2, m = 5): 1 failure in 20,000 against the bound 2⁻¹².
- The threshold (2J + 1)^(16u) is 2^(O(M·log^(3/2) M)), with a constant near 1,000 at these sizes.

## 4. The decoder

- An affine subspace S of codimension t has an affine set of attainable b of
  dimension ≥ m − t, and every fibre {a : (a, b) ∈ S} is a coset of the same V = {a : (a, 0) ∈ dir S}, of
  codimension ≤ t. ✓ The direction is common because S is affine.
- For fixed b, a ↦ π(ab) is affine on the fibre with linear part v ↦ π(bv); it is onto unless a
  nonzero character ℓ vanishes on π(bV). ℓ∘π is x ↦ Tr(γx) with γ ≠ 0, so b ↦ (x ↦ Tr(γbx)) is linear
  and injective, hence a bijection onto the functionals; those vanishing on V
  number ≤ 2^t. So ≤ (2^M − 1)·2^t bad b, fewer than 2^(m−t) because t < u gives M + 2t < M + 2u = m. ✓
- A good b gives an affine right inverse on its fibre; composing with an affine
  right inverse of the map onto S makes every antichain bit, hence every source
  bit, affine in z. ✓
- Script V1 (exact): GF(2⁵): all 2,046 affine hyperplanes with M = 1..3, and 4,000
  random subspaces of codimension 2 with M = 1; GF(2⁶): all 8,190 hyperplanes with
  M = 1..4, and 4,000 of codimension 2 with M ≤ 2; projections onto the low bits
  and random surjections. Attainable b ≥ 2^(m−t), bad b ≤ (2^M − 1)·2^t and a good b exists in
  every case. (With M + 2t = m + 1 random subspaces still have a good b; the
  counting argument, not the conclusion, is what stops there.)

## 5. Quantifier order

Fixed: program, n, a tag satisfying the requirement. As defined in the
stream-model post, that requirement forbids a bad printout on **any** gate list
and asks for a successful branch on **every** zero description. It does not
mention a template, so it holds for the template of every H at once.

1. Good H exist (section 3); no construction is needed.
2. Claim: for a good H*, no pair of successful zero-answer blank paths with
   matching records on the template of H* has more than (2J + 1)^(16u) legal vectors.
3. Suppose one did. Sections 1, 2 and 4 give an antichain, an A and an affine
   section. So the fixed verifier (input: n, program, tag, binary sizes; H is
   in the witness, not in the input) accepts a witness consisting of H*, the two
   runs on that template, the records and the affine formulas.
4. Easy witness: some accepted witness has a small lookup circuit. Its H′ may
   differ from H* and need not be good.
5. That does not matter: the verifier has checked, for the witness's own H′,
   the runs on the template of H′, every implication and the identity π(a(z)·b(z)) = z for all z
   (as polynomial identities of degree ≤ 2). These are exactly what the
   programming argument uses. Goodness of H was needed only in step 3, to
   show that some witness exists.
6. The programmed description on the template of H′ contradicts the tag
   requirement, which applies to that template by universality.

So the order is: tag (universal over gate lists) → H* exists → [pair on H*] →
witness accepted → easy witness with H′ → contradiction on H′. ✓ Two remarks
(mine):
- The supposition "every H admits a pair" is more than is used: the argument
  shows the claim for every good H. For the intended route one must force the
  count on some good H, or on all H.
- The step would fail if tag goodness were defined relative to one fixed
  template; it is not. The hardwired H′ costs 2m·J = poly(M) gates, fixed before a.

## 6. Does a shared cut record force high width? (mine; exploratory, unproved)

- The target is modest: width 16u ≈ 16·M·√(log M)-scale, about √(J·log J), against the .87J independent
  switches obtained with a predictor in project 204.
- Width ≥ (number of influential components)/(length of the longest chain), by
  Mirsky's theorem. So it would suffice to show that few regions merge and that
  chains, which must alternate path-0 reads and path-1 reads of differing
  positions, stay short.
- Generic differences are hopeless: two blanks differing on about r positions
  per region give far more read constraints than there are segments, and one
  expects a single component. Sparse differences exist in principle (flip the
  same position on both sides of a pair: the syndromes change equally), and a
  pigeonhole inside a subspace of such changes finds two members of a record
  class differing only there. But the subspace needs dimension above the
  record length, so about K·(s + n²)/J changed positions per pair, and then a segment
  meets on average d·(s + n²) of the reads of changed positions: not sparse. Heuristic
  only.
- I found no argument that forces the width, and no counterexample at the
  level of actual programs.

## Script

`compare.py`: V1 affine sections; V2 up-sets and antichains; V3 union bound.
