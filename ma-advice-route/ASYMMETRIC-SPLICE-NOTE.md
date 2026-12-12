# A splice with no predictor on y (working note)

Written 2026-12-12 21:48. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = exhaustive at toy size; **simulated** = Monte
Carlo (`asym.py`, under fate); **light** = read through, found consistent; "mine" marks
my own remarks, and section 6 is exploratory and **unproved**. The switching step is
the one checked in project 201 A and is reused as stated there. Unconditional (a
restricted branching-program statement; the list predictor on x is an assumption
of the model).

## Verdicts

| item | verdict |
|---|---|
| (1) **the asymmetric splice** | **correct** (proved; exact on 1,694,246 toy cases) |
| (2) the reduction | **correct** (proved; constants recomputed) |
| (3) the y sampling, with member-dependent forbidden sets | **correct** (proved; simulated) |
| (4) the lift and the count | **correct**: 3/8 + .34 + log₂(1/.85) = 0.9495 < 1 |
| (5) the variable-prefix consequence; the example k = 2, L = 64 | **light**: consistent; the example needs bias δ < 1.03·10⁻⁶ |
| (6) selecting the x basis without a predictor | **no replacement found**; one obstruction example and one predictor-free variant under a different hypothesis (mine, unproved) |

## 1. The splice

Let π₁ accept (x, y) and π₂ accept (X, Y), both cut into the same L intervals, and let P be a
set of intervals. The hybrid follows π₁ on the intervals of P and π₂ on the others.
- It is a path of the program iff the two paths are at the same node wherever the
  source changes, which is at entry and exit nodes of intervals of P (start and
  sink are common). Nodes inside P or inside the complement need not match. ✓
- On P it makes π₁'s tests. Those on x hold (the input has x). Those on y hold for Y
  iff no y position with y ≠ Y is read by π₁ inside P.
- Outside P it makes π₂'s tests. Those on y hold. Those on x hold for x iff no x
  position with x ≠ X is read by π₂ outside P.
- Nothing is required of π₁ outside P or of π₂ inside P, so the two other conditions
  of the symmetric version are indeed unnecessary. With different syndromes,
  Hx ≠ HY, and (x, Y) is falsely accepted. ✓
- Script A1: 40 random layered nondeterministic programs on 3 + 3 bits, all
  pairs of sampled accepting paths with inputs, all P: 1,694,246 cases meeting
  the border and the two conditions; the hybrid is a valid consistent path in
  every one. In 372,854 of them a dropped condition fails, so the asymmetric form
  is strictly more general.

## 2. The reduction

- Switching on the x outputs only, with constant outputs at y indices: the lemma
  is per index and does not care that some indices have trivial outputs. ✓
  Conditioning costs 2^(r+a+h) ≤ 2^(1.375r) as before, since a + h ≤ 3r/8.
- Mask: an interval touching ≤ N/(16k) y positions keeps ≤ W/(15k) of them; errors ≤ .011W. ✓
- Discards: .003W nonlocal; .011W/.04 = .275W with marginal error > .04; O(r) with a rare bit.
  At least .722W ≥ .70W remain. ✓
- Each retained index has two lists (one per own bit), union of ≤ 2k intervals. The
  number of possible unions is Q = Σ_(j ≤ min(2k,L)) C(L, j), so one union P occurs on ≥ .70/Q − o(1) > δ + const of
  the x mask. A set of columns of proportion β spans codimension c with β ≤ 2^(−c) + δ + o(1),
  so c = O(1). ✓ (For k = 2, L = 64: Q = 679,121 and c is about 20.)
- Basis of r − O(1) such positions; expected errors ≤ .04r; by Markov a fifth of the
  class has ≤ .05r. ✓

## 3. The y sampling

- For one fixed member, a draw fails if the position is read inside P on that
  member's path (≤ 2k·W/(15k) = 2W/15 positions) or its column lies in the span of the earlier
  draws (codimension ≥ 11, mass ≤ 2^(−10) + δ + o(1) by annihilator characters). So each draw
  succeeds with probability ≥ .8617 > .85 whatever the earlier draws were, and all
  r − 10 succeed with probability ≥ .85^(r−10). ✓
- The forbidden set may depend on the member arbitrarily: the bound is proved
  member by member, and only then is the expectation over members taken to fix
  one sample that keeps ≥ .85^(r−10) of the fifth. Linear independence is a property of
  the sample alone, so the y span is common to all kept members. ✓
- Script A2 (r = 24, 6,000 random columns, a fresh forbidden set of 2/15 per
  member): all 14 draws succeed with frequency 0.1345, against (13/15)^14 = 0.1349 and
  the claimed bound .85^14 = 0.1028.

## 4. Lift and count

- The x basis span and the y sample span meet in dimension r − O(1); lifting gives
  blank-preserving changes with injective syndrome. ✓
- Record: error positions on the basis and the bits there, (H₂(.05) + .05)r = .3364r < .34r; and the
  entry and exit nodes of the ≤ 2k intervals of P, 4k⌈log₂(B + 2)⌉ bits. ✓
- Some coset holds ≥ 2^(r − O(1) − a − h)·.85^r kept members; with a + h + 4k⌈log₂(B + 2)⌉ ≤ 3r/8 two share the records
  because .375 + .34 + .2345 = .9495 < 1. ✓
- For such a pair: changed x positions are on the basis and error-free for both,
  so on either path they are read only in listed intervals, inside P; changed y
  positions are sampled ones, read by either path only outside P. Both
  conditions of section 1 hold (in fact for either order of the pair). ✓

## 5. Example and consequence (light)

k = 2, L = 64 for a read-twice path: cut after every N/32 y tests; each x bit lies in
≤ 2 intervals. Consistent. It needs δ < .70/679,121, hence the remark about enlarging the
code's constant. The variable-prefix bound follows as in the earlier post.

## 6. Selecting the x basis without a predictor (mine; exploratory, unproved)

- **Why x is harder than y.** For y a sampled position must avoid P: a rare failure.
  For x a position must be read only inside P: for a small P that is a rare
  success. Sampling x columns with per-draw success q is affordable only if
  log₂(1/.85) + log₂(1/q) + cost/r < 1, so q > 0.59 even at zero cost. The predictor is what lets the proof
  choose, instead of sample, a basis inside a set of proportion only .70/Q.
- **A predictor-free variant under a different hypothesis.** If each selected path
  has a set P of ≤ 2k intervals (P may vary; recording it costs O(1) bits) such that at
  least 86% of the x positions are read only inside P, then x can be sampled the
  same way as y: no circuit, no restriction, no error record. Expected outcome
  a + 4k⌈log₂(B + 2)⌉ > c·r with c near 1 − 2·log₂(1/.85) = 0.53. I did not write out the proof. The
  hypothesis says x-reads and y-reads are separated into few intervals, which
  is close to a bounded-alternation condition, so this is probably of limited
  interest.
- **An obstruction to a per-P density argument.** Suppose the set X_P(m) of x
  positions read only inside P is {i : x_i = 1} (zeros are re-read elsewhere). Then a pair
  can be spliced through P only if one x dominates the other bitwise, and an
  antichain (for instance one weight class) has density about W^(−1/2) but contains no
  such pair. So no argument can work that uses only "X_P(m) is large for every
  member"; it must use the freedom in P or more structure of the program. (In
  this example the lists depend on the own bit only, so the predictor theorem
  applies and simply pigeonholes a different P.)
- **Member-dependent bases in a common sample** cost too much: with a sample of
  about Q·r positions, recording which ones are usable for a member takes about
  r·log₂(eQ) > r bits.
- I found no replacement. A possible route is a directed version of the count
  (only the second path's x set and the first path's y set matter), which the
  present proof does not exploit; I have no lemma for it.

## Script

`asym.py`: A1 splice lemma; A2 y sampling; A3 constants.
