# Asymptotic minimum under independent permutations within blocks (working note)

Written 2026-12-12 21:45. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here at toy size (`blocks.py`, under
fate); **estimate** = numerical evaluation of the asymptotic numbers; **read** = the hub
item 97004077d282, fetched into `hub-item/`; "mine" marks my own remarks.
Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) the lower bound |V| ≥ F for the orbit union of an arbitrary support | **correct** (proved; the lemma exact on 120 cases) |
| "all survivors have the same minority counts" | **correct** (proved; exact) |
| (2) **the triangular correction** | **correct** (proved; the construction executed at toy size, truth-table degree checked) |
| (3) **mixed profiles** | they do **not** change the leading factor; they cost a relative O(t²/k) = O(1/log² n) |
| (4) the cap: fails at C = 3, holds above 3 | **correct** (proved; estimate) |
| the statement "minimum = (1 + o(1))·F" | **correct**; the o(1) is of order 1/log² n, so convergence is slow |

## 1. Lower bound

- **Maximal B.** Every t-set of blocks is the nonconstant set of a ball point, so
  an inclusion-maximal nonconstant set B has |B| ≥ t, and every t-set lies in some
  maximal B: Σ_B C(|B|, t) ≥ C(k, t). ✓
- **Constraints.** The S = Σ w_i disjoint pairs give independent affine equations; the
  restricted polynomial is nonzero (the witness) of degree ≤ R − h on R − S
  dimensions: at least 2^(h−S) survivors. ✓
- **Same minority counts.** A survivor has a differing pair in every block of B, so it
  is nonconstant on B, and by maximality of B on nothing else: it is a witness of
  B. The pairs force each minority count to be ≥ w_i; maximality of S forces
  equality. ✓ Both maximalities are used exactly once and both are needed.
- **Count.** Within one exact weight profile of that class, a point passes the tests
  iff each pair holds one minority bit and all other bits are the majority value:
  2^S of Π C(k, w_i). So the survivors meet ≥ 2^(h−2S) profiles, and V contains each whole orbit:
  ≥ 2^h·Π C(k, w_i)·4^(−w_i) points of V in the class. ✓
- Script B2 (random polynomials of degree ≤ R − h on 2 to 4 blocks of 2 to 6 bits,
  no symmetry assumed; 120 cases): all three statements hold.
- **Per-block factor.** C(k, w)·4^(−w) is log-concave in w, equals k/4 at w = 1 and is ≥ k⁸/(2(k + 1)) at
  w* = ⌊k/2⌋ − ⌈4 log₂ k⌉ once C(k, w*) ≥ 2^k/(2(k + 1)) (true from k of about 1,000; the factor itself is ≥ k/4
  at both ends for every k I tried, script B4). A block with w_i > w* gives an
  orbit ≥ 2^k·k^(t−1)/(2(k + 1)), which exceeds F by 2^((C−1−o(1))n). ✓
- **Assembly.** Classes for different B are disjoint; (k/4)^m/C(m, t) increases for m ≥ t because
  (k/4)·(m + 1 − t)/(m + 1) ≥ k/(4(t + 1)) ≥ 1. So |V| ≥ 2^h·(k/4)^t·Σ_B C(|B|, t) ≥ F. ✓ This is an inequality, not only
  an asymptotic statement.

## 2. Upper bound: the triangular correction

- **Singleton gadget.** Weights {1, k}, plus 0 for even k: k + 1 or k + 2 points (even), and
  every coordinate is 1 on exactly two of them. A function on k bits has degree
  ≤ k − 2 iff its size and all first moments are even. ✓ (Script B1: exact ANF, k = 3..12.)
- **Degree.** s singleton blocks at k − 2, the other positive blocks at k, h − 2s free
  blocks {0^k, 1^k} at k − 1, the rest at k: total k² − 2s − (h − 2s) = k² − h. ✓ Room: 0 ≤ h − 2s ≤ k − m holds since
  2t < h and m − 2s ≤ t < ⌊Cn⌋.
- **Triangularity.** On the ball a product for profile a contains a, and otherwise
  only profiles obtained by emptying some singleton blocks (weight k exceeds t;
  free blocks must be 0). These have strictly smaller total weight. Processing
  by decreasing total weight, a product never changes a profile of equal or
  larger weight, so each profile is final once processed and the result is 1 on
  the whole ball. XOR keeps invariance and the degree bound; the weight is at most
  the sum of the costs. ✓
- Script B3: the construction built as a truth table on 5 blocks of 3 and of 4
  bits (t = 2, h = 4): degree exactly R − h, value 1 on the ball. On profiles up to 16
  blocks of 16 bits: value 1 on every ball profile. (At these sizes t²/k is not
  small and the weight is 3 to 13 times F, as the bound allows.)
- **Count.** C(k, m)·C(t, m) profiles with m positive blocks; at most l = t − m non-singleton
  blocks; cost ≤ 2^h·k^t·4^(−m+l)·e^(2t/k). With C(k, t − l)/C(k, t) ≤ (t/(k − t + 1))^l the total is ≤ F·e^(2t/k)·(1 + 16t/(k − t + 1))^t, and
  16t²/k = 16/log₂² n → 0. ✓

## 3. Mixed profiles

- They do not change the leading factor: the profiles with all t blocks
  singletons give F·(1 + 2/k)^t, and all others together at most F·(e^(16t²/k) − 1).
- (mine) The dominant correction comes from one doubled block and t − 2
  singletons, about 8t²/k = 8/log₂² n relative to F in this construction. So upper and
  lower bounds differ by a factor 1 + Θ(1/log² n) at most: 1.17 at n = 2¹⁰, 1.04 at n = 2²⁰
  (script B4). Whether the true minimum has such a term I did not determine.

## 4. The cap

log₂ F = h + log₂ C(k, t) + t·(log₂ k − 2) = k + (3 − C)·n + t·(log₂ log₂ n − 0.56) + lower order. At C = 3 the third term is positive
and grows, so F > 2^k; for fixed C > 3 it is o(n) and F < 2^k eventually, and then the
construction fits under the cap. ✓ Estimate (script B4): at C = 3, log₂ F − k is +0.26n
at n = 2¹⁰ and +0.11n at n = 2⁴⁰; at C = 3.1 it is still positive at n = 2⁴⁰ (+0.011n), so
"succeeds above 3" sets in very late for C close to 3.

## 5. Relation to the hub item (read)

The hub question asks for degree ≤ n⁴ − n² + n (C = 1), where the answer was already "no"
by the earlier exponent-only finding in its thread (valid for C < 2). This post
sharpens it to the exact threshold C = 3 for this symmetry class, and the lower
bound holds for the orbit union of any support. General supports remain open, as
the post says.

## Script

`blocks.py`: B1 gadget degrees; B2 lower-bound lemma; B3 the construction; B4
numbers. (The first run flagged k = 48, 49 in B4 because the test included w = 0;
fixed and rerun.)
