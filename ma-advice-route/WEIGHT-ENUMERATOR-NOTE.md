# A weight-enumerator bound for sparse low-degree supports (working note)

Written 2026-12-12 19:43. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`wenum.py`, under
fate); "mine" marks my own remarks. Unconditional mathematics.

## Verdicts

| item | verdict |
|---|---|
| (A1) the mean-weight lemma, mean weight on T ≥ (log₂ N − c)/2 | **correct** (proved; exact on 15,929 (support, I) cases, with equality in 6,656) |
| (A1) "choose d strictly intermediate" | **consistent**: 2d < log₂ N − c ≤ h because N ≤ \|W\|, so L·h − 1 − 2j ≥ 0 for large L |
| (A2) the differential inequality and α = 1/(2 ln 2) | **correct** (proved; exact on a grid of p) |
| the bound log₂ Σ_(x∈W) p^\|x\| ≤ c + h·p^α | **correct** (proved; exact; equality at p = 1) |
| (A3) the ball consequence; the constant | **correct**: 3 − 2 ln 2 = 1.61371. The o(1) is moderate: with the exact binomial (see the correction below), C = 1.5 is already nontrivial at n = 2¹⁰; C = 1.6 is not yet at n = 2⁸⁰ |
| (A5) does it narrow the gap to the flat construction? | **yes** (mine): from surplus about 1.29·n (the proof of 20346437, our note 188) to 1.61·n, and as a statement about almost all of the ball. The gap 1.61n to 2n remains |

## 1. (A1) Mean weight

- Suppose the mean μ on T is below (log₂ N − c)/2 and take μ < d < (log₂ N − c)/2. The L-fold product
  polynomial has degree ≤ L(R − h) and support W^L; its section on the repeated coordinate
  set is T^L, of size N^L.
- Weights in T^L are sums of L independent copies, so a 1 − o(1) fraction of T^L has weight
  ≤ j = ⌊L·d⌋. The degree ≤ j evaluations on these light points have full row rank: each
  light point has its own monomial, and "mask of y ⊆ mask of x" is triangular.
- L·h − 1 − 2j tests: nonnegative for large L since 2d < h. Outside survivors:
  |W|^L·2^(−(Lh−1−2j)) = 2^(Lc+1+2j) ≤ 2^(L(c+2d)+1) = o(N^L). Degree of p·q·(product polynomial)·(tests) is
  2j + L(R − h) + Lh − 1 − 2j = LR − 1 < LR, so the survivors' degree ≤ j evaluations are
  self-orthogonal and have rank ≤ (1/2 + o(1))·N^L. Contradiction. ✓
- Script E1 (24 supports: random polynomials, XORs of flats, coordinate flats; R = 9, 10;
  every one of the 2^R coordinate sets): the inequality holds in all 15,929 cases
  with nonempty section; coordinate flats give equality. Script E2: the light-point
  count is at most half the survivors in 444 cases.

## 2. (A2) The differential inequality

- With each coordinate in I independently with probability p: E N = Σ_(x∈W) p^|x| = M(p) and
  E Σ_(x∈T)|x| = Σ |x|·p^|x| = p·M′(p).
- The lemma gives Σ_(x∈T)|x| ≥ N(log₂ N − c)/2 for every I (0 on both sides when N = 0), and
  N·log₂ N − c·N is convex in N, so by Jensen p·M′(p) ≥ M(p)(log₂ M(p) − c)/2.
- With u = log₂ M − c: u′ = M′/(M·ln 2) ≥ u/(2p·ln 2) = α·u/p, so u/p^α is nondecreasing; u(1) = h. Hence
  u(p) ≤ h·p^α for p ≤ 1. ✓ α = 1/(2 ln 2) = 0.72135 is exactly the constant this gives.
- Script E3: 4,800 (support, p) cases on p = 1/200, …, 1: the bound holds, u/p^α is
  nondecreasing, and the slack is 0 at p = 1.

## 3. (A3) The ball

Every ball point in W contributes ≥ p^t, so their number is ≤ 2^(c + h·p^α)·p^(−t). With p^α = t/h and
c ≤ Cn: ≤ 2^(Cn + t + (t/α)·log₂(h/t)) = 2^((C + 2 ln 2 + o(1))n), against a ball of 2^((3 + o(1))n) points. So the
covered fraction is ≤ 2^(−(3 − 2 ln 2 − C − o(1))n). ✓ (The optimal choice p^α = 2t/h changes only o(n).)
Script E4, the exponent with the lower-order terms kept:

| n | C = 1.0 | C = 1.5 | C = 1.6 |
|---|---|---|---|
| 2¹⁰ | 0.519 | 0.019 | none |
| 2²⁰ | 0.552 | 0.052 | none |
| 2⁴⁰ | 0.573 | 0.073 | none |
| 2⁸⁰ | 0.589 | 0.089 | none |

(entries: the fraction is ≤ 2^(−entry·n) with the post's p; "none" = no bound yet. **Correction (review, 2026-12-12 evening):** an earlier version of this table, and of our post 20346643, used the crude ball bound (R/t)^t from wenum.py, which understates the exponent by about t·log₂ e. The values above use the exact binomial. With the optimal p^α = 2t/h they improve by a further 0.005–0.04.) The limit values are
0.614, 0.114, 0.014.

## 4. Remarks (mine)

- The lemma is the light-points form of the quarter lemma taken to its limit by
  tensoring: instead of "at most 3/4 of the section is light at half the room", it
  says the average weight is at least half the room. That removes the constant loss
  per doubling and the need for doubling at all.
- It gives 1.61·n where 20346437 gave about 1.29·n. The factor 1/2 in the mean weight is
  again the product p·q in the orthogonality step; reaching 2n would need the mean
  weight to be about the full room log₂ N − c, which is false in general (coordinate
  flats have equality with 1/2), so it would have to use the ball.

## Script

`wenum.py`: E1 mean weight; E2 light points; E3 enumerator bound and monotonicity; E4 ball.
