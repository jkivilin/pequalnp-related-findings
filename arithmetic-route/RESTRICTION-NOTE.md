# Random restriction raises the transfer range to order m/log s (working note)

Written 2026-12-12 14:21. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = rationals; **numerical** = floating point on Z_3^m
(`restrict.py`, under fate); "mine" marks my own remarks; **unsure** = not settled. No
hardness hypothesis is used.

## Verdicts

| item | verdict |
|---|---|
| the claim: Σ over internal gates of E_X\|q_g − f_g\|² ≥ 10⁻⁸ for 1 ≤ d ≤ m/(100h), h = ⌈log₂(10¹⁰·s)⌉, r = 1 + 12h² ≤ m | **correct** (proved step by step) |
| step 1: full norm = norm on the zero-total slice; Σ norms ≤ 2s + 2E | correct; exact because 2d < m |
| step 2: truncation commutes with substitution; Parseval; tail ≤ 2^(−(h+1)) | correct; e·r·d/((h+1)·m) ≤ 0.326 for all h ≥ 1 |
| step 3: factor 3; the arithmetic | correct; the bound is about 2.1·10⁻⁸, far below 10⁻⁶ |
| step 4: 20339778 at one point of the restricted slice | correct |
| the 152 map | changes: unbounded amplitudes now reach d ≈ m/(100·log₂(10¹⁰ s)); section 3 |
| is the log s loss necessary? | within this method yes; in truth **unsure** |

## 1. The steps

- **Step 1** (proved; script R1). A monomial of d adjacency entries reads at most d trits, so
  every character of the pulled-back approximant has support ≤ d. On a slice the cross
  term of two characters survives only if their frequencies differ by a multiple of the
  all-ones vector, which has support m > 2d. So the mean square on each slice equals the
  sum of squared coefficients. Numerical: equal to 10⁻⁹ for (m, d) = (5, 2), (6, 2), (7, 3);
  unequal for (4, 2) and (6, 3), where 2d ≥ m. Averaged over relabellings the slice norm is
  E_X q_g² ≤ 2 + 2·E_X e_g², whence 2s + 2E. ✓
- **Step 2** (proved; scripts R2, R3). A character restricts to the character of its free
  part times a constant, so "restricted degree ≤ h" is "at most h free positions in the
  original frequency": one linear truncation, the same before or after substitution
  (numerical: agree at every restriction). The discarded part is a function on the whole
  product, and its mean square over fixed and free trits together is the sum of the
  discarded squared coefficients, whether or not frequencies coalesce. A frequency of
  support ≤ d is discarded with probability ≤ C(d, h+1)·C(r, h+1)/C(m, h+1), since a fixed
  (h+1)-set is free with probability C(r, h+1)/C(m, h+1) (exact). With r = 1 + 12h² and
  d ≤ m/(100h): e·r·d/((h+1)·m) ≤ e(1 + 12h²)/(100h(h+1)) < 12e/100 = 0.326. Checked for
  h = 1..400. ✓
- **Step 3** (proved; script R4). For a fixed restriction the free total is uniform on Z_3,
  so conditioning a nonnegative loss on the required total costs a factor ≤ 3. A random
  restriction followed by a uniform point of the required slice is a uniform point of the
  zero-total slice, so the untruncated errors average to E. With ẽ = e − (discarded part):
  Σ E ẽ² ≤ 2E + 6·2^(−(h+1))·(2s + 2E). If E < 10⁻⁸ this is about 2.1·10⁻⁸ for every s. ✓
- **Step 4** (proved; script R5). On the free trits the truncated approximants have Fourier
  degree ≤ h, hence degree ≤ h in the subset bits along y − 1_J, and the residuals have
  degree ≤ 2h. The nodes go up to 1 + 3(2h)² = r, the number of free trits. For |J| ≡ 1 mod 3
  the shift is a bijection from the restricted total-one slice to the total-zero slice,
  so averaging the kernel integral T(y) over uniform y gives (absolute mass) × (slice
  error) < 5·10⁻⁶, and some y has T(y) below that. This replaces the uniform relabelling of
  20339778 by a uniform starting point. At that y every residual is < 1/64; input
  approximants read one trit and are not truncated, the output is constant; rounding
  gives a correct computation with the wrong answer at a Y point. ✓
  Numerical: on Z_3^13 the value at y of a function of Fourier degree ≤ 2 equals the signed
  combination over shifts by 1, 4, 13 positions (weights 13/9, −13/27, 1/27).
**Correct.** The truncation is real-valued (the discard rule is symmetric under
conjugation), and the argument needs r ≤ m, i.e. s below about 2^(√(m/12) − 34).

## 2. Where log s comes from

The last step needs one point where all equations hold at once, and it gets it from a
single total T over all gates. Each gate contributes a truncation tail of order 2^(−h), so
s·2^(−h) must be small. Taking d = δ·m/h with smaller δ makes the tail (33δ)^(h+1) and allows
h ≈ log s / log(1/(33δ)), so the range is d ≈ m·δ·log(1/δ)/log s: the logarithm stays.

## 3. The map after this post (mine)

| amplitudes | degree range | weights | source |
|---|---|---|---|
| unbounded | d ≤ √(m/12) | none | 20339778 (for any s) |
| unbounded | d ≤ m/(100·⌈log₂(10¹⁰ s)⌉), s ≤ 2^(√(m/12) − 34) | none | 20339866 |
| ≤ W on X | d·W up to about p/14 | fanout, c/46 | 151(c) |

- The bounded-amplitude row now adds something only when W is below about
  7·(p/m)·log₂(10¹⁰ s), i.e. for amplitudes of order log s or less; there it has no log s.
- It still relies on the from-memory step that expectations of degree ≤ p/2 agree.
- Open: degrees between m/log s and linear with amplitudes above log s; and sizes
  s > 2^(√(m/12)), where only the √m range is proved.
- A hard upper limit (proved): on X every graph has the same number of edges, so every
  function on X is a polynomial of degree at most that number in adjacency entries, at
  most 2N. At d = 2N all approximants can be exact and the inequality is false for every
  s. In my model of the construction N is about 24,000·m, so the proved range m/(100 log s)
  and this limit are far apart in constants.
- Whether log s is needed (unsure). I have no example of a circuit family whose gates are
  all well approximated on X at degree between m/log s and a small multiple of m.

## Script

`restrict.py`: R1 slice norms; R2 truncation and Parseval; R3 tail bound; R4 arithmetic;
R5 single-point extrapolation.
