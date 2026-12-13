# The stability factor 5 (working note)

Written 2026-12-13 02:22. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `stab.py` (self-contained, `python3 -I` under
fate, passed on the first run); "mine" marks my own remarks. Builds on
project 234. Unconditional.

## Verdict

**Correct: η ≤ 5·δ(W) for every nonempty binary point set W.** Every step checks, and
the inequality D ≥ B·g(m) holds exactly on all 65,399 subsets of GF(2)^4 with m ≥ 3 and on
every affine type of set with m ≤ 8. The factor 5 is still not sharp: the
largest η/δ over all subsets of GF(2)^4 is 0.9497.

| check | verdict |
|---|---|
| g convex, C¹ at 6; (1/4)·g((m+3)/2) = g(m) for m ≥ 9; m²·g(m) ≥ 1/5 for m ≥ 3 | **correct** (exact) |
| D ≥ D_0 + D_1 for a linear bit; bad triples of a part = surviving bad triples | **correct** (proved; exact) |
| survival 1/4; conditional part size (m+3)/2; Jensen | **correct** (proved; exact average over all 16 bits) |
| a nonconstant split does at least as well; induction | **correct** |
| small cases: L = 2m − 2 − d, the table, B = 36, 48, 42 | **correct** (exact, 661 sets covering every affine type with m ≤ 8) |
| flat extraction for δ < 1/80 | **correct**; gives |W △ flat| < 46.7·δ·m (60·δ·m with the post's 12) |

## 1. The induction step (m ≥ 9)

- **Split.** m·δ(W) ≥ a·δ(A) + b·δ(B) holds for any affine bit (project 234), in particular a linear
  one, and trivially for a constant bit. ✓
- **Bad triples.** For x, y, z in one part, x+y+z has the same bit (three equal bits
  sum to that bit), so x+y+z ∉ W iff x+y+z ∉ part: B_i counts exactly the bad triples of W that
  land together in part i. ✓ (Exact on 300 random splits.)
- **Survival.** A bad triple has three distinct, hence affinely independent
  points; it stays together iff the bit vanishes on x+y and x+z: probability 1/4
  for a uniform linear functional. ✓
- **Part size.** Any other w ∈ W differs from x+y+z (which is not in W), so w+x is outside span(x+y, x+z) and
  its bit is uniform given survival: expected size 3 + (m−3)/2 = (m+3)/2. ✓ The functional
  being zero is one of the outcomes and causes no problem: it is a
  constant split.
- **Jensen** is applied per triple to the size of its part (always ≥ 3, inside
  the domain of g): E[B_0·g(m_0) + B_1·g(m_1)] ≥ (1/4)·B·g((m+3)/2) = B·g(m), the last equality needing (m+3)/2 ≥ 6, i.e. **m ≥ 9**. For
  m = 8, 7, 6 the ratio (1/4)·g((m+3)/2)/g(m) is 0.926, 0.741, 0.500, so the boundary between the two regimes is
  exactly where the post puts it. ✓
- **Nonconstant split.** Constant splits give exactly B·g(m), so the average over
  the nonconstant ones is also ≥ B·g(m); one exists for m ≥ 2. Parts of size < 3 have B_i = 0. ✓
- **Conclusion.** D ≥ D_0 + D_1 ≥ B_0·g(m_0) + B_1·g(m_1) ≥ B·g(m), then η = B/m³ ≤ δ/(m²·g(m)) ≤ 5δ. On [3, 6], m²(15 − 2m)/135 ≥ 81/135 > 1/5. ✓
- Script S3: for all 26,332 subsets of GF(2)^4 with m ≥ 9 and B > 0 the exact average
  over the 16 linear bits is ≥ B·g(m); the smallest ratio is 1.31.

## 2. Small cases (3 ≤ m ≤ 8)

- A degree-3 mask needs its 8 submasks, so m = 8 with exactly 3 singletons: d = 3,
  a flat. For non-flats the degrees are 0, 1 (d times), 2: L = 2m − 2 − d, D = m·log₂ m − 4m + 4 + 2d. ✓
- With B ≤ m(m−1)(m−2): m = 3, d = 2: 0.755 ≥ 0.4; m = 4, d = 3: 2 ≥ 1.244; m = 5..8 with d ≥ 4: 3.61 ≥ 2.22, 3.51 ≥ 2.67, 3.65 ≥ 2.63, 4 ≥ 2.69. ✓
- d = 3, m = 5, 6, 7: 42 ordered triples of distinct cube points sum to a fixed q, 18
  use a given other point, 6 use two given others: B = 3·(42 − 36 + 6) = 36, 2·(42 − 18) = 48, 42. Then D = 1.610, 1.510, 1.651 against
  B·g = 1.333, 1.067, 0.525. ✓
- Script S4: sets {0, e_1, …, e_d} plus up to 7 − d further points of GF(2)^d, d ≤ 7, cover every
  affine type with m ≤ 8 (661 sets). L = 2m − 2 − d for all non-flats; D ≥ B·g(m) in all; the
  three-cube values are exactly 36, 48, 42. The tightest case overall is
  m = 5, d = 3 with D/(B·g) = 1.207.

## 3. Exhaustive check and sharpness

- Script S2: all 65,399 subsets of GF(2)^4 with m ≥ 3 (B by a Walsh–Hadamard
  convolution, cross-checked by direct counting on 300 sets): D ≥ B·g(m) and η ≤ 5δ with
  no violation; D = 0 only when B = 0.
- **Largest η/δ in GF(2)^4: 0.9497**, at a six-point set (W = {1, 2, 4, 6, 8, 9}, affine dimension 4).
  GF(2)^5 and GF(2)^6 (524 random sets, near-flats and hill-climbing runs) give
  the same maximum, at a six-point set again. So the true constant may
  be about 1; the proof gives 5. (The search in dimensions 5 and 6 is a
  sample, not exhaustive.)

## 4. Flat extraction

The isolation argument of 20352148 needs η < 1/16, which now follows from δ < 1/80. With the
bound (4 + 4/(1−4η))·η·m < 9.34·η·m of project 234: |W △ flat| < 46.7·δ·m; with the post's constant 12: 60·δ·m.
Together with δ ≤ ln(1+ε)/ln(1/Q): linear stability with an explicit constant, independent of
the ambient dimension. ✓
