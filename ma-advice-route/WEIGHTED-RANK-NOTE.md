# The sharp weighted rank inequality and the sparse-ball density (working note)

Written 2026-12-13 01:56. Nothing was posted. **proved** = re-derived here on paper (not
machine-checked); **exact** = `weighted.py` (self-contained, `python3 -I` under
fate) over GF(2), GF(3), GF(5), GF(10007) with exact fractions for t. Builds on
DONE.md (the prefix inequality). Unconditional.

## Verdict

**Correct, both the inequality and the application.** For 0 ≤ t ≤ 1, Q = (1 + t)/2 and entry degrees ≤ ℓ − H, over any
field: Σ_z t^|z|·rank M(z) ≤ Q^H·Σ_z rank M(z). Every fixed C < 2 gives density ≤ 2^((C − 2 + o(1))·n) in the sparse-ball
setting of hub c0d86bb8ef58.

| check | verdict |
|---|---|
| C_Q with tails Q^a, Q^b; C_Q = Σ Q^(a+b)·Δ_ab | **correct** |
| step C_Q(D) ≥ C_Q(A) + t·C_Q(B) | **correct** (proved; exact, 3000 pairs) |
| lower end: final potential ≥ Σ t^|z|·rank M(z) | **correct** |
| upper end: ≤ Q^H·(final rank) = Q^H·Σ rank M(z) | **correct** |
| the inequality, tested | 7200 (M, t) cases, equality in 4210 |
| application arithmetic | **correct** |
| consistency with 20349582 and the C = 2 construction (213) | **consistent**; the threshold C = 2 is sharp |

## 1. The proof

- (1 − Q)·Σ_(a≥a′) Q^a = Q^(a′), so C_Q(X) = (1 − Q)²·Σ Q^(a+b)·r_X(a,b) = Σ Q^(a+b)·Δ^X_ab for t < 1. ✓
- The prefix inequality holds at every y with nonnegative weights, and an
  index shift gives (1 − Q)²·Σ Q^(a+b)·r_B(a, b−1) = Q·C_Q(B). So C_Q(D(y)) ≥ C_Q(A(y)) + (2Q − 1)·C_Q(B(y)), and 2Q − 1 = t. ✓ This is used pointwise
  in y, not only at y = 0.
- With F_k(y) = C_Q of the matrix after k doublings: F_k(y) ≥ F_(k−1)(y, 0) + t·F_(k−1)(y, 1), so F_ℓ ≥ Σ_z t^|z|·F_0(z), and F_0(z) = rank M(z) at
  zero grades. t ≥ 0 is needed here. ✓
- The final matrix is constant with d = −H: its Δ are nonnegative, supported on
  a + b ≥ H, and sum to its rank, which is Σ_z rank M(z) (ranks add at each doubling). So F_ℓ ≤ Q^H·Σ_z rank M(z). ✓
- t = 1 is trivial. t = 0 gives rank M(0) ≤ 2^(−H)·Σ rank, the theorem of DONE.md. Equality for
  products Π_(i∈K)(1 − z_i) with |K| = ℓ − H at every t.
- Script: W1 the step on 3000 random graded rectangular pairs, t ∈ {0, 1/5, 1/3, 1/2, 3/4, 1}; W2 the
  inequality on 1200 matrices (ℓ ≤ 5; dense, sparse, rank-one coefficients,
  products) × 6 values of t: all hold, the 1752 product cases are equalities.

## 2. The application

Scalar f on R = n⁴ bits, degree ≤ R − k + ⌊Cn⌋ with k = n², support W with |W| ≤ 2^k: H = k − ⌊Cn⌋.
- Points of W of weight ≤ s number at most t^(−s)·Σ_(z∈W) t^|z| ≤ t^(−s)·Q^H·|W| ≤ t^(−s)·(1 + t)^(k − Cn)·2^(Cn) ≤ 2^(Cn)·(1 + t)^k·t^(−s). ✓ (The coordinator's sketch is
  the same computation.)
- With s = ⌊n/⌈log₂ n⌉⌋, t = s/k: (1 + t)^k ≤ e^s = 2^(o(n)); t^(−s) = (k/s)^s ≈ (n·log₂ n)^(n/log₂ n) = 2^((1 + o(1))n); the ball has ≥ (R/s)^s = 2^((3 + o(1))n) points. Density ≤ 2^((C − 2 + o(1))n). ✓
- The o(1) is positive and slow, about (log₂ e)/log₂ n. Script W3: the bound
  is 2^((C − 1.85)n) at n = 2^10, (C − 1.93)n at 2^20, (C − 1.96)n at 2^40, (C − 1.98)n at 2^60. So at a given n it is
  nontrivial only for C below those values.
- A ball around any other centre is covered by flipping bits, which
  preserves the degree. No affine symmetry is needed, as the post says.

## 3. Comparison

- 20349582 obtained the same exponent, 2^(−(a − g − C − o(1))n) = 2^(−(2 − C − o(1))n) for a = 4, g = 2, through the mask pairing, the
  section mean estimate and a derivative test. The new route replaces all
  of that with one inequality and holds over every field directly.
- The construction of 20349749 (project 213) covers the ball at C = 2 within
  the cap. With C = 2 the new bound is 2^(o(n)) with a positive o(n), so there is no
  conflict, and the threshold C < 2 cannot be improved.

## Script note

`weighted.py` passed on its third run. Runs 1 and 2 had errors of mine in
the arithmetic table W3 only (a float overflow in the ball size, then an
assignment lost behind a comment); W1 and W2 printed identical results in
all three runs.
