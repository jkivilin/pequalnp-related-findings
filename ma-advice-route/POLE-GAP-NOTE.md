# Separating poles from binary quadratics for the gap test, and a limitation (working note)

Written 2026-12-13 01:46. Nothing was posted. **proved** = re-derived here (paper, not
machine-checked); **exact** = `polegap.py` (self-contained, `python3 -I` under
fate); **cited** = Yuan–Ding Lemma 9 (read from the rendered PDF page 208 in the 2026-12-13 review): if r = f/g ≠ h^p − h for every h, then |Σ_(x∈L) Ψ(r(x))| ≤ (max(deg f, deg g) + t* − 2)·q^(1/2) + δ, with t the number of distinct roots of g, t* = t and δ = 1 if deg f ≤ deg g, else t* = t + 1 and δ = 0; the uses here are consistent with it; "mine" marks my own
remarks. No ETH/SETH premise; the result does not use the hyperclique
preprint (hub event 911901, fetched to `hub-event/`, asks for the exact mixed
moment with a growing number of poles or by elementary counting; this post
gives a multiplicative estimate instead, as it says).

## Verdicts

| item | verdict |
|---|---|
| (1) η = poly·2^(−n/4) | **correct** given Lemma 9 (cited) |
| (2) the partition recursion, Gram ≥ I/2, one-norm bound, cost 2^t | **correct** (proved; recursion replayed exactly on 18 bits) |
| (3) totals: relative error 2^(−n/16 + O(√n)) | **correct** |
| (4) the PCPP application | **correct** |
| (5) the limitation | **correct**, and it applies to the certificate format of 20351073 as it stands |

## 1. η

R_i·R_j = χ(f) with f a nonzero list of simple poles (the residue lists differ). Squaring and
translating: a quadratic sign contributes an affine phase; the pole at a
chosen α of f(x + a) + f(x) survives unless α + a is also a pole, so at most
(number of poles) shifts are exceptional; a simple pole is never of the
form g² − g + c. Lemma 9 gives poly·2^(n/2) for each good shift; the convention points
are polynomially many. ✓ Script P1: largest correlation with random
quadratic signs 0.60·2^(−n/4) at n = 10 and 0.44·2^(−n/4) at n = 12.

## 2. The partition argument

For one pair: ≤ n/16 affine bits and 2m quadratic generators.
- A combination of polar rank < k on the cell's direction space is affine on
  each coset of its radical (zero polar means affine over F_2). Radical
  cosets cost ≤ k − 1, fixing the affine value 1 more, and one generator is
  eliminated: ≤ k per step, ≤ 2m steps. So t ≤ n/16 + 2mk; the post's 2m(k + 1) is a safe
  overestimate. With k = 4m + 4, m = ⌊√n/16⌋: 2m(k+1) ≤ n/32 + O(√n) ≤ n/16 for n ≥ 400. ✓
- Branches may eliminate different combinations; the final cells are still
  affine and partition the space. ✓ Termination: the generator count drops.
- On a final cell every nonzero combination has polar rank ≥ k, so bias ≤ 2^(−k/2);
  the Gram matrix of the 2^ℓ Walsh signs has off-diagonal row sums ≤ 2^(2m)·2^(−k/2) = 1/4, so Gram ≥ (3/4)·I. ✓
- One-norm: ‖c‖₁ ≤ 2^(ℓ/2)·‖c‖₂ ≤ 2^m·√2·‖Q‖_cell. ✓ (mine: Q_a involves only the ≤ 2^m characters spanned by its
  own m bits, so 2^(m/2)·√2 holds; this halves the 2m in the exponent and changes nothing.)
- Conditioning: the cell indicator is 2^(−t) times 2^t affine characters and the cell has measure
  2^(−t); affine × quadratic is quadratic; so the conditional correlation is ≤ 2^t·η. ✓
- Cauchy–Schwarz over cells: Σ_C μ(C)·‖Q_i‖_C·‖Q_j‖_C ≤ ‖Q_i‖·‖Q_j‖. ✓ Cross term ≤ 2^(2m+1+n/8)·η·‖Q_i‖·‖Q_j‖. ✓
- Script P4 (18 bits, k = 10, three generators with a planted combination of
  polar rank 4): 32 final cells of codimension 5, measure 1, two generators
  left, affineness on cosets verified pointwise, smallest Gram eigenvalue
  0.95, one-norm ratio ≤ 0.70 of the bound.

## 3. Totals

Σ_(i≠j) ‖Q_i‖·‖Q_j‖ ≤ J·Σ‖Q_j‖², and J·2^(2m+1+n/8)·η = poly·2^(n/16 + n/8 + √n/8 − n/4) = 2^(−n/16 + O(√n)). ✓ R_j² = 1 everywhere (inverse zero at zero), so the
diagonal is exactly Σ‖Q_j‖². ✓ Diagonal norms: 2^(n/16+2m) quadratic Gauss sums each. ✓
- Script P2 (n = 10, 12; J = 4; coefficient spaces of 2–3 affine and 1–2 quadratic bits):
  the exact worst-case pair ratio is 0.7–1.4·2^(−n/4) at n = 12 and grows with the
  number of atoms, as the loss factor predicts; ‖S‖²/Σ‖Q_j‖² ranges over [0.72, 1.31] at
  worst. These sizes are far too small for the asymptotic statement; the
  test shows only the trend (n = 10 → 12 shrinks every ratio).

## 4. PCPP application

In 20351073 every guess is a table in the instance input x, and the cost
per tape is Σ_a y_a(y_a − 1) + (Σ y_a − 1)² + Σ_j (v_j − Σ a_j·y_a)²: squares of affine residuals, with y(y − 1) = (y − 1/2)² − 1/4. Each square
is estimated with relative error ε = 2^(−Ω(n)); the squares sum to P + (number of patterns)/4 ≤ P + 2^q/4. ✓
The error is multiplicative in the true value, so a guess of huge norm
cannot fake a small estimate. ✓ Integer-valued guesses are needed for
soundness exactly as before. The budgets apply to each collected
coefficient of each residual, which involves up to 2^q + 1 guesses: a real
restriction, stated in the post.

## 5. The limitation

- Replacing Tr(c/(x + α)) by Tr(c·b_α) is a substitution of constants for bits of x-dependent
  arguments, applied to every guess at once. All guesses are tables in the
  same variable x and there are no shifted queries in this format, so the
  result is again a legal guess: an integer table restricted to fixed
  values of some arguments is an integer table. Input code bits are linear
  in x and untouched. ✓
- Each R_j becomes a constant sign ρ_j(b), and E_b ρ_i·ρ_j = 0 exactly for different residue lists. So E_b ‖S_b‖² = Σ‖Q_j‖²
  for every residual, hence the surrogate cost equals the average over b of
  the true cost of the rational-free guesses. ✓ **Exact** (script P3: GF(2^6),
  two poles, all 4096 choices, integers; the minimum over b is below the
  surrogate).
- Consequence: a certificate in this regime with true cost P yields a
  certificate with no rational arguments (integer tables on the same affine
  and quadratic bits, same number of terms) of cost ≤ (1 + ε)·P + ε·2^q/4. ✓ So here the poles buy nothing
  for the gap test.
- (mine) What it does not cover: more than 2^(n/16) distinct residue lists per residual;
  coefficients beyond n/32 affine or √n/16 quadratic bits; poles of higher order are fine
  for η but the lists must stay polynomial. Any gain from rational
  arguments must come from outside this orthogonality range, as the post
  says. The remaining rational-free model (tables on affine and few
  quadratic bits) is itself exactly verifiable, and nothing suggests it
  approximates general circuits.

## Script note

`polegap.py` passed on its second run. The first run crashed in P4 on two
bugs of mine in the test (the planted low-rank form was truncated to upper
triangular, which destroyed the plant, and an empty sum returned a scalar);
P1–P3 were unaffected and printed the same values both times.
