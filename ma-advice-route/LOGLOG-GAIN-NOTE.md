# A log-log gain and a one-flat estimate for the rank test (working note)

Written 2026-12-12 23:30. Nothing was posted. Status words: **proved** = argument re-derived or
found here (paper, not machine-checked); **exact** = computed here over all affine
cuts on 5 to 8 bits, or on all listed flats (`loglog.py`, under fate); **estimate** =
numerical evaluation of the asymptotic numbers; "mine" marks my own remarks.
Builds on project 209's bound, used as a lemma. Unconditional.

## Verdicts

| item | verdict |
|---|---|
| (1) **the induction**, T_h·F(V) ≤ s(log₂ s + ½·Σ L_j·2^(−j/2)) | **correct** (proved; exact on 198 spaces) |
| "U has deficit h, not h − 1" | **no problem**: the hypothesis at h − 1 covers every space of deficit ≥ h − 1 |
| (2) parameters: T ~ C·n·d, retention e^(−A/C) − o(1), union threshold C > A/(−ln(1 − 2^(−A))) | **correct asymptotically**; T/(C·n·d) is only 0.68 to 0.95 at n = 2¹⁰..2¹⁸ (estimate) |
| (3) **sharpness for one flat** | **the stated sentence is false**: "every codimension-d flat has rank at most Σ_(i≤b) C(m − d, i)" fails for flats that contain the support or cut it in fewer than d independent conditions. What is true: the bound holds for flats cutting the support in codimension d, and the average-cut estimate is sharp to leading order. A direct sum of generic copies repairs "every flat" (mine, proved in outline) |
| (4) the remaining gap | converse at deficit Θ(n); obstruction now from about C(A)·n·log n/log log n |

## 1. The induction

Statement Q(h): for every space V of deficit ≥ h with log₂ dim V ≤ B, T_h·F(V) ≤ s(log₂ s + E_h), E_h = ½·Σ_(j≤h) L_j·2^(−j/2).
- **Induction on h alone is valid.** Q(h − 1) is a statement about all spaces of deficit ≥ h − 1
  within the budget. U (deficit ≥ h) and W (deficit ≥ h − 1) both qualify, and their
  dimensions are ≤ s, so the same B serves. Applying T_(h−1) to U wastes a little and
  is not an error. (Project 209's induction has the same shape.)
- **f ≤ u_h.** f = F(V)/s ≤ 1/2 because the losses of a cut and its complement sum to ≤ s; f ≤ (log₂ s + 3)/(2h) ≤ (B + 3)/(2h) is 209. ✓
- **A good first cut.** With x the relative loss of a cut and y = min(x, 1 − x) = x − 2(x − 1/2)₊: E y = f − 2·E(x − 1/2)₊ ≥ f − 2^(−h/2)/2, so some cut
  (possibly constant, which is harmless) has y at least that. ✓
- **Entropy.** For z = min(y, u_h) ≤ y ≤ 1/2: H₂(y) ≥ H₂(z) ≥ z·log₂(1/z) ≥ z·L_h. ✓
- **Subadditivity** holds for every first cut (209 proved it pointwise). ✓
- **Step.** Q(h − 1) on U and W gives T_(h−1)·F(V) ≤ s·log₂ s − s·H₂(y) + s·E_(h−1). It remains to show L_h·f − H₂(y) ≤ ½·L_h·2^(−h/2), which follows from
  H₂(y) ≥ L_h·(f − 2^(−h/2)/2) (using f ≤ u_h; if the bracket is negative the claim is trivial). ✓ Exactly the stated
  error, and Σ ½(1 + log₂ j)·2^(−j/2) = 2.83.
- Script G1: 198 spaces, budget B = log₂ s: the bound (largest ratio 0.71) and all
  three intermediate facts, for every cut.

## 2. Parameters

- T_h = (B + 3) + Σ_(j>B+3) log₂(2j/(B + 3)) ≈ h·log₂(h/B). With B = An and h ~ C·n·d/log₂ d: log₂(h/B) = log₂ d − log₂ log₂ d + O(1), so T ~ C·n·d. ✓ The relative
  error is of order log log d/log d, with d = log₂ 4n: at n = 2¹⁰..2¹⁸ the ratio T/(C·n·d) is 0.68
  to 0.95 depending on C (script G3). Asymptotically right, numerically slow.
- d successive hyperplanes, each no worse than the nonconstant average: the
  retained fraction is ≥ (1 − (B + c)/T_(h−d+1))^d → e^(−A/C). ✓ This is multiplicative, which is
  where it beats 209's additive bound (e.g. 0.77 against 0.55 at A = 1, C = 4).
- Unions: iterating on the kernel at the original deficit, 2^(An)·(1 − e^(−A/C) + o(1))^n < 1 iff C > A/(−ln(1 − 2^(−A))): 1.44 at
  A = 1, 6.95 at A = 2, 62 at A = 4. ✓ So deficit ω(n·log n/log log n) is excluded for 2^(O(n))
  functions. The dependence on A is still about A·2^A, as in 209; the gain is
  the factor log₂ d = log log n.

## 3. The one-flat example

V = all polynomials of degree ≤ b on an m-dimensional coordinate flat Φ, extended by
zero; m = h + b; dimension s = Σ_(i≤b) C(m, i) with log₂ s = (A + o(1))·n. ✓
- For any affine flat G, the restriction of V to G lives on G ∩ Φ, which is empty or a
  flat of some codimension d′ in Φ, and the rank is exactly Σ_(i≤b) C(m − d′, i) (degree is preserved by
  affine changes of coordinates, so non-coordinate flats behave like
  coordinate ones). ✓ (Exact, script G2, on every flat tried.)
- **But d′ can be smaller than d.** If some of G's equations are constant on Φ, G meets
  Φ in codimension d′ < d; in particular any G ⊇ Φ keeps the full rank s, and such G of
  codimension d exist because Φ has codimension r − m ≥ d. So "every codimension-d flat
  has rank at most Σ_(i≤b) C(m − d, i)" is **false**.
- Script G2 (r = 8, m = 5, b = 2, s = 16): among all 510 hyperplanes, 7 keep rank 16
  against the claimed maximum 11; for d = 2 and 3, 52 and 137 of 1,501 flats
  exceed the claimed maximum (7 and 4).
- **What is sharp.** For this V a uniform cut loses s·(b/m)(1 + o(1)), and b/m ≈ A/(C·d) matches (log₂ s)/T_h: the
  average-cut bound of section 1 is tight to leading order, and a random
  flat of codimension d retains C(m − d, ≤ b)/C(m, ≤ b) → e^(−A/C). So the method (cuts no worse than
  average) cannot give more than e^(−A/C). It does not show that the best flat
  retains only that.
- **A repair (mine; proved in outline, probabilistic existence).** Take N = poly(n)
  random m-flats Φ_j with random base points and V′ = ⊕ V_(Φ_j). The flats are pairwise
  disjoint with high probability (2m < r), so dim V′ = N·s and log₂ dim V′ = (A + o(1))·n. A fixed
  flat G of codimension d cuts Φ_j in fewer than d conditions only if one of
  2^d − 1 forms vanishes on its direction space: probability ≤ 2^(d−m), independently
  over j. A union over the ≤ 2^(d(r+1)) flats shows that, for N > 2rd/(ε·(m − d)), every G cuts all but
  εN of the Φ_j in exactly d conditions (or misses them). Then **every** flat of
  codimension d retains at most (1 − ε)·e^(−A/C) + ε + o(1). So the claimed sharpness is true for
  a modified example.

## 4. Where the gap is now

- Possible (project 210): deficit n; with the same family, deficit up to
  about (a/2)·n for span 2^(an).
- Impossible (this post): deficit above C(A)·n·log₂ n/log₂ log₂ n with C(A) = A/(−ln(1 − 2^(−A))), about A·2^A for large A.
- Open: between Θ(n) and Θ(n·log n/log log n), and the dependence on A (linear on one
  side, exponential on the other). As the post says, the one-flat example does
  not show that the union iteration is tight.

## Script

`loglog.py`: G1 the refined bound and its steps; G2 ranks on flats for the
example; G3 numbers.
