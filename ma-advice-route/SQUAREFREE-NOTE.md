# Below the quadratic threshold via squarefree monomials (working note)

Written 2026-12-12 17:34. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`squarefree.py`,
under fate; it uses my implementation of the 20343309 algorithm from project 174,
copied to `lemma_core.py`); "mine" marks my own remarks. Unconditional; no hypothesis used.

## Verdicts

| item | verdict |
|---|---|
| (A1) the lift identity, A linear in v_s(z) | **correct** (proved; exact for all z, r on 10 instances) |
| (A2) the rank claim | **correct** (proved; exact). "Linear rank" is the rank ρ of the linear part of r ↦ F_z(r); the lifted rank is exactly N_s(ρ) |
| (A3) the minimal-monomial step | **correct** (proved; exact) |
| (A4) the union bound | **correct** (proved; exact). The threshold "rank > h" is on the unlifted map; the lift is used only for the low-rank z |
| (A5) k > 8h²/s | **correct** (proved; the constant needed is e² ≈ 7.39). Exact least k tabulated below |
| (A6) a smaller monomial family for larger s | **unsure**; two observations below |
| end to end | **works** (exact): 10 instances with k < (h+1)², where the unlifted selector does not apply |

## 1. (A1) Lift

Each coordinate of F_z(r) = A(1, z)·r + b(1, z) is affine in z and in r separately. A product
of at most s coordinates, reduced by x² = x, is squarefree of degree ≤ s in r with
coefficients squarefree of degree ≤ s in z. So v_s(F_z(r)) = 𝒜(π)·v_s(r) at π = v_s(z), with 𝒜 linear
in π ∈ F₂^(N_s(h)). The lemma is then applied to the whole linear family 𝒜(π), which contains
the points π = v_s(z). The constant monomial is in v_s(r), so no separate offset span is
needed. ✓ (Script G1: identity checked for every z and r.)

## 2. (A2) Rank

- Column span = span of values: values are combinations of columns, and the column of
  the monomial r_S is the sum of the values at the indicators of the subsets of S
  (Möbius inversion over F₂). ✓
- If the linear part has rank ρ, the values F_z(r) fill an affine space y₀ + B·t, t ∈ F₂^ρ. Then
  v_s(y₀ + B·t) = C·v_s(t), so the lifted rank is ≤ N_s(ρ); and it equals N_s(ρ) because the
  coordinates of t are affine in y. For ρ ≤ h: ≤ N_s(h). ✓ (Script G2: equality in every case.)

## 3. (A3), (A4) Choosing y

- Lemma with D = d = N_s(h): a space S of dimension ≤ N_s(h)² containing the lifted values of
  every z of rank ≤ h. If N_s(k) > N_s(h)², take φ ≠ 0 vanishing on S; P(y) = φ(v_s(y)) is a nonzero
  multilinear polynomial. For an inclusion-minimal monomial T of P, P(1_T) is the sum of
  the coefficients of the subsets of T, which is 1 (if the constant term is 1, T is
  empty and y = 0). ✓
- For z of rank ≤ h: P(F_z(r)) = 0 for all r, so y is never produced. For z of rank ≥ h + 1 every
  word has probability ≤ 2^(−h−1). Union over 2^h values of z: ≤ 1/2. ✓
- Script G3 (h = 3, k = 10 < 16 and h = 2, k = 6 < 9; tape width 5; s = 2; planted low-rank and
  random): returned dimension 0 to 34 against the bound 49 (8 to 15 against 16); y is
  never produced by a low-rank z; every other z has probability ≤ 2^(−h−1); the exact sum over
  z is at most 0.031.

## 4. (A5) Arithmetic

(k/s)^s ≤ C(k, s) ≤ N_s(k) and N_s(h) ≤ (e·h/s)^s for 1 ≤ s ≤ h, so k > e²·h²/s suffices; 8 > e². For fixed
ε > 0, s = ⌈8/ε⌉ gives k ≥ ε·h² in polynomial time. For h = n², s = ⌊n/log₂ n⌋: k > 8n³·log₂ n, with
tables of size n^(O(s)) = 2^(O(n)). ✓
Exact least k with N_s(k) > N_s(h)² (script G4):

| h | s = 1 | s = 2 | s = 4 | s = 8 | s = h/4 | s = h |
|---|---|---|---|---|---|---|
| 100 | 10,201 | 7,143 | 4,476 | 2,531 | 791 | 202 |
| 1000 | 1,002,001 | 707,815 | 451,352 | 264,329 | 8,307 | 2,002 |

At s = 1 this is k ≥ (h+1)², one better than 20343309 because the offsets are absorbed.
The gain at small s is modest (a factor √2 at s = 2). At s = h the threshold is 2h + 2,
but the tables are then exponential. For n = 64 (h = 4096, s = 10): least k = 3,698,297
against h² = 16,777,216, with 2⁹⁸ parameters.

## 5. (A6) A smaller family? (mine, unsure)

- On the output side any N_s(h)² + 1 monomials suffice, for instance all monomials of
  degree ≤ s on a subset of the outputs. That shrinks the tables but does not allow
  larger s.
- The binding cost is on the parameter side: d = N_s(h) coefficients in z, and the rank
  bound D = N_s(h) is attained (section 2). With a 2^(O(n)) clock and h = n^a this caps s at
  O(n/log n) whatever is done on the output side. To go further one needs a lift whose
  dependence on z has few parameters; I do not have one.
- The lemma's bound D·d was far from attained in the small runs (34 of 49). Whether
  lifted families satisfy a better bound than D·d is open to me.

## Script

`squarefree.py`: G1 lift identity; G2 rank; G3 selector end to end; G4 arithmetic.
`lemma_core.py`: the 20343309 algorithm (from project 174).
