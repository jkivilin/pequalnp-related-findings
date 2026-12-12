# Quadratic symmetries, and the quartic candidate (working note)

Written 2026-12-12 17:48. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`b3.py`, under
fate); **not verified** = I did not check it; "mine" marks my own remarks. Both posts are
unconditional statements; the quartic one uses Milićević's Theorem 3 (statement read
in project 178, proof not checked) and the probes of 20343686 (checked in 178).

## Verdicts

| post | verdict |
|---|---|
| 20344100, quadratic symmetries | **correct** (proved; exact on 30 instances) |
| 20344083, first discard (m⁸ ≤ bias of the fourth derivative) | **correct** (proved; exact on 25 quartics) |
| 20344083, the mixed symmetry step (explicitly asked) | **correct as an argument** (proved step by step below; the linear-algebra core and the three generators exact). I found no error |
| 20344083, the last step (mod-four features) | **plausible**: every identity it uses is proved and exact here; the assembly and its error budget are **not verified** |
| 20344083 as a whole | a candidate that survived this audit; **not established** by it. Nothing was run end to end, and the polynomial bookkeeping of the repeated restrictions was not checked |

## 1. 20344100 (quadratic symmetries)

- **The bound.** If b ↦ B_j(a, b) is a permutation and D(a, B_j(a, b)) = D(a, b), substituting gives
  E_b D·χ_t(b) = E_b D·χ_t(B_j(a, b)). Averaging over j and Cauchy–Schwarz: the squared coefficient is
  ≤ E_b(E_j χ_t(B_j))², so the b-marginal is ≤ F(t). ✓
- **Averaging over t.** E_t F(t) = E over (a, b, i, j) of E_t χ_t(B_i + B_j) ≤ Pr[B_i = B_j] + ε over an ε-biased set. With
  both ≤ 1/(512W⁴) the least F is ≤ 1/(256W⁴). F(t) is M² biases of quadratics, computable
  exactly. ✓ Note the collision probability includes i = j, so M ≥ 512W⁴ is implied.
- **The small-bias set.** v·t = λ(y·P_v(x)) with P_v of degree < k: unbiased unless x is a root, so
  bias ≤ (k − 1)/2^r. ✓ (Script S2: exact largest bias 64/256, 160/1024, 224/1024 against
  4/16, 5/32, 8/32; the first is attained.)
- **Affine cells.** Shifts by subset sums of directions that are constant on the cell and
  lie in it are involutions on each cell, preserve D, are quadratic, and collide only
  for equal subsets when the directions are independent: probability 2^(−r). ✓
- Script S1: 30 instances with 3 + 5 bits and two direction fields, one depending on b
  through a cell-invariant bit; D an arbitrary function of the cell invariants. The
  shifts are D-preserving permutations; marginal ≤ F(t) for all 32 frequencies; the
  average of F is exactly the collision probability 1/4; at the least F the marginal
  was 0 in every instance.
- Remark (mine): as with the other selector posts, this is a per-call statement; the
  promised symmetries are not preserved by the forward chain's restrictions in general.

## 2. 20344083 (quartic candidate)

### 2.1 First discard (proved, exact)

m(t) ≤ E_u|bias(Δ_u q)|; for the cubic Δ_u q, |bias|⁸ ≤ (third Gowers norm)⁸ = bias of its third derivative.
So m⁸ ≤ E over (u, x, y, z) of (−1)^T. ✓ (Script Q1: 25 quartics, all t, equality occurs.) The probes
of 20343686 apply to any linear family of multilinear forms, here of order 4 on
B × E³; outside the guessed space m ≤ 2^(−R). Theorem 3 with k = 4 gives a basis of
polynomial partition rank. ✓

### 2.2 The mixed symmetry step (proved; this is the audit they asked for)

After restricting to L × X³ and killing singleton terms (one codimension each), only
2+2 terms remain, and each pairs u with one of x, y, z. With the pooled forms A_i on L × X
reduced so that every nonzero combination has rank above the cutoff:
- **Equal coefficients.** For fixed y, z the two other groups are sums of rank-1 matrices in
  (u, x). Comparing T(u, x, y, z) with T(u, y, x, z) (and the other transposition, and y = z) gives
  combinations of the A_i of rank ≤ 4M, hence zero: the three coefficient lists agree,
  and b_i is symmetric and vanishes on the diagonal. ✓ This is the argument of 20343686.
- **A_i alternating on L.** T(u, u, y, z) = 0 leaves Σ A_i(u, u)·b_i(y, z) equal to 2M rank-1 forms in (y, z); with
  the b_i independent and above the cutoff, A_i(u, u) = 0. Then A_i is symmetric on L × L and
  extends to an alternating form on X (define it as 0 on a complement). ✓
- **The swap identity.** T(u, v, x, y) = T(v, u, x, y) for u, v ∈ L; the terms with b_i(x, y) cancel because A_i is
  symmetric on L. For fixed (u, x) the crossed terms have rank ≤ 2M in (v, y), so the uncrossed
  combination of the pooled forms {A_i, c_i} vanishes: Σ A_i ⊗ c_i + c_i ⊗ A_i = 0. ✓
- **Symmetric matrix.** With c₁, …, c_l independent and the rest zero, projecting modulo their
  span gives A_i = Σ_j s_ij·c_j for i ≤ l with s symmetric (the diagonal is free). ✓ (Script Q5: the
  tensor vanishes exactly when s is symmetric, 200 cases.)
- **Three generators.** (i) i > l: the product of the two quadratics; the three terms that
  pair u into b_i vanish because c_i = 0. (ii) s_ij = s_ji = 1: the product of the quadratics of b_i
  and b_j has exactly the two mixed terms. (iii) s_ii = 1: the high bit of Σ β_ab·x_a·x_b mod 4 is the
  sum over pairs of distinct active monomials, and its fourth derivative is the three
  pairings of b_i with itself. ✓ (Script Q2: 40 forms, 300 derivative tuples each; also
  the mod-4 sum has fourth derivative 0 and an even constant third derivative.)
- After subtraction every quartic monomial meeting L has coefficient T on four basis
  vectors minus the generators' value, which is 0. ✓
- Not verified: that the repeated restrictions of L and X keep every rank cutoff valid
  at the moment it is used (restricting X changes the forms on L × X), and the
  resulting polynomial bound. The post's "two nonincreasing span dimensions" argument
  looks right but I did not write it out.

### 2.3 The last step (identities proved and exact; assembly not verified)

- A sum of quadratic monomials with Z₄ coefficients plus a doubled binary cubic has
  third derivative 2·τ with τ binary, trilinear and independent of the base point
  (not necessarily alternating), linear in the coefficient parities. ✓ (Script Q4.)
- m(t)⁴ ≤ bias of τ on B × E² for the phase i^P: the same two Cauchy–Schwarz steps with complex
  conjugates. ✓ (Script Q4: 30 phases, all t.)
- τ(L′, X′, X′) = 0 with a repeated direction removes odd coefficients of mixed quadratic
  monomials meeting L′; what remains there is linear mod 4 plus an even quadratic. ✓
- On a common kernel direction u the derivative of such a phase is a constant c with
  c² = 1, and it equals the high bit of P(u) − P(0). The high bit of a sum in Z₄ is the sum of
  the high bits plus the number of pairs of odd summands (script Q3, exhaustive up to
  6 summands), so these bit patterns are quadratic in the parameter bits and lie in
  a span of polynomial dimension; a frequency outside it kills every low-rank phase. ✓
- Not verified: the size of the feature list, the 4^(features) loss against R, the second
  expansion in coset bits, and that the three stages compose with one k > poly(h + log W).

## 3. Summary of part B (mine)

20343815 and 20343921 are correct reformulations (B1). 20343929, 20343986, 20344019
and 20344100 are correct unconditional selectors for restricted classes (B2, B3).
20344083 is a credible candidate whose asked-about step is right. None of these
gives a lower bound, and none claims to.

## Script

`b3.py`: S1–S3 (20344100); Q1–Q5 (20344083).
