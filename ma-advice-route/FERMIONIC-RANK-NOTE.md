# An exponential fermionic rank obstruction for the indexed selector (working note)

Written 2026-12-12 18:53. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here exactly (`fermion.py`, under fate;
ranks modulo a prime for the pivot test); **numeric** = floating-point linear algebra
with explicit matrices (same script); **read** = statement and proof read in the
fetched paper (`paper-wei-2610.02172/`, arXiv v1, Appendix B.1.a); "mine" marks my own
remarks. Unconditional. The hub proposal (event 860435, `hub-events/`) was read; its
Lean lemma `outwardPivots` was not compiled here.

## Verdicts

| item | verdict |
|---|---|
| (A1) bias and collision bounds for the list | **correct** (proved; exact over GF(16)). The bias bound is loose: the true bound is (number of y-blocks − 1)/2^(n/2), attained |
| (A2) **the pivot argument** | **correct** (proved; exact on 22 random instances, 632 columns) |
| (A3) Wei et al., Lemma 13 | **applies** (read): rank F_p(G) = C_(n,p) for every nonzero pure Gaussian state of either parity and p ≤ n; the bound r·C_(n,p) extends to border Gaussian rank by lower semicontinuity (their Eq. B18). Numeric check on 4 and 5 modes |
| (A4) **the disconnected-site Walsh extension** | **correct** (proved; numeric with explicit Majorana matrices on 6 modes). "Grows by at most four" must be read as a factor of 4 |
| the count, rank ≥ 2^(n−o(n)) | **correct** (proved) |
| (A5) the meaning | agreed (mine): the obstruction is a property of the list, so a rank test in such frames cannot be the selector |

## 1. (A1) The list

- A nonzero linear form on the tape is Tr(c·x) + Tr(y·P(x)) with P of degree at most the number of
  y-blocks minus 1. Averaging over y leaves the roots of P; if P = 0 the form is Tr(c·x) with
  c ≠ 0, balanced. So |bias| ≤ (blocks − 1)·2^(−n/2) ≤ R·2^(−n/2). An affine bijection of the bits permutes
  characters up to sign, so the bound holds in every affine basis. ✓
- Collision on an n-set S: 2^(−n)·Σ over characters on S of bias² ≤ (1 + R²)/2^n. ✓
- Script G1 (n = 8, GF(16)): largest bias 16, 32, 48, 48 out of 256 for R = 12, 16, 18, 20,
  equal to the root bound in each case; for R = 16 the worst of the 12,870 n-sets has
  collision probability 0.0181 ≤ 0.0195 = (1 + 2^n·bias²)/2^n. At this size the post's own
  bounds (R/16, (1+R²)/2^n) exceed 1, so they are not tested, only the sharper forms.

## 2. (A2) The pivot argument

Setting: ψ supported on ≤ 2^k tapes, nonzero on H; F a set of f frozen sites such that
every support point agreeing with a centre h on F differs from h in ≤ f places.
- **Frozen sites exist.** A difference set of size > f is missed by a random f-set with
  probability < e^(−f²/R); there are ≤ 2^(n+k) pairs; f² ≥ (k + n + 1)·R suffices. ✓
- **Columns.** For an n-set S and an orientation σ, the product of a_i or a_i† over S maps |x⟩ to
  ±|x ⊕ 1_S⟩ if x agrees with σ on S and to 0 otherwise. It is a combination of degree-n
  Majorana monomials, so its image of ψ lies in the column space of F_n(ψ). ✓
- **Pivot.** For a centre h take x_h in its fibre with the largest w(E), E = x_h ⊕ h. For S avoiding
  E and F and σ = h on S, the row x_h ⊕ 1_S has the entry ±ψ(x_h) ≠ 0, because a row has one source.
- **Other columns on that row.** If the column (T, τ) is nonzero there, its source
  y = h ⊕ 1_((E∪S)⊕T) is a support point in the fibre of h (flip sets avoid F). Then
  w(E) + w(S) = w(E ∪ S) ≤ w((E∪S) ⊕ T) + w(T) ≤ w(E) + w(T): the first step because E ∪ S ⊆ ((E∪S) ⊕ T) ∪ T, the
  second by the maximality of E. So w(T) ≥ w(S). Binary weights determine the set, so
  equality gives T = S, and then the source is x_h and τ = σ: the same column. ✓
- **Independence.** In a dependence among retained columns take one of largest flip
  weight; no other column of the dependence reaches its pivot row, so its coefficient
  is 0. ✓ (This is the hub lemma `outwardPivots`: its hypotheses sep, free, diag, orient
  and extreme are exactly the five facts above.)
- Script G2: 22 random instances (8 to 10 sites, n = 2, 3, supports with near
  neighbours of the list so that E is nontrivial, Jordan–Wigner signs, integer
  amplitudes): 632 retained columns, independent in every instance (rank modulo
  2⁶¹ − 1); 19 off-pivot hits, each from a strictly heavier flip set. (18 further
  random draws were skipped because fewer than n sites remained free.)
- **Count.** Marks: ≥ 2^n·C(R − 2f, n). Multiplicities: Σ μ² ≤ 2^n·(1 + R²)·C(R, n) by the collision bound. So
  the number of distinct columns is ≥ 2^n·C(R−2f, n)²/((1 + R²)·C(R, n)). Dividing by
  C_(R,n) = Σ_j C(R, n − 2j) ≤ (n/2 + 1)·C(R, n): rank ≥ 2^n·(C(R−2f, n)/C(R, n))²/poly(n). The ratio is
  e^(−O(n·f/R)) with n·f/R = n^(1 − (a−g)/2 + o(1)) = o(n). ✓

## 3. (A3) Lemma 13 (read)

"For every nonzero pure Gaussian state |G⟩ on n modes and every 0 ≤ p ≤ n,
rank F_p(|G⟩) = C_(n,p)", where the columns of F_p are γ_J|ψ⟩ over p-subsets J. The proof shows the
image on the vacuum is the sum of the sectors with p − 2q particles, so
C_(n,p) = Σ_q C(n, p − 2q) (script G3: numeric, 4 and 5 modes, vacuum and random even and odd
Gaussian states, every p). Odd parity is covered by a reflection; the consequence
rank F_p(φ) ≤ r·C_(n,p) is stated for border rank (Eq. B18). Here n is the number of modes
(R, or R + 1 with the extra site) and p = n ≤ R, so the lemma applies. ✓

## 4. (A4) Disconnected Walsh sites

- **Factor 4.** ψ′ ⊗ (|0⟩ + |1⟩) is two terms, each a Gaussian decomposition tensored with a basis
  state; the projector is (1 + Z-string)/2 and the Z-string is a Gaussian unitary. So the
  rank is multiplied by at most 4. ✓ (G4: the projection equals the sum of the four
  images.)
- **Pairs.** X_i·(Z on the gap)·X_j = −i·γ_(2i+1)·γ_(2j) in my indexing: disjoint Majorana pairs along
  the chain B, appended site. On the projected character of x its eigenvalue is
  (−1)^(x_i + x_j + gap bits), with x = 0 at the appended site. ✓
- **Rotation.** A product of braids (1 + γ_a·γ_b)/√2, each a rotation by a quarter turn in one
  plane, moves every pair onto the standard pair of a site of B and the two
  remaining Majoranas onto the appended site. It is a Gaussian unitary of
  determinant one and touches no other site. The image of each projected character
  is then a joint eigenvector of all Z, a basis state. Its bits are an invertible
  affine function of x plus one determined bit. ✓
- Script G4 (5 sites and one appended, B = {0, 2, 3}, all 32 values of x): the operator
  identities, the eigenvalues, a single basis state after the rotation, injective
  and affine in x, commutation with Z on the untouched sites.
- With this, a vector after an affine bijection and Walsh on B has rank at least a
  quarter of the rank of a vector supported on ≤ 2^k tapes of R + 1 sites and nonzero on
  an affine image of H, to which section 2 applies with one more frozen site. ✓

## 5. (A5) Meaning (mine)

- The bound is tight (H itself has rank ≤ 2^n) and it is about the list, not about how
  hard A is: A(i, x) = 1 − [x ∈ H] has a near-linear circuit and defeats the test. So
  "find a frame where a row discrepancy has small Gaussian rank" cannot be a general
  selector.
- What the argument does not cover: frames other than affine maps followed by Walsh
  on a subset of sites (for instance Walsh followed by a second affine map), and
  approximate decompositions (the post says no norm error is claimed).

## Script

`fermion.py`: G1 list; G2 pivots; G3 Lemma 13; G4 Walsh extension. `lemma_core.py`: field
arithmetic (from project 174).
