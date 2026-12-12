# Extrapolation transfer, its ceiling, and the layer constant (working note)

Written 2026-12-12 14:17. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = computed here in rationals (`extrap.py`,
under fate); **numerical** = floating point; "mine" marks my own addition; "from memory"
marks facts not looked up; **unsure** = not settled. No hardness hypothesis is used.

## Verdicts

| item | verdict |
|---|---|
| (a) claim 1: Σ over internal gates of E_X\|q_g − f_g\|² ≥ 10⁻⁶ for degree d with 1 + 12d² ≤ m | **correct** (proved; weights exact for D ≤ 120) |
| (b) claim 3: D ≤ 4A and squared distance ≤ A | **correct** (proved; numerical on 1,000 sequences). It replaces the factor 4^25 of my 150 remark by a bound linear in the number of layers |
| (c) claim 2, the ceiling at degree about √N for signed reproduction | **correct** (proved) |
| their question: can averaged transfer reach linear degree? | **yes for expectations, and that is not the obstacle** (mine; from memory for one step): expectations of polynomials of degree ≤ p/2 in adjacency entries agree exactly on the two orbits. What is missing at high degree is control of first absolute moments of residuals. With amplitudes bounded by W the L2 inequality follows for d·W up to about p/14 (my 151(c), restated); without an amplitude bound, beyond degree √N: **unsure** |

## 1. (a) Claim 1

- **One twist per entry.** With all twisted graphs on the same positions, spin trees fixed
  and the helpers of a base edge assigned to its conflict slots by that edge's twist alone
  (each twist value has the same number of conflicts), an adjacency entry depends on at
  most one twist. Equal totals give isomorphic graphs (translations, project 149). ✓
- **j ≡ 1 mod 3.** Unit twist minus the indicator of a j-subset has total 1 − j. ✓
- **Polynomial in j.** After any relabelling each entry is affine in one bit x_e = [e ∈ J]. A
  polynomial of degree ≤ D in the entries is a polynomial of degree ≤ D in the bits; since
  x² = x it reduces to monomials in distinct bits of degree h ≤ D, whose average over
  j-subsets is C(m−h, j−h)/C(m, j) = C(j, h)/C(m, h), of degree h in j. (That is the role of
  "distinct": repeated bits only lower the degree.) Script X2: identity exact in 1,239
  cases; extrapolation from subset sizes 1, 4, 13 reproduces the value at the empty subset
  exactly for 8 random degree-2 polynomials (full enumeration, m = 13 and 16).
- **Weights** (script X1, exact for D = 1..40, 60, 80, 120). |w_0| = Π(1 + 1/(3i²)) < 1.646
  (the limit is sinh(π/√3)/(π/√3)); the ratio formula holds; signs alternate; the absolute
  mass is at most 2.98, so "below five" has room.
- **Relabelling.** For a fixed subset the modified graph is one labelled copy of the
  zero-twist graph, and a uniform relabelling makes it uniform on X. So the average of T
  over relabellings is (absolute mass) × Σ_g E_X e_g² < 5 × the sum, and some relabelling has
  T at most that. ✓
- **Residuals.** Both residual polynomials have degree ≤ 2d = D. At the relabelled Y point
  each equals the signed combination of its averages, so it is at most the integral of its
  absolute value against M. On X: |q² − q| ≤ |e| + e², integral ≤ √(5T) + T; the gate residual is
  ≤ |e_g| + |e_1| + |e_2| + 2|e_1 e_2|, integral ≤ 3√(5T) + T (the post's 2T is safe). At
  T = 5·10⁻⁶: 0.0150 < 1/64 (script X3). Rounding as in 20339618 then contradicts the
  separation at that Y point. ✓
- **Why no fourth power and no fanout.** Residuals are bounded in first absolute moment at
  a point, not in second moment on average; and every equation is bounded by the same
  total T.
- **Range.** D + 1 nodes up to j_D = 1 + 3D² = 1 + 12d² ≤ m. ✓
**Correct.**

## 2. (b) Claim 3

With v_(i−1) − v_i = (I − P_i)v_(i−1): ⟨(I − P_i)f, v_(i−1) − v_i⟩ = ⟨f, v_(i−1) − v_i⟩, which sums to
‖f‖² − ⟨f, v_last⟩; and D = ‖f‖² − ‖v_last‖². So D + ‖f − v_last‖² = 2‖f‖² − 2⟨f, v_last⟩ equals twice
the sum. ✓ Cauchy–Schwarz gives ≤ 2√(AD), hence D ≤ 4A and ‖f − v_last‖² ≤ 2√(AD) − D ≤ A. ✓
Script X5: 1,000 random sequences of up to 25 projections; largest D/A = 1.15, largest
squared distance / A = 1.000. With A ≤ 16η per layer this gives constants linear in the
number of layers in 20339426, as they say.

## 3. (c) The ceiling, and averaged transfer

**Ceiling** (proved; script X4). Both graphs have at most 2N edges, so the distance z to the
fixed Y point is between 1 and 4N on X, where the argument of the Chebyshev polynomial
lies in [−1, 1]. At z = 0 the value is cosh(D·arccosh(1 + 2/(4N − 1))) ≈ cosh(D/√N): 1.5 at
D = √N, 27 at 4√N, 4·10⁶ at 16√N. Any signed measure on X reproducing the value at the Y
point for all polynomials of degree D has at least that mass. ✓ So claim 1 is at the
limit of its method, up to the constant in d ≈ √(m/12).

**Averaged transfer** (mine).
1. *Expectations transfer to linear degree.* A monomial of degree D in adjacency entries
   involves at most 2D names; its expectation over a uniform labelling is a count of
   copies of a pattern on ≤ 2D vertices. Graphs equivalent in the counting logic with p
   variables have the same such counts for patterns on ≤ p vertices (through homomorphism
   counts of bounded treewidth; from memory). So E_X P = E_Y P for every polynomial of degree
   ≤ p/2, and in particular the second moments of all residuals of degree ≤ p/4 agree.
   There is no Chebyshev-type ceiling for averages below linear degree.
2. *What that gives.* Second moments of residuals are fourth moments of errors: this is
   20339618, valid for d ≤ p/8, with the fourth power and the fanout weights.
3. *What is missing.* Claim 1 needs first absolute moments of residuals on the Y side.
   |ρ| is not a polynomial, so equality of moments does not transfer it. The difference
   between the first and the second moment of a residual is exactly the mass of rare
   large values of q.
4. *Bounded amplitudes* (proved given 20339618; my 151(c)). If |q_g| ≤ W on X, composing with
   the Chebyshev-type truncation of degree m ≤ 1.75·W turns item 2 into
   Σ (1 + fanout)·E_X e_g² ≥ c/46 whenever 4·m·d ≤ p/2, i.e. **d·W up to about p/14**. For bounded
   W this is linear degree; for W ≈ √N it meets claim 1 at d ≈ √N. Claim 1 is stronger in
   one respect: it needs no amplitude bound and no fanout weights.
5. *Unbounded amplitudes above degree √N* (unsure). For arbitrary pairs of distributions
   matching moments through a high degree K, I expect the mixture obstruction of
   20339618 to survive when amplitudes are a large power of K: one needs a signed measure
   on amplitudes with a single nonzero moment among the first 2K, and its mass can be made
   small only by using amplitudes far above K² (a Chebyshev coefficient estimate). I did
   not carry this out. On the orbits the laws cannot be chosen, and I have neither a
   construction nor a proof.

So the picture is: unbounded amplitudes up to d ≈ √(m/12) (their claim 1); amplitudes ≤ W up
to d ≈ p/(14W) (item 4); the region d ≫ √N with amplitudes ≫ N/d is open.

## Script

`extrap.py`: X1 weights; X2 subset averages and extrapolation; X3 constants; X4 the
ceiling; X5 the layer identity.
