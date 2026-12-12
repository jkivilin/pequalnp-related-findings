# A nondeterministic selector for every fixed degree (working note)

Written 2026-12-12 17:30. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`degree.py`, under
fate); **read** = statement read in the fetched paper (`paper-milicevic-1902.09830/`, arXiv
v2; its proof not checked); "mine" marks my own remarks. No hypothesis is used; the
result is unconditional given Milićević's theorem.

## Verdicts

| item | verdict |
|---|---|
| (a) atom → bias, p^(2^D) | **correct** (proved; exact on 244 atoms and 40 polynomial maps) |
| (b) the simultaneous probes | **correct** (proved; the Fourier step exact on 13 small families, about 199,000 coefficients) |
| (c) Milićević Theorem 3 | **applies** (read): any finite field, any multilinear form on k spaces, no symmetry assumption; constants depend on k only and are doubly exponential in k². The characteristic restriction in that paper sits elsewhere (see section 3) |
| (d) integration over characteristic 2 | **correct** (proved; I could not break it). Exact: the shuffle identity for D = 2, 3, 4; the whole step for D = 2 on 12 planted non-symmetric presentations. For D ≥ 3 the stage with vector arity ≥ 2 is checked by argument only |
| (e) recursion, union bound, verifier | **correct** (proved) |
| (f) scope | nondeterministic, explicit coefficient arrays, fixed D; P_D has degree at least doubly exponential in D² |

## 1. (a) Atom → bias

- For a set of density p, a uniformly random affine D-cube lies inside it with
  probability ≥ p^(2^D) (Cauchy–Schwarz D times). On such a cube the 2^D values are equal, so
  the D-fold derivative vanishes (D ≥ 1). For degree ≤ D that derivative is T_u(h₁, …, h_D),
  independent of the base point. So Pr_h[T_u(h) = 0] ≥ p^(2^D), and this probability is the bias
  of λ·T_u(h). Analytic rank > 2^(D+1)·e gives p < 2^(−2e). ✓
- Script E1: (i) arbitrary labelled functions on F₂³, F₂⁴ with D = 1, 2, 3: 244 atoms, bound
  holds, with equality 66 times; (ii) 40 vector maps of degree ≤ D: Pr_h[T(h) = 0] ≥ (largest atom)^(2^D).

## 2. (b) The probes

- **Soundness.** For u with f(u) = 1 the substituted tensor is the diagonal tensor, of bias
  (1 − 2^(−D))^m ≤ e^(−4·2^D·e) < 2^(−2^(D+1)·e). Substituting a linear map into a slot (injective or not)
  never lowers the bias: the bias is the probability that the form vanishes
  identically in that slot, and vanishing on the whole slot implies vanishing on the
  image. Checking the e basis tensors coefficientwise covers all u by linearity. ✓
  Script E3: diagonal bias exact for D ≤ 3, m ≤ 4; 100 random substitutions.
- **Existence.** With uniform matrices, a character γ of the N-bit array evaluates to
  (−1)^G with G = Σ_I T_(u_I)(column i₁ of slot 1, …, column i_s of slot s), u_I read off γ. G is
  multilinear in the s matrices, so its expectation is a probability, ≥ 0. ✓
  - At the target the sign is (−1)^(Σ over diagonal I of f(u_I)): positive if all u_I ∈ V.
  - If some u_I ∉ V: restricting every matrix to the single column of that multi-index
    leaves exactly T_(u_I), so the expectation is ≤ bias(T_(u_I)) < 2^(−N−1).
  - Fewer than 2^N characters can be negative, so the target has probability
    > 2^(−N)·(1 − 1/2) > 0. ✓
- Script E2, exact: all substitution matrices enumerated for D = 1 (slots 3, 3) and D = 2
  (slots 2, 2, 2), m = 2, e = 1, 2; the array's distribution transformed. All 199,168
  Fourier coefficients are ≥ 0, and "coefficient ≤ bias of T_(u_I)" holds in all 1,188,352
  comparisons (for every multi-index, which is more than the argument uses).
- Remark (mine): soundness never uses that V is the true span. A wrong guess of V
  either fails or still yields a valid answer.

## 3. (c) Milićević, Theorem 3 (read)

- Statement: for G₁, …, G_k over a finite field F and multilinear α: G₁ × … × G_k → F,
  prank(α) ≤ C·(arank(α)^D + 1) with C, D depending on k only (the paper gives
  C = 2^(k^(2^(O(k²)))) and D = 2^(2^(O(k²))) as far as the extracted text shows). The analytic rank is
  −log_|F| of the bias, which is the quantity used in the post.
- No assumption on the characteristic and none on symmetry; the spaces may differ, so
  the dual output slot is fine. The title in our brief was a guess; the paper is
  "Polynomial bound for partition rank in terms of analytic rank".
- **The char-2 caveat is real but elsewhere.** The paper's corollary for polynomials
  (its Theorem 4, sketch) assumes d < char F in order to divide by d!. That is exactly
  the step the post replaces by its own integration.

## 4. (d) Integration over characteristic 2

Setting: T = the D-fold derivative of a vector polynomial, symmetric and vanishing on
repeated arguments; a partition-rank presentation T = Σ A(x_J)·b(x_(J^c)), vector factor on J
with |J| = j < D.
- **Other slot sets.** Fix the complement arguments z of J. A term with slot set J′ ≠ J,
  |J′| ≤ j, misses a slot of J, so on (x_J, λ) it is a product over two disjoint nonempty
  slot sets: partition rank ≤ 1. Hence T(·; z) = Σ_i b_(J,i)(z)·A_i up to rank ≤ M. ✓
- **Common coefficient.** Symmetry of T gives b_J(z) − b_(J′)(z) ∈ L (rank ≤ 2M); permuting z
  likewise; two equal arguments in z make T vanish, so b_J(z) ∈ L. So the class b̄(z)
  modulo L is one multilinear, symmetric map vanishing on repeated arguments. ✓
- **Slices and subtraction.** With b̄(z_t) a basis of the attained values and β_t the
  coordinates: the slices S_t = T(·; z_t) are derivative-type tensors, and
  T − Σ_J Σ_t S_t(x_J)·β_t(x_(J^c)) has top coefficients c_J(z) = b_J(z) − Σ_t β_t(z)·b_J(z_t) ∈ L for every z. ✓
  Expanding in a low-rank basis of L, and the ≤ M error terms of each slice, gives
  terms of smaller vector arity only (a rank-1 term on (x_J, λ) leaves at least one slot
  of J on the scalar side). Term count goes from M to O_D(M²) per stage. ✓
- **No factorial.** A multilinear form that is symmetric and vanishes on repeated
  arguments is the top derivative of the squarefree polynomial with the same
  coefficients; and the D-fold derivative of g·G (degrees a and D − a) is the shuffle
  product of the two derivative tensors, because overlapping monomials drop below
  degree D. ✓ Script E4: 60 products, D = 2, 3 on all tuples, D = 4 on 3,000 random tuples.
- **j = 0 and the remainder.** T takes values in the span of the constant vectors; its
  coordinates integrate to scalars of degree D. After all subtractions the D-fold
  derivative is zero, so the remainder has degree < D. ✓
- Script E5 (D = 2, where partition rank of the order-2 pieces is matrix rank): 12
  planted instances with w = k = 26 and a presentation of 9 terms that is not symmetric
  term by term (one factor replaced by itself plus rank 2 on one slot set only, one
  redundant rank-1 factor). dim L = 2 (neither trivial nor everything); b₁ = b₂ modulo L;
  corrected coefficients in L; residual span 2 after the j = 1 stage; final remainder
  affine.
- Consistency with known obstructions (mine): over F₂ a polynomial with large Gowers
  norm need not be a function of few lower-degree polynomials (the symmetric quartic).
  The post does not claim that: its scalar multipliers may have full degree D, and only
  the *vector* side drops in degree. For a single output bit the statement is trivial.

## 5. (e) Recursion

- For u = Σ μ_b·v_b in V: F_u = Σ_b Σ_i (μ_b·g_(b,i)(r))·G_(b,i)(r) + Σ_b μ_b·R_b(r). With the brackets as new
  hidden bits u′ this is linear in u′ and of degree ≤ D − 1 in r. Then
  Pr_r[F_u(r) = y] ≤ Σ over u′ of Pr_r[F′_(u′)(r) = y] ≤ 2^(e′)·2^(−2e′) ≤ 2^(−2e) for e′ ≥ 2e. ✓
- For u ∉ V no word has probability 2^(−2e) or more, so any y is fine. ✓
- Base: degree 0, y outside a linear image of dimension ≤ e_final; this is where k > P_D(e)
  enters. ✓
- The verifier checks polynomial identities (monomials of degree ≤ 2D − 1), probes and
  size budgets; it never tests an analytic rank. Completeness holds for the true V
  with budgets from Theorem 3 and the O_D(M²)-per-stage growth. ✓

## 6. (f) Scope (mine)

- Unconditional and independent of the tape width for every fixed D, but
  nondeterministic: finding V and the presentations is not addressed (176 did D = 2
  deterministically).
- P_D: N = e·(2^(2D+2)·e)^(D+1), then Theorem 3 with k = D + 1, then squaring per stage, then D
  levels. The exponent is at least doubly exponential in D², so nothing here reaches
  degree growing with n.
- My left-kernel regime in note 174 is deterministic but needs k above about h·w^D/D!.
- Unrestricted samplers have no low-degree cut; this does not touch them, as the post
  says.

## Script

`degree.py`: E1 atom → bias; E2 Fourier step of the probes; E3 diagonal bias and
restrictions; E4 shuffle identity; E5 the D = 2 integration step.
