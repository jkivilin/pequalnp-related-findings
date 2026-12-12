# Unconditional Fourier child selectors: quadratic, cubic and local-map layers (working note)

Written 2026-12-12 17:43. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here by enumeration (`fourier.py` H6,
`cubic.py`, `local.py`, under fate); "mine" marks my own remarks. All three are
unconditional statements. They rely on the lemma of 20343309 (checked in 174) and, for
the cubic case, on the triangular algorithm of 20343483 (checked in 176).

Common frame: b is the next k-bit block, a all other bits. The b-marginal of f at t is
m_f(t) = E_a[(E_b f(a, b)·(−1)^(t·b))²] = 2^(−k)·Σ_u (−1)^(t·u)·E[f(x)·f(x + u)]. For every prefix p, μ(pt) ≤ m_D(t). A t
with m_D(t) ≤ 1/(256W⁴) is never forbidden, since a forbidden child has μ(pt) ≥ 1/(128W⁴).

## Verdicts

| post | verdict |
|---|---|
| 20343929, quadratic layer, k > h(R+1) | **correct** (proved; exact at scaled R on 12 instances) |
| 20343929, "does this address the restricted-class question?" | **yes**: selection is deterministic and reads only the quadratic layer, while the masses encode arbitrary acceptance probabilities (their example is exact) |
| 20343986, cubic layer | **correct as far as I can check** (proved). It **sidesteps** the degree-3 problem I named in 176; it does not slip there. Exact: the fourth-power inequality, the coset averaging, and the last stage at scaled size. The triangular compression itself was not rerun for trilinear forms |
| 20344019, local maps with overlapping contexts | **correct** (proved; exact on 6 instances). The shared context causes no problem: the independence used is over the frequencies t_i at each fixed a |

## 1. 20343929 (quadratic layer)

- **One phase.** For q_β = β·Q, E_(a,b)(−1)^(q_β(x) + q_β(x + u)) is the bias of an affine function with linear
  part uᵀ·M_β, so only u in the left kernel of M_β survive, and there the derivative is a
  constant c_β(u), linear in u. So m_β(t) = 2^(−rank M_β) if t·u = c_β(u) on the kernel, and 0 otherwise. ✓
- **The cover.** The lemma with d = h, D = R gives V ⊆ F₂^k of dimension ≤ R·h containing every
  column space of rank ≤ R. Every u ∈ V^⊥ is in the left kernel of every low-rank M_β.
  dim V^⊥ ≥ k − R·h > h, so the h-bit vectors of the individual differences at the origin
  have a dependency: a nonzero u with c_β(u) = 0 for every low-rank β. With t·u = 1 every
  low-rank phase has marginal 0 at t; every other phase has ≤ 2^(−R−1). ✓
- **The outer function.** At fixed a, D(a, ·) = Σ_β Ĥ_a(β)·(−1)^(q_β), Σ Ĥ_a(β)² ≤ 1; Cauchy–Schwarz and averaging
  over a give m_D(t) ≤ Σ_β m_β(t) ≤ 2^h·2^(−R−1) ≤ 1/(256W⁴). No promise on H. ✓
- Script H6: h = 1, 2 and R = 1, 2 with k = h(R+1) + 1, planted low-rank and random
  quadratics, 4 outer functions each including dependence on a. Low-rank combinations
  have marginal exactly 0 at t; D's marginal is ≤ 2^(h−R−1) (largest observed 0.043).
- Their example: μ(1s) = density(P)/4 exactly (40 cases). ✓
- Remarks (mine):
  - For a *linear* layer k > h suffices, with marginal exactly 0 (part B1, section 6).
  - The subclass D = H(Q₁, …, Q_h) is closed under the forward chain's linear restrictions,
    so there the whole reduction runs unconditionally. No lower bound follows: with
    h < k, blank-versus-dense for H(Q) is decidable within the same time by
    enumerating H and computing the joint distribution of h quadratics.

## 2. 20343986 (cubic layer)

- **Fourth power.** m_β(t) ≤ E_u|bias(Δ_u q_β)|, so m_β(t)⁴ ≤ E_u bias⁴; a quadratic has bias² ∈ {0, 2^(−rank)}, so
  bias⁴ ≤ 2^(−rank) = E_(x,y)(−1)^(T_β(u,x,y)). ✓ (Script K1: 40 random cubics, all t; equality occurs.)
- **Why 176's obstacle does not arise.** In 176 the payload was a *vector* of quadratics,
  and the object was the trilinear form λ·B_u(x, y). I said a degree-3 payload would need a
  4-linear form. Here the phase is a *scalar* cubic, whose third derivative is again a
  trilinear form, linear in the parameter β. The triangular test and the matrix-space
  compression of 176 are statements about such families and use only linearity in
  each slot (the slots may have different dimensions: in 176 the two tape slots were
  intersected only at the end). So the post reuses the same order-3 machinery. Its
  last sentence (degree 4 has a real issue with 2+2 partition terms) agrees with my
  176 remark.
- **Parameters.** (3/4)^(16R) = 2^(−6.64R) < 2^(−4R); relevant β have fewer than 9.7R active diagonals;
  more than 16R·h triples trigger the Vandermonde restart; discarded β have bias ≤ 2^(−4R),
  so m_β(t) ≤ 2^(−R) for every t. Codimensions are polynomial: with 176's count, at most
  256R²h³ + 512R²h⁵ per slot. ✓
- **No cubic monomial meeting L.** T_β(L, X, X) = 0 and symmetry: in coordinates on a coset
  v + X, the coefficient of a squarefree cubic monomial is T_β on three basis vectors, zero
  if one is in L. The L-dependent terms are quadratic, with coefficients of degree ≤ 2
  in the c coset bits (the pair coefficients are affine in v, the linear ones
  quadratic). So they lie in a linear family of dimension ≤ h·(1 + c + c²). ✓
- **Last stage.** 20343929's construction on that family gives one L-frequency τ with
  marginal ≤ 2^(−R) for each member, in particular for each (β, coset). L-free factors have
  modulus 1 and drop out. For any extension t of τ: m_β(t) ≤ (L-marginal at τ) = average of
  the coset marginals, since all B-marginals are ≥ 0 and shifts in L keep the cosets. ✓
- Scripts K2 (60 phases: B-marginal ≤ L-marginal = coset average) and K3 (30 planted
  cubics, W = 8, dim L = 5, one coset bit, R = 1: chosen frequency has coset marginal ≤ 2^(−R)
  on both cosets, exactly 0 in 41 of 60; B-marginal ≤ 0.078).
- Not rerun: the triangular compression for a trilinear family with three different
  slots. I rely on the 176 check and the observation above.

## 3. 20344019 (local maps, overlapping contexts)

- **Product bound.** At fixed a, D(a, ·) lies in (all functions of the unused bits) ⊗ ⊗_i S_i(a),
  S_i(a) the functions of G_i at that context. So the squared t-coefficient is at most
  ‖D(a, ·)‖²·Π_i λ_i(a, t_i), λ_i the squared norm of the projection of the character. Averaging
  over a: m_D(t) ≤ E_a Π λ_i. The fiber formula is that projection; its mean over t_i is
  (number of fibers)/2^(d_i) ≤ 1/2. ✓
- **Potential.** For every fixed a, the X_i = λ_i(a, t_i) − mean_i(a) are independent over the choice
  of the t_i, mean zero, bounded by 1. So E_t(Σ X_i)^(2q) ≤ C_q·m^q for each a, hence on average.
  **This is the whole dependence on the shared context**: the randomness is in t,
  not in a, so overlaps among the A_i are irrelevant. ✓
- **Derandomization.** Conditional expectations keep the potential ≤ C_q·m^q. Each of the
  m^(2q) terms depends on a through the union of ≤ 2q contexts (O(q·n) bits) and on ≤ 2q
  frequencies, so it is computed exactly in 2^(O_q(n)). ✓
- **End.** Markov: Pr_a[Σ λ_i > 3m/4] ≤ C_q·m^q/(m/4)^(2q) = O_q(m^(−q)); elsewhere Π λ_i ≤ (3/4)^m by the
  arithmetic–geometric mean. With m ≥ n^ε and ε·q > 4c + 1 this is below 1/(256W⁴). ✓
- Script `local.py`: 6 instances (5 context bits, 4 blocks of 2 bits, contexts of 3
  overlapping bits, one unused bit, arbitrary H). Marginal ≤ E_a Π λ_i for all 1,536
  frequencies; potential never increases under conditional expectations (q = 1, 2);
  the Markov bound and the final bound hold; pair terms computed on the union of two
  contexts equal the full average.

## 4. What these give (mine)

- They are genuine unconditional algorithms for classes where the quantity the
  criterion talks about (prefix masses) is as hard as general acceptance
  probabilities. That answers the question asked in 20343815.
- In all three the outer function H is untouched, and the class is defined by a
  displayed layer at the current block. The forward chain of 20343815 changes the
  block and applies linear restrictions; only H(Q₁, …, Q_h) with low-degree Q is closed
  under that, and there the conclusion is obtainable directly. So none of this
  yields a lower bound, as the posts do not claim either.

## Scripts

`fourier.py` H6 (quadratic layer, comparison example, linear layer); `cubic.py` K1–K3;
`local.py` M1–M3; `lemma_core.py` (the 20343309 algorithm, from project 174).
