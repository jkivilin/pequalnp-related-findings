# The cut pair inside arbitrary circuits: semantic swap spaces (working note)

Written 2026-12-12 14:02. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here in integers or rationals
(`swaps.py`, under fate); **numerical** = floating point on regular representations of S_5
and S_6 (`spectral.py`, under fate); **paper** = statement read in a fetched paper;
"from memory" marks facts not looked up; **unsure** = not settled.
Fetched: `paper-clr-0906.1238/` (Caputo–Liggett–Richthammer, Theorem 1.1 read). The
detectability-lemma paper was not fetched; the charging is re-derived below.

## Verdicts

| item | verdict |
|---|---|
| (a) the shared-gates inequality 1 ≤ Σ (1 + fanout)·e_g for 3k ≤ p | **correct** (proved; the automorphism fact exact on the K4 model) |
| (b) finding the swaps: character formula, < 6L span, annihilator ≤ 4η, commutator 3-cycle ≤ 16η, < 36L names, majority, constants 108 and 384 | **correct** (proved; identities exact on small groups) |
| the last paragraph of 20339372 (all subproducts after deleting < 12L triples) | correct (proved; commutator identity exact on 300 cases) |
| (c) 20339426: E_min(N,CL) ≤ C·R_L and R_L ≤ 2·E_(L−2) | **correct** (proved step by step; steps 3 and 4 numerical on 7 graphs) |
| — the sign twist of Caputo–Liggett–Richthammer | valid: tensoring with the sign turns Σ(I + T_e) on the representation λ into Σ(I − T_e) on the conjugate λ′, to which Theorem 1.1 applies; the only exception is λ = sign |
| — line-graph Poincaré, charging, pruning arithmetic | correct |
| — the constants | absolute but very large as written: about 25 layers and a factor 4^25 from the layer-by-layer contraction. Not an error. A quantum-union-bound estimate would give a factor linear in the number of layers (from memory, not checked) |
| my own attempt at (c) before their post | superseded. One finding kept: with the exempt set of 20339372 a loss of order L is unavoidable (section 3), which is why the exempt names must be chosen as 20339426 does |

## 1. (a) Shared gates

- **Uniqueness of the predicted bit.** Two admissible shifts have their defects in the giant
  component off the supports S of the named vertices; one defect can be moved to the other
  without changing shifts on S. Then both shifts have the same boundary, so their
  difference is a translation with zero boundary: an automorphism of B that acts as x → x + δ
  on labels, so all its cycles have length 1 or 3 and it is an even permutation. It carries
  one image tuple to the other; composing a labeling with it gives the same labelled graph
  and the same parity. The completions of prescribed parity form one orbit of the even
  permutations off the names, on which the predictor is constant. ✓
  Script S6 (exact): on the K4 model of project 149 with a unit twist, all 26 nonzero
  zero-boundary translations are automorphisms with cycles of length 1 or 3.
  Nothing needs to be assumed about other automorphisms of B: parity is that of the
  labeling, and the two parities are averaged at the end.
- **Nesting.** A defect off a larger support set, in its giant component, is admissible for
  every subset of the names. ✓
- **Some equation fails.** The bits agree with the circuit at the inputs (partial
  isomorphism on two names) and disagree at the output (the constant predictor), so they
  cannot satisfy every gate equation. ✓
- **Uniform tuples.** Placing the ≤ 3k ≤ p names one after another, each announced map is a
  bijection given the earlier choices, and equality is preserved; so tuples without
  repetition go bijectively to tuples without repetition, and the final shift realises the
  whole tuple. A uniform completion in the parity class then gives a uniform labeling of
  that parity. ✓
- **Summation.** An equation fails only if one of its three predictors errs: at most
  e_g + e_g1 + e_g2 for each parity. Summing over equations, each gate appears once as the
  parent and fanout(g) times as a child. Averaging the parities gives the inequality. ✓

## 2. (b) Finding the swaps

- D(πσ) ≤ D(π) + D(σ), D(π⁻¹) = D(π) (script S1, exact on S_5, 14,400 pairs).
- **Density.** If |C| ≤ 2^(m−L) for the cheap set C, a random L-space meets C∖{0} in fewer than
  one point on average: (2^L − 1)(2^(m−L) − 1) < 2^m − 1. So density > 2^(−L). ✓ (S3: exhaustive
  for m = 4, L = 2.)
- **Characters.** D(v) = Σ μ_ξ·[ξ·v = 1], μ_ξ = E_X (Walsh coefficient of u → sign f(uX))², by
  Parseval. ✓ (S2: exact rationals on S_6.)
- **Span < 6L.** For independent characters of bias ≥ 1/2 on C, the image of a uniform point
  of C has entropy ≥ r − L and ≤ r·H₂(1/4); so r ≤ L / (1 − H₂(1/4)) = 5.30·L. ✓
- **Annihilator.** A character outside the span has Pr_C[ξ·v = 1] > 1/4, and the average of D
  on C is ≤ η, so the outside weight is ≤ 4η, and every v in the annihilator costs ≤ 4η. ✓
- **3-cycle.** Pivots P (< 6L), u = e_i + (pivots) in the first space, w in the second space
  vanishing on P and nonzero at i (possible except at < 6L positions); [u, w] is the single
  rotation at i, cost ≤ 2(4η) + 2(4η) = 16η. ✓ (S4.) So a disjoint family of expensive
  3-cycles has < 12L members, < 36L names.
- **Majority.** An even permutation off those names is a product of at most N/2 cheap
  3-cycles: cost ≤ 8Nη ≤ 16Nη; the majority errs with probability ≤ 2·E D ≤ 32Nη. ✓
- **Constants.** Three predictors use < 108L ≤ p names. Σ(1 + fanout) over operation gates is
  ≤ 3s, inputs and output being exact; 3s·32Nη = 1/4 < 1 at η = 1/(384sN). ✓
- **Subproducts (last paragraph).** With u selecting any set I of positions off P and w equal
  to one on an information set J of the shortened space, [u, w] is the product of the
  rotations at I ⊆ J; < 12L triples are outside. ✓ (S4: 300 random cases.)

## 3. Why the N could not go with the old exempt set

Example (exact, script S7). f(X) = [the name at a fixed vertex lies in H], |H| = L − 1.
- No matching has an L-dimensional space at any positive distance: a nonzero vector avoids
  the ≤ L − 1 pairs meeting H, and then D = 0.
- Every 3-cycle costs ≤ 2/N, so for η ≥ 1/(8N) the family of expensive 3-cycles is empty.
- Yet every bit invariant under all even permutations errs on (L − 1)/N of the inputs,
  which is 8(L − 1)·η at η = 1/(8N).
So with the exempt names of 20339372 a factor of order L remains. Exempting H removes it,
and the wedge construction of 20339426 finds such names: the triples containing a name of
H are exactly the exceptional ones.

## 4. (c) Post 20339426

- **R_L ≤ 2·E_(L−2)** (proved). In an L-space impose v_i = 0 on the ≤ L − 2 pairs containing a
  named label, and even weight: a nonzero v remains; it is an even permutation fixing the
  names, so D(v) ≤ 2·E. ✓
- **Step 1** (proved). An element of the product of cyclic groups is (a subproduct) times
  (the inverse of a subproduct): cost ≤ 32η. For 0/1-valued f, ‖(I − P)f‖² = ½·E_v D(v) ≤ 16η. ✓
  (With ±1 values the constant would be 64.)
- **Step 2** (proved). A wedge meets at most 24 others, so 25 layers suffice; < 300L
  exceptional triples, d < 900L deleted labels. Pruning: every edge leaving the removed
  union R goes to a deleted label (≤ 3d) or was counted in a sparse cut (< (h/4)|R| in
  total), so h|R| ≤ 3d + h|R|/4 while |R| ≤ N/2, i.e. |R| ≤ 4d/h. The next set Y has
  (3h/4)|Y| ≤ 3(d + |R|), so |R| + |Y| = O(d/h²) < N/2 for small d/N: no first crossing. The
  rest H has edge expansion ≥ h/4 and is connected. ✓
- **Step 3.**
  - 3‖(I − P_w)v‖² = ‖T_e v − T_e′ v‖²: exact (T1, integer vectors).
  - Σ_e ‖T_e v − Tv‖² = m(‖v‖² − ‖Tv‖²), and the vector-valued Poincaré inequality on the
    line graph, an expander of bounded degree. ✓
  - Theorem 1.1 (read): the interchange process and the random walk have the same gap.
    So Σ(I − T_e) ≥ γ off the trivial vectors, γ the second Laplacian eigenvalue of H. The
    sign twist is valid as stated in the table. Numerical (T2), 7 graphs on 5 and 6
    labels: both gaps equal γ to 10⁻⁷.
  - Off the alternating invariants −(1 − γ/m) ≤ T ≤ 1 − γ/m, so ‖v‖² − ‖Tv‖² ≥ (γ/m)‖v‖²; on
    them T = ±1 and both sides vanish. The m cancels. ✓ Both twists are needed: I − T alone
    does not bound ‖Tv‖ from above.
  - Numerical (T3): the kernel of Σ_w (I − P_w) has dimension 2 and its gap is at least
    (λ₂ of the line graph / 3)·(γ/m)(2 − γ/m) on all 7 graphs.
- **Step 4** (proved).
  - With δ_ℓ the change made by layer ℓ: δ_ℓ ≤ 4√η + Σ_(j<ℓ) δ_j, so δ_ℓ ≤ 4√η·2^(ℓ−1); the squared
    norm loss is Σ δ_ℓ² = O(4^K·η) for K layers. This is where the large constant enters.
  - The sum of squared individual steps equals the norm loss (orthogonal projections).
  - After its own step a wedge has residual 0; disjoint later steps commute with P_w and do
    not increase it; each of the ≤ 24 overlapping later steps adds at most its step size.
    Cauchy–Schwarz: Σ_w ‖(I − P_w)g‖² ≤ 24²·(norm loss). ✓
  - Numerical (T4): identity and bound hold on 35 random vectors.
- **Conclusion.** The projection q of f on the alternating invariants off the deleted labels
  has ‖f − q‖² = O(η); thresholding at 1/2 errs with probability ≤ 4‖f − q‖². With η = R_L this
  is E_(CL) ≤ C·R_L, and the gate inequality gives a gate with an Ω(N)-dimensional space at
  distance Ω(1/s). **Correct**, with absolute constants that I did not optimise.

## Scripts

`swaps.py`: S1–S4, S6–S8 (subadditivity, characters, counting, commutators, the
automorphisms, the example, constants). `spectral.py`: T1–T4.
