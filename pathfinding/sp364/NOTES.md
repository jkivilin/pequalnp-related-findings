# SP364 notes: Xiao's G_b in our Lean chain

Source: Xiao, arXiv 2612.22450 v1, local copy
`side-project349_workdir/papers/arxiv_2612.22450.txt` (page numbers are the printed pdf pages).
Ramírez–Rider–Virág is cited only as Xiao prints it; the local copy of that paper was not read.
No repository and no web source was opened.

All Lean is in `lean/GUEChain.lean` (namespace `SP364`); `lean/Weighted.lean` and `lean/Gb.lean`
hold stages A and A–C alone.

## Definitions next to the paper

**G_b** (p. 2, §2.1): "Call the vertices of the complete graph on [b] centers. Replace center i by
a path (i,1) → (i,2) → ··· → (i,b). For i < j add the cross edge (i,j) → (j,i)."
Lean: `Gb b` (vertices `Fin b × Fin b`, 0-based), `lexOrient b` (path edges forward, cross edge
`(i,j) → (j,i)` for `i < j`), `Gb_connected`, `Gb_degree` (≤ 3), `Gb_edges` (`2m ≤ 3b²`).

**t(c), h(c)** (p. 9, (5.1)): "Integrate c along the path of each center, setting its first vertex
potential to zero ... For i < j, set h_ij(c) = c_{(i,j)→(j,i)} − t(c)_{i,j} + t(c)_{j,i}."
Lean: `tPot`, `tOf` (path integration from `(i,0)`), `hQ`, `hOf` (antisymmetric array with zero
diagonal). The three properties used later: `hOf_cob` (c + Bᵀg changes h by g_{i0} − g_{j0}),
`hOf_pert` (changing ≤ L entries of c changes h only on rows/columns of a set of ≤ L centers),
`hOf_surj`/`hOf_fibres` (h is a surjective group map; all fibres have equal size, so a uniform c
gives a uniform h).

**A(h)** (p. 9): "Draw a Hermitian b by b matrix Z with independent entries above the diagonal
distributed as (X + iY)/√(2b), and diagonal entries distributed as X/√b ... A(h)_ij = Z_ij ζ^{h_ij}
(i < j), A(h)_ii = Z_ii."
Lean: `wAdj q Z h` (stage A); `gueMeasure b` = product of `N(0, 1/b)` (diagonal) and
`N(0, 1/(2b)) ⊗ N(0, 1/(2b))` (each pair `i < j`), `gueMat b`, `gueLaw b` = its image on
matrices. "For fixed h this is a normalized GUE matrix": `wAdj_law` (the law of `A(h)` is
`gueLaw b` for every antisymmetric `h`, from `rot2_preserving`).

**(5.2)** (p. 9): "1 ≤ λ1, ‖A‖op ≤ 4, λ1 − λ2 ≥ b^{−3/4}." **(5.3)** (p. 10): "‖v‖∞ ≤ b^{−1/2} log b,
#{i : |v_i| < b^{−1/2−1/100}} ≤ b^{1−1/100}."
Lean: `SpecEv b L gap mu eps0 K A` (one explicit event on one matrix: unit top eigenvector, the
two norm bounds, the quadratic-form bound with gap, mass ≤ mu on every 4L coordinates, at most K
coordinates with `|v_i|² b < eps0²`). `HypGUE b L gap mu eps0 K δS := gueLaw b {A | ¬SpecEv} ≤ δS`.
It mentions no graph, labeling or decoder. We use the mass form `Σ_{i∈J}|v_i|² ≤ mu` of the first
part of (5.3), which is what the proof of Lemma 5.1 uses ("loses at most 12‖v_K‖²").

**Lemma 5.1** (p. 10): "Suppose A′ agrees with A off the rows and columns in I, |I| ≤ L."
Lean: `lemma0_rc`, `lemma0_count_rc`, `aligned_close_rc`, `theoremB_core_rc` (hypothesis
`∀ i j, i ∉ I → j ∉ I → A' i j = A i j`).

**Lemma 5.2** (p. 11): "There are at most (1+qm)^L ... perturbations." Lean: the union runs over
`EPert` (perturbations of c), `card_EPert_Gb : ≤ (1 + 2b²(q−1))^L`, in `gb_prob`.

**Decoder, proof of Lemma 4.1** (p. 12): "s(c) = [(t(c)_{i,j} + a_i(h(c)))_{i,j}]."
Lean: `gbDecoder b q Z L α e c x = tOf c x + wDecoder q Z L α e (hOf c) x.1`;
`gbDecoder_equivariant` is (4.1); `gb_good_of_W` gives (4.2) from goodness of the array decoder.
The decoder is our 360/361 decoder (maximiser after deletions, gauge classes, rounding), applied
to `A(h)`, not a transcription of §5.4.

**Lemma 4.1** (p. 7, "a fraction 1 − o(1) of all labelings are good") and its use (p. 8,
Proposition 3.2 with D = L): `gb_half` (some Z, α, e make at least half of all labelings good),
then `SP362.lemma42` and `SP363.prop32` in `gb_chain`.

**Section 2.2** (p. 3): the proof system is 363's `Refutation` (our reading, unchanged).

## Stage F: what is proved about the Gaussian matrix

- `specEv_of_eig`: (5.2) as eigenvalue statements + (5.3) for the moduli of Mathlib's top
  eigenvector ⇒ `SpecEv` (deterministic, spectral theorem).
- (5.3), p. 10: "the squared moduli before normalization are independent mean-one exponentials".
  `deloc_prob` proves (5.3) for `α/‖α‖` with explicit failure `delocBound` (Hoeffding on counts,
  exact complex Gaussian tails, union bound) under `DelocNum`.
- `‖A‖op ≤ 4` (p. 9): `bnd_prob`, failure ≤ `normFail b = 2·121^b·exp(−(92/25)² b/2)`
  (1/5-net of the unit sphere by a volume argument, `x*Ax ~ N(0, ‖x‖⁴/b)` from the
  characteristic function).
- `λ1 ≥ 1` (p. 9): `top_prob`, failure ≤ `topFail b`. Test vector `(1, (11/10)u + (1/5)v)` with
  `u = w/‖w‖` (w the column below the corner) and `v = Bu − (u*Bu)u` (B the minor): `test3`.
  Probability inputs: unitary invariance of the Gaussian Hermitian matrix (`conjL_preserving`,
  via `charFunDual` and the Frobenius norm), independence of the first row/column from the minor
  (`splitL_preserving`), chi-square lower tail (`chi_lower`, Chernoff), Fubini (`G_prob`).
  Hence **HypNorm is proved** (`hypNorm_holds`).
- Remaining: **HypGap** (λ1 − λ2 ≥ gap with probability ≥ 1 − δG; Xiao: RRV Theorem 1.1 and
  Proposition 3.5, or Proposition B.1) and **HypHaar** (moduli of the top eigenvector have the law
  of `α/‖α‖`; Xiao p. 10: "the law of its top eigenspace is unitarily invariant ... Thus the moduli
  ... have the law of independent standard complex Gaussian moduli divided by their Euclidean
  norm"). HypHaar includes a.e. measurability of the moduli map, because Mathlib's
  `Measure.map` of a non-AE-measurable function is not zero.

## Findings

1. **Section 5 needs more than our 360 theorem.** 360's `lemma0`/`theoremB_core` assume `A'`
   differs from `A` only inside `I × I`; Lemma 5.1 changes whole rows and columns. The 360 proofs
   only use agreement on `Iᶜ × Iᶜ`; re-proved as `*_rc` (stage A). The verbatim 360/361 theorems
   are unchanged.
2. **q = 2 needs nothing new (stage G).** `theoremB_core_rc` holds for `q ≥ 2` (360 had `3 ≤ q`);
   `gb_chain` and its variants take `2 ≤ q ≤ 3`, so q = 2 uses the same complex matrix (ζ = −1).
3. The union bound runs over perturbations of c (≤ (1+2b²(q−1))^L), not over all row/column
   changes of h.
4. **Constants.** With gap = b^{−3/4}, δF = 1/4 (tools/nonvac.py, logs/nonvac_F.txt), using the
   parameters proved in `deloc_prob` (r1² = 1/2, t1 = 1/10, r2² = ln(40b), t3 = 1/400,
   eps0² = 1/(400 r2²), K = b/200, mu = 4L r2²/(r1²(e^{−1/2} − 1/10) b), delocBound ≈ 0.025):
   `GbNum` is empty for b ≤ 10^60; largest admissible L ≈ 227 (q=2) / 100 (q=3) at b = 10^70,
   3614 / 2578 at 10^80, 9.2e5 / 6.5e5 at 10^100, 1.5e18 / 1.0e18 at 10^200. The conclusion
   `L < 100(p+1)((p−1)⌈4 log(4S+4)⌉)^d` is trivial for L < 1800, so the theorem says something
   from about b = 10^80. Xiao's L = ⌊b^{1/100}⌋ is admissible wherever GbNum is non-empty, and
   b ≥ 10^6000 is far beyond what our inequalities need. With Xiao's exact second part of (5.3)
   (eps0 = b^{−1/100}, K = b^{99/100}) GbNum is empty up to b = 10^130 (K ≤ b/20 needs
   b ≥ 20^100). Asymptotically the binding constraint allows L up to about b^{1/8}/polylog.
   topFail and normFail are below 10^{−20} for b ≥ 10^6. Non-vacuity rests on HypGap (with an
   explicit δG at the chosen b) and HypHaar; nothing below about 10^70 is covered.
5. **The gap stays a hypothesis.** Appendix B (pp. 14–15), Proposition B.1 (gap b^{−0.77}), needs:
   (a) the Dumitriu–Edelman tridiagonal coupling (B.1) for all eigenvalues: iterated first-column
   split + unitary rotation of the minor (our `splitL_preserving` and `conjL_preserving` are the
   single step), chi tails, and Weyl's inequality for all eigenvalues (not in Mathlib);
   (b) the Hermite recurrence p_j = z p_{j−1} − ((j−1)/b) p_{j−2}, p′_j = j p_{j−1}, the Stieltjes
   bound m(2+2η) ≥ 1 − O(√η), and E λ1 ≤ 2 + O(η) (our net bound only gives 4);
   (c) eigenvalue perturbation theory at a simple spectrum (∂²λ1 = 2Σ|v_i*H_a v1|²/(λ1 − λi)),
   Gaussian integration by parts with second differences and Fatou, and Euler's identity for the
   homogeneous λ1. (c) has no Mathlib support. Estimate: several thousand lines; not attempted.

## Readings and choices

- 0-based indices; the corner of path i is `(i, 0)`.
- `SpecEv` asks for one unit eigenvector v of λ1 with the stated properties; `topMod` uses Mathlib's
  `eigenvectorBasis` (moduli do not depend on the choice when λ1 is simple).
- `GbNum` collects the numeric side conditions of stage A–C in one predicate; `gb_chain*` quantify
  over all of 363's `Refutation` objects for the Tseitin CNF of `G_b` with every charge.
