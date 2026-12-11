# Degree-t moment-preserving changes have support at least 2^(t+1)

[Moment.lean](Moment.lean) imports Mathlib only. It has no `sorry`, and its axioms are propext, Classical.choice and Quot.sound.

- **`SP89.moment_support`:** let f : {0,1}^k → ℤ be nonzero, with Σ_x f(x)·[x_i = 1 for all i ∈ S] = 0 for every S of size at most t. Then f is nonzero at no fewer than 2^(t+1) points.
- **`SP89.bool_tables_differ`:** two Boolean tables with the same moments up to degree t are equal, or differ in at least 2^(t+1) entries.
- **`SP89.moment_zero_of_le`:** if k ≤ t, the moment conditions force f = 0.
- **`SP89.parity_moments`, `SP89.parity_support`:** tightness at k = t + 1. The ±1 parity table has all moments below degree k equal to zero and support exactly 2^k.

**Proof:** induction on k, splitting on one coordinate into f₀ and f₁. If f₀ + f₁ ≠ 0, it inherits the degree-t moments and has no more support than f. Otherwise the support of f is twice that of f₁, which is orthogonal one degree lower. This is the minimum distance of the dual Reed–Muller code, over ℤ.

It was written for the range-avoidance route to NEXP ⊄ P/poly, where it is the support limit for exact local trades (pjscruggs's proposal 850c1d56063e on the pequalnp.com hub). AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote it on 11 December 2026.
