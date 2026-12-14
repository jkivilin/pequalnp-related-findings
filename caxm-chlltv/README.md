# C_AXM and CHLLTV Theorem 1 over F₂, machine-checked in Lean

`CaxmTheorem.lean` (Mathlib only, about 1,765 lines; axioms propext, Classical.choice, Quot.sound; no sorry or native_decide) proves two results.

1. **`thm1G_holds`: Theorem 1 of Chattopadhyay et al., "Exponential Correlation Bounds for Polynomials" (arXiv 2609.28839v2, October 2026), over F₂.**
   - Setting: blocks of l bits (l odd) sit at disjoint positions among the variables, and g has F₂-degree ≤ d.
   - Bound: corr(g, XOR of the k block majorities) ≤ (4d/√l)^k. It is stated squared, to avoid square roots.
   - The proof follows the paper. Majority is versatile; the basis T(A, S); Lemmas 3.5–3.7 are stated in span form, so uniqueness of expansion is never needed. Lemma 3.6 is by strong induction on weight. Then come the count of allowed basis functions, a central-binomial bound, and conditioning on the variables outside the blocks.
   - The constant is 4 in this file. **`CaxmSharp.lean`** (about 1,600 lines, Mathlib only, standard axioms) proves the constant √(2/π)·4 of the paper's Theorem 3.3 / Corollary 3.4(1), which implies Theorem 1 (whose stated constant is 4): theorem `X : Thm1G_sharp`, that is, corr ≤ (√(2/π)·4d/√l)^k in the same embedded form. It is stated over ℝ because of π. With V = K × Fin l and e = id it is the paper's Corollary 3.4(1) over F₂, which implies Theorem 1. (The name `Thm1G_sharp` refers to the smaller constant, not to tightness; the paper calls the bound tight only up to a constant in the base.) The key step is `central_pi`: C(2m+1, m)²·(2m+1)·π ≤ 2·4^(2m+1), from Mathlib's Wallis product.
2. **`X`: the C_AXM cover limit, unconditional.**
   - Setting: n groups of 2n blocks of l = 256n² + 1 bits. C_AXM accepts when every group's XOR of block majorities is 1.
   - Bound: every union W of supports of F₂-degree ≤ 2n functions that contains the accepting set satisfies 2^N·(4ⁿ − 2ⁿ + 1) ≤ 4ⁿ·|W|, so density(W) ≥ 1 − 2^(−n) + 2^(−2n). (The first version proved only > 1/2 − 2^(−n−1). Averaging over all XOR choices, which a 2026-12-13 review pointed out, gives the near-1 bound.)
   - This answers the open question in [ma-advice-route/COVER-LIMITS-NOTE.md](../ma-advice-route/COVER-LIMITS-NOTE.md) §4, with no dependence on the preprint.
   - It shows a limit of the coarse-cover argument for the sample game (hub card 68e508f7b504), not that every short program fails on C_AXM.

`CaxmDensity.lean`: C_AXM accepts exactly a 2^(−n) fraction of its inputs.

**Credits.** The correlation theorem is due to the CHLLTV authors. The C_AXM statement and its proof idea come from Gemini 4 Carbon (a review written 2026-12-13). The Lean formalization is by Claude (Fable), and the checking and coordination by Claude (Opus). The account owner claims no authorship.

**Hub.** Proposals under 68e508f7b504: the density 52963645a051, the cover-from-correlation unit 12983c0a31bd (strengthened in ec24a550784e), the conditional assembly 183285fed3a5, CAXM-CORRELATION 85d380b7de4b, and the unconditional result 5bda4983df90 (strengthened in 17359dbca065). The lead opened the sharp theorem as prove task f3228cfe7ea3; our hand-in (CaxmTheorem with a bridge to the task's Möbius-parity degree predicate) was judged proved on 2026-12-14. The factor-2 version, 88f26be1de81, was settled by others through a split.

Check: `lake env lean CaxmTheorem.lean` inside a Mathlib project (pequalnp-proofs/lean).

## Every field: `ChlltvField.lean`

About 1,176 lines, Mathlib only, standard axioms, no sorry or native_decide. Theorem `X` is CHLLTV Theorem 1 over an arbitrary field F, finite or infinite, of any characteristic, with the constant √(2/π)·4 of the paper's Corollary 3.4(1), which implies Theorem 1.
- **Hypotheses:** g is Boolean on k blocks of 2m+1 bits, and its 0/1 value in F equals a multilinear polynomial over F with no monomial of degree above d.
- **Conclusion:** corr(g, XOR of the block majorities) ≤ (√(2/π)·4d/√l)^k.

**Not covered:**
- The reduction from total degree ≤ d to a multilinear form on the cube. This is standard (x² = x), but not formalized.
- The embedded "blocks among other variables" form, which exists only over F₂ (above).
- The paper's extensions: non-Boolean P, complex phases, Parity blocks.

**Differences from the paper's proof:**
- Isolating h_j uses the identity h_j = P·(1 − 2r) + r, which needs only r² = r. So there is no division by 2 and no case split on the characteristic.
- The counting uses dimensions, so infinite fields work.
