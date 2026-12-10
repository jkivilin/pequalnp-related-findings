# Valiant 1977: rigid matrices have no small log-depth linear circuits

A matrix A is (ρ, t)-rigid if every way of writing A = B + C with rank B ≤ ρ leaves C with more than t nonzero entries.

- **`SP54.depth_reduction`.** In a graph whose edges carry a depth labelling below 2^k, for r ≤ k there is a set R of at most r/k of the edges whose removal leaves a labelling below 2^(k−r). `lab_iff_paths` shows that a labelling below D exists exactly when every path has fewer than D edges.
- **`SP54.valiant_decomp`.** A linear circuit (fan-in 2, any field) with s gates and depth below 2^k computing A gives A = B + C with k · rank B ≤ 2rs and at most 2^(2^(k−r))/2 nonzeros in each row of C.
- **`SP54.valiant`** and **`SP54.valiant_explicit`.** So a rigid enough matrix has no such circuit. With explicit constants: rigid for rank 2r · cn / k and n · 2^(L/q) changes (L = ⌊log₂ n⌋) means no circuit of depth at most dL with at most cn gates.

The theorem is L. G. Valiant's (1977). The Lean proof is [lean/Valiant.lean](lean/Valiant.lean): Mathlib only, standard axioms. DONE-style lemma list: `small_classes`, `comp_lt`, `comp_lex`, `lab_spec`, `lab_iff_paths`, `depth_reduction`, `edges_card_le`, `eval_unique`, `span_decomp`, `valiant_decomp`, `nnz_le`, `valiant`, `valiant_explicit`, `changes_le`.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs). No mathematician has reviewed it.
