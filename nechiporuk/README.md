# Nechiporuk's formula lower bound

For a block S of the variables, let c_S be the number of distinct subfunctions of f on S, over all ways of fixing the other variables.

- **`SP56.nechiporuk`.** Take disjoint blocks S_1, …, S_m with c_i ≥ 3 each. Every De Morgan formula for f with s leaves has Σ (⌈log₂ c_i⌉ + 2) ≤ 4s, which in particular gives s ≥ (1/4) Σ log₂ c_i.
- **`SP56.block_bound`, the counting step.** A formula with l ≥ 1 leaves in S has at most 16^l / 4 subfunctions on S. The induction goes through a set of functions closed under negation and constants.
- **`SP56.ed_lower`, element distinctness.** For m numbers of 2t bits with m ≤ 2^t: m (t(m−1) + 2) ≤ 4s, about n² / (16 log₂ n) leaves.

**A caution on the usual statement.** Without c_i ≥ 3 the bound s ≥ (1/4) Σ log₂ c_i is false. A block the function does not read can have c = 2, the two constants, with no leaf in it: f = x₁ with eight one-variable blocks {x₂}, …, {x₉} has Σ log₂ c_i = 8 but a formula with 1 leaf.

The theorem is É. I. Nechiporuk's (1966); see Jukna, *Boolean Function Complexity*, section 6.5. The Lean proof is [lean/Nechiporuk.lean](lean/Nechiporuk.lean): Mathlib only, with the pequalnp.com project's formula definitions inlined, and standard axioms.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs) (Apache 2.0 definitions). No mathematician has reviewed it.
