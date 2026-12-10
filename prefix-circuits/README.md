# Prefix computations in linear size and logarithmic depth

**`SP60.prefix_program`.** For every n there is a straight-line program with at most 2n gates and n outputs, each of depth at most 2⌊log₂ n⌋. Each gate multiplies two earlier wires. In every semigroup, on inputs x₁, …, xₙ, the outputs are the n prefixes x₁ ⋯ xᵢ. The program does not depend on the semigroup.

**`SP60.carry_prefix`.** The (generate, propagate) pairs of binary addition form a semigroup, and the carries are the generate bits of their prefix products. So with the theorem above, carry-lookahead addition has linear size and logarithmic depth.

The recursion is Brent and Kung's: multiply neighbours, recurse on the half, fill in the even positions. Ladner and Fischer (1980) give the family with depth exactly ⌈log₂ n⌉. **The adder ([Adder.lean](Adder.lean)).** `SP67.adder`: one list of at most 15n + 1 AND, OR and NOT gates of fan-in at most 2 on the 2n input bits, with an output wire for each sum bit i ≤ n, each of depth at most 4⌊log₂ n⌋ + 6, on the pequalnp.com project's `Circuit` (Defs.CircuitLowerBounds; run it in a clone of pequalnp-proofs). Each gate of the prefix program becomes three Boolean gates, and each sum bit is the XOR of the propagate bit and the carry.

The Lean proof is [lean/Prefix.lean](lean/Prefix.lean): Mathlib only, standard axioms.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs). No mathematician has reviewed it.
