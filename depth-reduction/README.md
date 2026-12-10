# Circuits to depth O(s log log s / log s)

**`SP59.pv`, `SP59.pv_log`.** Every circuit of AND, OR and NOT gates of fan-in at most 2 with s ≥ 1 gates has an equivalent circuit of the same kind, on inputs of each length n, whose depth d satisfies ⌈log₂(s+1)⌉ · d ≤ 4s (⌊log₂ ⌈log₂(s+1)⌉⌋ + 1) + 2⌈log₂(s+1)⌉. That is roughly d ≤ 4s (log₂ log₂ s + 2) / log₂ s + 2. The new circuit is exponentially large; only its depth is bounded.

The proof cuts an r/k share of the wires with Valiant's depth reduction ([valiant-rigidity](../valiant-rigidity)), guesses the values on the cut wires, and checks every guess with formula trees of small depth. Paterson and Valiant (1976) get depth O(s / log s); the log log factor here is not removed.

## Checking it

The file imports Mathlib and the pequalnp.com project's `Defs.CircuitLowerBounds`. In a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), run `lake env lean` on it from its `lean` folder.

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs). No mathematician has reviewed it.
