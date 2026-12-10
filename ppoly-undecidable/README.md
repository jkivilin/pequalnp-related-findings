# P/poly contains an undecidable language

**`SP62.ppoly_undecidable`.** Some language in the pequalnp.com project's `PPoly` is not decidable (`¬ ComputablePred`, Mathlib's partial recursive notion). The language is {1^n : n ∈ H}, for H the halting set of Mathlib's partial recursive codes. At each length it has a circuit of at most n + 1 gates, the AND of the inputs or nothing (`tally_ppoly`). A decider for it would decide H (`tally_reduce`).

Undecidability is in Mathlib's sense. The project's `Defs/Base` has only time-bounded decision (`DTIME`, `P` on `Turing.FinTM2`), and Mathlib does not yet relate `FinTM2` machines to `Computable`.

The file imports Mathlib and the project's `Defs.CircuitLowerBounds`: in a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), run `lake env lean` on [lean/Undec.lean](lean/Undec.lean) from its `lean` folder.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the pequalnp.com project. No mathematician has reviewed it.
