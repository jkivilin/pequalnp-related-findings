# Kannan 1982: for every k, Σ₂ has a language without circuits of size n^k

- **`SP72.kannan4 k`.** Some language in Σ₄ ∩ Π₄ has no circuits of size c·n^k + c, for any c.
- **`SP72.kannan2 k`.** Some language in Σ₂ has no circuits of size c·n^k + c, for any c.

Both are stated on the pequalnp.com project's classes. `SIZE` and `PPoly` come from Defs/CircuitLowerBounds: fan-in-2 AND/OR/NOT circuits, one per length. Σ_k and Π_k are in the verifier form of Defs/TimeAlt.

`kannan2` is the usual case split, done with [Karp–Lipton](../ph-collapse):
- if NP ⊆ P/poly, the Σ₄ language lies in Σ₂;
- otherwise some NP language outside P/poly already does it.

**The Σ₄ language.** The proof uses a code-block count where Shannon's count of circuits would usually go:
- **The table.** At length n it is the lexicographically first truth table that no short circuit code computes. The project's evaluator `evq` runs the codes. Such a table exists by pigeonhole, since there are fewer code blocks than tables.
- **Where the input is read.** The input picks a position in the table: its 2k+5 blocks are each read as a count of leading ones and combined as digits.
- **The quantifiers.** Four quantifier blocks of one polynomial length say "there is a first hard table, and its bit at x is 1". The same form with 0 gives the complement, so the language is also in Π₄.
- **Where circuits come in.** Only at the end: a circuit with c·n^k + c gates has a code short enough to fit a code block, which contradicts hardness.

The file imports Mathlib and the project's `Defs.TimeAlt`, `Defs.CircuitLowerBounds`, `Outside.L_lib_25639` and `MetaComplexity.Helpers.LgpB.LgpInP` (build the latter with `lake build` first). Its first part repeats [KarpLipton.lean](../ph-collapse/KarpLipton.lean). In a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), run `lake env lean` on [Kannan.lean](Kannan.lean) from its `lean` folder. Axioms: propext, Classical.choice, Quot.sound.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the pequalnp.com project. No mathematician has reviewed it.
