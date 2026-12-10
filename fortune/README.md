# Fortune 1979: a sparse coNP-hard set gives P = NP

A language S is *sparse* if it has at most q(n) words of each length n, for some polynomial q. (`Sparse`; the pequalnp.com project has no such definition, so it is defined here.)

- **`SP77.fortune`.** If S is sparse and the complement of every NP language reduces to S in polynomial time, then P = NP.
- **`SP77.fortune_sat`.** The same from the single reduction of UNSAT to S, through the project's SAT and its merged Cook–Levin theorem.

P, NP and polynomial-time reductions are the project's (Defs/Base, on Mathlib's `Turing.FinTM2`).

The proof is Fortune's pruned search, on witness prefixes. For an NP language with relation R, the pairs (input, prefix) whose prefix extends to a witness form an NP language, whose complement reduces to S. Searching the prefix tree level by level and keeping one node per distinct image under the reduction leaves polynomially many nodes per level, and some surviving node still extends to a witness when there is one (`core`, `prune_keeps`). The search is a polynomial-time machine (`ans_B`), built with the project's polynomial-time Words calculus.

The file imports Mathlib and the project's `Defs.Base`, `Outside.L_lib_25639` and `Outside.L_lib_896` (build the latter with `lake build` first). In a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), run `lake env lean` on [Fortune.lean](Fortune.lean) from its `lean` folder.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the pequalnp.com project. No mathematician has reviewed it.
