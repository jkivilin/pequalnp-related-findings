# The polynomial hierarchy collapses

**`SP71.collapse`.** If P = NP, then every level Σ_k^P of the polynomial hierarchy is contained in P. Here P and NP are the pequalnp.com project's classes on Mathlib's `Turing.FinTM2` machines (Defs/Base), `Alt` is its alternating quantifier (Defs/TimeAlt), and Σ_k^P is the class used in the project's own tasks: L is in Σ_k^P if x ∈ L ⟺ Alt k (p |x|) (λ w, (x, w) ∈ R) for a polynomial p and a relation R on pairs decidable in polynomial time.

The proof is by induction on k, collapsing one quantifier block at a time. The machine work is in three closure facts (`close0`, `close1`, `close2`), built with the polynomial-time calculus of the project's merged `Outside/L_lib_25639` and its pairing machines. The file also shows how to prove another relation on pairs polynomial-time (`bRel`, `relOfB`).

**The general collapse ([PHGeneral.lean](PHGeneral.lean), which contains the file above).** `SP74.ph_collapse`: if Σ_k^P = Π_k^P for some k ≥ 1 (Π_k^P the complements), then PH, the union of the levels, equals Σ_k^P; `collapse_general` gives Σ_j^P = Σ_k^P for every j ≥ k. The step merges two leading existential blocks after replacing a complement by a Σ_k^P form (`sigma_step`).

**Karp–Lipton ([KarpLipton.lean](KarpLipton.lean)).** `SP76.karp_lipton`: if NP ⊆ P/poly (the project's `PPoly`: fan-in-2 AND/OR/NOT circuits of polynomial size, one per length), then PH = Σ_2^P; the main step is `pi2_sub_sigma2`. The route skips SAT and Cook–Levin. For the inner relation, the padded triples (input, universal block, prefix) whose prefix extends to an accepted witness form an NP language, so they have circuits. Such a circuit finds a witness bit by bit, and the Σ₂ verifier guesses the circuit's code, runs the search with the project's circuit evaluator, and checks the result. This file also imports `Defs.CircuitLowerBounds` and `MetaComplexity.Helpers.LgpB.LgpInP` (build that module first with `lake build`).

The file imports Mathlib and the project's `Defs.TimeAlt` and `Outside.L_lib_25639`: in a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), run `lake env lean` on [PolyRel.lean](PolyRel.lean) from its `lean` folder.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, for a library question of the pequalnp.com project. A few definitions (`pairTime`, `pFst`, `pSnd`, `inP`, `inNP`) are restated from the project's polynomial-time calculus. No mathematician has reviewed it.
