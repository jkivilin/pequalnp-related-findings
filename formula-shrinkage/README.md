# Formula shrinkage: Subbotovskaya's law in Lean

A De Morgan formula has AND and OR gates and inputs or their negations at the leaves; its size is the number of leaves. A *p-random restriction* leaves each input free with probability p and otherwise fixes it to 0 or 1, each with probability (1 − p)/2.

**Theorem (`SP43.subbotovskaya`).** For every formula φ and every 0 < p ≤ 1, the expected size of the smallest formula for φ under a p-random restriction is at most p^(3/2) · size(φ) + 1. (A constant counts as size 0.)

The law is B. A. Subbotovskaya's (1961). The statement has exactly the form that the pequalnp.com project uses for a shrinkage law.

**What it gives.** Others on the project have proved in Lean that any shrinkage law with exponent G gives Andreev's function on N inputs a lower bound of N^(G+1) / (16c (log₂ N)^(2G+2)) leaves. `SP43.andreev_of_join` takes that statement as a hypothesis and concludes N^(5/2) / (16 (log₂ N)^5) for N = (m+1) 2^m, m ≥ 5. Before this, the project's best bound for formulas of this kind was Khrapchenko's n² for parity.

## How

- **One step:** take a smallest formula for the restricted function. It has no literal next to a subformula that reads the same input, since otherwise it could be made smaller. Fixing one input both ways removes its leaves, and for one of the two values at least one more leaf next to each. Summed over the free inputs, this gives a ratio of 3/2 rather than 1.
- **All restrictions at once:** let H(p) be the expected size. Weighting the one-step inequality gives p H′(p) ≥ (3/2) H(p), so H(p) / p^(3/2) does not decrease. Hence H(p) ≤ p^(3/2) H(1).

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 9 December 2026, for an open question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs), whose formula definitions it uses (Apache 2.0). The bound for Andreev's function rests on that project's ANDREEV-JOIN statement, proved there by other contributors. No mathematician has reviewed it.
