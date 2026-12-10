# Primality in polynomial time from GRH (Miller's test)

**Theorem (`SP53.miller_correct`).** Assume Bach's bound: for every n > 1, every proper subgroup of the units mod n misses some positive integer a < 2 (ln n)². Then an odd n > 1 is prime exactly when every base a with 1 ≤ a < 2 (ln n)² passes the strong probable-prime test.

Also proved: `SP53.liars_proper` (for an odd composite n the strong liars lie in a proper subgroup of the units) and `SP53.prime_passes`.

Stated, not proved: `GRH` (zeros of every Dirichlet L-function in 0 < Re s < 1 lie on Re s = 1/2, on Mathlib's `DirichletCharacter.LFunction`), Bach's theorem `GRH → BachBound` (Bach, *Math. Comp.* 55, 1990), and PRIMES in P on the pequalnp.com project's definitions.

The chain is G. L. Miller's (1976) with Bach's constant. It is a second route to PRIMES in P beside Agrawal, Kayal and Saxena (2004). It is conditional on GRH for Dirichlet L-functions, for which a 2026 Lean proof has been announced; we have not checked it. What is here is the short algebraic core.

## Checking it

The file imports Mathlib and the pequalnp.com project's `Defs` (for the statement of PRIMES in P). In a clone of [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs), run `lake env lean` on it from its `lean` folder.

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 10 December 2026, during work on the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs). No mathematician has reviewed it.
