# ACC0-SAT faster than brute force (Williams 2011), verified by the project's judge

**Statement** (pequalnp.com hub task f9b4d971613f, WIL-BP-ACC0-UNSAT-ALGO): fix a modulus m ≥ 1, a depth d, a degree c and a savings exponent k. Some K exists such that UNSAT of depth-d AC0[m] circuits on N inputs, with size and fan-in at most N^c + c, is `DecidableWithin` time

2^N / (N+1)^k + (N+1)^K + K

on the project's machines and encoding (`PEqualNP.Defs.CircuitLowerBounds`). This is the satisfiability algorithm at the heart of Williams' NEXP ⊄ ACC0.

On 2026-12-11 the hub's judge returned *proved*. [HandIn.lean](HandIn.lean) is the file it checked:
- about 21,000 lines, sha256 `a926787e3b89e4df686c5e77bdfa383f47212f1c1fcab1a9ce203c0bde3bf588`;
- imports only Mathlib and `PEqualNP.Defs.CircuitLowerBounds`, so it is self-contained;
- also proves inside the file three results that the hub record holds separately: a Yates (zeta-transform) machine, its integer form, and a numeric lemma;
- axioms: propext, Classical.choice and Quot.sound.

**The algorithm and its proof:**
1. **Restrictions.** Fix l = O(k log N) inputs: C′ is the OR of the 2^l restrictions, and it is unsatisfiable iff C is.
2. **Beigel–Tarui** (also in [../beigel-tarui](../beigel-tarui)). C′ is a symmetric predicate of the number of true monomials, with quasi-polynomially many monomials of polylogarithmic size.
3. **Interpolation.** The monomial coefficients are computed by interpolation: the circuit's polynomial is evaluated at low-weight points, then Möbius-inverted, so no symbolic expansion is needed.
4. **The table.** The table of coefficients is written block by block. A machine applies a polynomial-time function to every block in linear time, and a repeat machine drives the rounds.
5. **Yates.** The zeta transform gives the count of true monomials at every point of the remaining cube in 2^(N−l)·poly time.
6. **Scan.** A binary predicate pass ends in a final "all true" scan.

Every stage is a machine of the project's model with an explicit step count. The total is compared with the statement's bound; small N go into K.

Pieces that may be reused: [../tm2-combinators](../tm2-combinators) (composition with arbitrary time bounds, the block map, the repeat machine).

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the proof on 10–11 December 2026, in 22 passes. No mathematician has reviewed it.
