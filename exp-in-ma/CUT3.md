# cut3 (the proof system for a second-level language): plan

Nothing of cut3's machine side is built. `Primes.lean` (`prime_misses`) is the one new proved
piece. Tags: [proved] in the folder; [plan] worked out here, not checked.

## The statement

`cut3 : ∀ L, Sigma2Form L → HasProtocol L` (see `CUT.lean`): polynomial-time queries `Qf`
that do not depend on answers, a polynomial-time decision `V0`, an honest prover language `O`
in EXP, acceptance on 2/3 of the random strings with `O`, on at most 1/3 with any language.

## Design decisions [plan]

1. **No ∃ and ∀ operators are needed; the plain sum-check is enough.** `x ∈ L ↔ ∃ y1 ∀ y2 R`.
   The prover's first answers are the bits of `y1`. What is left is a coNP statement,
   `∀ y2 R(x, y1, y2)`. Cook-Levin (merged `npHard_SAT`) turns its negation into a CNF `φ`
   depending on `(x, y1)`, and the claim is that `φ` has no satisfying assignment: the sum of
   `aCNF φ` over the cube is 0 (`aCNF_eval` [proved]). `sumcheck_sound` [proved] is the whole
   soundness argument; Shamir's operators of `Arith.lean` are not used.
2. **Small primes instead of one large prime.** The sum is a count between 0 and `2^m`. By
   `prime_misses` [proved], if it is not 0 it is nonzero modulo some prime of any set of more
   than `m` primes. The verifier runs the sum-check modulo every prime in a range `[B0, B]`
   with `B` polynomial. Then every number in the protocol is below a polynomial and can be
   written in unary: field arithmetic is `nAdd`, `nMul`, `nMod` of the Words calculus, and a
   prime is recognized by trial division (`wForall`). No certificate of primality and no
   arithmetic on long numbers.
   - Needed: more than `m` primes in `[B0, B]`. From Mathlib's central binomial lemmas
     (`Nat.four_pow_le_two_mul_add_one_mul_central_binom`, `Nat.factorization_choose_le_log`
     and the factorization of `centralBinom`): `4^n ≤ (2n+1) (2n)^(π(2n))`, which gives
     `π(2n) ≥ n / log₂(2n)` roughly. Not yet proved.
   - `B0` must be at least `9 m d` for the per-prime soundness (`d` the degree bound).
3. **Soundness needs one good prime only.** If the count is not 0, at the prime that does not
   divide it the claimed sum 0 is false and `sumcheck_sound` bounds the accepting challenge
   vectors by `m d p^(m-1)`. Completeness is perfect at every prime.
4. **Values, not coefficients.** In each round the prover gives the values of its polynomial
   at `0, …, d` (numbers below `p`, each as a count of true answer bits, as `sv` in
   `Meyer.lean`). The verifier interpolates at the challenge (Lagrange; inverses modulo
   `p` by search). The bridge to `sumcheck_sound`: the values define a polynomial over
   `ZMod p` (`Lagrange.interpolate`), and the verifier's unary arithmetic computes its value.
5. **Random field elements from bits.** A challenge is `k` random bits read as a number and
   reduced modulo `p`, with `2^k ≥ m p`. The map from bit strings to challenge vectors has
   fibers of at most `⌈2^k / p⌉^m` strings, so the accepting bit strings are at most
   `(1 + 1/m)^m m d / p` of all: below 1/3 for `p ≥ 9 m d`. This is a counting lemma like
   `card_pre_le` of `CUT.lean`. Not yet proved.
6. **The honest prover as one language.** Queries cannot depend on answers, so the honest
   prover fixes `y1` itself: the first `y1` in lexicographic order with `∀ y2 R` (as `first_exists` in
   ../kannan/Kannan.lean). A query carries `x`, the prime, the round, the challenges so
   far, the index of the value and of the bit, and a padding `1^(n^k)` so that the query is
   long enough for the exponential padding trick: the language is decided by a polynomial-time
   function of the exponentially padded query (as `oracle_exp` in `Meyer.lean`), which
   does the brute-force sums with `wRange` over ranges up to the padding length.
7. **The final check.** The verifier evaluates `aCNF φ` modulo `p` at the challenge point. It
   needs the clauses of `φ` from the house code `Search.encodeCNF` (pairs of bits: digit, end
   of literal, end of clause) and a product over the clauses modulo `p` (an iteration).

## Parts and my size estimates [plan]

| Part | Content | Lines |
|---|---|---|
| P1 | primes in a range: the count of primes below `2n`; trial division in the calculus | 250 |
| P2 | bits to field elements: the counting lemma | 150 |
| P3 | unary arithmetic modulo `p` against `ZMod p`: sums, products, interpolation | 400 |
| P4 | parsing `encodeCNF` in the calculus; evaluating `aCNF` modulo `p` at a point | 600 |
| P5 | the verifier `V0`, the queries `Qf`; the relation is polynomial-time | 400 |
| P6 | the honest prover: canonical `y1`, partial sums by brute force; its language is in EXP | 700 |
| P7 | completeness and soundness; assembly into `HasProtocol` | 500 |

About 3000 lines. P4 and P6 are the ones I am least sure of: P4 depends on how the merged
Cook-Levin output can be read back (I have not studied `L_lib_896`'s formula layout), P6 on
writing nested exponential sums as polynomial-time functions of a padded input.

## An alternative for P4 worth checking first [plan]

`Meyer.lean` already turns a run of a house machine into local checks on a table
(`Valid2`). For a polynomial-time `R` the table has polynomially many cells, so its bits could
be the Boolean variables directly and the checks the clauses, without going through
`encodeCNF`. The checks compare whole words (heights in binary), which do not arithmetize
with low degree as they stand; with heights and times in unary and one variable per
(time, value) pair they would. I have not worked this out.
