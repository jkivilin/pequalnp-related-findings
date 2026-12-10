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

## Current state

- **P1, the mathematics: proved** (`Primes.lean`). `primes_in_range m B0`: more than `m` primes
  `p` with `B0 ≤ p ≤ 2 (m + B0 + 2)^2`. With `prime_misses`: a count between 1 and `2^m` is
  not divisible by some prime of that range. Trial division in the calculus is not written.
- **P2: proved** (`Sample.lean`). `pre_card` (tuples whose images lie in a set: at most the set
  times the largest fiber to the tuple length), `mod_fiber` (a residue class below `N` has at
  most `N / p + 1` members), `succ_pow_le` (`(q+1)^m ≤ 2 q^m` for `q ≥ 2m`). Together: with
  `2^k ≥ 2 m p`, the accepting bit strings are at most `2 |Acc| (2^k / p)^m`.
- **P3: not started.** Its exact form depends on P4, see below.

## The P4 question: my answer is the table checks, not the merged formula

I looked at what the merged Cook-Levin theorem gives: `npHard_SAT` states a reduction `f` with
`x ∈ L ↔ f x ∈ SAT`. It does not say that `f x` is the code of a formula when `x ∉ L`, nor
bound the variable numbers of that formula; both would have to be taken from the internals of
`L_lib_896`, and the house code writes variable numbers in binary, so a formula with few
clauses can name huge variables. The verifier needs a dense variable numbering to sum over.

The table checks of `Meyer.lean` avoid this and reuse what is proved:

1. For the fixed relation, take the code `c` of the machine deciding its complement
   (`compile` for pair inputs), running `T = n^k` steps. Take `W` with `2^W - 1 ≥ T`: now
   `W = O(log n)`, so time words, position words and heights have logarithmically many bits.
2. The Boolean variables of the sum are: the bits of `y2`, and the bits `β f t k j i` of the
   certificate on the domain of `chk_complete'` (polynomially many: `2^W` times, `2^W2`
   positions, `nstk` stacks, a constant or `W2` bits each). A dense numbering is a mixed-radix
   index of `(f, t, k, j, i)`.
3. The polynomial is the product, over all `(t, j, u)`, of the multilinear extension of the
   Boolean check `chkInitB ∧ chkStepB ∧ chkFinalB` in the variables that check reads. Its sum
   over the cube counts the pairs (`y2`, certificate passing all checks); by `meyer_oracle`
   that is 0 exactly when no `y2` makes the complement accept. Certificates are not unique
   (bits the checks do not constrain), which is harmless: the count is still 0 or not, and
   still at most `2^m`.
4. One change to the checks is needed: `chkStepB` reads the stack entry at the position
   `pred0 (height)`, a position that depends on other variables, so the set of variables a
   check reads is not fixed. Add the top index as a certificate field of its own (as in the
   first certificate form `Cert` of `MeyerCore.lean`) with the extra check
   `j = pred0 (height) → entry at j + 1 = top index`. Then every check reads a fixed set of
   `O(W2)` variables, and its multilinear extension is a sum over `2^(O(log n))` assignments,
   which the verifier can compute.
5. The input symbols of the `y2` part enter only `chkInitB` (`el input u`), one variable per
   check.

So P3's content becomes: (a) the multilinear extension of a Boolean function of `w` named
variables, evaluated at a point modulo `p` by a sum over `2^w` assignments in unary
arithmetic, and its agreement with `mle` of `Arith.lean` over `ZMod p`; (b) products modulo
`p`; (c) interpolation of the prover's values.

## Revised parts

| Part | Content | Status |
|---|---|---|
| P1 | primes in a range | mathematics proved; trial division in the calculus open |
| P2 | bits to field elements | proved |
| P3 | unary arithmetic modulo `p` against `ZMod p`; multilinear extension by enumeration; interpolation | open |
| P4a | the checks with a top-index field: soundness and completeness again (`chk_sound`, `chk_complete'` adapted) | open |
| P4b | variable numbering; the product polynomial; its cube sum is 0 exactly when the universal statement holds | open |
| P5 | the verifier and the queries in the calculus | open |
| P6 | the honest prover in EXP | open |
| P7 | assembly into `HasProtocol` | open |

P4a is a rework of about 400 lines of `Meyer.lean`; P4b is new and is where the design can
still fail (the degree of the product in one variable is the number of checks reading it, a
polynomial, so the primes must start above `9 m d` with that `d`).

## Current state

Proved, all in `Cut3Core.lean` (it contains `Meyer.lean`, the top-index checks and `PolyCount.lean`;
`PolyCount.lean` alone is Mathlib-only):

- **P4a.** `nchkB`: the check with the top index as certificate field 4 (`tauF`) and the
  consistency check `consB`. `nchk_old`: if it passes everywhere, the old three checks pass.
  `nchk_complete`: an oracle that is right about the real run on the domain passes. The old
  soundness and completeness proofs are reused unchanged (the step check is the old one with
  the top indices as a parameter, `chkStepB_eq`).
- **P4b.**
  - `nchk_dep`: the check at `(t, j, u)` depends only on the variables in `depS` (an explicit
    list of blocks of oracle bits and at most one input variable).
  - The numbering `idx` (mixed radix; the stack number is cut at `nstk`) is one-to-one on the
    domain (`idx_inj`) and below `mTot` (`idx_lt`).
  - `good_sound`, `good_complete`, and for the concrete input (the pair of `x` and `y1`
    followed by the free variables) `Good_sound`, `Good_complete`, `Good_dep`.
  - `count_iff`: the number of assignments of the first `mTot` variables that pass all checks
    is not 0 exactly when some `y2` makes the code accept `pairB x (y1 ++ y2)` within
    `2^Wt - 1` steps.
- **P3, the algebra.** `mleL` (multilinear extension of a Boolean function of listed variables
  as a sum over assignments), `mleL_eval`, `mleL_deg`; `gprod`, `gprod_eval`, `gprod_deg`;
  `cnt`, `cnt_le`, `cnt_pos`, `sum_cnt`. For cut 3: `gPoly` (the product over all check
  instances), `gPoly_sum` (its cube sum is the count, in any field), `gPoly_deg`.

So the statement the protocol has to verify is now: the cube sum of `gPoly` is 0. With
`prime_misses` and `primes_in_range` it is equivalent to: the sum is 0 modulo every prime of a
polynomial range. `sumcheck_sound` applies to `gPoly` over `ZMod p` as it stands.

## What is left

- **P3, the verifier's arithmetic.** Unary arithmetic modulo `p` in the Words calculus and its
  agreement with evaluation in `ZMod p`: the value of `mleL` at a point (a sum over `2^|S|`
  assignments of a product over `|S|` factors), the product over the check instances, and
  Lagrange interpolation of the prover's `d + 1` values at the challenge. Needs a product
  combinator in the calculus (an iteration with a running product modulo `p`).
- **P1, rest.** Recognizing primes by trial division in the calculus.
- **P5.** The queries and the decision as polynomial-time functions. Layout decided: the same
  random bits serve every prime (only one prime's soundness is used); the prover's first
  answers are `y1`; a query carries `x`, the prime, the round, the challenges reduced modulo
  the prime, the index of the value and of the bit, and a padding.
- **P6.** The honest prover: `y1` the first block with `∀ y2`, the values of the partial sums
  by brute force on the exponentially padded query; its language in EXP as `oracle_exp`.
- **P7.** Completeness (the honest values are the values of `hg`, of degree at most `d`, so
  interpolation returns them) and soundness (`prime_misses`, `sumcheck_sound`, `pre_card`,
  `succ_pow_le`), and the assembly into `HasProtocol` with the machine of the complement
  relation (`compileBool` on the language of pairs the relation rejects) and a logarithmic
  clock `Wt`.

The parameters for P7: `Wt` with `2^Wt - 1` at least the running time and `2^Wt` polynomial;
`W2` with `2^W2 > |input| + 2^Wt + 2`; `Bc = bnd c + 1`; `I = Bc + W2`; `s0 = |y2|`.
