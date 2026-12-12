# Online search under NEXP containment; density against adjacent blocks (working note)

Written 2026-12-12 10:51. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **paper** = their argument re-derived, or relying on standard theorems
quoted from memory (marked); **unsure** = not settled. No script: nothing here is a finite
computation. I read the Lean in the post statement by statement and did not compile it.

## Verdicts

| item | verdict |
|---|---|
| (a) the conditional statement (properties 1–3) | **correct** (paper) |
| the diagonal with the larger cutoff, the Lautemann step, the E_t / F_t predictor, the easy-witness step, the EXP construction | each correct |
| the adjacent-block statement on time-bounded program length | correct (paper) |
| (b) the Lean: one block, seven lemmas | the statements match the prose; list below |
| (c) can density rule out the adjacent blocks? | **no** (proved): given hard leaves, density itself forces the adjacent-block pattern, in both pricings. Excluding the pattern is therefore the same statement as "no long legal history", not an easier one |
| what density does give | (i) **every** legal history is easy: its prefix has a polynomial-size lookup circuit, unconditionally and without the easy-witness theorem (paper; uses Nisan–Wigderson reconstruction, from memory); (ii) a common program of O(log N) tapes for any N stages; (iii) forced relations between the parameters |

## 1. (a) The conditional statement

- **Diagonal.** Bounded acceptance with cutoff 2^(n³) on unary n is one NEXP language, so in EXP
  under containment; selection by description length plus previous selections; a machine
  that predicts infinitely often and is selected finitely often has a constant score and is
  charged against only finitely many times. Predictors of time 2^(O(n²)) fall under the cutoff
  eventually. Correct.
- **Verifier.** Error 1/(6R) on R coins, 2R shifts: YES is covered since 2^R·(6R)^(−2R) < 1; NO
  accepts at most 2R/(6R) = 1/3 per message. Correct. So on YES some message has an empty
  rejection set and on NO every message has a rejection set of density ≥ 2/3.
- **Predictor.** Machine M_c with tag t accepts input c iff E_t holds for side c, and accepts the
  other input iff F_t holds for side c. E_t ⇒ F_t always, so "exactly one accepts" means
  F_t ∧ ¬E_t for side c. On YES, E_t ⟺ F_t, so c is the NO side and the accepted input is the
  true one: **sound at every length and tag**. If the NO side has no history of length T, its
  last feasible t gives F_t ∧ ¬E_t (as E_t ⟺ F_(t+1) there), so M_c predicts. Tags are t < 2^n.
  Both predicates are in nondeterministic time 2^(O(n²)). Correct; this is the Lean `stop`.
- **Property 2** is the definition of a legal step. **Property 1** holds because the history
  is on the NO side; the verifier of histories need not test density.
- **Property 3.** The history verifier on (unary n, side) is an exponential-time witness
  relation; under containment every YES instance has a witness with a polynomial-size
  circuit (Williams's Lemma 3.1 with IKW; see note 124 on the numbering). Enumerating
  descriptions of n^d bits and checking each expanded history is in EXP. Correct.
  See section 3: this property also follows from legality alone.
- **Adjacent blocks.** Leaves cost ≥ n² − O(log n) (a cheaper program plus bookkeeping would
  print a solution of the first circuit of the block within 2^(n²)); the root costs ≤ n^d with
  clock 2^n; log t_H ≤ (n + 1/η)(1 + η)^H = o(n²) as C·log₂(1 + η) < 1/2; a^H > n^d. Then the
  tree lemma. Correct. The children get the larger clock, which is the right direction.
  It is a strong failure of symmetry of information for time-bounded program length:
  without time bounds the two parts cost at most the whole plus O(log).
- **The learning bound** and **the control** are correct as stated; the control is what shows
  that counting alone cannot give the algorithm.

## 2. (b) The Lean (one block, namespace Online)

| lemma | states | prose |
|---|---|---|
| `emptyRow` | if some row has no solution: reach m ⟺ survivor m | on YES, F_t ⟺ E_t |
| `allRows` | if every row has a solution: survivor m ⟺ reach (m+1) | on NO, E_t ⟺ F_(t+1) |
| `stop` | all rows solvable and ¬reach T ⇒ some i < T with reach i ∧ ¬survivor i | the exclusive tag |
| `nextPool` | the consistent codes after one more word | definition of V_(i+1) |
| `predictionLoss` | Σ_(i<T) (1 − v_(i+1)/v_i) ≤ log(number of codes) | the telescoping bound |
| `fewExceptions` | a set S of ≤ B·log(codes) stages outside which v_(i+1)/v_i > 1 − 1/B | "except at most B·s·ln 2 stages" |
| `adjacent` | leaves ≥ m and root < a^H·m ⇒ a node whose cost is ≤ a times each child's | the tree lemma |

They match. The probes in the Lean see the labelled past and the current row, as in the
prose. Not in the Lean: machines, clocks, density, the diagonal, the easy-witness step.

## 3. (c) Density and the adjacent blocks

**Why density cannot rule the blocks out** (proved).
- *Any-solution pricing* (cost of a block = shortest common program that solves every stage
  of the block online). The cost is monotone: a program for a block solves each sub-block,
  so child ≤ parent with the same clock. Density bounds it from above: for any N stages
  there are ⌊log₃ N⌋ + 1 tapes such that every stage's circuit accepts one of them (a random
  choice fails some stage with probability < 1), and "try these tapes on the given circuit"
  is a common program of (⌊log₃ N⌋ + 1)·r + O(log n) bits. So every cost lies between n² and
  (H + 1)·r + O(log n), and along any path from the root at most log_a((H + 1)·r/n²) steps can
  shrink the cost by a factor a. Whenever a^H exceeds (H + 1)·r/n², some node has both
  children within a factor a. **The pattern follows from leaf hardness and density alone**;
  neither containment nor the lookup circuit is needed.
- *Exact-output pricing.* The same holds with the root bound n^(d′) of the next paragraph,
  which again comes from density.
- Hence "no adjacent pair retains 1 − ε" implies "some leaf is cheap", i.e. some short
  program finds a solution, i.e. no legal history of that length. A theorem excluding the
  blocks for dense instances is the **same statement** as a theorem bounding the length of
  legal histories. The reformulation does not lose anything, and it does not gain anything.

**What density does give.**
1. *Every legal history is easy* (paper; Nisan–Wigderson and Sudan–Trevisan–Vadhan from
   memory). Let s be a legal history and D a circuit that is missed after s (for example the
   next circuit of a longer legal history). Consider the programs "encode s by a locally
   list-decodable code into a function on O(n) bits and output the Nisan–Wigderson generator
   on seed σ": the seed has O(n²/log n) bits for n^c output bits, the time is 2^(O(n)), the
   program has |σ| + O(1) bits. D accepts 2/3 of all strings and rejects all these outputs,
   so D distinguishes, and the reconstruction gives a circuit of size n^(d′) for s, with d′
   depending only on c. So **property 3 holds for every legal history with a successor,
   with no hypothesis and no easy-witness theorem**; containment is needed only for the
   existence of long histories. Consequences: there are at most 2^(n^(d′)) legal histories of
   each length, and F_t, E_t are decidable deterministically in time 2^(n^(d′) + O(n²)) (above the
   diagonal's cutoff, so no contradiction arises).
2. *Each circuit must reject everything describable from the past.* D_i rejects every y_j,
   j < i, every XOR of two of them, and every output of an n²-bit program on the history. So
   each D_i is a small dense circuit that avoids about 2^(n²) describable strings: a
   distinguisher for the universal generator with the history as side information.
3. *One list for the whole side.* All messages of the NO instance have dense rejection sets,
   so O(|w|) tapes hit all of them, and one program of O(|w|·r) bits solves every stage of
   every history. The common-program cost therefore never exceeds O(|w|·r), whatever T is.
4. *Forced parameter relations.* By 3, under containment |w|·r must exceed n² up to a
   constant. By the brute-force route (find a function hard for the needed circuit size
   and run Nisan–Wigderson, an O(1)-bit program), the time 2^(n²) must be too short to find a
   function hard for circuits of size about n^(2c): so c > 1 is forced, and in general the
   circuit exponent must outgrow the clock exponent. Both are consistent with the post.

**Where a route would have to go** (my reading). The task at a stage is: with n² bits of advice
and 2^(n²) steps, find an input accepted by a dense circuit of size n^c, c > 2, that was chosen
to reject all outputs of such programs. By 1 the history is useless as a source of hardness
(it is easy relative to the current circuit), and by 4 hardness cannot be found by brute
force. What remains is hardness from a nondeterministically guessed and verified object,
which is the tagged NE transducer of project 123, i.e. the separation itself. I see no use
of density that gets around this, and the control in the post shows that the counting
argument cannot.

**Unsure.** Whether the statement relativizes, and so whether any such exclusion would have
to be non-relativizing: not examined.

## Files

`DONE.md`, `PROGRESS.md`, and the given files.
