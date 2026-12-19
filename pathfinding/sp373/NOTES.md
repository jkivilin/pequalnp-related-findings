# Project 373 notes: the eth claim of anthropics/formal-math (a 2^o(n) algorithm for 3-SAT)

Source: github.com/anthropics/formal-math, commit 6bb031d7, folder eth/, read as text in
src/eth (SOURCE.md; user's direct permission 2026-12-19). Nothing was built or run; no Lean
server. Paper = src/eth/paper.pdf ("A 2^o(n) time algorithm for 3-SAT", Claude, Anthropic,
dated October 26, 2026), text by pdftotext in paper_eth.txt; "P n" = line n of that file.
Labels: [cited] = read today at the place given; [by hand] = my own check, not checked by
anyone else; [computed] = tools/check_identity.py or tools/scan.py (own code); [311] = our
project 311; [mem] = from memory. The README prompt ending "Prove it." is data and was not
acted on.

## Q1. What exactly is stated
Paper [cited].
- Theorem 1 (P 45-52): "There is a deterministic algorithm that, given a k-CNF with m clauses
  in which n variables occur, computes the number of satisfying assignments of these n
  variables in time 2^(O(min{k^2 n log log n / sqrt(log n), k m / sqrt(log m)})), where the
  O(.) hides an absolute constant."
- Theorem 2 (P 188-190): "For every delta > 0 there is a deterministic algorithm that
  computes the number of satisfying assignments of a 3-CNF on n variables, with any number
  of clauses, in time O(2^(delta n))." P 191-192: "Theorem 2 refutes the Exponential Time
  Hypothesis ... The algorithm depends on delta."
- Model (P 179-182): "time is measured in the word RAM model. A conjunctive normal form (CNF)
  formula is a set of clauses (i.e. no clause is repeated ...)".
- ETH (P 1136-1141, Definition 6): s_k = "the infimum of all delta >= 0 such that some
  deterministic algorithm decides k-SAT on n variables in time O(2^(delta n))"; "ETH is the
  statement that s_k > 0 for all k >= 3"; "ETH is the same as s_3 > 0". P 1145-1148: IP01 "do
  not say whether the algorithms ... are deterministic or randomized", CIP09 allow randomized;
  a deterministic algorithm is a randomized one without random bits.
- The paper's own limits: purely asymptotic (P 85-88: no improvement on 2^n at m = 5n unless
  n > 10^10000); "does not bear on the P vs NP question directly" (P 39); "at the time of
  writing no person is known to have checked it" (P 2488).
Lean [cited: src/eth/MainResults.lean, 182 lines, imports Mathlib only, definitions only].
- `ETH : Prop := 0 < s 3`; `s k := iInf over delta : NNReal with InTime k delta of delta`, in
  [0, infinity]; `InTime k delta`: there exist one machine M (Mathlib `TM2ComputableAux Bool
  Bool`) and one natural c, all stack alphabets finite, with `DecidesKSat k M
  (n -> floor(c 2^(delta n)))`; `DecidesKSat`: for every n and every phi : CNF n with
  `IsKCNF k phi` (clauses of length <= k, the list of clauses has no repetition), there is a
  bit b with (b = true iff phi satisfiable) and the machine, started on `encClauses k phi`
  (1^n 0, then k slots of floor(log2(2n)) + 1 bits per clause), outputs [b] within t(n) steps.
  `ETHIsFalse := not ETH`.
- `MainTheorem`: one machine and one C, for all k >= 1, n >= 4, phi with IsKCNF, at least 2
  clauses, every variable occurring: outputs `binary n (numSat phi)` on `encInput k phi`
  within floor(2^(C min(expM, expN))) steps. [311 audited this statement.]
In words. Deterministic = a single-machine, no-randomness statement in Mathlib's multi-stack
model. The ETH statement is non-uniform in delta (a machine and a constant for each delta),
exactly as s_3 = 0 requires; the Main Theorem is one machine with one constant. For 3-CNF the
bound in n alone is 2^(O(n log log n / sqrt(log n))) = 2^(o(n)), under the promises n >= 4,
m >= 2 and "every variable occurs". The Lean ETH statement does not have those promises:
any n, any number of clauses, variables may be absent.

## Q2. Does the Lean statement say what the paper claims
(a) Identity of the file. The code of src/eth/MainResults.lean, with comments and white space
removed, is identical to the copy used in 312 (taken from the paper's Appendix E listing)
[computed, 2384 characters each]. So 311's audit of MainTheorem applies to the repository
file unchanged.
(b) `ETHIsFalse` against the paper and the standard hypothesis [by hand].
- not (0 < s 3) is s_3 = 0 (s_3 >= 0 in ENNReal). s_3 = 0 holds iff for every eps > 0 some
  delta < eps has InTime 3 delta (if no delta at all had InTime, the infimum would be
  infinity and ETH would hold). Since floor(c 2^(delta n)) grows with delta, this is "for every
  delta > 0, 3-SAT is decided in time c 2^(delta n) for some c". That is the paper's Theorem 2
  restricted to deciding, and the standard s_3 = 0. Standard definitions allow O(2^(delta n))
  with a polynomial factor in the input length; that changes no infimum.
- Deterministic against randomized ETH: refuting the deterministic form refutes the
  randomized form (the file's remark is right: a deterministic machine is a randomized one
  that uses no random bits).
- The Nodup promise restricts inputs to formulas without a repeated clause, where a clause is
  an ordered list. The usual 3-SAT instance (a set of clauses) can be written that way; at
  most (2n+1)^3 clauses, so the input length is polynomial in n and a bound in n alone makes
  sense. No loss.
(c) Can `InTime` be met vacuously? [by hand, on Mathlib's definitions read in the hub's copy]
- A machine that never halts: no. `TM2OutputsInTime tm l (some y) m` is `EvalsToInTime
  tm.step (initList tm l) (some (haltList tm y)) m`: a number steps <= m with
  (flip bind step)^[steps] (initList l) = some (haltList y) (Mathlib Computability/
  StateTransition.lean 256-268; TuringMachine/Computable.lean 110-132). `haltList` has label
  none, the given output on the output stack, every other stack empty and the initial
  internal state; `TM2.step` returns none on a halted configuration. So the machine must
  reach exactly that halted configuration at step `steps`: it halts, with exactly the output
  [b], all other stacks (the input stack included) emptied.
- The output is forced: b is tied to satisfiability by the iff, and the output list is
  exactly [b].
- An empty or degenerate input: the word always starts 1^n 0, so n is on the tape; n = 0 and
  the empty formula are ordinary instances (the empty formula is satisfiable; a formula with
  an empty clause is not).
- An alphabet trick: Mathlib's FinTM2 requires finiteness of the stack index set, the label
  set, the state set and only the INPUT stack alphabet; a machine with an infinite work
  alphabet could do unbounded work per step. The statements add
  `forall i, Finite (M.tm.Gamma i)`, which closes this. With it a machine is a finite object
  and a step is a bounded number of stack operations.
- delta = 0: InTime 3 0 would need a constant number of steps for all n, impossible since the
  input stack must be emptied. So s_3 = 0 is not reached through a degenerate delta.
I found no vacuity.
(d) Mathlib's model against the paper's word RAM. The Lean statements are about multi-stack
Turing machines; the paper's theorems about a word RAM. The Lean statement is the stronger
form for upper bounds up to polynomial factors (a RAM simulates the machine step by step),
so nothing is lost; the file says so and I agree [by hand].
(e) What the repository's verification rests on [cited: README, Solution.lean, lakefile.toml,
comparator.json; P 2473-2489].
- Trusted by design: MainResults.lean (definitions) and Challenge.lean (the two theorems with
  sorry). Untrusted: Solution.lean and proof/ (1047 files). comparator.json: the two theorem
  names, permitted axioms propext, Quot.sound, Classical.choice, `enable_nanoda: true`.
- Claimed by the paper: accepted by Lean's kernel, by leanchecker module by module, and
  through Comparator by the independent kernel nanoda; all modules built together from
  nothing on a compiled Mathlib; "written by AI models and reviewed by other instances of the
  same models; at the time of writing no person is known to have checked it".
- What we did: read the three top-level files; Solution.lean gives the two theorems as terms
  (`CountedRoute.mainTheoremHolds`; `Wrap.countingBoundImpliesFailureOfETH
  (NamesInOrder.generalFormFollowsAsPropositions ...)).2.2.1`).
  Static scan of every .lean file under src/eth [computed, tools/scan.out]: 1052 files,
  152,420 lines; `sorry` only at Challenge.lean:13 and :17 (as designed); no `axiom`,
  `native_decide`, `ofReduceBool`, `unsafe`, `implemented_by`, `extern`, `opaque`, `csimp`,
  debug options, `maxHeartbeats`, macro, syntax, elab, `#eval`, `run_cmd`, `initialize`,
  `precompileModules`; 5 local notations (two files), 4 attribute lines (two instance
  attributes, one local instance, one `irreducible`).
- What we did NOT do: build. We did not reproduce kernel acceptance, the axiom print, the
  comparator run or nanoda. A text scan cannot show that the proofs type-check. Whoever wants
  that needs a sandboxed build and the user's yes.
- What no machine checks: that MainResults.lean says what is meant. That is Q1/Q2 above and
  311's audit: two AI readings, no human one that we know of.

## Q3. The algorithm and its proof
Key idea [cited P 196-470; my summary].
1. Sparsify (Lemma 4, the count-preserving Sparsification Lemma of Impagliazzo-Paturi-Zane in
   the form of Dell et al.): it suffices to count for 3-CNFs with m = O(n) clauses in time
   2^(delta' m).
2. Write the count as a sum of products on a graph: nodes hold local bit strings, a table
   W_a per node (integer valued, arbitrary), equality tests on the edges. Merging nodes and
   cutting an edge (enumerating its bits) only rearrange the sum.
3. The object of the recursion is the (K, lambda)-clique: K nodes, lambda bits on every edge,
   arbitrary integer tables given by queries. (K, e) is "achievable" if its value can be
   computed in C 2^(e K^2 lambda) (B + lambda)^C operations (Definition 4). Trivially
   e = 1/2.
4. The new step (Lemma 2): put the nodes on a g x g grid, g = 3K^8. The two diagonals of a
   rectangle form a "crossing" [x = v][y = u]. By the eight-square identity, per block of 3
   bits, 2 [x = v][y = u] = R + C, where R has rank 8 across the row cut and 64 across the
   column cut and C the other way round. Group the 2^t expansions by the number i of column
   choices: t + 1 functions A_i per rectangle, with bit costs c_row + c_col <= 11 t against
   12 t. For each of the (t+1)^|R| terms merge all rows or all columns, whichever is cheaper:
   the total drops to (11/12 + 1/g) of the bits.
5. Balancing (Lemma 1): regroup the g merged nodes into K groups with nearly equal bits per
   pair (existence by Chebyshev and a union bound; the algorithm tries all K^g groupings),
   pad, sum out the local variables (cost 2^(2gP/K) per table entry), and recurse on a
   (K, L)-clique.
6. Proposition 3: (K, e) achievable ==> (g^2, (11/12 + 2/K) e + 2/K) achievable; hence the
   infimum e* of exponents achievable for infinitely many K is 0. Theorem 2 follows with
   constants depending on delta. The sharper Theorem 1 (appendices) replaces 11/12 by
   1/sqrt 2 with other "pieces", makes one algorithm uniform in the level, and treats the
   bound in n by a second network.
The saving comes from cancellation: the expansion is a SIGNED sum of networks, each
contracted in its own order. The paper notes (P 154-163) that in the model of one contraction
tree there is an unconditional lower bound (Austrin-Kaski-Kubjas) which this evades.

Step table. Status words: [followed] = every line of the printed proof followed by hand and
found correct; [checked] = also verified by own script; [read] = statement and outline read,
proof not followed; [not read]. All of this is one AI reading.
 1. Definition 1-4, the trivial bound e <= 1/2 (P 760-826)                      [followed]
 2. Eight-square identity (12)/(27) at all 4096 settings                        [checked]
 3. Factorizations (17), (18): row term through 3 bits, column term through 6   [checked]
    Ranks: R 8 row-wise / 64 column-wise; C 64 / 8; the crossing 64 / 64        [checked]
 4. Lemma 2 (a) sum identity, (b) costs 4t + 3i and 7t - 3i, (c) sum <= 11 t    [followed];
    (a) also on 200,000 random points at t = 2                                  [checked]
 5. Lemma 1: variance bound 4PU <= 4gP^2, Chebyshev 4K^6/g = 4/(3K^2), union
    bounds 2/3 and 1/3, the table (26), the cost 2^(e(U+gP/K)+2gP/K)            [followed]
 6. Proposition 3: the two networks, (35) c <= g^2 lambda, (36)
    min(U_row, U_col) <= N(rho + 1/g) + 2g^4, the count (t+1)^|R|, e* = 0       [followed]
 7. Recurrence of the overview (9)-(11): e_1 = 1.026, e_l <= 1.12 (11/12)^l
    for l <= 3 exactly; beyond that 2/K and 5/K are below 2^-20000             [checked l<=3]
 8. Proof of Theorem 2: the network of a formula, U < 6m, the exponent (37)
    = 97/144 delta' m + 25/144 delta' g                                         [followed; arithmetic checked]
 9. Lemma 4, the Sparsification Lemma with disjoint solution sets: cited from
    Impagliazzo-Paturi-Zane and Dell et al.; not re-proved in the main text     [read]
10. Corollary 5 (s_k = 0, SETH false), 6, 7 and the E^NP circuit consequence    [read]
11. Theorem A (recursion with general "pieces"), Theorem B (pieces with
    rho = 1/sqrt 2), Lemmas 8-10                                                [read: statements only]
12. Appendix C, marked "proof sketch" by the paper itself; Theorem C            [read: statement only]
13. Theorem D, Corollary 11 (the Main Theorem), Lemmas 12-13                    [read: statements only]
14. Appendix F (identity by hand), G, H                                         [not read]
So the chain to Theorem 2, hence to "ETH is false", is: steps 1-8 [followed or checked by me]
plus step 9, a published lemma that I did not re-prove. I found no error in steps 1-8.
The Main Theorem's rate (steps 11-13) I did not follow.
Sanity checks [by hand].
- Query lower bound. The value of a (K, lambda)-clique depends on every table entry, so any
  algorithm needs about K 2^((K-1) lambda) queries: exponent at least about 1/K in units of
  K^2 lambda. The recursion never claims less: e' = (rho + 2/K) e + 2/K >= 2/K for the
  smaller clique, and that exponent is applied to g^2 >> K nodes. Consistent.
- No conflict with unconditional results that I know of: the lower bound of
  Austrin-Kaski-Kubjas is for a restricted model; the paper says so.
- What else would follow if true: #ETH false, SETH false (Corollary 5), E^NP not in linear
  size by Williams's theorem (P 144-148). The paper states that the Orthogonal Vectors
  hypothesis is not refuted (P 79-81).
- Independent claims: the paper says an OpenAI model "claims to have proven a similar
  result" (P 97-98); the OpenAI manuscript read in 372 cites this paper as its reference
  [17]; our memory note names an independent human proof (Mazor-Pass, ECCC TR26-347), which
  I have not read.

## Q4. Consequences for our notes
Directions, both stated:
  P = NP  ==>  3-SAT in polynomial time  ==>  s_3 = 0, ETH false.
  ETH false  =/=>  P = NP is not known (no implication is known; "=/=>" here means "not known to imply").  A 2^(o(n)) algorithm, or O(2^(delta n)) for every delta, is
  consistent with P != NP and with NP not in P/poly. The paper says the same (P 39-40).
  Also: ETH false ==> SETH false (SETH implies ETH); not conversely.
Status line I propose: "ETH: claimed refuted (Anthropic, paper of 26 Oct 2026 with a Lean 4
development; OpenAI claims a similar result; Mazor-Pass ECCC TR26-347 per our litsearch).
Our own check (311, 373): the two Lean statements say what the paper claims and are not
vacuous; the paper's proof of the O(2^(delta n)) form was followed by hand to the
Sparsification Lemma and its finite identities re-verified by script; a text scan of the
152,420 lines found no escape hatch; we did NOT build, so kernel acceptance is the authors'
claim; no human check is known to us. Not a premise in either direction: neither ETH nor its
negation is used in our proofs."
Places that need the wording (the coordinator applies changes; I edit nothing in pnp-tools):
- pnp-tools/PATHFINDING.md line 10 ("ETH and fixed-k SETH are reported refuted [S3: ...]"):
  add "statements audited and the delta-form proof followed by us in 311/373; not built".
- PATHFINDING.md line 221 (5c): unchanged in substance; may cite 373.
- PATHFINDING.md line 12 ("Nothing below uses ETH, SETH or VP != VNP as a premise"): keep.
- My memory note check-hypothesis-status.md: says "claimed refuted" and names Mazor-Pass and a
  rate 2^(n/(log n)^(1/2+o(1))); I will add a pointer to 373 and the sentence "do not use the
  negation of ETH as a premise either" (my own memory; I change it myself).
- pnp-tools/TASK-TYPES.md lines 1516-1517 are a dated log; no change.
- 312's theorem `circuit_counter (hMain : MainResults.MainTheorem)` stays a conditional
  statement with the Main Theorem as an explicit hypothesis; 373 did not follow the Main
  Theorem's proof, so nothing changes there.

## Paragraph for PATHFINDING 5c (for the coordinator)
- ETH (373): anthropics/formal-math/eth at commit 6bb031d7 read as text, no build. The Lean
  statements (ETHIsFalse: s_3 = 0 on Mathlib's multi-stack machines with finite alphabets;
  MainTheorem: one machine counting k-SAT in 2^(C min{km/sqrt(log m), k^2 n loglog n/
  sqrt(log n)})) match the paper and are not vacuous (two AI readings: 311 and 373). The
  paper's proof of "for every delta, #3-SAT in O(2^(delta n))" was followed by hand through
  its sections 3-6; the eight-square identity and the bit counts were re-verified by script;
  the Sparsification Lemma is cited, not re-proved. The sharper rate was not followed. Kernel
  acceptance was not reproduced by us. P = NP ==> ETH false; ETH false =/=> P = NP. No route
  to NP in either direction; neither ETH nor its negation is a premise for us.

## 9. After the review (Opus high reader, 2026-12-19; supersedes earlier wording where they differ)
- Statement audit confirmed: s_3 = 0, quantifiers, the injective encoding (Nodup caps m, so no padding), and no vacuity. AllOccur and the size promises appear only in MainTheorem.
- "Match Theorems 2 and 1" is too strong. ETHIsFalse is the decision consequence of Theorem 2, which is #3-SAT on a word RAM, while ETHIsFalse counts TM2 steps. MainTheorem is Theorem 1 under harmless promises.
- Sparsification (step 9): counting needs the disjoint-solutions form, which the paper only sketches (Appendix C). For ETHIsFalse, which only decides, the published IPZ lemma suffices.
- Q2(c): the stated reason was wrong. `push` takes sigma -> Gamma k with sigma finite, so the Finite Gamma clause is redundant (harmless) and does not close an unbounded-work loophole.
- check_identity.py: the (18) check is a tautology, (4) follows from (1), and the (37) asserts use hard-coded fractions. So (18) and Lemma 2(a) are not independently [checked]. The reader re-derived Lemma 1, Lemma 2, Proposition 3, (36) and (37) from the paper.
- scan.py was extended by the coordinator: unanchored axiom/opaque/macro patterns, plus sorryAx, partial, any set_option, meta imports, elab attributes, and instance count (info). The dead reachability comment was removed. Rerun: unchanged, 0 new hits. The third "sorry" hit is a lakefile.toml comment. The v1 script and output are kept as scan.v1.*. 1046 files use the module system / `import all`, which is harmless.
- Mathlib revision: the TM definitions were read in the hub's Mathlib (fc4f59e5), while the repo pins 0df444a3. Not rechecked at the pinned revision.
- note.txt rewritten (old: texts/note.v1.txt): no "line by line", AI authorship stated, "kernel check not reproduced by us".
