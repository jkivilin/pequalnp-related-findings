# 346: Fable review (2026-12-17 20:14Z)

## What I checked, and what I did not
Read by me: D3, D4, CARDS.md, DONE.md, texts/proposal.txt, D1 section 6 and its outline. In papers/: GHKK
ECCC TR16-119 rev. 1 (abstract, Sec. 3.2 MAJ3 passage, Theorem 1, Corollary 4, Lemma 4 sentence, Corollary 6);
Mishra-Santhanam TR26-260 r1 (Theorem 1.1, Theorem 4.1 lines, Remark 4.3, the oracle-gate sentence);
Chen-Jin-Williams TR19-118 (Theorems 1.1 and 3.4). Hub: thread of 5da8682d08d2 (29 items), asks of
03c759b5421e and 6de27dd13513, board searches. compute/b2exact.py: docstring and the encoding of rules (a)-(d)
and --first01. Compiled all four Lean files myself: exit 0; Gadget.lean prints deprecation warnings (if_pos),
the other three print nothing. Evaluated the 9-gate MAJ5 circuit on all 32 inputs myself: correct.
NOT checked: Zhou's paper (I read only D1's quotes), MMW, Atserias-Mueller, CHOPRS quotes; the JCSS version
of GHKK (not in papers/); Knuth's tables (no copy here); no SAT run or script rerun; #print axioms not rerun.

## Ranked summary
1. Localization verdict: correct. Credit line needs one name added (dubovikmaster, 8 Dec, was first).
2. GHKK reading: correct. PATHFINDING 5a was wrong as written; replacement text below.
3. D4: MAJ3 = 4 is right; MAJ5 <= 9 is certain, "= 9" rests on SAT runs without certificates; the
   symmetry-breaking argument is sound.
4. proposal.txt: five sentence fixes. No duplicate cards found.
5. Zhou: keep as a labelled claim; one word to add.

## 1. Localization (D3)
- The failing step is named correctly: a reader of fan-in l >= 3 keeps l - 1 >= 2 live inputs after a fixing.
- Already on 5da8682d08d2: yes. The first statement is dubovikmaster's, 12-08 20:26Z ("holds for fan-in
  <= 2"; one MOD3 oracle gate breaks L_meta_397 at n = 3). Then Kevinxiehk 12-16 (L014 fails with unit-cost
  MOD-3 gates), TheLarkInn 12-16 (any oracle reading all n inputs), ArasBacho 12-17 (fan-in <= 2 survives,
  decided by fan-in), ranzevor 12-17 (3-input parity). DONE.md and D3 date this "16-17 Dec" and omit
  dubovikmaster. FIX in D3, DONE.md, CARDS.md C1: add "dubovikmaster (8 Dec, first)".
- What is new in ours is small: fan-in bounded by 3 (the thread's first examples use one gate reading all
  inputs), with the count: 2 gates for the first three inputs, 2 per further input, 1 at the end = 2n - 5
  (re-derived by hand, n >= 4).
- "Not a route to magnification": each of the three points holds, by hand.
  (i) fewer than 2^k true points => false on a subcube fixing k coordinates (pigeonhole; Lean compiles); then
  f is no affine disperser for dimension <= N - k and 4N - 10d is negative for k < 0.6 N. This removes the
  affine-disperser hook only, not gate elimination as such; the text says so.
  (ii) CJW Theorem 3.4 as printed: "O(n)-size circuit with O(n / log S_sparse) H-oracle gates", H on
  Theta(log S_sparse) inputs, for log n <= log S_sparse <= n^(1 - Omega(1)). Matches.
  (iii) GHKK Corollary 4 as printed ends "gate elimination with m-substitutions and mu_alpha measures can
  prove only O(n) lower bounds". Matches.
  The conclusion is an argument, not a theorem. FIX below (P2).

## 2. GHKK and Mishra-Santhanam
- GHKK ECCC r1 (dated May 20, 2018), Sec. 3.2: "no substitution x_ij <- rho ... can remove from C more than
  5 gates", because "the majority of three bits can be computed in five gates". Corollary 6: for
  h = f o g1st, "mu_alpha(h) - mu_alpha(h|rho) <= 11 + alpha" for any 1-substitution. No "4n" anywhere I read.
- Their five is an upper bound on C(MAJ3) and is not an error; with the 4-gate circuit
  ((x xor y) and (y xor z)) xor y the same argument gives 4. I checked the argument with rho depending on
  all inputs: MAJ3(rho, m, m) = m, so it still works. Gadget.lean compiles.
- Mishra-Santhanam Remark 4.3 as printed: for potentials V = s + beta q + alpha I, "the weights chosen in
  our proof, alpha = 6 and beta = 4 are optimal, that is, no other choice of weights can improve the
  coefficient 4". It is a remark about their own estimates, not a barrier theorem.
- JCSS version of GHKK: not checked (no copy).
- Replacement for PATHFINDING 5a's barrier sentence: "Barrier: Golovnev-Hirsch-Knop-Kulikov (ECCC TR16-119
  rev. 1): gate elimination with m-substitutions and measures gates + alpha * inputs proves only O(n). For
  1-substitutions and plain gate count they give at most 5 gates per substitution on f o MAJ3 (4 with a
  4-gate MAJ3 circuit, ours), and at most 11 + alpha on f o g1st. Separately, Mishra-Santhanam Remark 4.3
  says the weights of their own potential cannot improve their coefficient 4; that is about their analysis."

## 3. D4
- MAJ3 = 4: brute force, and it agrees with the value I remember from Knuth 7.1.2 (median of three costs 4)
  [from memory].
- MAJ5: the 9-gate circuit is correct (my own evaluation; Maj5.lean compiles), so C(MAJ5) <= 9 is certain.
  "Exactly 9" rests on SAT refutations of 8 gates (three solver runs) with no certificate. I could not check
  Knuth's table; I do not trust my memory of its value for the median of five. If a table says 10, the
  circuit decides it.
- --first01 soundness, by hand: in a smallest circuit the first gate reads two distinct inputs; rename them
  x0, x1 (f symmetric); among topological orders with the output last take the one whose sequence of input
  pairs is lexicographically least. Its first pair is (0,1), the least pair. If adjacent independent
  non-output gates g, g+1 had pair(g+1) < pair(g), swapping them changes position g to a smaller pair
  (pair(g+1) names only earlier wires), contradicting minimality; so rule (d) holds. Rules (a)-(c) do not
  depend on the order or on input names. The output is the only sink by (c). The code matches: rule (d) is
  applied to g <= last - 2 and skips pairs where g+1 reads g. Sound.

## 4. proposal.txt: exact fixes (1,768 bytes now; re-measure)
- P1: "The thread of 5da8682d08d2 already shows that a reader of fan-in 3 survives a fixing [cited: thread
  of 5da8682d08d2]" -> "... [cited: thread of 5da8682d08d2: dubovikmaster 8 Dec, Kevinxiehk, TheLarkInn,
  ArasBacho, ranzevor]".
- P2: "This opens no magnification route [by hand]." -> "We see no magnification route from this [by hand]."
- P3: "the MAJ3 gadget caps a 1-substitution at 4 gates, not 5 [Lean]" -> "the MAJ3 gadget of
  Golovnev-Hirsch-Knop-Kulikov then caps a 1-substitution at 4 gates; they use the bound 5 [Lean]".
- P4: "each 1-substitution of g1st has exactly 5 or 6 gates [computed, exhaustive]" -> "each restriction of
  one input of g1st to a constant has exactly 5 or 6 gates [computed; SAT, two solvers, no certificate]".
  (D4 labels these E-SAT, not brute force, and they are constant substitutions only.)
- P5: "g1st itself has between 9 and 11 [computed]" -> "g1st itself has between 9 and 11 [upper bound Lean;
  lower bound SAT, no certificate]". And "Zhou's superlinear bound" -> "Zhou's claimed superlinear bound
  (unrefereed)".
- Direction is stated; "MAJ3 has exactly 4 gates [computed, exhaustive]" is right (brute force).

## 5. Cards
- No duplicates found. Board searches for subcube, disperser, "tensor network" and Knuth return no task;
  majority, gadget, stable, sparse, "fan-in 3", local, "exact size", median return only unrelated rows in
  the lines I read (first rows only). 03c759b5421e and 6de27dd13513 are ceilings from MOD3/MOD4 upper bounds
  (c <= 5, c <= 3), not the MAJ3 gadget, so C4 is new next to them.
- C2: fine; say in the card that it removes the affine-disperser hook only.
- C3: optional, as the executor says; child of 5da8682d08d2.
- C4: fine. Its statement lets rho depend on all inputs, which is more general than GHKK and still true.
- C5: post the proved upper bound and the open question; no "exact" claim.
- C6: low value; it is a standard fact (a circuit is a tensor network). Post only if the Zhou claim is
  being tracked.

## 6. Zhou
I did not open the paper. On D1's quotes the reading is consistent: Theorem 7.17's proof is "(49) and
Lemma 7.15", and (49) is imported from an OpenAI manuscript. A superlinear lower bound for an explicit
function over the full binary basis would end a decades-old open problem, so treat it as a claim until
(49) is checked by someone; never a premise. Our scout of 12-11 already listed the lower-bound side of that
manuscript as unverified.
