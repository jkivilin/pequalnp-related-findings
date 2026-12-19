# SP368 done: the shift construction cannot reach a random 3-CNF

Start 2026-12-19 10:10:40 UTC, end 2026-12-19 10:14:48 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
The expectation written in PLAN.md held; the "more interesting outcome" (a rank-deficient core
above the threshold) did not occur in any sample.

## Result
1. Bridge [by hand]: a 3-CNF F is a sub-formula of CNF(S_F), S_F its parity system. Bound or
   local evaluation for CNF(S_F) ==> for F; not conversely; not for sub-systems. CNF(S_F) is
   unsatisfiable exactly when S_F is inconsistent; F unsatisfiable implies it. Both are
   unsatisfiable w.h.p. for Delta > about 4.49 [mem for the number]. S_F has polynomial Frege
   refutations by Gaussian elimination [mem], so any bound through it is a bounded-depth bound
   with MOD_p gates, p odd.
2. C1 [by hand]: Xiao's Lemma 4.2 for any system B f = beta mod q; the graph enters only
   through ker B^T = <1> and the n/2 uniqueness, which become ker B^T and its minimum weight d.
   dim V = q^(|E| - rank B). Not formalized.
3. C2 [Lean] lean/DimOne.lean, 285 lines, exit 0, three axiom prints, all
   [propext, Classical.choice, Quot.sound]; verbatim block = 363 Prop32.lean lines 27-96 (cmp
   identical); sha256 in lean/DimOne.lean.sha256:
   - sat_of_dim_one: LocalEval K V F D, finrank V = 1, U != bot, 2 <= D ==> F satisfiable;
   - no_dim_one: contrapositive;
   - sat_of_common_eigen: F' subset of F, nonzero u in U with T_i u = t_i u for every variable
     of F', 2 <= D ==> F' satisfiable. (Added beyond the plan; it is what section 4(b) needs.)
4. C3 [by hand on the Lean statements]: with full column rank the space is one-dimensional;
   with an inconsistent 2-core of full column rank every basis vector is a common eigenvector
   for the core variables, for any phases. So no shift-type local evaluation with U spanned by
   classes exists, whatever the decoder.
5. C4 [computed] tools/rank3xor.py ALL OK (controls: empty system; cubic-graph incidence):
   n = 1000 and 4000, 5 samples per density: core column deficiency 0 in every sample for
   Delta >= 0.95; raw deficiency 0 in every sample for Delta >= 4.3.
6. C5: the construction gives nothing for random 3-CNF above the threshold. C6: remarks on
   pigeonhole and clique, no construction. C7: verdict (line closed as a route toward NP) and
   a tentative recommendation for 369 (negation-limited circuits, PATHFINDING 5e), to be
   checked against the notes of 346, 348, 358 before any plan.

## Files
PLAN.md, PROGRESS.md, NOTES.md (PATHFINDING paragraph in section 9), DONE.md,
texts/note.txt (1,994 bytes, ASCII), lean/DimOne.lean (+ .sha256), logs/DimOne.log,
tools/rank3xor.py, tools/rank3xor.out, papers/pittel_sorkin.pdf and ps.txt (arXiv 1212.1905;
only the first two pages came down; the abstract is what is quoted).
No repository was opened.

## Limits
- The exclusion covers the shift construction with U spanned by classes. A general subspace U
  need not contain a common eigenvector; local evaluations of another kind are not touched.
- "The 2-core of random 3-XOR has full column rank above the threshold" is a finite-sample
  observation (n <= 4000, 5 samples per row), not a theorem; no source was found today.
- The clause-to-parity bridge is elementary and by hand; its attribution to
  Ben-Sasson-Impagliazzo is [mem]. The thresholds 0.918, 4.267, 4.49 are [mem]; the quoted
  abstract gives m/n = 1 for the constrained model and the existence of the unconstrained one.
- C1 is by hand; the exact lower bound on L in the general lemma was not re-derived.
- Gaussian elimination in polynomial-size Frege is [mem].

## After the review (2026-12-19): corrections, which supersede the text above where they differ
1. "The 2-core has full column rank above the threshold" was wrong as a w.h.p. statement and
   wrong even as "every sample": with more samples, 6 of 100 cores at Delta = 1.0 and 9 of 100
   at 0.95 are rank deficient (n = 1000); 40 and 70 of 400 at n = 300. The condition is now
   stated with W = {e : 1_e in im B^T} and S_W = the equations supported in W: if S_W is
   inconsistent, no shift-type local evaluation of CNF(B, beta) exists. tools/rank3xor.py
   computes |W|, the dependencies of S_W and the deficient-core count (second table in NOTES
   section 5); controls added: a cubic graph is its own 2-core, and its W is its set of bridges.
   For Delta >= 1.5, S_W had at least 150 dependencies in every sample; for Delta >= 4.3, W was
   all variables occurring in equations in every sample.
2. Result item 6 / NOTES section 6 ran the bridge backwards ("none of CNF(S_F), hence none of
   F"). Replaced by the direct argument: F's own 2-core is unsatisfiable when F is (pure
   literals); for x in W the operator T_x = T_{x,1} is diagonal; so if the clauses of F on
   variables of W are unsatisfiable, F has no local evaluation of the shift type.
3. "U spanned by classes" is not needed. New Lean theorem sat_of_eigen_functional (statement
   suggested by the reviewer; proof written here, the reviewer's file was read, not compiled
   or copied): a functional phi with phi o T_i = t_i phi on the variables of F' and
   phi(u) != 0 for some u in U makes F' satisfiable. Coordinate functionals of the class basis
   serve for any nonzero U. lean/DimOne.lean is now 371 lines, exit 0, four
   axiom prints, all standard; sha256 updated.
4. Verdict wording: "Decoder line parked as a route toward NP. 366: the black-box bound is of
   D^(O(1)/d) type for every formula. 368: Xiao's shift construction (any decoder, any phases,
   any monomial basis) gives no local evaluation for a random unsatisfiable 3-CNF; by hand on
   Lean lemmas, with the W condition computed in every sample and not proved. Untouched: other
   constructions and formulas (PHP, clique). 360-367 stand." Random 3-CNF through this bridge
   was never Frege-hard, since CNF(S_F) has polynomial Frege refutations.
5. Operators that are not monomial in a class basis are not covered by the forced-quotient
   argument (NOTES section 4, last paragraph).
texts/note.txt is the pre-review text and is superseded; the coordinator writes the hub note.
