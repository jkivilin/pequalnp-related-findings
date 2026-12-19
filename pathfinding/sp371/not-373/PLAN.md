# Project 373 plan (Fable, 2026-12-19 15:36 EET): the gluing candidate from 371, proof or obstruction

Planner and executor: Fable (rule: all = 55, fable = 61 at 13:33Z; I execute). Review: one Opus
reader after, run by the coordinator. No repositories; own code only.

## The statement, exactly
Notation of 371 (probe/glue.py). n variables, a = 2. A = edge set of a graph on [n] (the
weight-2 points where f = 1), B = a set of triples containing every triple that contains an
edge of A (the weight-3 points where f = 1). Circuits: AND/OR, fan-in two. Free inputs
("model 2"): x_i; the thresholds Thr_j of x, of x without one variable, of x without two
variables. On the two slices only these are non-constant:
  slice 2: x_i, NOT x_i, NOT(x_i AND x_k), NOT x_i AND NOT x_k;
  slice 3: x_i, NOT x_i, NOT(x_i AND x_k), NOT x_i AND NOT x_k, and T = 1 (T = 0 on slice 2),
but a wire is one monotone function on both slices: e.g. Thr_2(x without x_i, x_k) is
NOT x_i AND NOT x_k on slice 2 and NOT(x_i AND x_k) on slice 3.
La2, Lb2 = least size of a circuit correct on slice 2, slice 3 alone; B2 = least size of a
circuit correct on both. (Two-slice sizes; a band needs 0 to 2 more gates.)
Candidate C(c): for all n, A, B as above: B2 <= La2 + Lb2 + c.
Data (371): c >= 1 is needed (G6_0069: 4, 1, 6; G7_0093: 4, 2, 7); c = 1 suffices on 485
non-trivial exact instances with n <= 7, almost all of slice size <= 6.

## What thinking about it before planning already shows [by hand, to be written out]
- A general gluing is G = (C_b AND T) OR (C_a AND M) where M is monotone, 1 on A, and on slice
  3 at most f wherever C_a evaluates to 1 there. Wire substitution cannot produce M: any
  monotone function that equals an antitone literal on slice 2 is forced to 1 on slice 3
  (371 NOTES 4, and the argument in 358). So C(c) is a statement about cheap separators M.
- At a = 2 everything is small anyway: a slice has at most n^2/2 points, so every two-slice
  function has a monotone circuit of size O(n^2), whatever its slices cost. C(c) is a
  fine-grained statement at the bottom of the cube.
- What it would give if true, and if true for every weight a with the same free inputs:
  band(f, a, 2) of monotone size O(s) + (cost of the n^2 thresholds) instead of Kardes's
  O(n s). For width D the free inputs would be the thresholds with up to D variables removed,
  about n^D of them, so the term n^(D+O(1)) stays and only the factor s moves out of the
  product. The thin-interpolation question is n^D against 2^(O(D)); C(c) does not touch it.
  Direction: C(c) for all a ==> a better two-layer band bound; nothing toward
  "bands cost 2^(O(D)) poly", and nothing from a = 2 alone toward any a.
So the honest prior: small value for thin interpolation, some value as a clean combinatorial
question about monotone gluing, and a real chance that it is false for large n.

## Steps, each with its test
1. Write the statement and the three remarks above in full (NOTES.md), with the exact wire
   tables on both slices. Test: the wire tables are checked against glue.py by a script that
   prints them for n = 5.
2. Read the optimal circuits that 371 stored (every JSON has the circuit) for the excess-1
   instances and a sample of excess-0 instances with both slices non-constant: how does the
   optimal glued circuit use the slice circuits? Is it of the form (C_b AND T) OR (C_a AND M),
   and what is M? Test: a table of at least 20 instances with the decomposition found or
   "no such form".
3. Proof attempts, in this order, each stopped when it fails with the failing step written
   down: (a) shadow instances (B = exactly the triples containing an edge), where f is the
   same positive DNF on both slices; (b) general B; (c) the weaker forms
   B2 <= La2 + Lb2 + O(n) and B2 <= c1 (La2 + Lb2) + c2, in case C(c) resists.
4. Refutation attempts: (a) by hand, a family where the separator M provably needs more than
   O(1) gates beyond the slices (candidates: disjoint unions of copies of G6_0069; graphs
   where the complement is a perfect matching); (b) by computation, exact sizes with the lean
   encoding for targeted n = 7, 8 instances built from the excess-1 patterns, looking for
   excess 2. All heavy runs via fate run --mem <= 8G --name sp373; caps recorded; results
   labelled suggestive.
5. If something is proved: the statement in Lean only if it is short and can be stated on
   371's objects without new infrastructure (a function on two slices, a circuit over a list
   of wire tables); otherwise by hand with every step labelled. No sorry.
6. NOTES section "what this gives": bands (the 0 to 2 extra gates), width D, and the
   implication direction toward thin interpolation, with the plain sentence that it does not
   settle it. DONE.md with measured times; hub text only if there is a result worth a card.

## Expectation, written before starting
Most likely outcome (my estimate 60%): neither proved nor refuted; a description of what M is
in the optimal circuits, a proof for a sub-class, and the obstruction for the general case.
Refuted with a family of growing excess: 25%. Proved with an explicit c: 15%.

## Risks and stop conditions
- Exact sizes beyond about 10 gates are out of reach (371), so a counterexample with excess 2
  may exist only at sizes we cannot certify; then only upper bounds on B2 and exact slice
  sizes are available, and I say so.
- The K7/K8 follow-up of 371 is still running under fate and will be added to 371's notes
  when it ends; it does not block 373.

## Not in scope
Any claim about thin interpolation itself; weights a > 2 beyond a remark; opening
repositories; ETH, SETH or k-Clique as premises.
