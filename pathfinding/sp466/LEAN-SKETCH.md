# SP466: shape of a finite Lean statement for the 6-variable gap (sketch only; no Lean written or compiled)

2026-12-23 21:08 UTC, Fable (AI model). Not reviewed. Purpose: a statement the hub could host; the proof plan is a certificate check, with honest counts of what the kernel would have to do.

## Definitions the statement needs (self-contained; I have not checked which of these the hub's Defs already provide)
 inductive F (n : Nat) : lit (i : Fin n) (neg : Bool) | const (b : Bool) | and (a b : F n) | or (a b : F n)
 F.eval : F n -> (Fin n -> Bool) -> Bool        F.depth : F n -> Nat (leaves 0, gates 1 + max)        F.Monotone : no leaf "lit i true"
 The function: f6 : (Fin 6 -> Bool) -> Bool given by the 64-bit truth table 0xe8a8e800e8888000 (bit t = value at the input whose i-th coordinate is bit i of t).
## Statements, in increasing cost
 S1 (the example; the one I would propose first):
    (exists phi : F 6, phi.depth <= 4 /\ phi.eval = f6)  /\  (exists psi : F 6, psi.Monotone /\ psi.depth = 5 /\ psi.eval = f6)  /\  (forall psi : F 6, psi.Monotone -> psi.eval = f6 -> 5 <= psi.depth)
    The middle conjunct is MANDATORY: it shows f6 is monotone and that the lower bound is not vacuous (for a non-monotone table no monotone formula exists and the third conjunct would hold trivially).
    An equivalent alternative is to add "forall x y, x <= y -> f6 x <= f6 y". Optionally also: "forall phi, phi.eval = f6 -> 4 <= phi.depth".
 S2 (all 26 classes): the same for each of the 26 truth tables in out/T07_6_counterexamples.txt (26 instances of S1's proof).
 S3 (minimality in n): forall n <= 5, forall f monotone on n variables, the least De Morgan depth equals the least monotone depth. Much heavier (see below); I would NOT propose it first.
 S4 (exactly 26 at n = 6): heavier still (needs the 4,529 refutations inside Lean); not proposed.
## Proof plan for S1 as a certificate check
 Upper bounds: give the two formulas; "eval = f6" is 64 evaluations each (decide, or rfl on truth tables as 64-bit numbers).
 Lower bound M(f6) >= 5. Work with truth tables as numbers below 2^64; AND / OR of functions are bitwise and / or.
  (a) Lemma (by induction on the formula, generic): if psi is monotone of depth <= d then tt(psi) is in S d, where S 0 = {0, all-ones, the 6 variable tables} and S (d+1) = S d together with all a AND b, a OR b for a, b in S d.
  (b) Certificates as explicit sorted arrays: L1 (38 tables), L2 (498 tables), and, for depth 3, only the two filtered lists B (the 284 members of S 3 that are <= f6 pointwise) and A (the 9,593 members that are >= f6).
  (c) Checks the kernel must do:
      S 1 is contained in L1: 2 * 8^2 = 128 operations with membership tests; S 2 is contained in L2: 2 * 38^2 = 2,888;
      every a op b with a, b in L2 that is <= f6 lies in B, and every one that is >= f6 lies in A: 2 * 498^2 = 496,008 operations, each with a comparison and at most one binary search (9 or 14 steps);
      f6 is not in L2 and not of the form a op b with a, b in L2 (covered by: f6 not in A intersect B as an element);
      no two members of B have OR equal to f6: 284^2 = 80,656 tests; no two members of A have AND equal to f6: 9,593^2 / 2 = about 46 million tests.
  (d) Then: a monotone psi of depth <= 4 with tt = f6 is a op b with tt a, tt b in S 3; if op is OR both are <= f6, hence in B; if AND both are >= f6, hence in A; contradiction with (c).
 The 46 million AND tests are the bottleneck. They can be cut by grouping A by its values on a few fixed points outside f6 (two tables can AND to f6 only if their patterns there are disjoint); I have not
 measured by how much. Without native evaluation this is a long kernel computation; with our rule (no native_decide) I do not know whether it is practical. That uncertainty is the main risk of S1 as a hub task.
 Lower bound D(f6) >= 4 (optional part): same scheme one level lower with negated literals: lists of 134 and 6,724 tables; 2 * 6,724^2 = about 90 million tests unfiltered, or filtered lists as above.
## Why S3 is much heavier
 It needs, inside Lean, the monotone depth of 7,581 functions and the De Morgan depth sets of 5-variable functions up to depth 3 (695,496 tables) with one more level for MAJ_5: pair checks in the hundreds of millions
 even after filtering. The Python certificate for it runs in seconds; a kernel-checked version is a project of its own.
## What a hub statement should say about provenance
 The function and the formulas were found by a SAT search; the lower bounds were then certified by closure in two independent implementations. A Lean proof would be a third, kernel-checked route for S1.

## A much smaller certificate (2026-12-24 00:01 UTC) [computed by tools/pattern_cert.py; the two facts by hand; not reviewed]
 The 46 million AND tests are unnecessary. Two facts about monotone functions P, Q and a monotone f:
  (OR)  if P, Q <= f then  P OR Q = f   iff every MINIMAL TRUE POINT of f is a true point of P or of Q;
  (AND) if P, Q >= f then  P AND Q = f  iff every MAXIMAL FALSE POINT of f is a false point of P or of Q
        (a monotone function that vanishes on all maximal false points of f vanishes on every false point of f).
 f6 has 8 minimal true points and 9 maximal false points. So a depth-3 function matters only through its 8-bit pattern on the minimal true points (if it is below f6) or its
 9-bit pattern on the maximal false points (if it is above f6). Computed: the 284 functions below f6 have only 77 distinct patterns, and no two of them cover all 8 points; the
 9,593 functions above f6 have only 211 distinct patterns, and no two of them are disjoint (as sets of maximal false points where the function is TRUE).
 Certificate for "M(f6) >= 5": the list L2 of the 498 monotone functions of depth at most 2, and two small pattern sets PiOr (77 eight-bit numbers), PiAnd (211 nine-bit numbers).
 Kernel work: (i) L2 is closed over the 38 depth-1 functions (2 * 38^2 = 2,888 operations); (ii) for all a, b in L2 and both operations (2 * 498^2 = 496,008 results): if the result is
 below f6 its pattern is in PiOr, if above f6 its pattern is in PiAnd (and likewise for the members of L2 themselves); (iii) 77^2 + 211^2 = 50,450 pair tests on small numbers.
 That is about half a million bitwise operations on 64-bit numbers in all, instead of the 46 million unordered pair tests: plausibly within reach of a kernel-checked "decide"-style proof.
 The two facts (OR) and (AND) need short proofs in Lean; they are also the reason the monotone Karchmer-Wigderson game lives on minimal true points against maximal false points
 (an 8 x 9 matrix here), so a proof by exhaustive protocol search on that 8 x 9 game is an alternative route of similar size.
