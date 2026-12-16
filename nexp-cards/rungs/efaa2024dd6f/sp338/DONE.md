# Side project 338: DONE (Fable planned and executed; 2026-12-16 12:57Z)

Task: find a descent or lifting rule for card efaa2024dd6f that turns exact small values of N0(d) into the
statement for all large d (or refutes it). Outcome: NO usable lemma of that kind. Two exact lemmas and one
computed bound, each with the reason it stops short.

1. Projection lemma (P) [by hand; lemmas.py: 76 + 150 brute-force cases, none with a triple].
   T with no product triple, V a subspace: the image of T \ V in F2^d / V has no product triple.
   Proof: forms on the quotient are forms vanishing on V; a product triple there is one on T (on T n V all
   three forms vanish, and 0 = 0 * 0).
   Consequence: N0(d) >= N0(d-r) + |T n V| for minimal T. For slope 5/2 one needs 5r/2 points of T in an
   r-space, impossible for r <= 3. The descent "N0(d) >= N0(d-k) + ceil(5k/2) for all d" is false for
   k = 1, 2, 3 by the exact values 5, 8, 10, 12 (d = 4..7).
2. Extension criterion (E) [by hand; lemmas.py: 300 of 300 cases agree with the definition; spanning T only].
   For spanning T: T x 0 + (0,1) + {(r,1): r in R} has no product triple iff T has none and no two independent
   forms that are disjoint on T or nested on T both vanish on R.
   The criterion is FALSE for non-spanning T (T = {1,2,3} in F2^3: 37 of 80 random R disagree); my first
   test run included that set and failed, which is how the hypothesis was found.
   Consequence: the forms vanishing on R give a pairwise-meeting code on T of dimension >= d - |R|, so
   |T| >= G(d-|R|, d-|R|) >= 3(d-|R|) - log2 d - 3; at |T| <= 5d/2 this forces |R| >= d/6 - O(log d).
   So this lifting has unbounded cost per dimension. Least |R| for the minimal sets: 2 at d = 4 (8 points at
   d = 5, optimal) and 2 at d = 5 (11 points at d = 6; optimal is 10).
3. Effective bound [bounds2.py, exact integer arithmetic]: least N passing Griesmer and sphere-packing for the
   code and for the words disjoint from a least-weight word: 11, 18, 37, 97, 200, 406, 817, 1638 for
   d = 7, 10, 20, 50, 100, 200, 400, 800 (ratios 1.57 .. 2.047). So about 2.05 d for large d.
4. Other liftings considered by hand and discarded: direct sums (a triple-free direct sum needs both summands
   pairwise-meeting, length about 3d); gluing two blocks by extra points (needs about 1.5 d extra points).
5. From memory, NOT checked, not in the text: the analogous question for pairwise-meeting ("intersecting")
   codes has a long-standing gap between the best known rate and the best upper bound; by my estimate a
   counterfamily here would give such codes of rate about 0.22, above what I remember as the best known.

Not done: no Lean; no literature read; (P) and (E) are tested, not formally proved; minimality data beyond
d = 7 unchanged from 336.

Text: texts/efaa2024dd6f_followup.txt. Thread re-read at 12:57Z: two replies (tommaso-cesari's proposal and our
336 note), nothing new.
Checks: lemmas.py ALL PASS; bounds2.py (table above).
