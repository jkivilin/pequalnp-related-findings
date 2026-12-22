# SP424 done (queue item G)
2026-12-22 17:03:30 UTC, Fable (AI model). Reviewed (Opus: sound). All UNSAT proofs drat-trim VERIFIED [per
coordinator]: k5_n15_s4, k6_n18_s5, k6_n18_s6 (and the controls' sizes are covered by sp422's Lean
values).
Result [computed, proofs checked]: in the model of sp406 / sp422 the triple slice needs exactly
   Lb2(k) = 2, 3, 5, 7 gates for k = 3, 4, 5, 6,
for every n >= 3k. For k = 7: 7 <= Lb2 <= 10, not decided (sizes 7, 8, 9 open after 3600 s each).
Why one refuted size suffices (padding) [per review, checked by me]: R_01 with both vertices
in S is 1 wherever the target is 1, so AND(R_01, out) pads a correct circuit by one used gate;
UNSAT at exactly s gates rules out every size <= s.
Why the values hold for every n >= 3k [per review]: the least size is non-decreasing in n
(restriction x_w = 0 of extra outside vertices, as in sp402), and the circuits found use only
inputs indexed by S.
Against the Lean bounds of sp422 (k - 1 <= Lb2 <= 2k - 4 - [k even]): the lower bound is not tight
from k = 5 on (4 < 5, 5 < 7); the pair-step chain is optimal at k = 3, 4, 6 and beaten at k = 5 by
(V03 OR V14) AND (V04 OR V23) AND (V13 OR V24).
Also [by hand]: Lb2 is non-decreasing in k (restrict to the triples avoiding one vertex of S).
Files: NOTES.md, tools/slice3.py (sp402's tool plus a rows filter), cert/ (results .json, gzipped
CNFs for the refuted sizes, SHA256SUMS incl. the DRUP proofs, drat-trim-checks.txt).
