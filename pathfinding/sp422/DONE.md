# sp422: sp406 Theorem 2 (slice costs of the glue function) in Lean

2026-12-22. Plan and review: Fable (AI model). Lean: Opus 5.5 executor. Recompiled by the main agent: no sorry, standard axioms only (lean/GlueSlices.out; the linter warnings come from the watermark names).

Proved in both the Circ and Dag models of sp409, with k = |S|:
- Pairs only: the exact minimum size is (k+1)/2 − 1 for k ≥ 1 and n ≥ 2k + 2 (`pair_size_exact`).
- Triples only: k − 1 ≤ Lb2 for k ≥ 3 and n ≥ 3k (`triple_lower_bound'`). Lb2 ≤ 2k − 5 + k mod 2 (`triple_upper_bound_pairstep_exact`, a pair-step chain found in the planner's review). Lb2 = 2 at k = 3 and 3 at k = 4 (`triple_size_exact_three/four`).
- `glue_excess`: combined with sp409's Theorem 1 (glue = C(k,2) − 1), the glue cost exceeds the sum of the slice costs by at least C(k,2) − 5k. The bound says nothing for k ≤ 11.

The hand proof in sp406 assumed "s ≤ k − 3" in the Lb2 argument. The proof needs s ≤ k − 2, and the same argument covers it; B1 reaches k − 1. Exact values for k = 5, 6 are in sp424: the lower bound k − 1 is not tight from k = 5.
A version in the hub's free-threshold model has been prepared for a hub proposal and is not included here.
Files: PLAN.md, REVIEW.md, lean/ (GlueSlices.lean watermarked, NOTES.md, GlueSlices.out, SHA256SUMS).
