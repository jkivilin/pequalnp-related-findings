# sp448: the second-order term of the triple slice

2026-12-22. Proved by AI models and reviewed by AI models (the planner, plus an independent Opus 5.5 xhigh review); NOT refereed. Plan and review: Fable. Proof: an Opus 5.5 executor. The main agent independently rechecked the new circuits.

Model: the triple-slice glue model of sp422/sp431/sp447, with n ≥ 3k.
- Theorem A: every correct circuit has at least k + log₂k − 3 gates, for k ≥ 5. Fully proved in Lean (lean/GlueSlicesK4.lean: `triple_lower_bound_log(_dag)`, k ≤ 2^(size + 3 − k), and `triple_lower_bound_clog(_dag)`, k + ⌈log₂k⌉ ≤ size + 3; Circ and Dag; standard axioms). It improves on sp431's k + 1 from k = 17.
- Theorem B, CONDITIONAL on Sergeev's monotone bound C(T₂ⁿ) ≥ 2n + √((2n−4)/3) − 19/6 (Diskr. Mat. 32(1), 2020, Thm 2(ii); statement confirmed at source; proof structure read 2026-12-23 but not checked line by line; it quotes F. Yao's 2n−4 ∨-gate count; harmless typo on p. 89 step v, min for max): at least k + √((k−2)/6) − 37/12 gates for k ≥ 10.
- Upper bounds:
  - adapting Adleman's grid (first printed by Bloniarz 1979) gives k + 2√k + O(k^¼);
  - adapting the Krapivin–Przybocki–Subercaseaux multipartite scheme (their Thm 6) gives k + √(2k) + O(k^⅓);
  - built circuits reach 17 gates at k = 12 (sp447's grid: 19) and 38 at k = 27, checked on all triples.
- Unconditionally: k + log₂k − 3 ≤ Lb2(k) ≤ k + √(2k) + O(k^⅓). Given Sergeev's theorem: Lb2(k) = k + Θ(√k).
- No novelty is claimed for the grid, the multipartite scheme or Sergeev's bound. Our parts are the transfers into this model and Theorem A.
- This is a side question in our own model, not progress toward NP.
Files: PLAN.md, PROOF.md (v2), REVIEW.md (the planner's review), tools/ (scripts and outputs).
