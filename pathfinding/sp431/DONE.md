# sp431: better lower bounds for the triple slice

2026-12-22. Plan and review: Fable (AI model). Proof: an Opus 5.5 executor. Lean: an Opus 5.5 executor. Recompiled by the main agent: no sorry, standard axioms only (lean/GlueSlicesK.out; the linter warnings come from the watermark names).
Model: sp406 / sp422 (monotone fan-in-2 circuits over free threshold inputs). Triple slice: on every triple, output 1 iff the triple meets S in at most one vertex.
- Theorem 1 [proved by hand, and in Lean]: Lb2(k) ≥ k for every k ≥ 5 and n ≥ 3k (`triple_lower_bound_k`, Circ and Dag). This improves sp422's k − 1. The Lean route uses a slot count and Hansel's counting (Lemma H, also proved in Lean on its own). It does not rule out k = 3, 4, where k − 1 is exact. With sp424's circuit, Lb2(5) = 5 is proved in Lean (`triple_size_exact_five`).
- Theorem 2 (the equality structure at k = 4): proved in Lean except part (3d).
- Theorem 3 [proved by hand, and in Lean: lean/GlueSlicesK3.lean, `triple_lower_bound_k1`, Circ and Dag; also Lb2(6) = 7 exact, `triple_size_exact_six`]: Lb2(k) ≥ k + 1 for k ≥ 6. It is tight at k = 6 (sp424: 7), so 8 ≤ Lb2(7) ≤ 10.
Not established: Lb2(7) ≥ 9. A general 2k − 5 lower bound is false for large k: sp447 gives Lb2(k) ≤ k + O(√k).
Our own model; elementary.
Files: PLAN.md, PROOF.md, REVIEW.md (planner's review), lean/ (GlueSlicesK.lean watermarked, NOTES.md, GlueSlicesK.out, SHA256SUMS).
