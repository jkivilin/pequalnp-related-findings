# sp447: the triple slice costs at most k + O(√k) gates

2026-12-22. Found by Fable (AI model). The computation was rerun and checked by the main agent with an independent evaluator built on the Lean input definitions; the argument has not been independently reviewed.
Model: sp406 / sp422 / sp431 (monotone fan-in-2 circuits over free threshold inputs; triple slice).
- Write z_v = [v ∈ triple]. The target is NOT T2(z) on S. On triples the model's inputs Q_v, R_uv, V_uv are NOT z_v, NOT(z_u ∧ z_v) and NOT(z_u ∨ z_v), so a monotone circuit for "at least two ones" with free pair-ORs and pair-ANDs dualizes into a model circuit of the same size.
- Lay S out as an a × b grid. Two ones differ in their row or in their column, so T2 = T2(row ORs) ∨ T2(column ORs); this grid decomposition is classical for monotone circuits. The row and column ORs cost about k/2 each, thanks to the free pairs. The total is k + 2(a + b) − O(1), i.e. Lb2(k) ≤ k + 4√k + O(1).
- Checked on all triples of n = 3k vertices for k = 4..26 (tools/grid.py, and tools/indep_check.py with the Lean semantics; outputs included). The circuits use only vertices of S, so correctness carries over to every n ≥ 3k. Sizes: equal to 2k − 5 + k%2 at k = 12, 13, and strictly below it from k = 14 (k = 16: 23 vs 27; k = 24: 35 vs 43).
Consequence: a lower bound of the form 2k − c is false for large k. With sp431 (Lb2 ≥ k + 1 for k ≥ 6), the open part is the second-order term, between +1 and about +4√k. All earlier statements remain true; the small exact values (k ≤ 6) had suggested 2k − 5, which was never claimed.
