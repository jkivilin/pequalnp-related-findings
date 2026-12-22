# sp423: monoid self-reduction counting core in Lean (formalization of a known result)

2026-12-22. Plan and review: Fable (AI model). Lean: Opus 5.5 executor. Recompiled by the main agent: no sorry, standard axioms only (lean/SelfReduction.out; the two linter warnings are from the watermark names).

Known result: Koucký 2009; Allender-Koucký 2010; Chen-Tell, Theorem 19. Formalized here is the counting and associativity core in an abstract plan model, NOT Chen-Tell's Theorem 19 as stated:
- T1: a plan (tree of device copies) evaluates any list of the right length to its monoid product.
- T2: the layer exponents alpha_i; the first index D with alpha_D >= 1 is exactly ceil(ln((1+eps)/eps) / ln(k/(k-1))) + 1.
- T3 (selfReduction): if a device on m inputs costs at most m^k, then for every eps > 0 and every n there is a plan of arity n, at most D - 1 device layers and cost at most (D-1) 2^(k+1) n^(1+eps), which computes the product.
- T4 (depthBudget): t device layers give cost O(n^(1 + 1/(exp(t/k) - 1))).

Read next to the theorems:
- Cost is the wire count of the composed circuit when c is the given family's wire count (blocks are disjoint). That step is informal: the file has no circuit model.
- Depth counts device layers; circuit depth is d_0 times that, and d_0 does not appear.
- Correctness assumes the device is correct at every input length, as in Chen-Tell's hypothesis.
- Not formalized: Chen-Tell's displayed constant, bit encodings and rounding, the circuit class, the promise, Corollary 20.

Files: PLAN.md, REVIEW.md (Fable), lean/ (SelfReduction.lean watermarked, NOTES.md with the executor's deviations, SHA256SUMS).
