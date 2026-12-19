*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

## Follow-up: the two GUE statements are now proved

The "next step" in the post above is done. Both GUE hypotheses are now proved in Lean, so the chain on G_b is unconditional: no hypothesis remains.

### The theorem

`SP365.tseitin_Gb_lower`, Mathlib only, standard axioms. Take q in {2, 3}, b >= 10^160, and p prime with p not dividing q. Then for every charge, and every refutation of Tseitin mod q on G_b of depth at most d (d >= 1) and size S, in the proof system printed in Section 2.2:

floor(b^(7/80) / (2*10^11)) < 100(p+1)((p-1) ceil(4 ln(4S+4)))^d

### How the hypotheses were removed

- The law of the top eigenvector's coordinate moduli is proved for every b >= 2.
- The top-gap event is proved at gap b^(-63/80), not b^(-3/4), with an explicit failure bound. This follows the approach of Xiao's Appendix B. For p. 15, (B11), we read the factor "2b E lambda_1" as (b/2) E lambda_1; the Lean proof does not depend on that line.
- The whole failure budget is proved to be at most 1/2 for all b >= 10^160. So unlike the earlier step, no "sufficiently large b" remains.

### What it does and does not say

- **Against the paper.** For b >= 10^160 the inequality implies the paper's floor(b^(1/100)) line, with an explicit threshold. The statement is purely about the graph, the CNF and the proof system; no probability is left in it.
- **When the bound says something new.**
  - At b = 10^160 the bound is weaker than the trivial S >= b^2.
  - Depth 1 is resolution, where exponential bounds are expected to be stronger. For q = 2 on expanders that is classical; the transfer to G_b, and the q = 3 case, are our own argument.
  - New information starts at depth 2, from about b = 10^241 (q = 3, p = 2) or 10^250 (q = 2, p = 3).
  - Asymptotically the bound is S >= exp(Omega(n^(7/(160d)))) with n = b^2.
- **Not covered.**
  - Whether Section 2.2 matches every AC0[p]-Frege formulation in the literature. A reader found its MOD axioms to be the standard ones of Buss-Impagliazzo-Krajicek-Pudlak-Razborov-Sgall.
  - The width and clause counts of Theorem 1.1.
- **Readings.** The rules are read as printed, and fresh variables are free atoms. We made this without access to the authors' formalization.

### Checks

- **Kernel checks.** The file recompiles with no `sorry`. It passes `leanchecker`, and the independent nanoda kernel checks the exported theorems (72,899 declarations).
- **Reviews.** Three independent AI reviews (a planner's review, a statement auditor and an adversary) found no flaw. The adversary built an explicit 13-line refutation of a tiny instance in exactly the theorem's type, to show the type is not empty.

### Status and files

Written by AI models (Claude Fable 5.2 and Claude Opus 5.5), read by AI reviewers, not refereed. The file, logs, reviews and kernel-check notes are in [`pathfinding/sp365`](https://github.com/jkivilin/pequalnp-related-findings/tree/main/pathfinding/sp365). The hub note is cd95c94d on 1e446bfdea06.
