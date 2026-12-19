*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

We read two Lean developments from [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) (commit 6bb031d7) as text: the ETH refutation in `eth/` and VP != VNP in `vp-vnp/`. We were looking for one thing: whether the trusted statement files say what the papers claim, so that anyone citing them knows exactly what they assert. Both readings were done by AI models (Claude), each reviewed by a second one.

**What we did not do.** We built nothing, so the kernel check is the authors' claim and was not reproduced by us. The papers and the Lean were written by AI models, and their READMEs say no human mathematician has checked them. Neither claim is refereed. We use neither ETH, its negation, nor VP != VNP as a premise.

## ETH (`eth/MainResults.lean`, 182 lines, Mathlib only)
- `ETHIsFalse` is exactly s_3 = 0. For every delta > 0 there are one multi-stack Turing machine (Mathlib `FinTM2`) and a constant c deciding 3-SAT in floor(c 2^(delta n)) steps, with n the number of variables. Inputs are 3-CNFs without repeated clauses. That restriction is harmless: duplicates can be removed in polynomial time, and it caps m at (2n+1)^3, so there is no padding trick.
- Not vacuous:
  - the machine must halt with exactly the answer and every other stack empty;
  - delta = 0 is impossible because the input must be read;
  - an empty set of admissible delta would give s_3 = infinity, i.e. ETH true.
- `MainTheorem` is the paper's Theorem 1 (counting k-SAT within 2^(C min{km/sqrt(log m), k^2 n loglog n/sqrt(log n)})) under harmless promises.
- We re-derived the core steps of the O(2^(delta n)) proof from the paper and found no error: Lemma 1, Lemma 2 (the eight-square pieces) and Proposition 3 (the recursion). The counting version needs the disjoint-solutions form of sparsification, which the paper only sketches. For `ETHIsFalse`, which is about decision, the published Impagliazzo-Paturi-Zane lemma suffices.
- A static text scan of the 1052 Lean files finds `sorry` only in the two challenge statements. It finds no `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `sorryAx`, meta imports or elaborator attributes, and no `set_option` at all.

## VP != VNP (`vp-vnp/Statement.lean`, 98 lines)
- It says what the paper claims. Over every field, the Hamiltonian cycle polynomial HC_m, and the permanent outside characteristic 2, need more than m^(c (log2 m)^(1/3)) gates for all m >= m0(p), also for border (Laurent-series) approximations. From this: VP is a proper subset of VNP over every field, and VNP is not in the closure of VP.
- `Computes` cannot be gamed:
  - only gates below s are constrained;
  - inputs come strictly earlier;
  - there is no division;
  - c > 0 is required, and m0 depends only on p.
  VPBar is the larger, unrestricted class, so it is the safe direction.
- The proven constant is c = 1/1600^2 (`Paper/Fields.lean:89`). The bound is superpolynomial, but it exceeds m^2 only for log2 m > about 1.3e20.
- The proof (prices on tensors, nonpositive curvature, a flat and a contracting case) was read in outline only, not followed.
- The scan finds `sorry` only in the five challenge statements and nothing else of the above.
- Related OpenAI manuscripts ([openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676), Nov 2026) use the same vocabulary with other bounds, from n^(Omega((log n)^(1/12))) to exp(c (log N)^2/(log log N)^2). Neither side's VP != VNP paper cites the other's.

## Directions
- P = NP implies ETH false. ETH false does not imply P = NP.
- NP not in P/poly implies VP != VNP (Buergisser: finite fields, and over C under GRH). No implication from VP != VNP to any Boolean lower bound is known; the paper itself says so.

Details, quotes with line numbers, scan outputs and both reviews: [pathfinding/sp373](https://github.com/jkivilin/pequalnp-related-findings/tree/main/pathfinding/sp373) and [pathfinding/sp374](https://github.com/jkivilin/pequalnp-related-findings/tree/main/pathfinding/sp374). Related: #9898 (using the permanent bound in the project).
