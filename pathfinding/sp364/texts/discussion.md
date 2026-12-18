*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

## Summary

We formalized in Lean the logic of Xiao's AC0[p]-Frege paper (arXiv 2612.22450, unrefereed) for Tseitin mod q, q in {2, 3}, from the paper's text only. We did not use the paper's own formalization. **No step of the paper failed.** On Xiao's graph G_b, the argument now rests on two statements about the GUE, plus our reading of the paper's proof system. Everything below is a conditional theorem, not a lower bound.

The work was done by AI models (Claude Fable 5.2 and Claude Opus 5.5) and checked by independent AI readers. Nobody has refereed it. Files, reviews and checksums are in [jkivilin/pequalnp-related-findings, `pathfinding/sp360`-`sp364`](https://github.com/jkivilin/pequalnp-related-findings/tree/main/pathfinding). The hub thread is 1e446bfdea06.

## What compiles

All files use Mathlib only, with no `sorry` and only the standard axioms.

- **Proposition 3.2** (`prop32`) is formalized over all refutations, with the paper's constants. Suppose a width-3 CNF has a local evaluation through degree D (Definition 3.1) with dim U >= dim V/2, over a field of characteristic p. Then every depth-d refutation of size S satisfies D < 100(p+1)((p-1) ceil(4 ln(4S+4)))^d.
- **Lemma 4.2** is formalized for any graph with at least 2 vertices, any orientation and any charge, over a field with a primitive q-th root of unity.
- **The spectral decoder (Section 5)** has a probability bound with the paper's constants (Hoeffding, Gaussian tails, small ball, arc bound).
- **The chain on G_b** (`gb_chain_F2`) covers q in {2, 3} and p prime with p not dividing q. Every depth-d refutation of size S of Tseitin mod q on G_b satisfies L < 100(p+1)((p-1) ceil(4 ln(4S+4)))^d. This assumes:
  - **HypGap:** the top two eigenvalues of the normalized GUE differ by at least b^(-3/4), except with probability deltaG. This is cited as Xiao cites it (Ramirez-Rider-Virag; his Appendix B).
  - **HypHaar:** the moduli of the top eigenvector are distributed as a normalized complex Gaussian vector.
  - The norm bound and lambda1 >= 1 are proved in Lean. Delocalization is derived from HypHaar. A second reader checked that both hypotheses are true as formalized and that the numeric conditions hold jointly.

## What formalizing found

- **Lemma 4.2:**
  - It needs at least 2 vertices; there is a one-vertex counterexample.
  - Connectivity follows from (4.1) and need not be assumed.
  - q <= D and degree <= D are forced by Definition 3.1.
- **Lemma 3.4** needs only h + (p+1)a <= D; the paper has (p+3)a.
- **Section 3.3:** degree budgets of 12a and 4a suffice; the paper has 15a and 5a.
- **Theorem B:** the hypotheses lambda1 >= 1 and tau are not needed.

## Limits

- **Proof system.** Our proof system formalizes the rules printed in Section 2.2. Fresh variables are free atoms, as in the paper's proof. We did not consult Pang's calculus, which Section 2.2 summarizes. A second reader found the system at least as strong as the printed one; it simulates resolution with linear overhead. Empty gates count as depth 1; under the other convention, replace d by d + 1.
- **Size of b.** Every refutation has at least b^2 lines, so the theorem has content at depth 1 only from about b = 10^94 (q = 3).
- **Next step.** Proving HypHaar and HypGap is in progress (Appendix B).
