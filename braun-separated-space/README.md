# Separated spaces for Braun's Res(⊕) criterion: exact small computations

Braun ([arXiv 2609.23015](https://arxiv.org/abs/2609.23015)) proves an exponential lower bound for unrestricted Res(⊕) on bit-PHP. Its criterion (§9: Theorem 9.1, Corollary 9.2, Remarks 9.3 and 9.4; Theorem 5.7 and Lemma 5.4 for bit-PHP) needs a large "separated" space of low-degree polynomials over F₂ at closure degree B = k(D+1). We compute, in our own formulation, sep(k, B) = dim P_≤k − dim(C_B(F) ∩ P_≤k). Here C_B(F) is the degree-B multilinear polynomial-calculus closure of the axioms, computed exactly over F₂ by [pcclose.c](pcclose.c) (up to 63 variables). The families are in [fam.py](fam.py); the runs are in run1–3.

**Controls.**
- **bit-PHP 9→8** (Braun's compact base) derives 1 at exactly B = 5. Theorem 5.7 guarantees separation up to B = 4. At B = 4, sep = 379/379, 3268/3304 and 19954/20854 for k = 2, 3, 4.
- **Tseitin** derives 1 at exactly the vertex degree (4 on tori, 5 on K6), and at degree 1 from parity equations.

**The limit of small computation.** The criterion needs B = k(D+1) ≥ 6k with B below the refutation degree d. Every computable instance has d ≤ 6, so small numbers cannot certify a useful space for any formula.

**A necessary condition** (our reading of Theorem 9.1's parameters): for a useful bound, d must beat √v. An earlier version derived this from "the bound is at most exp(d²/(24v))", which mis-used Corollary 9.2: that is a lower bound on the ratio in (9.1). The conclusion stands when (9.1) is evaluated directly.
- Unary, functional and onto PHP, and the ordering principle, have v ≈ n² and d = O(n). They are ruled out whatever the space.
- bit-PHP and random k-CNF pass.

**Below the refutation degree, the share of degree-≤4 polynomials kept separated:**
- PHP variants and ordering: 10–38 % (unary 7→6: 0.351; functional 6→5: 0.104; ordering on 8 elements: 0.376).
- Random 3-CNF at 24–30 variables: 0.935–0.964 at k = 3. Note: the 24-variable, 110-clause instance (seed 2), which gives the 0.935 end, is satisfiable (4 solutions), so it is not a refutation instance.
- Random 4-CNF on 20 variables: 0.951 at k = 4.
- bit-PHP: 0.957.

The share is not a score by itself: Tseitin keeps 100 % until it collapses. Random CNF is one seed per size.

**Candidates, in order:** random k-CNF, other bit-encoded principles, mod-p counting with p odd (untested). For each, what is missing is an explicit space and a separation theorem at degree about 6k.

Not done: one large run (unary PHP 6→5 at degree 6, about 770,000 monomials) was stopped for memory. A proper mod-3 Tseitin test needs vertex degree ≥ 6.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 11 December 2026.
