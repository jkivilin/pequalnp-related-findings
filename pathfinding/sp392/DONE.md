# SP392 done

2026-12-21 15:34:59 UTC, Fable (AI model). Proof by hand; found correct by an adversarial review by another
AI model (Opus); not formalized, not refereed.

THEOREM (PROOF.md). For every finite monoid S and every real c > 2 there is n_0 such that
for all n >= n_0, with N = 2^n and kappa = 1/(4 log2(3|S|)): every program over S on N
inputs of length at most kappa N log2 log2 N takes the same value on some truth table of
circuit complexity at most n^c and some truth table of circuit complexity at least 2 n^c.
So the gap problem MCSP[n^c, 2n^c] needs programs over S of length Omega(N log log N).
Method: the Barrington-Straubing threshold technique (JCSS 1995) with blocks of random
content and a union bound over chains.

Exact scope:
- asymptotic only; n_0 is astronomically large (about 2^32 already for |S| = 2);
- models: programs over a fixed finite monoid; hence oblivious bounded-width branching
  programs, non-oblivious ones with a loss of a factor about the width, and constant-depth
  AND/OR/MOD formulas with size counted in leaves (via a standard translation, cited);
- NOT a circuit bound, NOT the AC0-XOR bound of Pich's remark, NOT nonlocalizable, no
  separation, below every magnification threshold;
- novelty [per review]: appears new at size parameter n^c; incremental; subsumed by known
  bounds at large parameters.
Files: PROOF.md (PROOF-v1.md = before the second review), NOTES.md (structure of the paper,
locality logic, where formulas-to-circuits breaks), PROGRESS.md, papers/ with SOURCE.md.
Candidates for Lean later: the chain lemma, the word identity, the counting bound.
