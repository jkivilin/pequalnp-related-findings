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
  separation, below every magnification threshold we know of;
- novelty [per review]: appears new for bounded-width programs and for formulas with MOD gates
  at s = n^c; incremental. Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam (ECCC TR19-168) Thm 52 already gives Omega(N log N) gates for MCSP[n^c, n^(2c)] against constant-depth AND/OR circuits (even with small-fan-in oracles) for one fixed constant c (T 1971-1973, proof 2104-2110), so the AND/OR-formula
  part is not new for such c; CKLM, CHMY and GIIKKT are at thresholds 2^Theta(n).
Files: PROOF.md (PROOF-v1.md = before the second review), NOTES.md (structure of the paper,
locality logic, where formulas-to-circuits breaks), PROGRESS.md, papers/ with SOURCE.md.
Candidates for Lean later: the chain lemma, the word identity, the counting bound.
