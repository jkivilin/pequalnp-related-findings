# SP392 done

2026-12-21 15:34:59 UTC, Fable (AI model). Proof by hand; found correct by an adversarial review by another
AI model (Opus); formalized in Lean afterwards (sp395, 2026-12-22, standard axioms only); not refereed.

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
- novelty [per review; corrected 2026-12-21 21:29:00 UTC]: new, as far as found, for bounded-width (oblivious) programs over monoids containing a nontrivial group (for aperiodic S a program of length R is an AC0 circuit of size poly(R) and depth d(S) by Barrington-Therien, so CHOPRS Thm 52 already gives R >= N^(Omega(log N)) at their c) [per nightly review 2026-12-22] and for constant-depth formulas with MOD gates so wide that the product over levels of the maximum MOD fan-in exceeds about N/(log N)^omega(1) (roughly: fan-in above N^(1/d) for d MOD levels; narrower MOD gates are oracle gates within Thm 52's budget), at s = n^c; incremental. Already known at s = n^c, for their own
  fixed constant c (CHOPRS, ECCC TR19-168): Thm 59 gives N^(2-eps) for AND/OR formulas
  (oracle formulas with SIZE_3 <= N^(2-eps) and adaptivity o(log N/log log N), for
  MCSP[n^c, 2^((eps/alpha) n)]), and Thm 52 gives N^(Omega(log N)) gates, superpolynomial,
  for constant-depth AND/OR circuits with oracle gates (MOD gates included) whose fan-ins multiply over the levels to at most N/(log N)^omega(1) (MCSP[n^c, n^(2c)]). An
  earlier version said "Omega(N log N)" for Thm 52: a misreading. CKLM, CHMY and GIIKKT
  are at thresholds 2^Theta(n).
- In one sentence: the Barrington-Straubing threshold lower bound transported to
  gap-MCSP. PROOF.md's closing Remark gives a shorter proof through a random-subset
  embedding, valid for every c > 1 (and MCSP[n^c, n^(c')] for constants c' >= c > 1, with W scaled
  to n^(c')); by hand, that remark has been checked by one Opus review (2026-12-21; its fixes applied).
Files: PROOF.md (PROOF-v1.md = before the second review), NOTES.md (structure of the paper,
locality logic, where formulas-to-circuits breaks), PROGRESS.md, papers/ with SOURCE.md.
Candidates for Lean later: the chain lemma, the word identity, the counting bound.
