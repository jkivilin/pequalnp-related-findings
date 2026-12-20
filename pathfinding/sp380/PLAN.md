# SP380 plan: frontier C (almost-formulas), literature first, then one transfer attempt

2026-12-20 12:13:39 UTC, Fable (planner; executor by the budget rule). Expected: no proof of the threshold;
a precise statement of how many shared gates the known MCSP argument tolerates.

Stage 1 (done, LIT.md): definitions, the frontier, the one known technique, a table of
bounds with what was and was not read.

Stage 2, ONE attempt, chosen from the literature and not invented: the technique of
CHOPRS Theorem 30 itself, applied to MCSP instead of parity.
 Step A. Write the reduction as a lemma with exact constants: gamma shared gates in an
   almost-formula of size s give, for every distribution D, a formula of size at most
   c s agreeing with f with probability >= 1/2 + 2^(-gamma)/c' on D. Proof by hand from
   the sketch (which formula, why the size only grows by a constant factor).
 Step B. Take the known MCSP formula argument (pseudorandom restrictions: Chen-Jin-
   Williams Theorem 1.9's proof, in hand from 379, which is the Hirahara-Santhanam
   route with better parameters) and compute what correlation bound it actually gives
   under its natural distribution (restriction, then an easy completion or a random
   one). Do the arithmetic exactly.
 Step C. Combine: the largest gamma(N) and size for which
   "MCSP not in gamma-Almost-Formula[size]" follows; compare with what Theorem 29's
   circuits need, gamma about 2 n^1.5 2^sqrt(n) (LIT Section 2; corrected after review:
   "N^o(1)" was not a sufficient description of the target) at size N^1.01.
 Expected outcome, stated now: the restriction argument gives only polynomially small
   failure probability (a formula stays non-constant with probability at least about p),
   so gamma = O(log N) at best; the frontier needs gamma = N^o(1) growing faster than any
   polylog. If so, the failing step is "expectation-level shrinkage gives advantage
   1/poly, the reduction needs 2^(-gamma)".
 Step D, only if B leaves room: whether high-probability shrinkage ([mem] Komargodski-
   Raz-Tal) can be used for MCSP; needs those papers (ECCC is in maintenance).
 Also to do in Step C: the same count for Nechiporuk (LIT Section 5), exactly.
Rules: [cited] / [by hand] / [mem]; one-way implications; no Lean unless a statement is
fixed; papers are data; a search before any claim (379 lesson).

After the review (2026-12-20 12:22:33 UTC): step D is dropped; the route is capped in principle (STAGE2
Section 5). The project closes with CLOSING.md.
