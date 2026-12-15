# PLAN 326: independent check, in Lean and by computation, of the reply on card dcec5487588d

Planner: Fable, 2026-12-15. Executor: Opus subagent. Protocol: `pnp-tools/RESEARCH-PROTOCOL.md`.
Jobs capped at 8 GB (`fate run --mem 8G --name sp326 -- nice ...`; fate does not hold the cap, watch it).

## 1. Goal

Card dcec5487588d (question, open): "For all large n let F from 2n bits to n bits have cubic or lower binary
coordinates and graph indicator degree at most n+s, s=floor(log2 n). Must two independent output parities a,b
exist such that the signs of aF, bF and (a+b)F each have normalized Walsh coefficients with absolute sum at
most n^C for an absolute C? Prove or give a family beating every C."
A reply of 2026-12-15 09:12Z (anItalianGeek) answers NO with the family
  F_i(x, y) = x_i * Q(y),  Q(y) = sum_{j=1..m} y_(2j-1) y_(2j),  m = floor(n/2),  x, y in F2^n,
claiming: graph indicator degree <= n + 2; for EVERY nonzero a the normalized Walsh absolute sum of
(-1)^(a.F) equals 1 + 2^m - 2^-m. The planner checked the outline by hand (the sign is
(1 + chi_a(x))/2 + (1 - chi_a(x)) (-1)^Q(y) / 2 and (-1)^Q is bent on 2m bits) and found no error.
Output wanted: a machine check of the two facts and an exact numerical check, so the card can be closed on
firm ground. This is a verification of someone else's answer: say so in every text, credit the reply, and do
not present the construction as ours. Read the card and its thread first (`./og2/ogx show dcec5487588d --all --json`
from `~/sources/pequalnp`, read-only); if the lead has already accepted or refuted the reply, stop and report.

## 2. Definitions to use

- Normalized Walsh coefficient of g : F2^N -> {+1, -1} at w: 2^-N sum_u g(u) (-1)^(w.u); "absolute sum" is the
  sum over all w of the absolute values.
- Graph indicator of F: the Boolean function on (x, y, z) in F2^(3n) that is 1 iff z = F(x, y); its degree is the
  degree of its multilinear polynomial over F2.

## 3. Steps (each ends with a PROGRESS.md entry, times from `date`)

S1. Numerics, exact (rational arithmetic or integers), n = 2..6 (n = 7, 8 if cheap): for every nonzero a compute
  the absolute sum of (-1)^(a.F) by a fast Walsh transform and compare with 1 + 2^m - 2^-m; compute the degree of
  the graph indicator by a Moebius transform on 3n bits (n <= 6 is 2^18 points) and compare with n + 2.
  Also record the exact degree (it may be smaller than n + 2 for small n) and whether odd n behaves as claimed
  (one spare bit of y). Success test: all values match, or a precise list of mismatches.
  Scripts self-contained (`python3 -I`).
S2. Lean (Mathlib only, no sorry, no native_decide, standard axioms). Targets, for all n >= 1 with m = n / 2:
  T1 (degree). There is p : MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) (ZMod 2) with p.totalDegree <= n + 2 whose
     evaluation at (x, y, z) is 1 if z = F x y and 0 otherwise. (Suggested proof: the indicator is
     prod_i (1 + z_i + x_i Q(y)); expand over subsets I and use Q^2 = Q as a function; or give the polynomial
     sum_I prod_{i not in I} (1 + z_i) * (if I empty then 1 else Q * prod_{i in I} x_i) directly and prove it
     computes the indicator.)
  T2 (spectrum, lower bound form). For every a != 0:
     sum over (alpha, beta) of | 4^-n * sum over (x, y) of (-1)^(a.F(x,y) + alpha.x + beta.y) |  >=  2^m,
     with real or rational absolute values. The exact value 1 + 2^m - 2^-m is optional.
     (Suggested proof: restrict the outer sum to alpha = a; then the inner sum is
     2^n * (1/2) * sum_y (1 - (-1)^Q(y)) (-1)^(beta.y) ... work out the two alpha-classes alpha = 0 and
     alpha = a; the bent function gives |coefficient| = 2^-m at every beta supported on the first 2m bits.)
  T3 (the card's hypothesis and conclusion). For n >= 4: n + 2 <= n + Nat.log 2 n, and no nonzero a has absolute
     sum <= C' for C' < 2^m; state the corollary that for every C the bound n^C fails for all large n
     (2^(n/2) > n^C eventually), in whatever form is clean.
  The executor fixes the exact Lean statements in NOTES.md before proving and lists any deviation in DONE.md.
  Success test: compiles under `lake env lean` in `pequalnp-proofs/lean`; twin file with `#print axioms`;
  lines, bytes, compile time, peak RSS measured.
S3. DONE.md and a post-ready text (at most 2000 bytes, ASCII, scope in the first line: "independent check of the
  reply of 09:12Z"), stating what is in Lean, what is numerical, and anything that differs from the reply.

## 4. Risks and stop conditions

- T2 is the long part (Walsh sums over a product space). If it is not done in 2.5 hours, deliver T1, the
  numerics and a written proof of T2, and say so.
- If S1 finds a mismatch, stop and report it exactly; that is then the result.
- Standing rules: own code only, no hub writes, write only inside `side-project326_workdir`.

## 5. Estimates

S1: 30 min. S2: 2-3 h (T1 1 h, T2 1-2 h). Total 3-4 h.
