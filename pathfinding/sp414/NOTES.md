# SP414 (queue item 1): the algorithmic method, a map of the frontier

2026-12-22 11:18:14 UTC, Fable (AI model); a reading map from introductions and theorem statements; not reviewed.
No new result. Sources read today, with file and lines:
 MW  = Murray-Williams, SIAM J. Comput. 49(5) 2020 (side-project384_workdir/papers/user-supplied/
       18m1195887.txt): abstract, lines 196-245 (Theorems 1.4-1.6 and the Gap-UNSAT definition);
 CTW = Chen-Tal-Wang, ECCC TR26-039 (side-project411_workdir/papers/user-supplied/TR26-039.txt):
       lines 76-215 (introduction, Theorems 1.1-1.2, review of prior algorithms);
 Nag = ECCC TR26-167 v3 (same folder, paper_v3.txt): lines 100-330 (Theorem 1.1, Tables 1-2,
       relation to CTW and Kane-Williams). AI-assisted and unrefereed: reading material only.
Earlier: Chen-Tell (sp400, sp403); Williams' ACC paper on file (sp384), not re-read today.
NOT read: any proof; Tamaki; Alman-Chan-Williams; Chen-Williams; Chen-Lyu-Williams;
Kabanets-Kane-Lu; Bathie-Williams. Rows resting on them are marked "via" the citing paper.

## 1. The transfer theorems (algorithm => lower bound), all one-way
| Algorithm needed for class C | Conclusion | Source |
|---|---|---|
| non-trivial SAT or acceptance-probability estimation (time 2^n / n^omega(1)) for C | NEXP not in C | Williams, via CTW 104-112 |
| Gap-C-UNSAT on n inputs, size 2^(n^eps), nondeterministic time 2^(n - n^eps) | for all k: NTIME[2^(log^c n)] has no 2^(log^k n)-size C-circuits (NQP not in C at quasi-polynomial size) | MW Theorem 1.5 (lines 210-218) |
| Gap-C-UNSAT on n inputs, size 2^(eps n), nondeterministic time O(2^((1 - eps) n)) | there is c with: for all k, NTIME[n^(c k^4 / eps)] has no n^k-size C-circuits. That is a FIXED-POLYNOMIAL LOWER BOUND FOR NP against C | MW Theorem 1.4 (lines 205-209) |
| acceptance-probability estimation for an XOR of two n^alpha-size THR of THR circuits, non-trivial time | E^NP needs more than n^alpha-size THR of THR | Chen-Williams, Bathie-Williams, via CTW 143-146 |
| quantified derandomization of depth-d TC0 with n^(1 + c^(-d)) wires, c < 1.618 | NEXP not in TC0 | Chen-Tell (sp403) |
C must be "typical" in MW's sense for the first three rows (definition not re-read).
The third row is the only statement in this framework that reaches NP. Our earlier plans
(sp397, sp407) did not list it; PATHFINDING has Murray-Williams only for the NQP result.

## 2. What is proved (the frontier), with the hard function's class
| Class | Bound | Hard function in | Type | Source |
|---|---|---|---|---|
| AC0[m] (ACC0), polynomial size | not computable | NEXP; then NQP | worst case | Williams; MW (via CTW 84-88) |
| ACC of THR, size n^(log^k n) | not computable | NQP | worst case | MW abstract |
| THR of THR, n^(1.5 - eps) gates | | P | worst case | Kane-Williams, via CTW 92-94 |
| THR of THR, n^(5/2) / polylog wires | | linear time | average case | Kane-Williams, via Nag Table 1 |
| THR of THR, n^(5/2) / polylog wires (their "d = 1") | | P | worst case | Kabanets-Kane-Lu, via Nag Table 1 |
| THR of THR and SYM of SYM, n^(2 - eps) gates | | E^NP | worst case | Tamaki, via CTW 94-95 and footnote 3 |
| AC0 of THR of THR, n^(2 - eps) bottom gates, any number of middle gates | | E^NP | worst case | Alman-Chan-Williams, via CTW 126-129 |
| THR of THR and SYM of THR, n^(2.5 - eps) gates | | E^NP | worst case, infinitely often | CTW Theorem 1.1 |
| SYM of THR and THR of THR, n^3 / polylog wires | | E^NP | correlation 1/2 + n^(-c), almost every length | Nag Theorem 1.1 (unrefereed) |
| depth-d TC0, n^(1 + c^(-d)) wires, c = 2.414 | | P (parity) | worst case | Impagliazzo-Paturi-Saks (sp400); not the algorithmic method |
Nag also announces a "successor manuscript" reaching n^(7/2) / polylog wires (lines 118-119);
not on file, not assessed.

## 3. The smallest classes with no bound, as far as these sources say
(a) THR of THR with n^(2.5) gates or more (CTW 96-97 state n^(2.001) as the question their paper
    answers; the next exponent is open), or n^3 wires or more (beyond Nag).
(b) SYM of SYM with n^2 gates or more: CTW footnote 3 says their method does NOT extend to it;
    Tamaki's n^(2 - eps) is the record.
(c) Depth 3 with arbitrary thresholds in all three layers, even at n^(1 + eps) GATES for a
    function in E^NP: none of the rows above covers it (Alman-Chan-Williams has AC0 on top;
    Kane-Williams' depth-3 result has a majority on top [repo, sp404]). [by hand; I may be
    missing a paper: marked for the reviewer.]
(d) ACC of THR of THR: not covered by MW's ACC of THR [by hand, same caveat].
(e) Anything for NP: the hypothesis of MW Theorem 1.4 asks for savings 2^(eps n) on circuits of
    size 2^(eps n). The algorithms behind every row of Section 2 save 2^(n^delta) at best
    (CTW Theorem 1.2: time 2^(n - n^Omega(eps))). So the NP row is far from every known
    algorithm, for every class where the conclusion is not already known. [by hand]

## 4. One precisely stated open algorithmic problem (the plan's success criterion)
PROBLEM A (depth 3, gates). For some eps > 0, give a deterministic algorithm that, for an XOR
of two depth-3 circuits of arbitrary-weight threshold gates with n inputs and n^(1 + eps) gates
each, estimates the acceptance probability to additive error o(1) in time 2^n / n^omega(1).
By the transfer of row 4 of Section 1 (stated for depth 2 in the sources; the depth-3 form
has to be checked in Chen-Williams / Bathie-Williams, UNREAD) this would give a function in
E^NP without depth-3 threshold circuits of n^(1 + eps) gates: a one-way result for the E^NP / NEXP
track, not for NP.
Why this one: it is the first place where the restriction-plus-polynomial pipeline of
Chen-Tal-Wang has no obvious analogue (after restricting, the middle layer does not collapse
to counting polynomials), and it sits exactly at the Allender-Koucky scale n^(1 + eps), where for
SELF-REDUCIBLE functions such a bound would already be a breakthrough; for E^NP it is not
known to be.
Kill for item 8 of the queue (the second step): a paper that already has it, or a reduction
showing Problem A implies quantified derandomization at Chen-Tell's threshold.

## 5. For the pathfinding record
- The algorithmic method has a theorem that reaches NP (MW 1.4), with a hypothesis no known
  algorithm approaches. That is a precise "what would be needed" statement and belongs in
  the map; it is not a route we can act on.
- Every proved row has its hard function in E^NP, NQP or NEXP except the restriction-based
  ones, which are in P and stop at depth 2 or at the parity cap.
