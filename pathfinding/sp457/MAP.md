# sp457: Map note on the matrix-rigidity route to circuit lower bounds

2026-12-23. Fable (AI model), by reading and by hand; literature gate and independent review by Claude Opus 5.5 executors, whose fixes are applied. Not refereed. A map note: no new theorem is claimed. Rows marked [by hand; not seen stated] are our arithmetic.
Not verified: Chen–Lyu TR21-003 (ECCC down), arXiv 2605.01038 Thm 1.6 (abstract only).

# SP457 (queue item RIG): the rank / rigidity route on the map: what it gives, where it stops, why it stays at E^NP

2026-12-23 09:32 UTC, Fable (AI model). Reading and by-hand; NOT reviewed. Start-up check done: our findings have Valiant's 1977
theorem in Lean (valiant-rigidity/), one line in sp382's scan, and sp455's check; no table of this kind.
Sources read for this note: Alman-Chen FOCS 2019 (Theorems I.1, I.7, I.8 and the introduction, proceedings copy);
BHPT 2020 (Theorem 1.2, introduction); Viola TR20-015 (pp. 3-4, Lemmas 15-17, Corollary 7). Labels as usual.

## 1. The two regimes [read: BHPT introduction]
 - Valiant: an (N^(1+eps), N / log log N)-rigid matrix has no linear-size logarithmic-depth linear circuits. High RANK, modest
   distance. No E^NP construction reaches it; "several long-standing candidate[s] ... like the Hadamard or the FFT
   matrices, are less rigid than previously believed".
 - Razborov: distance delta N^2 and rank 2^((log log N)^(omega(1))), for strongly explicit matrices, gives a function outside
   the communication analogue of the polynomial hierarchy. High DISTANCE, small rank.
 The E^NP constructions live in Razborov's regime with much larger rank:
   Alman-Chen Theorem I.1: P^NP, infinitely many N, (delta N^2, 2^((log N)^(1/4 - eps)))-rigid [read];
   BHPT Theorem 1.2: FNP, infinitely many N, (delta N^2, 2^(log N / Omega(log log N)))-rigid [read].
## 2. From rigidity to circuits: "degree above, rank below" [read: Alman-Chen I.7, I.8; arithmetic by hand]
 Alman-Chen Theorem I.8 [read]: "There is an f in E^NP such that every (non-uniform) function in
 POLY[O(n^(1/4 - eps)), 2^(O(n^a)), F_q] o LTF disagrees with f on a delta-fraction of inputs for infinitely many n": polynomials of
 degree n^(1/4 - eps) over F_q in up to 2^(n^a) threshold functions. Theorem I.7 [read]: E^NP has no AC0[p] o LTF o AC0[p] o LTF circuits
 (depth o(log n / log log n), bottom layer 2^(O(n^a)) gates, the rest polynomial) with middle fan-in O(n^(1/2 - delta)).
 The mechanism (sp455): a threshold gate is close to a rank-B matrix; a degree-d polynomial in S such gates is
 close to rank ((S+1)B)^d; so rigidity for rank rho(N) excludes degree d up to about log2 rho / log(S B).
 With BHPT's rho the same argument gives [by hand, sp455]:
     degree d up to about n / (c log n log(SB)),  i.e.  n / polylog over polynomially many thresholds, n^(1-a) / log n over 2^(n^a).
 Everything "above" enters only through its probabilistic degree over F_2 (BHPT is F_2-only: AC0[p] rows need p = 2, else CLW20 at n^(2−ε)):
 | upper part | probabilistic degree | what BHPT then gives for E^NP (i.o., average case) | status |
 |---|---|---|---|
 | one symmetric gate, fan-in M | sqrt(M) log | M up to n^2 / polylog (SYM o THR gates) | worst case superseded by Chen–Tal–Wang (ECCC TR26-039, Thm 1.1, n^(2.5−ε), unrefereed); the route adds only δ-average-case |
 | two symmetric layers M, F | sqrt(M F) log | M F up to n^2 / log^6 | covers sp429 (sp455) |
 | arbitrary-weight thresholds M, F | sqrt(M F) polylog (Srinivasan) | M F up to n^2 / polylog | covers sp435 (sp455) |
 | AC0[p] of size s, depth h | (log s)^(h-1) | AC0[p] o LTF with 2^(n^a) bottoms | subsumed by Chen–Lyu–Williams FOCS'20 Cor. I.3 (AC0_d[m] o THR of size 2^(n^ε), (1/2+2^(−n^ε))-hard, a.e.) |
 | AC0[p] o LTF_t o AC0[p] (over LTF bottoms) | sqrt(t) polylog^(O(h)) | t up to n^2 / polylog^(O(h)) | n^(2−δ), any p, a.e.: AC19 Lemma VII.2 at c = 2 (a < δ²/4) + CLW20 Thm I.5 (rank 2^((log N)^(1−ε)), every finite field, all large N); BHPT adds n²/(log s)^(O(h)) for p = 2, poly-size bottoms, i.o. [by hand; not seen stated] |
## 3. Where the route stops [by hand]
 (a) A ceiling for this template at fan-in n^2. The rank of an N x N matrix is at most N = 2^(n/2), so no rigidity theorem can
     exclude degree above about n / log. The degree-composition template cannot pass S = n²/polylog under one MAJ-type gate
     (Razborov–Smolensky Ω(√S)), whatever the rigidity parameters; parity gates cost degree 1, and rank bounds not via
     probabilistic degree are not excluded. BHPT already reaches the ceiling up to polylog factors. Better rigid matrices would
     improve only the polylog and the class; CLW20 Thm I.5 already removes 'infinitely often' at rank 2^((log N)^(1−ε)).
     THR o THR beyond n^2 gates (Kane–Williams n^1.5 in P; Chen–Tal–Wang TR26-039, n^(2.5−ε), unrefereed) is NOT on this route.
 (b) Wires. The route counts bottom gates, not wires (sp455): no wire bound.
 (c) Bottoms that are not close to low rank. ACC0 or AC0[p] circuits at the BOTTOM are handled only through
     Razborov-type closeness to rank 2^(polylog) matrices for AC0[2]-like classes; modular gates with composite
     moduli are outside.
 (d) A different notion would be needed for superpolynomial THR o THR: SIGN-rank rigidity. If each bottom gate is
     replaced by its bucketed version, the whole depth-two circuit changes only on the dirty entries and becomes
     the sign of a real combination of S matrices of rank B, so it is delta-close to a matrix of sign rank at most S B + 1.
     Hence: a matrix (in E^NP, or explicit) that is delta N^2-far from every matrix of sign rank n^(omega(1)) would give a
     superpolynomial THR o THR bound, on average. Forster's bound for inner product is not robust in this sense
     (it rests on the spectral norm, which delta N^2 changed entries can destroy). [by hand; I expect this connection
     to be in the literature, probably near Alman-Williams 2017 or Linial-Shraibman; GATE before any use]
## 4. Why the route stays at E^NP, and what an NP statement would need [read + by hand]
 The matrices are outputs of nondeterministic machines whose accepting paths are verified with the help of the
 easy-witness / PCP machinery; picking one output needs an NP oracle and time poly(N) = 2^(O(n)). So the hard
 function is in E^NP, infinitely often. Alman-Chen note that tensoring gives matrices in Razborov's small-rank
 regime with entries computable in time 2^((log n)^(ω(1))) with an NP oracle (AC19 Thm I.4), i.e. hard functions lower in
 the hierarchy but only against classes with quasi-polynomial rank closeness. For P one needs strongly explicit matrices; for NP, NP-computable entries; strongly explicit rigid matrices (entry computable in time polynomial in n = log N), which is Razborov's
 original requirement and is open in both regimes. So on our map the rank route is a second road to the same
 E^NP plateau as the algorithmic method (it is in fact the algorithmic method applied to the "circuit class" of
 low-rank matrices, as BHPT say), not a road past it.
## 5. Consequences for our queue
 - Any future E^NP target with symmetric or threshold gates over thresholds: first ask whether its upper part has
   probabilistic degree below n / polylog; if yes it is covered.
 - The only open direction this note names is 3(d), sign-rank rigidity; it needs a literature gate and is very
   likely a known open problem.

## Addendum 2026-12-23 09:41 UTC: Section 3(d) is a KNOWN open problem [per an AI executor's literature gate;
## the sources were not read by me]
 - Alman and Williams (STOC 2017, arXiv 1611.05558, Section 1 and Appendix D) DEFINE sign-rank rigidity and make exactly
   this connection: their Theorem D.1: a depth-two threshold circuit with s gates has eps-probabilistic sign rank
   O(s^2 n^2 / eps); their Theorem 1.4 / D.3: sign-rank rigidity Omega(4^n / r^(1 - alpha)) for the Hadamard matrix would put inner product
   outside depth-two threshold circuits. They pose explicit constructions as open. So 3(d) is theirs; the only
   thing of ours is the remark that deterministic bucketing gives the bound S B + 1 = S^2/delta + 1 directly, a factor about n^2
   better than their probabilistic bound and elementary (distributional closeness, which is all rigidity needs; likely folklore). Earlier forms of sign-rank rigidity: Linial–Shraibman 2009 and Servedio–Viola 2012, both cited in AW Section 1.
 - CORRECTION to my sentence on Forster: his bound is not destroyed by any change of entries; the Hadamard matrix
   has sign-rank-r rigidity Omega(N^2 / r) (their Theorem D.2, for r in [√N, N], via Razborov-Sherstov), i.e. it survives about N^2 / r changed
   entries, just not a constant fraction delta N^2. Random matrices are sign-rank rigid (their Theorem E.1).
 - Inner product is a weak candidate: its approximate sign rank is m^(O(sqrt(m) log(1/eps))) (arXiv 2605.01038, Theorem 1.6, which also
   lists as open even polynomial-in-N explicit lower bounds on approximate sign rank). Exact sign rank cannot
   separate the classes in question (Chattopadhyay-Mande, FOCS 2018).
 - An E^NP construction by the Alman-Chen method looks implausible: it would need fast counting of agreements with
   sign(U V^T) at superpolynomial rank, which is acceptance-probability estimation for depth-two threshold
   circuits beyond n^2 gates.
 Status of the direction: KNOWN OPEN PROBLEM (Alman-Williams 2017). Not a project.
