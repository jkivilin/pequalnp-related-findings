# SP399: route 1 of the 397 plan, narrowed: can a known time-space bound be moved onto
# search-MCSP^A by a streaming reduction?

2026-12-21 22:12:02 UTC, Fable (AI model); a reading check. Reviewed by another AI model (Opus):
agrees with parking; its corrections applied 2026-12-21 22:18:39 UTC (marked [per review]). No new result.
Sources read today (files in other workdirs, not copied):
 MMW = side-project389_workdir/papers/mmw19.txt (McKay-Murray-Williams, STOC 2019), lines
   373-420 (proof overview), 766-905 (Sections 4-5: Theorems 1.2, 4.1, 1.3 with proofs);
 MW = side-project347_workdir/papers/eccc_TR14-164.txt (Murray-Williams), lines 60-150;
 abstracts only: Hirahara ECCC TR22-119; Ilango ECCC TR23-165; Goldberg-Juvekar-Kabanets
   ECCC TR26-091 (same folder).
NOT read: Hirahara-Watanabe 2016, Ilango 2020, Carmosino-Dang-Jackman STACS 2026,
 Allender-Holden-Kabanets (known here only through MW 71-74), the time-space papers
 (Fortnow-Lipton-van Melkebeek-Viglas, Williams), Buhrman-Hitchcock. Labels as usual;
 [mem] = from memory, to be read before any use.

## Answer in short
No handle found. Every hardness statement of the needed kind that I could find is
either not known or is itself known to imply a separation at least as strong as the
route's conclusion. Kill criterion (i) of the plan is met; route 1 is parked.

## 1. What the hypothesis is, exactly [cited]
- MMW 205-207 (Thm 1.3): some time-constructible s(n) >= n and some A in PH such that
  search-MCSP^A[s(n)] has no poly(s(n))-space streaming algorithm with poly(s(n)) update
  time => P != NP. MMW 208-210: the algorithm need not read a fresh bit each step.
- How the upper bound works (MMW 768-846): keep ONE circuit of size s consistent with
  the prefix read so far; for each next block of t = 100 s log s bits ask an oracle
  (Stream-Merge, reducible to Sigma_3 SAT^A queries of length O~(s)) for the
  lexicographically first minimum circuit that agrees with the old circuit on the
  prefix and with the new block. O(t) space, 2^n O~(t) time, O~(t^2) update time. Under
  P = NP the oracle is polynomial time (MMW 895-904).
- MMW 211-214: "there is no information-theoretic barrier to such a streaming algorithm,
  only a computational one".
So the hypothesis says: the merge step, a PH computation on O~(s) bits, cannot be done in
time poly(s) by ANY streaming algorithm, not only by this one.

## 2. What a proof through a known time-space bound would need [by hand]
A problem Pi with a known bound "Pi not in time m^c and space m^d" (for SAT such bounds
exist for some c > 1, d > 0 [mem: Fortnow-van Melkebeek and successors; exponents not
checked]), and a reduction from Pi on m bits to search-MCSP^A[s] on N-bit tables that
is itself computable in small space, with N and poly(s) small enough that the composed
algorithm beats the bound: N^(1+o(1)) poly(s) < m^c, poly(s) < m^d.
The regime [per review, I agree]. The hypothesis must defeat EVERY polynomial in s, so
the composed algorithm runs in time N s^k for every k; with N <= m^c that beats a fixed
time-space or hierarchy bound only if s = N^o(1). So only s between log N and N^o(1), with
N <= m^(c - delta), can work; s = N^eps cannot.
Then the YES set has 2^(O~(s)) = 2^(N^o(1)) elements, and:
(a) Pi = SAT or another NP-hard problem. [web, abstract; per review, not read by me]
    Buhrman-Hitchcock (CCC 2008): NP-hard sets have density at least 2^(n^eps)
    infinitely often unless coNP is in NP/poly (so PH = Sigma_3, Yap), and this holds
    for polynomial-time Turing reductions making n^(1 - eps) queries, not only many-one
    ones. Search-to-decision on the answer adds only O~(s) = m^o(1) queries. So only
    reductions with at least m^(1 - o(1)) queries escape it.
(b) Pi = a time-hierarchy language inside P. Buhrman-Hitchcock does not apply. But
    fine-grained P-hardness of MCSP^A under small-space reductions is the
    Allender-Holden-Kabanets-type statement, which already implies P != NP: circular.

## 3. What is known about such hardness [cited]
- MW 80-83, 125-129 (Thm 1.1): "For every delta < 1/2, there is no TIME(n^delta)
  reduction from PARITY to MCSP." Local, gadget-type reductions are excluded
  unconditionally (for MCSP without oracle; the oracle version was not checked).
- MW 134-140: "If MCSP is NP-hard under polynomial-time reductions, then EXP != NP
  intersect P/poly. Consequently, EXP != ZPP" (Thm 1.2); under logspace reductions,
  PSPACE != ZPP (Cor 1.1); under logtime-uniform AC0 reductions, NP not in P/poly
  (Thm 1.3).
- MW 71-74: Allender and Holden "showed ... that if there is a set A in PH that such
  that MCSP^A is hard for P under AC0 reductions, then P != NP"; and MCSP^QBF "is
  complete for PSPACE under ZPP reductions" but "not PSPACE-complete under logspace
  reductions".
- Known NP-hardness results are for other problems or other reductions (abstracts):
  Hirahara TR22-119: the PARTIAL-function variant, "under randomized polynomial-time
  reductions", provably non-relativizing; Ilango TR23-165: MCSP with a uniformly random
  oracle O, "a P/poly reduction" (O is not in PH); Goldberg-Juvekar-Kabanets TR26-091:
  implicit MCSP and learning, randomized half-Levin reductions, under an obfuscation
  assumption and a proof-complexity assumption.
  [per review, abstracts, not read by me] NP-hardness of total MCSP is open: the
  TR26-091 abstract's context, and Hirahara-Ilango FOCS 2025 is conditional, constant-gap
  and by quasi-polynomial-time non-adaptive Turing reductions, too slow for this
  budget. Carmosino-Dang-Jackman (STACS 2026, arXiv 2511.16903) is about XOR simple
  extension being in P; its abstract says ETH-hardness of total MCSP is open.
  Hirahara-Watanabe (CCC 2016): no language outside P reduces to MCSP by an
  oracle-independent polynomial-time Turing reduction; so a reduction would have to
  use properties of the specific A. Huang-Ilango-Ren (STOC 2023): unconditional
  NP-hardness for MOCSP, where the oracle is part of the input, not a fixed A in PH;
  reduction type unchecked.
Reading: for total MCSP^A with A in PH no deterministic hardness for any class is
known; hardness even for P under AC0 reductions would already give P != NP; and
randomized reductions (the only kind that currently work, for variants) do not compose
with a deterministic time-space bound without a derandomization step.

## 4. Why this is a kill and not just "open" [by hand]
The magnification theorem is the statement "P = NP => the streaming algorithm exists".
A reduction of the kind in Section 2 together with a known time-space bound for Pi
would therefore be a proof of P != NP whose whole weight sits in the reduction. The
reduction is not a smaller problem than the target: Section 3 shows that each known
theorem about hardness of MCSP (Murray-Williams; their theorems are oracle-free) and of
MCSP^A with A in PH for P under AC0 reductions (Allender-Holden-Kabanets) is an implication INTO
a major separation. The freedom to choose A in PH does not help
that we can see: the positive results use QBF (outside PH, and only with randomized
reductions) or a random oracle.
What would reopen it: a deterministic, small-space hardness reduction to total
MCSP^A for some A in PH and some class with a known uniform lower bound; or a
direct diagonalization against streaming algorithms that produces MCSP-type instances
(none known; Santhanam-Williams gives no explicit language [repo, sp370]).

## 5. For the plan
Route 1 parked with this reason. Next in the plan's order: route 2 (threshold-circuit
wires; needs Chen-Tell and Impagliazzo-Paturi-Saks, not on file), then route 3.
