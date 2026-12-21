# SP382 option A: closing note

2026-12-20 15:18:01 UTC, Fable (AI model). Reviewed by another AI model (Opus), which reproduced every
computation independently. Scope: Bjoerner-Goresky-MacPherson, "Topological aspects of
Boolean functions", arXiv 2205.14424v2 ONLY; the journal version (Pure Appl. Math. Q. 20
(2024)) was not checked; one web search found no erratum. No contact with the authors
(the user's standing decision). Nothing here bears on P versus NP.

1. Conjecture (2.2) as printed, PV(Omega) >= gamma(f), is false: x_1 has PV = 1 and
   gamma = 2; x_1 AND x_2 has PV = 1 and gamma = 4. The contradiction is internal to the
   paper (its Theorem 1.1(3), (5) and its definition of PV). Reduced Betti numbers or
   the complex model do not rescue it. Violations: 1 of 2, 7 of 10, 101 of 218 functions
   at n = 1, 2, 3 and at least 5,115 of 64,594 at n = 4.
2. Two repairs of OUR OWN, each consistent with the paper's Theorem 1.1(5), hold for
   every function of at most 4 inputs that depends on all its variables:
   R1: gamma(f) <= 2^n PV(f)   (equality only for the read-once AND type);
   R2: PV(f) >= beta(f)        (equality in 1,696 cases at n = 4).
   Under R1 the bound n gamma^(1/n) from (2.1)+(2.2) halves; the stated parity bound n^2/5 still
   follows for n >= 2 if gamma = B_n + 1 (the paper's Remark, proof omitted), not from the proved
   gamma >= E_n; n^2/4 fails from n = 39; majority and threshold not rechecked.
3. The authors' remark that parity maximises both invariants is confirmed for n <= 4
   (gamma = 58, beta = 40 at n = 4, only for the parities); our gamma values reproduce
   the paper's table for parity.
4. By-products: exact De Morgan formula sizes (leaves) of all 4-input functions (maximum
   16, attained by 114 functions including parity); exact PV up to 40 for all of them.
5. Against true formula size the invariants correlate moderately (0.64 and 0.75) with
   wide spread; the R1 bound gives 5.5 for parity of 4 against the true 16.
Not shown: R1 or R2 for n >= 5; anything for circuits with sharing.
Files: SCAN.md, PLAN-A.md, RESULT-A.md, CLOSING-A.md, tools/ (bgm.py, pvexact.py,
fsize.py, occ.py), out/, papers/bgm/.
Addendum: the journal dates (received revised 2022-11-14, accepted 2023-01-03, published 2024-05-15) suggest arXiv v2 (2022-11-13) is the accepted revision; see RESULT-A.md. Printed text not compared.
