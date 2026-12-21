# SP382 option A, result: Conjecture (2.2) of Bjoerner-Goresky-MacPherson is false as printed;
# two natural repairs hold for all functions of at most 4 inputs

2026-12-20 15:08:08 UTC, Fable (AI model); reviewed by another AI model (Opus), which reproduced the computations
independently; its points are applied (2026-12-20 15:18:01 UTC). Paper checked: arXiv 2205.14424v2 only (13 Nov 2022;
the arXiv record lists no later version). The journal version (Pure Appl. Math. Q. 20
(2024) 1029-1063) was NOT checked; one web search found no erratum or follow-up on the
conjecture. Labels: [cited] at the line of a text extraction of arXiv 2205.14424v2 (G n; not redistributed); [by hand];
[computed] with tools/bgm.py and tools/fsize.py, outputs in out/.

## 1. The printed conjecture fails for trivial functions
[cited] Conjecture (2.2), G 124-126: "Suppose the Boolean circuit Omega computes f. Then
PV(Omega) >= gamma(f)", with PV the product of the numbers of leaves per variable and
"a Boolean circuit is a tree if and only if PV(Omega) = 1" (G 116-117).
[by hand] f = x_1 on one variable: Z(f) = R minus {0}, two components, gamma = 2; the
formula x_1 has PV = 1. For x_1 AND x_2: gamma = 4 by Theorem 1.1(3) (multiplicativity,
G 68-69), PV = 1. In general a read-once AND of n variables has gamma = 2^n and PV = 1.
The paper's own Theorem 1.1(5) says trees have gamma <= 2^n (G 72-74), not <= 1. So the
contradiction is internal to the text of v2.
[computed] Violations of the printed inequality among functions depending on all
variables: n = 1: 1 of 2; n = 2: 7 of 10; n = 3: exactly 101 of 218; n = 4: at least 5,115
of 64,594 (PV exact up to 40), with 48 functions undecided (PV > 40 and gamma >= 42).
Robustness [by hand, per review]: the failure is not a matter of convention. With reduced
Betti numbers x_1 AND x_2 still gives 3 > 1; in the complex model each stratum is a torus
(C*)^k with Betti sum 2^k, so it fails too. Only a renormalisation such as R1 below
rescues it. Also, if f ignores x_i, a formula omitting x_i has PV = 0 while gamma(f) =
gamma(g) > 0 by Theorem 1.1(4); this is why all statements below are for functions that
depend on all their variables.

## 2. Two repairs of our own (not the authors'), each consistent with Theorem 1.1(5)
R1: gamma(f) <= 2^n PV(f).      R2: PV(f) >= beta(f).
[computed] R1 holds for EVERY function depending on all its variables for n = 1, 2, 3, 4
(2, 10, 218 and 64,594 functions). This is decisive: gamma is at most 58 at n = 4, so a
violation would need PV <= 3, and all leaf vectors of sum at most 7 were enumerated
(PV >= min(PV_7, 5) otherwise; note that no 4-input function has PV equal to 3 or 5, so
"PV <= 5" and "PV <= 4" describe the same 7,680 functions). Equality gamma = 2^n PV: at n = 4 only for 2 functions
(the read-once AND type). Largest ratio gamma / PV: exactly 2^n for n = 1..4.
[computed, decided after the first report, 2026-12-20 15:10:49 UTC] R2 holds for EVERY function depending on
all its variables for n = 1, 2, 3, 4. At n = 4: tools/pvexact.py computes PV exactly up to
the cap 40 by a closure over Pareto-minimal leaf vectors (universe: vectors with product
of max(a_i, 1) at most 40; correctness argument in its docstring). PV <= 40 for 51,040
functions, none with PV < beta; the other 13,554 have PV > 40 >= beta (beta is at most 40).
Equality PV = beta in 1,696 cases. At n = 3: leaf vectors of sum at most 12 decide all 218
functions (beta is at most 8). The new table agrees with the first one (sum at most 7)
wherever both are exact (0 disagreements on the 7,680 functions with PV <= 5) and never
exceeds an earlier upper bound. Values of PV that occur up to 40 at n = 4: 1, 2, 4, 6, 8,
9, 12, 16, 18, 24, 32, 36. PV of parity exceeds 40 (not computed exactly).
Consequence for the paper's Proposition 8.1 [by hand]: under R1 the bound from (2.1) and (2.2)
becomes CC(f) + 1 >= n (gamma(f)/2^n)^(1/n) = (n/2) gamma(f)^(1/n): the bound n gamma^(1/n) halves.
For parity, the stated bound n^2/5 still follows for every n >= 2 IF gamma = B_n + 1 (the
paper's Remark in 8.2, details omitted; our gamma matches it for n <= 4): (n/2)(B_n+1)^(1/n) - 1
>= n^2/5 was checked for n = 2..60, the ratio falling towards 2/(pi e) ~ 0.234 [computed, review].
From the paper's proved bound gamma >= E_n (8.1) alone, R1 gives only about n^2/(pi e) ~ 0.117 n^2,
and n^2/5 fails at every even n from 2 to 60. The n^2/4 refinement fails from n = 39 even with
gamma = B_n + 1. Majority and threshold constants not rechecked. For parity at n = 4 it gives
5.5 against the true formula size 16.

## 3. Checks of the implementation [computed]
- gamma by two independent methods (order complex of the sign-vector poset with ranks
  mod two primes; Theorem 4.3's formula with exact rational ranks): 0 disagreements on
  all functions, n <= 4 (3,904 permutation classes at n = 4).
- Parity: gamma = 4, 12, 58 at n = 2, 3, 4, equal to the paper's B_n + 1 (table at G 833-834:
  B_n = 3, 11, 57).
- beta was computed by one method of mine (from (3.1)); the reviewer's independent
  recomputation agrees on all classes [per review].
- pvexact.py agrees with the reviewer's unpruned brute force (leaf vectors of sum up to
  14) on all 20,192 functions with PV <= 12 [per review].
- Theorem 1.1(2): gamma(not f) = gamma(f) and beta(not f) = beta(f) hold on all pairs for
  n = 2, 3, 4 (the two functions whose punctured version is constant excluded for gamma,
  as in the theorem).
- Formula sizes: the minimum leaf count from the PV table agrees with tools/fsize.py on
  all 16,352 four-input functions that have a formula with at most 7 leaves.

## 4. Profile at n = 4 [computed]
- Maximisers: gamma = 58 exactly for the two parities (and the same functions with f(0)
  flipped, which gamma ignores); beta = 40 exactly for the two parities. This agrees
  with the authors' remark that parity seems to maximise both (G 127-129).
- Exact De Morgan formula sizes of all 65,534 non-constant functions: sizes 1..16 with
  counts 8, 48, 256, 940, 2048, 5248, 8672, 11768, 10592, 11536, 5472, 6304, 960, 1472, 96,
  114. Parity has size 16 (n^2 at n = 4, the known value); at n = 3 the maximum is 10.
- Against true formula size L(f): correlation of gamma with L 0.64 (rank 0.61), of beta
  0.75 (rank 0.75). Mean gamma grows from 3.0 at L = 4 to 35.8 at L = 16, but with wide
  spread: at L = 16 gamma ranges from 18 to 58, at L = 12 from 2 to 42.
- The R1 bound (n/2) gamma^(1/n) is tight only for the read-once AND type; for parity it is
  about a third of the truth.

## 5. What this does and does not show
- Shown: the printed (2.2) is false (by hand, from the paper's own statements); R1 and
  R2 hold for all n <= 4; the authors' computational remark about parity is confirmed for n <= 4.
- Not shown: R1 or R2 for n >= 5; anything about
  circuits with sharing (the paper's model is formulas); anything toward P vs NP: by the
  authors' own remark these invariants are maximised by parity, so they cannot give more
  than about n^2 for formulas.
- Not checked: the journal version; whether the authors intended another normalization.

## Files
PLAN-A.md, RESULT-A.md, SCAN.md, tools/bgm.py, tools/fsize.py, tools/pvexact.py, tools/occ.py (a side computation: every
variable needs at most 2 occurrences, so that bound is useless), out/bgm_n1..4.json,
out/bgm_n3_l12.json, out/pv_cap40.npy,
out/fsize3.npy, out/fsize4.npy, logs in out/, arXiv 2205.14424v2 (not redistributed; local copy papers/bgm/ in the workdir).

## Addendum (2026-12-20 15:37:18 UTC): the journal version's dates (supplied by the user)
The user copied the journal's page for the published article (Pure Appl. Math. Q., special
issue in honor of Claudio Procesi): "Received 2 June 2022; Received revised 14 November
2022; Accepted 3 January 2023; Published 15 May 2024". arXiv v2, the version checked here,
is dated 13 November 2022, one day before the revised submission. So v2 very probably is
the revised text that was accepted. That is an inference from dates: the printed article
itself was still not compared, and changes at proof stage cannot be excluded.
