> Correction 2026-12-23: the E^NP lower bound (T2/T2′) is implied by Viola ECCC TR20-015 Cor. 7 at least for small bottom-size exponents; see DONE.md. Novelty statements below are withdrawn.

# SP453 literature gate G1: run by the planner (reading only). Result: NOT killed; the range is recorded.

2026-12-22 22:15 UTC, Fable (AI model). NOT reviewed.
## (a) Chen-Lyu 2021 [read at source: abstract, Theorems 1.1-1.3, Section 1.1]
 - Theorem 1.1: "There is a function f in E^NP which, for every sufficiently large n and for any d <= o(n / log n)^(1/2), it
   holds that corr(f_n, d) <= 2^(-d)" (correlation with F_2 polynomials of degree d).
 - Theorem 1.3: "For every beta in (0, 1), there is an E^NP function f such that, for every sufficiently large n, it holds
   that corr(f, n^beta / log n) <= exp(-Omega(n^((2/3)(1 - beta))))."
 - Theorem 1.2 (why 1.1 is hard to improve): correlation 2^(-d) at degree d for an E^NP function gives depth-3 AC0 bounds
   2^(o(d)); "improving d to n^(1/2 + eps) ... is a notoriously hard open question".
 - The paper has no statement about a threshold gate above polynomials or above AC0[parity] (searched the text for
   THR, threshold, MAJ o; only MAJ o F appears, as a tool).
What these give for a threshold top [by hand]: if f = [sum_(i<=M) w_i g_i >= theta], the weights can be taken with O(M log M)
bits, and then f has correlation at least 2^(-O(M log M)) with some g_i or with a constant. So a correlation bound
2^(-t) against the bottom class excludes threshold tops of fan-in about t / log t.
 - bottoms = F_2 polynomials of degree n^(o(1)): Theorem 1.3 with beta -> 0 gives t about n^(2/3 - o(1)), so M up to about n^(2/3)
   is already excluded for an E^NP function. (Theorem 1.1 gives only M up to about n^(1/2).)
 - bottoms = AC0[parity] of depth D: a circuit is approximated within error 2^(-t) by a polynomial of degree about
   (t polylog)^D (Razborov-Smolensky), so balancing degree n^beta against t = n^((2/3)(1 - beta)) gives t about n^(2/(3 + 2D)):
   M up to about n^(2/7) at depth 2, less at larger depth. [by hand; rough]
So the exponent c of the gate is at most 2/3 (polynomial bottoms) and about 2/(3 + 2D) for depth-D circuits. This is
below 2 - delta. NOT KILLED. The project's range, to be stated in any write-up:
     n^(2/3) < M <= n^(2 - delta) for bottoms of degree n^(o(1));   about n^(2/(3+2D)) < M <= n^(2 - delta) for depth-D AC0[parity].
Below that range the statement is a corollary of Chen-Lyu by the correlation argument (and theirs is almost
everywhere, ours infinitely often).
## (b) Newer work on a threshold top over ACC-type circuits: none found [one extended search; not exhaustive]
Found: Vyas-Williams (2020/2022), lower bounds for EXACT-majority and sparse symmetric tops over ACC0 o THR from #SAT
algorithms (not a threshold top); Chen-Ren 2020, whose open problem 4 asks for an algorithmic approach to THR o ACC0;
Chen 2019 and Chen-Ren on average-case bounds against ACC0 o THR (thresholds at the bottom). No result for a
linear threshold gate ABOVE ACC0 or AC0[parity] turned up for 2021-2026.
## (c) Classical sign-rank results [from memory, not re-read]
They cover threshold tops over parities and over ANDs for inner product, and over AC0 (Razborov-Sherstov) for
specific functions in P; AC0[parity] contains inner product, and no sign-rank bound for a threshold top over
AC0[parity] is known to me. To be checked by the executor in ten minutes, not more.
## A caution for the executor, from Theorem 1.2
Strong statements in this area can imply depth-3 AC0 bounds beyond 2^(sqrt n), which are open. Before writing T2,
check that it does not: our bottoms have size 2^(n^eps) for a small eps, so depth-3 circuits of size 2^(n^(1/2 + eps)) are not
inside the class; say this in the sanity section.
