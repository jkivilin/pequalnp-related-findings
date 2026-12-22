# SP408 done
2026-12-22 04:24:06 UTC, Fable (AI model); reading plus by-hand arguments; reviewed (Opus): sound;
corrections applied 2026-12-22 04:27:37 UTC. No new result.
Route 4 of the 407 plan is parked.
(a) By Kardes's Lemma 5.1 applied to the band itself, C_mon(Band_D) <= n^(D + O(1)) (C(Band_D) + 1):
    at constant width band lower bounds are general lower bounds up to a polynomial (kill);
    at growing width there is a monotone-only window up to n^D, but a lower bound in it
    gives nothing for NP (one-way), and the useful direction, a band upper bound
    2^(O(D)) poly, has no known construction (the pseudo-complement selector fails).
(b) Rossman's negation transfer needs (2^(t+1) - 1) delta < 1/2 with delta at least about
    log n / sqrt n, so via that lemma under the uniform distribution it stops near
    (1/2) log n NOT gates [by hand]; Amano-Maruoka at (1/6) log log;
    the budget is log n - log log n + O(1). Not reachable by these.
Files: NOTES.md, papers/ros15.* with SOURCE.md.
