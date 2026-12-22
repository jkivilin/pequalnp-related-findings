# SP406 done
2026-12-22 04:06:56 UTC, Fable (AI model); by hand; reviewed (Opus): Theorem 1 and the corollary correct,
Theorem 2 correct after one fix in the Lb2 count; corrections applied 2026-12-22 04:11:28 UTC.
SUCCESS by the task's criterion: the glue excess is unbounded in sp371's model 2 at
weight 2. For A = K_n minus S, |S| = k, n >= k^2: the least two-slice circuit has exactly
C(k,2) - 1 gates (every pair {i,k} of S forces its own input R_ik: it is the only input
not mentioning two fresh outside vertices w, w' that is 1 on the good pair {w, w'} and 0
on the bad triple {i, k, w}), while the slices cost ceil(k/2) - 1 and between k - 1 and
4k - 7. Matches g(5) = 9 (certified), g(4) = 5 (SAT) and a k = 3 check; n >= k^2 is
sufficient, not necessary. So "glue <= slice sum
+ O(1)" and "glue = O(slice sum)" are both false in this model. One-way: sp371's hoped-for
O(s) band bound through free gluing is not available; nothing about the real band cost
or about Kardes's iff. No SAT search at k = 6 was needed.
