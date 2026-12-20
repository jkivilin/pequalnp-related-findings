# PROGRESS 382
- 2026-12-20 14:53:49 UTC start: eccentric-routes scan; checking PATHFINDING and earlier projects first.
- 2026-12-20 14:55:36 UTC four web searches (overlap gap; rigidity; descriptive complexity; topology); SCAN.md written from snippets and memory, no paper read; recommendation (d), then (b).
- 2026-12-20 14:59:29 UTC review fixes applied to SCAN.md ((d) rewritten: BGM is about De Morgan formula size, Conjecture (2.2); (b) first step corrected (not F_2 Hadamard); (a) GJW circuits are for independent sets; additions: catalytic/Williams 2025, range avoidance); re-ranked. Waiting for the user's pick.
- 2026-12-20 15:01:19 UTC option A chosen by the coordinator (2-minute rule): test BGM Conjecture (2.2) for n <= 4. Reading the paper first.
- 2026-12-20 15:08:08 UTC option A: (2.2) false as printed (flagged); n <= 4 computed (gamma two ways, beta, PV table to 7 leaves, exact formula sizes); PLAN-A.md and RESULT-A.md written. R1 holds for all functions n <= 4; R2 undecided for functions with PV > 5.
- 2026-12-20 15:10:50 UTC R2 decided: tools/pvexact.py (Pareto closure, cap 40, about 1 s) gives 0 violations at n = 4; n = 3 rerun with sum <= 12 decides all 218. RESULT-A.md updated. No contact with the authors (user's standing decision, relayed).
- 2026-12-20 15:18:01 UTC review fixes applied (counts 101 and 5,115 with 48 undecided; G 86-92; robustness note; beta and pvexact cross-checks per review); CLOSING-A.md written.
