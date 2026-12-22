# SP424 (queue item G): exact size of the triple slice for small k

2026-12-22 16:49:18 UTC, Fable (AI model). Reviewed by an Opus reviewer (sound; its two additions are Sections 3
and 4). Proof checks: drat-trim VERIFIED for k5_n15_s4, k6_n18_s5 (43 s) and
k6_n18_s6 (498 s), checksums matching [per coordinator].

## 1. Setting
As in sp406 / sp422: n vertices, S a set of k of them; on a triple t the target is 1 iff t has
at most one element of S. Monotone circuits (AND, OR, fan-in 2) over the free thresholds
x_j, P_j, Q_j, T, U_jl, R_jl, V_jl. Lb2(k) = least number of gates of a circuit correct on all
triples. Proved in Lean (sp422, published in sp422/lean): k - 1 <= Lb2 <= 2k - 4 - [k even] for k >= 3, n >= 3k (the upper
bound by the pair-step chain).

## 2. Results [computed, under fate; tools/slice3.py with GLUE_ROWS=3; n = 3k]
  k | n  | refuted sizes (seconds)      | found   | Lb2 | k - 1 | chain
  3 | 9  | 1                            | 2       | 2   | 2     | 2
  4 | 12 | 2                            | 3       | 3   | 3     | 3
  5 | 15 | 4 (3.0)                      | 5, 6    | 5   | 4     | 6
  6 | 18 | 5 (71.4), 6 (1066.3)         | 7       | 7   | 5     | 7
  7 | 21 | none (6, 7, 8, 9 not decided in 3600 s each) | 10 | 7..10 | 6 | 10
So the lower bound k - 1 is not tight from k = 5 on, and the chain is optimal at k = 3, 4, 6
and beaten at k = 5.
The k = 5 circuit: (V03 OR V14) AND (V04 OR V23) AND (V13 OR V24). A clause (V_p OR V_q) with disjoint
pairs p, q inside S is false exactly on the triples meeting both p and q, so it covers the
four cross pairs between p and q; the three clauses cover all ten pairs of S [by hand; the
circuit was also re-checked on all triples by the coordinator]. In general m such clauses
covering all C(k,2) pairs cost 2m - 1 gates: best at k = 5, quadratic for large k.
Circuits found: out/k*_s*.json. Proof files: out/k5_n15_s4, out/k6_n18_s5, out/k6_n18_s6 (.cnf, .drup;
checksums in cert/SHA256SUMS).

## 3. Why refuting one size refutes all smaller sizes [per review; checked by me]
The tool asks for a circuit with EXACTLY s gates, every gate but the last used. A correct
circuit with fewer gates can be padded: R_01 with both vertices in S is 1 on every triple
where the target is 1 (the target says at most one element of S is in t), so
AND(R_01, out) is again correct and has one more used gate. Hence UNSAT at size s rules out
every size <= s (for k >= 2).

## 4. The values hold for every n >= 3k [per review; I have not re-derived the first half]
Lower bounds: restricting a circuit for a larger vertex set by x_w = 0 for the extra outside
vertices w gives a circuit of the same size for the smaller one (the argument of sp402),
so the least size is non-decreasing in n. Upper bounds: the circuits found use only
inputs indexed by vertices of S, so they are correct for every n. Together with the proved
range of the Lean bounds this gives Lb2(k) = 2, 3, 5, 7 for k = 3, 4, 5, 6 and all n >= 3k.

## 5. Method and its checks
slice3.py is sp402's glue5.py with a rows filter (triples only): refinement on a subset of
rows (UNSAT on a subset implies UNSAT on all), symmetry breaking by operand order,
co-lexicographic gate order and sorted vertex signatures. [per review] the rules stay sound
on triples (the target is invariant under permutations of S and of the outside); the
rebuilt CNFs match the checksums; all SAT circuits were verified; and an independent
encoding with no symmetry breaking and all rows gives, for k = 5, sizes 1-4 UNSAT and 5 SAT.

## 6. k = 7: not decided [computed + by hand]
Sizes 6, 7, 8 and 9 each ran for 3600 s without an answer (the runs were still refining rows);
size 10 is SAT (1422.9 s). Monotonicity in k [by hand]: from a circuit for k = 7 on n vertices,
restrict to the triples avoiding one vertex v of S; every input mentioning v becomes a free
input without v on those triples (V_vj becomes Q_j, R_vj becomes P_j, U_vj and P_v are constant 1,
Q_v becomes T, x_v is 0), so the same circuit is correct for k = 6 on n - 1 vertices. Hence
Lb2(7) >= Lb2(6) = 7 (n - 1 = 20 >= 18), and 7 <= Lb2(7) <= 10. out/k7_n21_s6.cnf is a leftover of an
unfinished run, not a result.
## 7. Open
Lb2(7) exactly. Whether Lb2 grows like 2k or faster is not decided by four values.

## Files in this folder
Paths such as out/... above refer to the working directory where the runs were made; this folder holds the notes, the tools and cert/ (CNFs, SHA256SUMS including the proofs, drat-trim logs) where present. Large proof files and logs are not included.
