# SP386: the exact 4-input tables side by side

2026-12-21 10:54:58 UTC, Fable (AI model); reviewed by another AI model (Opus) on 2026-12-21, fixes
applied 2026-12-21 12:24:44 UTC. Descriptive; no route to NP, as expected in advance.
Everything [computed] is printed by tools/join.py (out/join.out, ALL OK) unless marked.

## 1. Three measures and which comparisons are like for like
For a 4-input function f (truth table as a 16-bit integer, bit r = value at row r, input i =
bit i of r; the same indexing in all sources, checked on the projections):
- C(f): AND/OR/NOT circuit size, fan-in 2, NOT gates COUNTED. Source: 376, out/lib4.json.
- A(f): AND/OR gates in a circuit with NOT gates FREE (equivalently AND nodes of an
  and-inverter graph with free complemented edges). NEW here: tools/aigfree.py, the 376
  encoding with n AND/OR nodes and NO bound on NOT gates, least satisfiable n, one
  representative per input-permutation class (3,982 classes). [per review, checked by me
  in the code] The script passes m = n + 6 as the NOT allowance, but encode() emits the
  at-most-m constraint only when m < n + 4 (the number of cost variables), so no NOT
  constraint is present at all: A is exactly the minimum and-inverter size with free
  complements. The stored circuit is re-evaluated and its AND/OR count checked.
  Independent checks by the reviewer (side-project386_workdir/review/, its scripts and
  outputs; [per review], not rerun by me): an exhaustive enumeration of free-inversion
  and-inverter graphs up to 7 gates (enum.c) matches all values with A <= 7 and shows
  A >= 8 for the rest; a separate SAT encoding in the style of Kojevnikov-Kulikov-
  Yaroslavtsev (kky.py) gives UNSAT at A - 1 and SAT at A for all 147 NPN classes with
  A >= 7; the four classes with A = 10 are UNSAT at 9 also under a second solver
  (Kissat 4.0.4). So A no longer rests on one encoding and one solver.
- L(f): De Morgan formula size in LEAVES, NOT free at the leaves. Source: 382, fsize4.npy.
  Formula AND/OR gates = L(f) - 1.
Like for like: A(f) against L(f) - 1 (both count AND/OR gates with NOT free; a formula is
a circuit with fan-out one, and inversions can be pushed to the leaves by De Morgan without
changing the gate count [by hand, standard]). So L(f) - 1 >= A(f), and the difference is
exactly what sharing saves. C(f) against L(f) mixes conventions (gates with NOT counted
against leaves with NOT free) and is reported only because it was asked for.
"Circuit size without counting NOTs" could not be read off 376's records: an optimal
NOT-counted circuit need not have the fewest AND/OR gates. Hence the separate run.
Laws checked on all 65,534 non-constant functions [computed]: A <= L - 1 (0 violations),
A <= C (0), C <= 2A + 4 (0; loose: the data give C - A <= 3).

## 2. Distributions [computed]
Functions per value:
- C (NOT counted) 0..13: 4, 16, 68, 228, 568, 1488, 3736, 6218, 11108, 16226, 14766, 9420,
  1538, 150.
- A (NOT free) 0..10: 8, 48, 256, 940, 2336, 6464, 10616, 18984, 17680, 7882, 320.
- L (leaves) 1..16: from 382 (8, 48, 256, 940, 2048, 5248, 8672, 11768, 10592, 11536, 5472,
  6304, 960, 1472, 96, 114).
- C - A (the difference of the two optima, not the NOT count of any one circuit): 0 for
  166 functions, 1 for 12,974, 2 for 44,288, 3 for 8,106.
NPN classes (221 non-constant) per A = 0..10: 1, 1, 2, 7, 9, 24, 30, 61, 45, 37, 4.
Maximum A is 10, on 4 NPN classes (320 functions): representatives 0x1669 (C 13, L 16),
0x166b (C 13, L 15), 0x1681 (C 13, L 15), 0x1683 (C 12, L 13). Parity has A = 9: with NOT
free, parity is NOT the hardest 4-input function for circuits, while it is among the
hardest for formulas (L = 16).

## 3. Is formula size determined by circuit size? No [computed]
Joint tables are in out/join.out. For A (like for like):
  A = 1, 2, 3: L - 1 = A always (no sharing helps below 4 gates).
  A = 4: L = 5 or 6.   A = 5: L = 6..8.   A = 6: L = 7..10.   A = 7: L = 8..12.
  A = 8: L = 9..14.    A = 9: L = 10..16.  A = 10: L = 13..16.
For C: every row except C = 0 has more than one formula size; e.g. C = 10 has L from 8
to 16.
The gap g = (L - 1) - A, over the 65,526 non-literal functions: 0 for 28,204, 1 for 21,120,
2 for 10,848, 3 for 3,112, 4 for 2,096, 5 for 64, 6 for 82. Mean 0.936. By NPN class: 91,
57, 40, 13, 14, 2, 3.
Largest gap 6 and largest ratio (L - 1)/A = 15/9 = 1.667: 82 functions, 16 permutation
classes, 3 NPN classes: parity and its complement; "exactly 2 of 4" (0x1668) and its
NPN class; and a third class (e.g. 0x16e9). All have A = 9, L = 16.
Mixed conventions, as asked: L / C is at most 2 (AND or OR of two literals: 2 leaves, 1
gate) and at least 5/7 (e.g. 0x02cf: C 7, A 4, L 5: three NOT gates counted); L - C ranges
from -2 to 6; the maximum 6 only at "exactly 2 of 4" and its complement (C 10, L 16).
Named functions (C, A, L): parity 12, 9, 16; XOR of 3: 8, 6, 10; XOR of 2: 4, 3, 4;
majority of 3: 4, 4, 5; 2:1 multiplexer 4, 3, 4; threshold >= 2 of 4: 7, 7, 8; threshold
>= 3 of 4: 7, 7, 8; exactly 1 of 4: 10, 9, 12; exactly 2 of 4: 10, 9, 16; exactly 3 of 4:
10, 9, 12; equality of two 2-bit numbers 9, 7, 8; 2-bit less-than 7, 5, 6; carry of 2-bit
addition 5, 5, 6; ab XOR cd: 6, 5, 8; (a XOR b) AND (c XOR d): 8, 7, 8.

## 4. Correlations [computed]
Pearson (rank) over all non-constant functions: C with L 0.883 (0.883); A with L 0.913
(0.918); C with A 0.948.
Topological invariants of 382, over the 64,594 functions depending on all four inputs:
  gamma with L 0.640 (rank 0.616)  [382 reported 0.64 and 0.61: reproduced]
  gamma with C 0.529 (0.542);  gamma with A 0.536 (0.553)
  beta  with L 0.745 (0.755)   [382: 0.75, 0.75: reproduced]
  beta  with C 0.664 (0.726);  beta  with A 0.636 (0.699)
PV (product of valences), on the 51,040 functions where it is known exactly (PV <= 40; the
others are only known to exceed 40, so these figures are for a truncated set):
  PV with L 0.926 (rank 0.982); log2 PV with L 0.976
  PV with C 0.763 (0.826);      log2 PV with C 0.866
  PV with A 0.807 (0.883);      log2 PV with A 0.919
Reading: all three invariants track FORMULA size better than either circuit measure, as
one would expect from quantities defined through formulas; PV is nearly a function of L
on the truncated set. None is a usable proxy for circuit size.

## 5. Against theory and the literature
- Khrapchenko [mem, standard]: parity of n bits needs n^2 leaves; at n = 4 that is 16, and
  L(parity) = 16 [computed in 382]: tight. "Exactly 2 of 4" also has L = 16.
- XOR costs 3 AND gates with free inversions [mem, standard]; so parity of 4 has A <= 9 and
  XOR of 3 has A <= 6; the table has A = 9 and A = 6 [computed]: these upper bounds are
  exact. Multiplexer 3 and majority-of-3 4 agree with the usual and-inverter values [mem].
- Knuth, TAOCP 7.1.2 [as reported by a secondary source found by web search, the EPFL
  paper "Classifying Functions with Exact Synthesis"; not read by me]: for the basis of
  ALL two-input operations the 222 NPN classes have cost 0..7 with class counts 2, 2, 5,
  20, 34, 75, 72, 12. A different basis (XOR is one gate), so no value-by-value check is
  possible; consistent in direction (our A <= 10 with XOR costing 3).
- Krinkin, arXiv 2603.09379 (March 2026, abstract and Section on n = 4 read): and-inverter
  optima for the 222 NPN-4 classes, "220 of 222 classes" exact by SAT and "the remaining 2
  classes have improved upper bounds". Same measure as A. [per review] Leaving out the NPN
  classes 0x1669 and 0x166b, our table reproduces his mutation-edge table exactly (987
  edges; differences 0..4 on 300, 414, 221, 45, 7 edges). So those two are his open
  classes (upper bound 10), and A = 10 for them (UNSAT at 9 in two encodings and two
  solvers) is the one value here that is new relative to that preprint. Everything else
  in the A table agrees with it as far as his paper allows a comparison.
- Krinkin, arXiv 2603.08033, "The Unit Gap" (March 2026; abstract, Sections 2-3 read): a
  DEFINITIONAL difference from our measure, not an error I can point to. The paper states
  "the gap between formula size and circuit size is always 0 or 1" in the and-inverter
  basis with free inversions. Its formal definition (text extraction lines 64-71): "The
  minimum formula size satisfies: tree(f) = min over a, b with f = a AND b [or its
  complement] of 1 + opt(a) + opt(b)", where opt is the CIRCUIT optimum of the two parts;
  and "The trivial decomposition f = 1 AND f always achieves 1 + opt(f)". Under that
  definition only the top gate is tree-like, and gap in {0, 1} follows as the paper's own
  two-line proof says [by hand: I followed that proof]. [per review] Computed from our A
  table, their recursive tree(f) gives gap 1 on exactly 3,096 of 20,660 functions, matching
  their Table 1; their "20,660 nontrivial" functions are exactly those with A in 1..6, so
  their n = 4 enumeration covers opt <= 6 only. Theorem 2 as proved concerns that
  recursive tree(f).
  What our table shows is about a different quantity: with "formula" meaning fan-out one
  at every gate (the usual meaning, and the one in the paper's prose two lines earlier),
  the formula-versus-circuit gap at n = 4 is NOT bounded by 1: it is up to 6 (parity: 15
  formula gates against 9) and exceeds 1 for 16,202 of the 65,526 non-literal functions
  [computed, Section 3]. De Morgan formulas with free NOT at the leaves and and-inverter
  trees with free inversions have the same gate counts [by hand, standard], so this is
  the same basis. Unrefereed single-author preprint; no contact.
- No published exact table of De Morgan formula sizes for all 4-input functions was found
  by these two searches; I did not search further.

## 6. Limits
A(f): my encoding and solver, plus the reviewer's two independent checks (Section 1).
Knuth's table is second-hand. The PV correlations are on a truncated set. Names of
functions are mine (tools/join.py).

## 7. Withdrawn: the SLACK=12 "confirmation"
My rerun with n + 12 NOT gates allowed (196 classes, 0 differences) checked nothing: for
both allowances the NOT constraint is not emitted, so both runs build the same formulas
(found by the reviewer; see Section 1). It is not evidence for anything and is kept here
only as a record.
