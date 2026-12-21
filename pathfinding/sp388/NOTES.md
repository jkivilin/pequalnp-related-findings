# SP388: exact depth profiles of all 4-input functions

2026-12-21 13:11:40 UTC, Fable (AI model); reviewed by another AI model (Opus), no errors found, fixes
applied 2026-12-21 13:58:52 UTC. A dataset; far too small to say anything asymptotic; no
route to NP, as expected in advance. [computed] values are printed by tools/report.py
(out/report.out, ALL OK) unless another file is named.

## 1. Conventions
The measure of the 387 chart, as in Rossman (arXiv 1508.07677, lines 21-23 of the text
extraction in side-project387_workdir/papers): "boolean circuits with unbounded fan-in AND
and OR gates and negations on inputs ... Size ... is measured by the total number of
gates. Depth is the maximum number of gates on an input-to-output path."
So here: the 8 literals are free inputs and are not gates; every AND/OR gate counts 1,
the output gate included; fan-out is free (circuits, not formulas); layers need not
alternate (a gate may read literals and gates of any lower level); S_D(f) = fewest gates
of a circuit of depth at most D. A literal has size 0; the two constants are excluded.
Invariance: S_D is unchanged by permuting inputs, negating inputs (literals are free) and
negating the output (De Morgan: swap AND/OR and negate literals). So one representative
per NPN class suffices: 221 classes, i.e. the 222 NPN classes minus the class of the two
constants.
Depth 2 is the classical two-level minimization: S_2 = 1 + the fewest non-literal terms of
a DNF (single literals as terms are free), or the same for CNF, whichever is smaller; 1 for
a single AND or OR of literals.

## 2. Methods and checks
- tools/depth2.py: depth <= 2 for all 65,536 functions by breadth-first search over
  functions (OR one more cube at a time; CNF side by De Morgan). No SAT.
- tools/dsat.py: SAT for depth limits D = 2..6, all 221 classes (out/dsat.jsonl), sizes
  s = 1, 2, ... until satisfiable; gate g reads any literals and earlier gates; depth by
  lower-bound counters. CaDiCaL 1.9.5 through PySAT. Every circuit found is re-evaluated
  in the script and again in report.py (value, real depth <= D, gate count).
- tools/enum3.py: every circuit with at most 3 gates, by enumeration (standard library).
- Checks [computed]: SAT at D = 2 against depth2.py on all 65,534 functions: 0
  differences. SAT against the 3-gate enumeration: 1,105 (class, depth) pairs, 0 disagree
  (covers exactly the classes of size <= 3 and certifies "more than 3" for the rest).
  Size non-increasing in D: 0 violations.
- Second check (reviewer, [per review], side-project388_workdir/review/; not rerun by me): a separate
  encoding (one-hot levels, or plain gate order for unbounded depth) with Glucose4 gives SAT at
  the stated size and UNSAT one below for all 220 non-parity classes at D = 3 and at unbounded
  depth; for parity, 8 gates is UNSAT at D = 3 and at unbounded depth (CaDiCaL 3.1.0), with
  drat-trim VERIFIED for both proofs. Depth 2 was also redone by a prime-implicant cover
  (d2pi.py): 0 differences on all 65,534 functions.

## 3. Results [computed]
Functions per size (0..9):
  D <= 2: 8, 144, 512, 3388, 20064, 29688, 9904, 1664, 160, 2
  D <= 3: 8, 144, 512, 3388, 20480, 30376, 9232, 1296, 96, 2
  D <= 4, 5, 6: identical to D <= 3.
NPN classes per size: D <= 2: 1, 3, 3, 19, 56, 88, 37, 10, 3, 1; D >= 3: 1, 3, 3, 19, 60,
89, 35, 8, 2, 1.
- Depth 3 is where the profile ends. From D = 2 to 3 thirteen NPN classes save one gate
  (none saves more); from D = 3 to 6 no class changes.
- Unlimited depth equals depth 3 for every class. S_infinity(f) < S_6(f) would need a
  circuit of depth at least 7, hence with at least 7 gates, so only classes with S_6 >= 8
  need checking; for those, D = 7 (the two classes of size 8: still 8, also at D = 8) and
  D = 8 (parity: 9 at D = 7 and at D = 8) cover all depths (out/dsat_deep.jsonl). Now also
  confirmed directly by the second check at unbounded depth.
- The hardest function does not change with depth: parity (and its complement), 9 gates
  at every depth limit 2..8, hence at unlimited depth. At D = 2 the optimal circuit is the 8-term DNF or CNF. Second
  hardest: at D = 2 three classes of size 8; from D = 3 two classes of size 8, 0x1669 and
  0x16e9.
- Named functions, S_2, S_3 (= S_4 = S_5 = S_6), then A, C, L from 386:
  parity 9, 9; A 9, C 12, L 16.       exactly 2 of 4: 7, 7; 9, 10, 16.
  0x1669: 8, 8; 10, 13, 16.           0x166b: 8, 7; 10, 13, 15.
  0x1681: 6, 6; 10, 13, 15.           0x1683: 6, 6; 10, 12, 13.
  majority of 3: 4, 4; 4, 4, 5.       threshold >= 2 of 4: 5, 5; 7, 7, 8.
  threshold >= 3 of 4: 5, 5; 7, 7, 8. exactly 1 of 4: 5, 5; 9, 10, 12.
  XOR of 3: 5, 5; 6, 8, 10.           XOR of 2: 3, 3; 3, 4, 4.
  multiplexer: 3, 3; 3, 4, 4.         equality of two 2-bit numbers: 5, 5; 7, 9, 8.
  ab XOR cd: 5, 4; 5, 6, 8.

## 4. Against 386's A(f) and 376's C(f)
A(f) = AND/OR gates of fan-in 2 with NOT free anywhere; S_D uses unbounded fan-in with NOT
only at the inputs. The inequality S <= A is not automatic [by hand]: pushing the NOTs of a
fan-in-2 circuit to the inputs by De Morgan can double the gates, since a gate may be
needed in both polarities. [computed] It nevertheless holds for all 65,534 functions,
already at depth 2: S_2 <= A with equality for 2,550 functions; S_3 <= A
with equality for 2,342. A - S_3 is 0, 1, 2, 3, 4 for 2,342 / 9,288 / 27,864 / 22,352 /
3,688 functions. So at n = 4 unbounded fan-in saves up to 4 gates, and the four classes
that are hardest for fan-in 2 (A = 10) need only 6 to 8 gates here.
For parity S = A = 9: wide gates do not help parity at all at n = 4, at any depth.
S_D <= L - 1 (formula gates) for every function at every D [computed]; C(f) (NOT counted)
is larger than A and is not compared further.
Relation of the two "hardness" orders: among functions with A = 9, S_3 ranges from 5 to 9;
among functions with S_3 = 7, A ranges from 7 to 10. The measures disagree on which
functions are hard, except at the very top (parity).

## 5. Literature
- The model and the asymptotic parity bound are as cited in project 387 (Rossman; Hastad).
  At n = 4 the asymptotic form 2^Theta(n^(1/(D-1))) says nothing; the exact values are 9
  gates at every depth. For D = 2 this is the classical fact that parity's minimal DNF and
  CNF have 2^(n-1) terms [cited in 387: Golovnev-Kulikov-Williams lines 104-106], giving
  8 + 1 = 9.
- One web search for a published exact table of constant-depth unbounded fan-in sizes for
  all 4-variable functions found none (it found Knuth's fan-in-2 tables and exact-synthesis
  databases for other measures). Two-level minimization for 4 variables is classical
  (Quine-McCluskey, Karnaugh maps), so the D = 2 column is certainly known in some form;
  I did not locate a table to compare with. No published exact depth-d parity sizes for
  n = 4 were found.

## 6. Limits
n = 4 only. The inequality S <= A is observed, not proved. Sizes are confirmed by a second
encoding and solver and, for parity's lower bound, by checked proofs (Section 2).
