# SP425 (queue item F): exact De Morgan formula depth of small symmetric functions

2026-12-22 18:17:28 UTC, Fable (AI model); reviewed (Opus 5.5); all 20 UNSAT proofs drat-trim VERIFIED [per coordinator]. Whether these values are in the literature is NOT checked: label "computed
here".
D(f) = least depth of a formula over binary AND/OR with negations on variables only.
Tool: tools/fdepth.py, sp419's complete-tree encoding (reviewed there) generalized to other
targets, with NO restriction on the root (ROOT = free) in every run below.

## Table [computed, under fate; every run ended on its own unless marked]
Entries: D = least depth; "(d UNSAT, d+1 SAT)" behind it; times in seconds for the two runs.
 n = 3:  MAJ_3 = 3 (2 UNSAT, 3 SAT);  XOR_3 = 4 (control).
 n = 4:  THR^2_4 = 3 (2 UNSAT, 3 SAT);  MOD_3 residues 0, 1, 2 = 4 (3 UNSAT, 4 SAT);
         EXACT_1 = 4;  EXACT_2 = 4 (the same function as MOD_3 residue 2 on 4 inputs: identical CNF);
         XOR_4 = 4 (control).
 n = 5:  THR^2_5 = 4 (3 UNSAT, 4 SAT);  MAJ_5 = THR^3_5 = 5 (4 UNSAT 2.0 s, 5 SAT);
         MOD_3 residues 0, 1, 2 = 5 (4 UNSAT under 1 s; 5 SAT in 28.7, 15.1, 167.7 s);
         EXACT_1 = 5, EXACT_2 = 5 (4 UNSAT, 5 SAT);  XOR_5 = 6 (sp419).
 n = 6:  THR^2_6 = 4 (3 UNSAT, 4 SAT);  THR^3_6 = 5 (4 UNSAT 5.7 s, 5 SAT);
         MOD_3 residue 0: NOT decided (depths 5 and 6 both ran 1800 s without an answer).
 n = 7:  THR^2_7 >= 5 (4 UNSAT 15.2 s; depth 5 not run);
         MAJ_7: depth 6 SAT (161 s), depth 5 not decided in 1800 s; and D(MAJ_7) >= D(MAJ_5) = 5 by
         fixing one input to 0 and one to 1 [by hand]. So MAJ_7 is 5 or 6.
Observations (facts of the table, no theory claimed): on 5 inputs counting mod 3 and the
exact-weight functions have depth 5 while parity has 6; majority has depth exactly n for
n = 3 and 5 and at most 6 for n = 7.

## Checks
- Controls: XOR_3 and XOR_4 give 4 with the root unrestricted (sp419 had the root fixed to OR).
- Every SAT answer is decoded and re-evaluated on all rows (formulas in out/res*.jsonl).
- The two encodings of one function (EXACT_2 and MOD_3 residue 2 on 4 inputs; MAJ_5 and THR^3_5)
  give identical CNFs or identical proof sizes, as they should.
- Proof files for every UNSAT depth used above: out/proofs/*.cnf, *.drup, SHA256SUMS (20 instances).
  The largest is thr_2_n7_d4 (1.39 million proof lines).

## Not done
MOD_3 on 6 inputs; MAJ_7 at depth 5; THR^2_7 at depth 5; anything on 8 inputs; the literature
(small exact depths may be known; Valiant-type results are asymptotic).

## Files in this folder
Paths such as out/... above refer to the working directory where the runs were made; this folder holds the notes, the tools and cert/ (CNFs, SHA256SUMS including the proofs, drat-trim logs) where present. Large proof files and logs are not included.
