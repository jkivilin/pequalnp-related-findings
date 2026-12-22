# SP419 (queue item 3-depth): exact De Morgan formula depth of small parities

2026-12-22 12:12:31 UTC, Fable (AI model); reviewed (Opus 5.5). The UNSAT proof below was later checked by drat-trim (VERIFIED); text kept as written:
checker yet (the coordinator runs drat-trim).

## Result
D(f) = least depth of a formula over binary AND/OR with negations on variables only.
[computed] XOR_5 has NO such formula of depth 5: the SAT instance out/xor5_d5.cnf (2431 variables,
20417 clauses) is UNSAT, CaDiCaL 1.9.5 through PySAT, 1150.9 s, one thread, under fate; DRUP proof
out/xor5_d5.drup (37,154,810 lines, 3.4 GB).
  sha256 cnf   90d4989cc99ec0e6a5a39fafb19887b4342d451ac5e544a8412c9df2a1436152
  sha256 drup  8001e9c0c71181c95c43d530193c89295199271162a6ede7cd303ac318c493e9
With the composition bound D(XOR_5) <= 2 + D(XOR_3) = 6 [by hand]:
   D(XOR_5) = 6    [computed + by hand; pending the proof check].
So the depth of parity is not ceil(2 log2 n) in general: for n = 5 that would be 5.
Table (n: D): 2: 2, 3: 4, 4: 4, 5: 6, 6: 6, 7: 6, 8: 6. For n = 3, 4 by the controls below; for
n = 6, 7, 8 by size (Khrapchenko n^2 > 32 leaves) and composition. For n = 9, 10, 11 the bounds
7 <= D <= 8 remain; the shortcut "D(XOR_5) = 5 would give 7" is now closed, but 7 is not excluded.

## What exactly the instance says (soundness of the encoding) [by hand]
- A formula of depth at most 5 embeds in the complete binary tree of depth 5: replace a leaf l
  at smaller depth by (l AND 1), repeatedly. Leaves choose one of the 10 literals or a
  constant; each of the 31 internal nodes chooses AND or OR.
- The root is fixed to OR. Sound for parity: from a formula with root AND, exchange AND and OR
  and negate every leaf (the De Morgan dual computes NOT XOR_5), then exchange x_1 and NOT x_1 in
  the leaves; this gives a formula for XOR_5 of the same depth with root OR.
- One value variable per node and row, the six clauses per gate and row, unit clauses on
  the root. No other symmetry breaking.

## Controls [computed, same tool, each under 1 s]
XOR_2: depth 1 UNSAT, depth 2 SAT; XOR_3: depth 3 UNSAT, depth 4 SAT; XOR_4: depth 3 UNSAT, depth 4
SAT; XOR_5: depth 4 UNSAT. Every SAT answer was decoded and re-evaluated on all rows
(out/res.jsonl holds the formulas). Positive control at n = 5: depth 6 is SAT (15.4 s, formula decoded and
re-evaluated; 64 non-constant leaves).

## Consistency with known size bounds
A depth-5 formula has at most 32 leaves; Khrapchenko gives L(XOR_5) >= 25, and [per review, not
read by me] Rychkov gives L(XOR_5) = 28. So depth 5 was not excluded by size; the computation
says that no formula with at most 32 leaves is balanced enough.

## Review (Opus, 2026-12-22) [per review]
The encoding is sound; fixing the root to OR is valid for every n. An independent recursive
encoder written by the reviewer, with the root fixed to AND, gives XOR_5 at depth 5 UNSAT in
944 s and reproduces all controls. Literature: D(XOR_3) = D(XOR_4) = 4 is standard; no statement
of D(XOR_5) was found by the reviewer either (Kombarov; Rychkov including a 2025 paper on
minimal formulas, size only; Chukhin-Kulikov-Mihajlin; Meir; the Karchmer-Wigderson parity
literature; Russian-language queries). Label: "computed here; not found in the literature".
The drat-trim check of the DRUP proof was still running when this was written.

## Literature (2026-12-22)
Not found: any statement of D(XOR_5). Looked at: Chukhin-Kulikov-Mihajlin (arXiv 2410.10189), Meir
(arXiv 2306.00615), one web search. NOT checked: Rychkov's and Tarui's papers on small parities,
the Mihajlin-Smal reports (ECCC down), the communication-complexity literature on the
Karchmer-Wigderson game for parity, where this value may well be known. So: "computed here",
not "new".

## Files
tools/xdepth.py, tools/run1.sh (the planned script; the runs were made through
side-project418_workdir/tools/run_all.sh and run_mix.sh), out/res.jsonl, out/controls.out,
out/xor5.out, out/xor5_d5.cnf, out/xor5_d5.drup.

## Files in this folder
Paths such as out/... above refer to the working directory where the runs were made; this folder holds the notes, the tools and cert/ (CNFs, SHA256SUMS including the proofs, drat-trim logs) where present. Large proof files and logs are not included.
