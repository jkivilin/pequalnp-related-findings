# SP425: state (2026-12-22 18:17:28 UTC)
Fable (AI model); review running; all 20 proofs drat-trim VERIFIED [per coordinator].
[computed] Exact formula depths (AND/OR, negated variables): MAJ_3 = 3; THR^2_4 = 3; MOD_3 (all
residues), EXACT_1, EXACT_2 on 4 inputs = 4; THR^2_5 = 4; MAJ_5 = 5; MOD_3 (all residues), EXACT_1,
EXACT_2 on 5 inputs = 5; THR^2_6 = 4; THR^3_6 = 5. Bounds: THR^2_7 >= 5; MAJ_7 is 5 or 6.
Not decided: MOD_3 on 6 inputs (two 30-minute runs); MAJ_7 at depth 5 (30 minutes).
Novelty not established. Files: NOTES.md, tools/fdepth.py, run1-3.sh, out/res.jsonl, res2.jsonl,
res3.jsonl, out/proofs/ (20 CNF + DRUP pairs, SHA256SUMS).

## Verification (2026-12-22)
- drat-trim: all 20 UNSAT proofs `s VERIFIED` (cert/drat-trim-checks.txt), run by the main agent. The proofs are not stored here; their sha256 are in cert/SHA256SUMS, and the CNFs are in cert/cnfs.tar.gz.
- Opus 5.5 review:
  - fdepth.py differs from the reviewed xdepth.py (sp419) only in the target, the root option and the timer.
  - The complete-tree encoding is complete for depth ≤ d, since constants allow padding.
  - Every witness was re-evaluated.
- Independent brute-force closure (no SAT) reproduces every n ≤ 6 value in the table. It also shows that at n = 6 every MOD3 residue and EXACT_1/2 needs depth ≥ 5 [per review].
- MAJ_7 ≥ 5 by restriction (fix one input to 0, one to 1) is sound. THR²_7 ≥ 5 rests on the depth-4 UNSAT proof (drat-trim VERIFIED; not independently cross-checked).
- Literature, from a brief search: Knuth's depth tables are over the full binary basis B2, not De Morgan formulas. MAJ_3 = 3 and THR²_4 = 3 are likely folklore. No source was found for the other values, which does not establish novelty.
