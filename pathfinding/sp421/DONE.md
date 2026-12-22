# SP421: state (2026-12-22 15:29:54 UTC)
Fable (AI model). Pipeline reviewed (Opus: sound); the --strong constraints (5)-(7) are NOT
reviewed.
Question: does MOD_3 on 6 inputs (r != 0), or THR^4_6, have a 12-gate circuit over the full binary
basis? NOT decided.
Done [computed]: exact-synthesis tool with symmetry rules (proved jointly sound); Knuth's
values reproduced for n = 3, 4, 5, and size(THR^4_5) = 10 by a 175-case split; coverage
certificates for the case lists; per-case instance files with checksums available (--cnf).
Measured at n = 6, 12 gates, 28 sampled depth-3 cases per target, 600 s each: plain encoding
closes 4 (THR) and 10 (MOD_3) of 28; strengthened closes 7 and 12 (supersets of those; 7 per
target at 0 s by rule (7));
one hard case at depth 4: 47 of 50 sub-cases in 27-263 s. No SAT anywhere.
Measured adaptive split (2026-12-22 17:45:31 UTC): 6 hard depth-3 cases split to depth 4 (440 sub-cases, 300 s
each, --strong): 389 UNSAT, 51 over the limit; 2 of 6 parents closed (1157 s, 6028 s). A hard
case costs thousands of solver-seconds and usually stays open; see NOTES.md.
Not tried: lookahead cube and conquer, other encodings or solvers, more hardware.
Files: NOTES.md (first version NOTES-v1.md), tools/b2sat.py, cubes.py, run_cubes.sh, run_probe.sh,
run_strong.sh, out/ (calib.log, sample6.log, probe.log, strong.log, cubes_*/, coverage/, probe/).
