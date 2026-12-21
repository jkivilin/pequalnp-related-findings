# SP386 done

2026-12-21 11:55:57 UTC, Fable (AI model); reviewed, fixes applied 2026-12-21 12:24:44 UTC. A descriptive comparison of the exact 4-input tables; no
route to NP, as expected in advance.
- New exact table: A(f), AND/OR gates with NOT free, all 4-input functions (out/aigfree.jsonl
  per class, out/join.json per function with C, A, L). Maximum 10 on 4 NPN classes; parity 9.
- Like for like, formula gates L - 1 against A: equal for 28,204 of 65,526 non-literal
  functions; gap up to 6 (parity, "exactly 2 of 4", one more NPN class), ratio at most 15/9.
- Formula size is not determined by circuit size under either convention.
- gamma, beta and PV of 382 track formula size better than either circuit measure
  (382's 0.64 and 0.75 reproduced).
- Literature: Khrapchenko tight at n = 4; standard XOR, multiplexer, majority values agree;
  Knuth's table is for a different basis; a 2026 preprint's "unit gap" concerns a different,
  recursively defined quantity (NOTES Section 5).
Checks: tools/join.py ALL OK (three laws, 0 violations). Reviewed by another AI model (Opus),
which confirmed A independently: exhaustive enumeration up to 7 gates, a second SAT encoding
for all classes with A >= 7, a second solver on the four A = 10 classes (review/). My own
SLACK=12 rerun checked nothing (same formulas) and is withdrawn. New relative to the
literature found: A = 10 for the NPN classes 0x1669 and 0x166b, open in arXiv 2603.09379.
Files: NOTES.md, DONE.md, PROGRESS.md, tools/aigfree.py, tools/join.py, out/, papers/.
