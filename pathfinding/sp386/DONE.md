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
SLACK=12 rerun checked nothing (same formulas) and is withdrawn. New relative to
Krinkin's preprint (arXiv 2603.09379; exact AIG tables for the 222 NPN-4 classes may
exist in EDA tooling, not searched): A = 10 for the NPN classes 0x1669 and 0x166b, open in arXiv 2603.09379.
Files: NOTES.md, DONE.md, PROGRESS.md, tools/aigfree.py, tools/join.py, out/, papers/.

**Literature gate (2026-12-23):** these values are not new. Knuth, TAOCP 4A §7.1.2, exercise 20 and its answer (R. Schroeppel, 2004), already gives the full canalizing cost distribution (AND-inverter size with free complements) for all 4-variable functions, including the four cost-10 classes. OEIS A401174 (2026-10-16) has the same counts and a DRAT-checked proof that 9 gates are not enough for 0x1669 and 0x166b. Our formula-size column matches Knuth's L̂. Our certification below is an independent re-check only.
Russian-language literature (sweep 2026-12-23): Kombarov (2011–13, Diskretnaya Matematika / Diskretnyi Analiz) describes all minimal parity circuits, including in this A(f) model; Sergeev 2018 shows depth 3 suffices asymptotically for unbounded fan-in AND/OR.

## Certification of A = 10 for NPN classes 0x1669 and 0x166b (coordinator, 2026-12-21)

The two values left open by Krinkin (arXiv 2603.09379) are now proof-checked. The reviewer's second encoding (review/kky.py, normal odd-weight gates, KKY style) at 9 gates was dumped to DIMACS (cert/kky_dump.py), solved by CaDiCaL 3.1.0 with DRAT output, and the proofs checked by drat-trim (commit 2e3b2dc0):

| class | CNF (vars/clauses) | solve | proof size | drat-trim |
|---|---|---|---|---|
| 0x1669 | 444 / 23,981 | UNSAT, 3,779 s | 4.34 GB | VERIFIED, 4,589 s (19.1M of 42.3M lemmas in core) |
| 0x166b | 444 / 23,981 | UNSAT, 4,435 s | 4.88 GB | VERIFIED, 5,488 s (23.4M of 47.5M lemmas in core) |

The same encoding at 10 gates is SAT for 0x1669 (sanity check of the dump). What this certifies: these two CNFs are unsatisfiable. That this means "no AND-inverter circuit with 9 AND gates and free complements computes the class" rests on the correctness of the KKY encoding, which differs from the one that first found A = 10 (aigfree.py). The proofs are deleted; their sha256 are in cert/hashes_cnf_drat.txt, and the CNFs are in cert/ (gzip).
