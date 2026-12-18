# Side project 352: progress (executor Opus)
2026-12-18T01:09Z started. Read PLAN.md, 351 NOTES.md (all), 349 VERDICT.md, Xiao Sections 4-5.
  System python3 has numpy 2.3.5 and scipy 1.16.3 (pnp-tools venv has no scipy); using python3 -I, no installs.
2026-12-18T01:13Z T3: edge_stats (q=2,3,5; n=2000..200000) and stability (n=2000,5000) running via fate; solver cross-checked vs dense (out/check_solver.txt).
2026-12-18T01:21Z T1/T2 derived by hand (writing THEOREMS.md); T4 sources fetched: Huang-Yau arXiv 2102.00963 into papers/hy/.
2026-12-18T01:24Z T3(i)/(ii) data in (q=2 to n=2e5, q=3,5 to n=1e5; extension runs going); constants table out/constants.txt. Writing THEOREMS.md.
2026-12-18T01:29Z THEOREMS.md written (Lemma 0, Theorem A, Theorem B, corollaries); Lemma 0 numerical check passes (out/lemma0_check.txt); T4 written in NOTES.md. Waiting for T3 runs.
2026-12-18T01:33Z Added Proposition B' (sketch): chaining on the top eigenspace gives n^(1/4) under an extra rigidity hypothesis (C4).
2026-12-18T01:52Z T3: extra q=2 n=5e5 runs (3x8 samples, separate files edge_q2_n500k_s*.tsv) to check the gap lower tail (3 of first 8 samples had n^(2/3) gap < 0.25).
2026-12-18T01:54Z T3 tables in NOTES.md; DONE.md written; text finalised (1999 bytes); waiting for n=5e5 extra gap samples and plain_scaling n=2e5.
2026-12-18T02:14Z DONE. n=5e5 tail: 3/32 below 0.25 (first 8 were a fluctuation). plain_scaling n=2e5 hit 40-min limit (exit 124), partial rows kept. All deliverables final: THEOREMS.md, NOTES.md, DONE.md, texts/qphase_decoder.txt.
- 2026-12-18 04:17 Fable review: REVIEW.md written; texts/qphase_decoder.txt rewritten (draft kept as qphase_decoder.draft.txt).
