# SP379 stage 3 plan (lane A): threshold table and one sharpening attempt

Written 2026-12-20 10:45:00 UTC by Fable.
1. Table: one row per magnification frontier already in the 378 data (CHOPRS A-E, MMW,
   Chen-Jin-Williams sparse form, Atserias-Mueller non-uniform and uniform): proven lower
   bound, threshold, gap, barrier (oracle upper bound), citations. Sources in hand only
   (CHOPRS text; 346 D1 quotes; 370 NOTES); anything else [mem]. Also as
   data/thresholds.yaml keyed by 378 node ids.
2. Sharpening target: frontier D, because its gap is the smallest (N^1.99 against N^2.01 in
   the same model). The size side is closed from both directions by CHOPRS themselves
   (D1_O for lower bounds; Section 5.2.2 for lowering thresholds by oracle constructions),
   so the attempt is on the CONCLUSION: why D1 concludes NQP and not NP, read from the
   proof of Theorem 25 (T 1038-1100), and whether another class can replace NQP.
3. Output: STAGE3.md with the table, the proof reading with line numbers, the attempt
   marked [by hand], what it would need to be a theorem, and a negative statement with the
   failing step if NP is not reached. No Lean, no compute.
