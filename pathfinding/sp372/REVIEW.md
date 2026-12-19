# Review of 372 (Opus high reader, 2026-12-19, 4 min)

check_tag.py was rerun (ALL OK, 53 s). The sha256 values match. Q1 and its direction are confirmed. The 4.1, 4.2 and 4.3 arithmetic and the quotes were checked. The Boolean consequence of [C] Thm 12.1 is valid and conditional on characteristic 2 having ports.

Fixes applied in texts/note.txt (the earlier version is note.pre-review.txt) and in PATHFINDING 5a; the rest are errata for NOTES/DONE:
1. Loops: the hedge is replaced by a normalization argument. Absorbing self-loops, merging parallel wires and multiplying in closed components never raises volume, so Thm 2.2 implies Hyp49 under either reading.
2. "No bearing on NP" becomes "no bearing on NP vs P/poly" (D_w is in AC0). The bound is (n^(1+delta) - 2n - 4)/9, if characteristic 2 has ports.
3. Ports: add [C] 127 ("no classification of the characteristics") and [C] 4117-4119 ("the two cases exhaust all characteristics"). [E] Prop. 11.2 decides nothing because of [E] Thm 1.2. F_2 stays undecided.
4. 4.3 imports: add the exact l^O(1)-size network for one copy of U*_l ([C] section 12.1). [E] Prop. 14.1's use was checked to hold. Say "five top-level imports".
5. The note keeps "conditional on unrefereed manuscripts".
6. The citation "[359 Distinct.lean 176-181]" should be sp359/lean/SP359All.lean 1478-1481.
7. PLAN's timestamps are inconsistent with the file mtimes.

Not posted on the hub: 357 and 359 had no fitting card. Archived only.
