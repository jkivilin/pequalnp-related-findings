# Review of 368 (Opus xhigh reader, 2026-12-19, 7 min)

The conclusion holds. Fixes, all applied by Fable (see DONE.md, "After the review"):
1. "Core full column rank w.h.p." was false: twins occur at a constant rate near density 1. Restated with W = {e : 1_e in im B^T} and an inconsistent W-subsystem.
2. NOTES section 6 ran the bridge backwards; it is replaced by a direct argument on F's own 2-core.
3. "U spanned by classes" was not needed: sat_of_eigen_functional covers any nonzero U. Fable wrote its own proof; the reviewer's scratch file was read for the statement only.
4. The verdict is reworded to "parked". Random 3-CNF through the bridge was never Frege-hard; the cap is 366's.
5. Minor: labels, a cubic-Tseitin core control, and that non-monomial operators are not covered.
Checked correct: the bridge direction, C1 against Xiao section 4, the forced quotient for monomial constructions, the Lean statements and verbatim block, and the script output.
