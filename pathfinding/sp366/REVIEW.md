# Review of 366 (Opus xhigh reader, 2026-12-19)

The verdict: sound negative result. FPS and GIRS quotes checked against independently fetched copies (same sha256). check_depth.py was rerun and independently recomputed. Derived.lean recompiled (standard axioms). tw(G_b) = Theta(b) confirmed. D = L in gb_chain confirmed.

Fixes applied in texts/note.txt (the pre-review version is kept as note.pre-review.txt). Errata to DONE.md and NOTES.md, which are kept as written:
1. NOTES section 1, BGIP transfer: the substitution argument shows the wrong direction. The correct argument derives our vertex clauses from BTS's vertex clause plus reversal constraints, at size S + O(n), with charge matching by renaming along paths. The conclusion survives; the label is [cited + by hand]; on G_b it gives 2^Omega(b), via the 365-review subdivision argument.
2. DONE item 4: "q = 3: same shape only if ..." should read "if" (sufficient, not necessary).
3. GIRS: the upper bound is the upper half of Thm 1, proved as Thm 19, for all large enough d (Pudlak-Buss derivations, depth 3d+O(1)). "The method cannot beat D^(O(1)/d)" holds for d >= d0.
4. Minor:
   - GIRS Thm 1 is from 2019.
   - "d <= 17 at b = 10^1000" is for q=3, p=2 (16 for q=2, p=3).
   - FPS needs depth at most C log s.
   - NOTES section 2 "never the converse" should be replaced by "one-way: bounds of shape exp(n^(O(1/d))) give no Frege bound".
   - The grid case was settled first by Hastad 2017.
   - NOTES section 4: the GIRS-system-to-PK step is standard but unstated. or-right needs merge before unmerge; and-left needs dnE, merge, unmerge, dnI. Only a constant depth change.
   - NOTES section 6: the resolution bound is exp(D/const)/O(n), since S is node count.
   - The verbatim copy is at lines 27-256.
