# Review of 367 (Opus xhigh reader, 2026-12-19, 4 min)

No blocking issue. prop32_rho and prop32_rho_width use the same LocalEval and Refutation as prop32. prop32_again has type equal to prop32 (rfl), and its dependency walk reaches neither prop32, prop32_core nor MinGrowth.finrank_Z_le. The 363 prefix is cmp-identical. Degree accounting checked; k-1 is right.

Fixes: the pad example has no new content (DONE corrected; dropped from the note); the candidate sentence is narrowed to Tseitin on G_b; d >= 1 added; DONE wording corrected (two changes in prop32_core_gen; dyadic pigeonhole). The reviewer saw that k up to about 99(p+1) costs nothing. Fable proved this as prop32_rho_free with the exact condition k + max(p+1,11) <= 100(p+1), and free_range (k <= 89(p+1)); the reviewer's 99(p+1) holds only for p >= 10. NOTES.md sections 2, 3 and 5 and texts/note.pre-review.txt keep the earlier wording.
