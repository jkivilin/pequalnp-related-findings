# sp437: re-derivation of the weakest form of Nag's wire bound for SYM∘THR

2026-12-22. Proved and reviewed by AI models; NOT refereed. Plan: Fable. Proof: an Opus 5.5 executor (v1, v2). Reviews: Fable, and an independent Opus 5.5 xhigh review that reran the check scripts and confirmed the v2 fixes.

We re-derive the weakest form of an unrefereed claim by Nag (ECCC TR26-167), using a different, standard transfer (Bathie–Williams / Chen–Williams) on sp429's estimation pipeline:
- T2w: some language in E^NP has, for infinitely many n, no depth-two circuit with n³/⌈log n⌉¹¹ wires made of a symmetric top gate over linear threshold gates, each bottom gate wired once to the top (worst case).
- T1w: the deterministic acceptance-probability estimator behind it (error 3/n, time 2^{n−log²n}·poly).

This is NOT a new lower bound:
- Nag claims stronger versions, and Nag's claim implies T2w.
- The algorithmic ideas are all Nag's: touching selection, exact residualization, the one-hot counting list, and per-offset tables selected by a column scan.
- The proof is independent of Nag in its text and its transfer only, and confirms none of Nag's almost-everywhere or correlation claims.
- For majority tops (and single count-threshold tops), exponential bounds for inner product mod 2, a function in P, have been known since Nisan (1994). The content here concerns other symmetric tops; e.g. parity over [x_i + y_i ≥ 2] computes inner product with 3n wires.
- Lemma S is an optional refinement; sp429's Lemma 4.2 suffices (Remark 4.6).
Assumed: Bertrand's postulate, the unary nondeterministic time hierarchy, Coppersmith's threshold, and sp429's imports.
Files: PLAN.md, PROOF.md (v2 plus three wording fixes), REVIEW.md (the planner's review), checks/ (toy checks with outputs).

Added 2026-12-23: also compare Viola (ECCC TR20-015, Definition 6 and Corollary 7, read at source): an E^NP function needs t ≥ n²/log^{O(h)} s for depth-h, size-s circuits of And/Or/Parity/Sym/Ltf gates in which the product of Sym/Ltf fan-ins along every root-leaf path is at most t. Here the path product is M times the bottom fan-in; Viola's Corollary 7 covers the circuits where that is at most n²/polylog.
