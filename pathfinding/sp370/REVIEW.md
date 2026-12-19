# Review of 370 (Opus high reader, 2026-12-19, 3 min)

15 quotes were checked against the paper copies and all match in substance. Theorem 27's quantifiers are exact. Q2's proof map is faithful. Q3(a), "not in P" implies H, is the right direction; the coordinator's doubt had it the wrong way round. The fixes below are applied in texts/note.txt (the earlier version is note.pre-review.txt); the rest are errata for NOTES/DONE:
1. Q5 size: the XOR part is O(n^(1+eps+2 gamma) log n), below n^(1+eps+delta) since 2 gamma = delta/(2c); "n^(1+eps+o(1))" holds only for sigma = 2^(o(l)).
2. Q3 converses: whether they fail for this problem is unknown. At class level they are proper by Santhanam-Williams Thm 1.1 (upper) and Prop. 2 (lower); DONE's "nothing for the upper" is wrong.
3. NOTES 116-117: "no hardness of any kind for MCSP-type problems" is false. Reword: no P-hardness under near-linear size-preserving reductions is known for sparse MCSP[2^o(l)] [mem].
4. Unflagged assumption: sigma must be computable in time poly(2^l), for MCSP[sigma] in NP and for the uniform step.
5. "Parity P is forced" becomes "needed by this proof". The "void" remark: the uniform analogue of NP in FML[n^c] is known false.
6. NOTES 148-152 conflate relativization with localization. Santhanam-Williams does not obviously localize because its proof evaluates circuits in P, and K-gates block that.
7. Write "Theorem 27 (implies Theorem 11)".
8. PATHFINDING paragraph: gamma = gamma(eps, delta); [by hand] and [mem] tags; second reopen condition: removal of parity P.
9. Three quotes are paraphrased inside quote marks (AM 794, Lemma 21, AM 97).
