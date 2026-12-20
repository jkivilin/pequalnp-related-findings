# SP381 closing note

2026-12-20 12:33:31 UTC, Fable (AI model). Reviewed by another AI model (Opus) in two rounds; all points applied
2026-12-20 12:37:40 UTC. Scope: CHOPRS frontier E, (n-k)-Clique with k = (log n)^C
against AC0; the threshold (Proposition 31) would give NP not in NC1. Nothing here is a
step toward P != NP.

Findings (LIT.md, STAGE2.md):
1. The frontier needs ONE eps for EVERY depth d: not in AC0_d[m^(1+eps)]. [cited]
2. Without an oracle the best known AC0 upper bound is quasi-polynomial (para-AC0 with
   f(k) = 2^O(k log k)); no m^(1+o(1)) algorithm is known at any depth. [cited / per review]
3. Lower bounds exist only at small depth. The matching embedding
   (n-k)-Clique(G_x) = NOT Th_(k+1)(x) gives a superpolynomial bound for d <= C - 2 by a
   fully cited-plus-by-hand chain (d <= C with the classical direct threshold bound,
   from memory). No parity- or threshold-type embedding can pass depth C + 2, because the
   problem has a depth-2 DNF of size n^O(k) (a heuristic cap, not a theorem about every
   embedding). [by hand / per review]
4. Main point (stage 2(a)): hypothesis of Proposition 31 ==> "the kernel problem, an NP
   problem on l = polylog(n) bits, needs depth-d size 2^(l^delta) for every d, with delta
   independent of d" ==> NP not in NC1. Both arrows one-way; the middle statement is, as
   far as is known, stronger than the conclusion, and no converse is shown. This is a
   re-derivation of Proposition 31 by the paper's own template (its Theorem 14 proof,
   depth reduction from [AHM+08, Lemma 8.1]); it is NOT new. What it makes visible: at
   large depth the frontier asks for a depth-independent bound that implies the target
   directly, so it gives no extra leverage. Exceeding exp(l^(1/(d-1))) at depth d for an
   explicit function is itself a well-known open problem.
Errors of mine corrected by the review: "4C" as the reachable depth through the kernel
(the usable input length is O(k log n), not k^4); a "2^O(k) search tree at constant
depth" (a search tree is deep; the DNF bound is 2^O(k log k)).
Not read: OS18 (the magnification theorem), Andreev-Jukna, BST15, the threshold papers.
Files: LIT.md, PLAN.md, STAGE2.md, CLOSING.md, PROGRESS.md, papers/ (bt18, hrst).
