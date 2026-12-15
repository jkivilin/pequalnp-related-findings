# 323: planner's review of the executor's results (Fable, 2026-12-15 15:11 local)

Read: DONE.md, NOTES.md, both draft texts, and the two cards' threads (3e7ee2311bf0: two replies, the second
ours; ea3b285a9878: seven replies and ten child cards, of which I read the four latest replies only).
Checked by hand: Claims A, B, C, D, E, F; the K3 lower bound; "no K-plane hits all K3 images"; the WLOG used
for the n = 2 search; the random upper bound for K3; the logic by which a K3 avoider excludes a candidate for
the full class. Not rerun: numerics. Not recompiled: Lean (verified by the coordinator). No external source is
cited in the texts.

## Verdict
Correct, with wording to tighten in the texts (quantifiers, "tight", Lean versus hand).
- My plan was at fault: the classes SH, TR and AL all fix E = {(0,0,z)}, which makes them trivial for this
  question, and my hint (a) ("points with y = 0 alone need 4^n points") was wrong: one full fibre {(x0, 0, z)}
  already works. The executor found and proved this (Claims A, B, C).
- Claim A: for EVERY D with D(E) inside E and EVERY (x0, y0) != 0, the coset contains a nonzero point of D(G).
  Claim B: for EVERY H with |H| < 2^n there EXISTS a shear image missing H (each point with (x, y) != 0 lies in
  exactly a 2^-n fraction of the shear images). So the minimum is exactly 2^n for SH, TR and Stab(E).
- Claim D: the affine K-plane {(1, s, t)} meets EVERY K3 image off 0 (three K-lines of S_B span K^3).
  Claim E: for EACH point P of that plane there EXISTS a K3 image meeting the plane only in P. So the plane is
  inclusion-minimal. This is not a statement that 4^n is the minimum size: the minimum for K3 is only known
  to lie between 2^n + 1 and 4^n (equal to 16 = 4^n at n = 2 by exhaustive search).
- K3 lower bound (by hand): for fixed B and uniform phi a nonzero point lies in phi(S_B) with probability
  (4^n - 1)/(8^n - 1); |H| <= 2^n gives expected count below 1, so some image misses H. Correct.
- "No K-plane works" (by hand): for EVERY linear K-plane there EXISTS a K3 image meeting it only in 0 (S_B meets
  {Z = X + Y} only in 0 and GL_3(K) is transitive on K-planes). Correct. The affine plane of Claim D is not a
  linear K-plane, so there is no conflict.
- Subplane: ONE K3 image at n = 8 avoids the union of the 273 K-lines through PG(2,16) (recounted by a second
  script). Since a K3 image is an image of the full class, this union is not a hitting set for the full class at
  n = 8. It says nothing for other n, and by counting an avoiding image of a random set with mean intersection
  270 would not be surprising (6 n^2 = 384); the evidence that subplanes are structurally weak is the comparison
  with 273 random lines under the same search (minimum found 116), which is numerical.
- Claim F: s(u) is well defined (4^n points over 4^n cosets, each coset at least one), f(u) = q(s(u)) has degree
  at most 4, f(0) = 0, and a minimal monomial gives a point of weight 1 to 4. Correct. Scope: D(E) = E only, and
  affine n-spaces (or linear (n+1)-spaces), not the linear n-spaces the card asks for.

## Texts
Final versions: texts/3e7ee2311bf0.txt and texts/ea3b285a9878.txt (rewritten from the executor's drafts; the
drafts are kept as texts/*.draft.txt).
