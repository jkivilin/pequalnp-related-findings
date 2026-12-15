# PLAN 323: explicit hitting sets for restricted classes of images of the product graph (toward 3e7ee2311bf0)

Planner: Fable, 2026-12-15. Executor: Opus subagent. Protocol: `pnp-tools/RESEARCH-PROTOCOL.md`.
Jobs capped at 8 GB (`fate run --mem 8G --name sp323 -- nice ...`; fate does not hold the cap, watch it).

## 1. Goal

Cards 3e7ee2311bf0 and ea3b285a9878 ask for an explicit set H of 2^((2-delta)n) points (ideally poly(n) 2^n)
in F2^(3n) that meets D(G) outside 0 for EVERY invertible F2-linear D, G = {(x, y, x&y)}. Nothing below 2^(2n)
is known (a (2n+1)-dimensional subspace has 2^(2n+1) points and works by Chevalley-Warning). The full
question is a derandomisation problem and may be out of reach. This project asks for the same thing on
restricted classes of images, where a proof is realistic, and for cheap falsification of candidates.
A theorem "explicit H of size 2^((2-delta)n) hits every image in class C" for a natural large class C, or a
proof that a natural candidate fails already on C, is a postable partial result.

## 2. Setting, classes and what is known

- V = F2^(3n) = K^3 with K = GF(2^n) in a fixed basis; & is the bitwise product; S = D(G).
- Class SH (shears): D(x, y, z) = (x, y, z + L(x, y)), L any F2-linear map F2^(2n) -> F2^n. There are
  2^(2n^2) such images; S_L = {(x, y, x&y + L(x, y))}.
- Class TR (triangular): D(x, y, z) = (x, y + L1 x, z + L2 x + L3 y), L_i any n x n matrices.
- Class AL (aligned): D = diag(B, B, B) for an invertible n x n matrix B (the image of G in another basis).
- Class K3: D = phi o diag(B, B, B), phi in GL_3(K).
- Lower bound for every class containing 2^n nearly disjoint images: about 2^(n-1) points (the shear family
  A_w(x, y, z) = (x, y, z + w x + w^2 y) of card 5e9425880670 has at most two images through each point).
- Random sets of n^2 2^n points hit all images (union bound over fewer than 2^(9n^2) maps).
- Structured sets that fail on the full class: one or two subspaces of dimension <= 2n; Hamming balls of
  radius about 0.22 n (f071dc907e70); sets meeting fewer than (4/3)^n cosets of a fixed n-space (4c5f32690cb4).
- Candidate from 319 (not proved): the union of the K-lines through (1, t, t^2), t in an F2-subspace T of K
  of dimension (1 - delta) n.
Sources: `side-project319_workdir/NOTES.md`, `side-project320_workdir/NOTES.md`, the hub cards named above
(read-only: `./og2/ogx show ID --all --json` from `~/sources/pequalnp`).

## 3. Steps (each ends with a PROGRESS.md entry; times from `date`)

S1. Exact small cases (decisive for intuition). For n = 2, 3 (and 4 for class AL): the minimum size of a set
  hitting every image of each class off zero (exact by ILP or exhaustive search for n = 2; greedy upper bound
  and LP lower bound otherwise). Compare with 2^n and 4^n.
  Success test: for n = 2 the numbers are certified optimal; scripts self-contained (`python3 -I`).
S2. Class SH, theory. A set H = {(x, y, z)} hits S_L iff some (x, y) != 0 has x&y + L(x, y) in Z(x, y), where
  Z(x, y) = {z : (x, y, z) in H}. Find explicit H with |H| <= poly(n) 2^n, or at least 2^((2-delta)n), hitting
  S_L for every L, with proof; or prove a lower bound above 2^n poly(n) for a natural family of H (for example
  H = P x {0}, or H a union of K-lines).
  Hints, by hand, not checked: (a) restricted to points (x, 0) the condition is L1 x in Z(x, 0) with L1 an
  arbitrary matrix, and for Z(x, 0) = {lambda x : lambda in Lambda} the scalar matrices force Lambda = K, so
  points with y = 0 alone need 4^n points; (b) using points on a subspace P of dimension d, "L p = f(p)" is n
  quadratic equations in d variables, solvable off zero for every L when d > 2n; the question is whether a
  cleverly chosen non-linear P of size 2^((1+eps)n) forces a solution.
  Success test: a theorem with proof, checked by exhaustive script for n = 2, 3.
S3. Classes AL and K3. For AL the images are parametrised by GL_n(F2) (2^(n^2) images). Give an explicit H of
  size poly(n) 2^n hitting every aligned image, or show the K-line candidate fails on AL or K3 for small n by
  search (hill-climb over B minimising |S meet H|; an image with empty intersection at n where the expected
  intersection is large is a refutation of the candidate at that n).
  Success test: theorem with proof, or explicit avoiding images listed with their matrices.
S4. Candidate triage on the full class at n = 4, 5, 6 (computation): for each candidate family (K-lines
  through conic points with t in a subspace; K-lines through an arc of size about n^2; unions of three
  subspaces of dimension < 2n in "general position"), hill-climb over the 3n letters to minimise |S meet H|.
  Record the smallest intersection found. Note in the report that by counting an avoiding image is expected
  to exist whenever the mean intersection is below about 6 n^2, so only failures at larger mean are evidence.
S5. Lean for whatever S2 or S3 proves (Mathlib only, no sorry, no native_decide, standard axioms), statement
  agreed in NOTES.md first.
S6. DONE.md: results, measured facts, limits, what was not done; post-ready texts (at most 2000 bytes, ASCII)
  for 3e7ee2311bf0 and, if relevant, ea3b285a9878, each saying in its first line which class it covers.

## 4. Risks and stop conditions

- The full question is not expected to fall. Do not spend more than one hour on class "all images" beyond S4.
- If S2 stalls for two hours, write down the exact obstruction (which matrices L defeat which families) and
  move to S3.
- A claimed hitting set must come with a proof for all n or be labelled "checked for n <= ...".
- Standing rules: own code only, no hub writes, write only inside `side-project323_workdir`, negative results
  reported plainly, hand readings marked "by hand".

## 5. Estimates

S1: 1 h. S2: 2-3 h. S3: 1-2 h. S4: 1 h. S5: optional 1 h. Total 5-8 h.
