# Side project 323: explicit hitting sets for restricted classes of images of G (toward 3e7ee2311bf0 / ea3b285a9878)

Executor: Opus subagent, 2026-12-15 11:41Z-13:08Z. Nothing posted, nothing handed in, no git.
Notation (NOTES.md): V = F2^(3n), G = {(x, y, x&y)}, E = {(0,0,z)}, K = GF(2^n), S_B = diag(B,B,B)(G) =
{(X, Y, beta_B(X, Y))}, beta_B(X, Y) = B(B^-1 X & B^-1 Y). H "hits" S if H meets S outside 0.

## Main finding in one paragraph
The plan's classes SH, TR and AL are degenerate: all three fix E, and every D with D(E) = E is hit by a
single coset {(x0, y0, z) : z} (2^n points, optimal already for shears); AL is even hit by one point.
The first non-degenerate class is K3 = phi o diag(B,B,B). For K3 the affine K-plane {(1, s, t)} (4^n points)
works and is tight (no proper subset works); at n = 2 the exact minimum is 16 = 4^n. Random sets beat 4^n
for K3 from n = 6 on, so K3 already carries the random-versus-explicit gap of 3e7ee; no explicit K3 set below
4^n was found. K-line unions over subfield subplanes are structurally weak for K3 (PG(2,16) at n = 8 is
avoided by a K3 image, while random line sets of the same count are not); conic unions behave like random line
sets. For the ea3b form (outside quadrics), O(n^4) explicit cosets of E work for every D with D(E) = E (Lean).
Nothing new for the full class beyond the triage.

## Results per step

### S1 exact small cases (numerics, exhaustive; scripts in num/)
| class | n = 2 | n = 3 | all n |
|---|---|---|---|
| SH (shears) | 4 (exact, 256 images) | 8 (exact, 262,144 images) | 2^n (Lean) |
| TR (triangular) | 4 (exact, 1,024 images) | - | 2^n (Lean, TR between SH and Stab(E)) |
| AL (aligned) | 1 (exact) | 1 (exact) | 1 (Lean) |
| K3 | 16 = 4^n (exact) | 9 <= min <= 64 | 2^n + 1 <= min <= 4^n (Lean upper, hand lower) |
| FULL | 16 <= min <= 28 | 9 <= min <= 127 | - |
Methods and measurements:
- SH, TR, AL: num/s1_small.py, lazy ILP (scipy milp) with exhaustive enumeration as oracle (<= 14 s).
- K3 n = 2: num/dump_k3_n2.py lists all 30,240 distinct K3 images; num/mhs64.c (branch and bound with
  packing bound) with e1, e2, e3 forced into H: no hitting set of size <= 15 (318,812,527 nodes, 265.6 s user,
  4:25.71 wall, 4,160 kB). WLOG (by hand): every K-plane is avoided by a K3 image (S_B meets {Z = X + Y}
  only in 0; GL_3(K) is transitive on K-planes), so a hitting set contains a K-basis, which GL_3(K) moves to
  e1, e2, e3. Upper bound: the affine plane. Lazy ILP (num/s1_k3.py) only reached >= 10 (HiGHS is slow on this
  symmetric set cover; LP value 4.2 = 63/15).
- K3 n = 3: lower bound 9 = union bound (= LP value 511/63 by transitivity; the lazy ILP dual bound also
  stayed at 9). Upper bound 64: affine plane, certified by the exhaustive oracle num/k3_oracle.c (all
  B in GL_3(F2), all psi = phi^-1 with normalised first row; 1.7 s); deleting any single point lets the oracle
  find an avoiding image (consistent with Claim E). A lazy greedy cover (num/s1_k3_n3_greedy.py, 2000 rounds,
  79,640 avoiding images collected) never got a certificate: covers of the collected images had 44-48 points and
  the oracle kept finding new avoiding images. Whether min < 64 at n = 3 is open.
- FULL n = 2: num/mhs_full2.c (branch and bound with lazily generated constraints, exhaustive rank oracle).
  Case H inside a hyperplane (e1..e5 fixed; a hitting set in a hyperplane spans it because all 651 4-dim
  subspaces are avoided, num/check_sub4.py): exact minimum 28 = hyperplane minus a 2-dim subspace
  (15,556 nodes, < 1 s). Case H spanning F2^6 (e1..e6 fixed): unresolved. The exact search for size <= 27
  (mhs_full2 28) ran 45 min without finishing and was stopped; the lazy ILP (num/s1_full2_ilp.py) proved >= 15
  after 32 rounds (9,600 images, 1,451 s), below the K3 bound 16, and was stopped. So 16 <= min <= 28.
- FULL n = 3: only trivial bounds (K3 lower bound 9; a 7-dim subspace, 127 nonzero points). Not computed.
- Comparison with 2^n and 4^n: classes fixing E sit at 2^n (or 1); K3 and FULL at n = 2 sit at or above 4^n.

### S2 class SH (by hand; Lean)
Claim A (coset_hits, card_coset): if D is linear, surjective and D(E) is contained in E, then for every
(x0, y0) != 0 the coset {(x0, y0, z)} (2^n points) contains a nonzero point of D(G).
Claim B (shear_lower): every set of fewer than 2^n points misses some shear image
{(x, y, x&y + L(x, y))}. So min = 2^n exactly for SH, for TR and for all of Stab(E), every n >= 1.
The plan's hint (a) ("y = 0 alone needs 4^n") assumed Z(x, 0) = Lambda x; one full fibre suffices.

### S3 classes AL and K3
- AL (aligned_one_point, Lean): (v, 0, 0) lies in every diag(B,B,B)(G); one point suffices.
- K3 (Lean): Claim D affine_plane_hits / k3_affine_plane_hits: the affine K-plane {(1, s, t)} hits every
  K3 image (stated for any field K and any beta with beta(X,0) = beta(0,Y) = 0, beta(X,X) = X).
  Claim E k3_affine_plane_tight: for each (1, s, t) the K3 image with phi(X,Y,Z) = (Z/g, X - Z + sZ/g,
  Y - Z + tZ/g), g = B(1..1), meets {(1,*,*)} exactly in (1, s, t).
- K3 by hand: lower bound 2^n + 1 (union bound over uniform phi); no K-plane hits all K3 images; random sets of
  about 0.7 (n^2 + 9n) 2^n points do (fewer than 4^n for n >= 6).
- K-line candidate on K3 (num/climb.c simulated annealing over (phi, B); num/s3_k3.out, num/s3_k3_n10.out,
  num/s3_n8_heavy.out). Smallest |S meet H| found (mean over random images in brackets):
  K-lines through (1, t, t^2) for t in K ("conic") or t in a d-dim F2-subspace ("half conic", 2^d lines).
  n = 4 (4 x 50k steps): conic (16 lines, 240 pts) 0 [15.4]; half conic d = 3 0; subplane PG(2,4) 0; 16 random lines 0;
  random 240 points 1 [14.7].
  n = 6: conic (64 lines, 4032 pts) 10 [63.4]; 64 random lines 9 [63.2]; random 4032 points 24 [62.2];
  subplane PG(2,8) (73 lines, 4599 pts) 0 [72.5]; conic arc 36 lines 2; half conic d = 5 1 [31.7].
  n = 8: conic (256 lines, 65280 pts) 100 [257]; 256 random lines 116 [257]; random 65280 points 166 [255] (12 x 400k: 153);
  subplane PG(2,16) (273 lines) 82 [271]; half conic d = 7 45 [131]; subplane PG(2,4) 0.
  n = 8, 12 x 400k steps: conic 105 (random B) and 102 (polynomial basis B); 256 random lines
  108 and 109; 273 random lines 116 and 113; subplane PG(2,16) 6 and 112 (see below).
  n = 10 (4 x 20k steps): subplane PG(2,32) (1,081,311 pts) 651 [1049]; conic 696 [1022]; 1057 random lines
  (1,081,311 pts) 715 [1049]. Above the threshold here (mean > 6n^2 = 600): no avoiding image, as expected for
  random sets too.
  n = 8, subfield subplane PG(2,16) (273 lines, 69,615 pts, mean about 270): AVOIDED. 24 restarts x 400k
  steps (num/s3_n8_subplane24.out): restart minima 0, 22, 24, 30, 32, ..., 105 (one 0, most 22-45); the image
  phi rows [39 244 138] [3 40 59] [174 150 59], B columns 55 214 56 49 169 86 247 131 (K = GF(256), x^8+x^4+x^3+
  x^2+1) meets it only in 0, recounted independently by num/check_image.py, det phi = 82 != 0. Same effort on
  273 random K-lines (12 restarts): 116; with B fixed to the polynomial basis the subplane stays at 112.
  Mean 270 < 6n^2 = 384, so by the plan's caveat this alone is no refutation, but 273 lines is above the
  rho-adjusted line threshold below (128-249 lines at n = 8), and the comparison with random lines
  of the same count says subfield subplanes are structurally weak for K3 (also PG(2,8) at n = 6 and PG(2,4)
  at n = 8 are avoided). The conic is not weak (102-105 vs 108-116 for random lines).
  Avoiding images found (all in the regime where counting predicts them, so NOT refutations):
  n = 4 conic, T0 = K (16 lines): phi rows [7 1 2] [15 15 1] [13 2 5], B columns 2 8 3 6 (K = GF(16), x^4+x+1);
  n = 6 subplane PG(2,8) (73 lines): phi rows [11 31 22] [60 28 8] [34 31 2], B columns 17 4 6 62 49 46.
  Counting caveat, measured: the fraction rho of K-lines meeting S_B off 0 (num/qdensity.py) is 0.29-0.30 for
  the polynomial (trinomial) basis at n = 5..10 and 0.44-0.57 for random bases; points cluster 2.4-3.4 per met
  line. So for unions of |T| K-lines the threshold is about (n^2 + 8n)/log2(1/(1 - rho)), roughly 2(n^2 + 8n)
  lines, not the mean intersection: every 73-line set at n = 6 is expected to be avoidable.

### S4 full class triage (num/run_s4.sh -> num/s4_full.out; 4 restarts x 50k SA steps; mean in brackets)
| n | conic (K-lines) | random, same size | subplane | three (2n-1)-spaces | random, same size | affine K-plane |
|---|---|---|---|---|---|---|
| 4 | 0 [14.8] | 0 [14.9] | - | 0 [22.8] | 0 [23.6] | 0 [16.2] |
| 5 | 1 [30.6] | 0 [30.8] | - | 0 [48.1] | 5 [47.8] | 0 [32.1] |
| 6 | 14 [63.2] | 10 [63.9] | 13 [71.7] | 2 [95.2] | 29 [97.2] | 0 [64.9] |
| 8 | 121 [256] | 131 [256] | 131 [271] | 13 [383] | 230 [384] | 0 [257] |
n = 8 FULL, 12 x 400k steps: conic 112 [253]; 256 random lines 112 [254].
Threshold 6n^2 = 96, 150, 216, 384 for n = 4, 5, 6, 8: every candidate here is below or at it, so only the
comparison with random sets of equal size carries information: conic and subplane K-lines match random sets;
three random (2n-1)-dim subspaces (n = 8: 13 vs 230 for random) and the affine K-plane (0 at all n) are
structurally weak. Time spent on the full class: well under the one-hour cap.

### S5 Lean (Mathlib only, no sorry, no native_decide; check twins with #print axioms)
- lean/sp323_parabolic.lean (313 lines, 14,111 bytes before watermarking; archived 325 lines, 14,802 bytes): card_coset, coset_hits, shear_lower, aligned_one_point,
  affine_plane_hits, k3_affine_plane_hits, k3_affine_plane_tight. Compile 3.02 s, peak RSS 6,772,160 kB
  (/usr/bin/time -v, one run), no warnings. Check twin check_sp323_parabolic.lean: all seven
  [propext, Classical.choice, Quot.sound].
- lean/sp323_quadric.lean (392 lines, 18,044 bytes before watermarking; archived 404 lines, 18,729 bytes): quadric_hits (Claim F below) with the low-degree
  machinery (LowDeg, LowDeg.mul, LowDeg.comp, LowDeg.exists_small = Hamming-ball lemma). Compile 4.90 s,
  peak RSS 6,749,540 kB, no warnings. Check twin: quadric_hits, LowDeg.exists_small, LowDeg.comp,
  LowDeg.mul, gpt_coord_lowDeg all [propext, Classical.choice, Quot.sound].

### Extra: Claim F, the ea3b285a9878 form for Stab(E) (by hand; Lean quadric_hits; numerics)
If D(E) = E and q has degree <= 2, q(0) = 0, q not identically 0 on D(G), then some coset u + E with
1 <= wt(u) <= 4 contains a point of D(G) outside q. So O(n^4) explicit affine n-spaces (or linear
(n+1)-spaces span(u, E)) work for this class. num/check_claimF.py: 0 failures in 30 (n = 3) and 10 (n = 4)
random D; with weights <= 3 the same test fails for 3 of 10 at n = 4, so radius 4 is needed in general.

## Statement status
- Lean: Claims A, B, C, D, E, F as listed in S5.
- By hand only: K3 lower bound 2^n + 1; "no K-plane hits all K3 images"; the WLOG reductions used by the
  exhaustive searches; the random upper bound for K3; the rho-adjusted counting threshold.
- Numerics: S1 tables (exhaustive where marked exact), S3/S4 annealing tables, qdensity, check_claimF.

## Files
NOTES.md (claims and proofs), PROGRESS.md, texts/3e7ee2311bf0.txt (1912 bytes), texts/ea3b285a9878.txt
(1653 bytes), lean/sp323_parabolic.lean + check twin + .log, lean/sp323_quadric.lean + check twin + .log,
num/: s1_small.py, s1_k3.py, k3_oracle.c, dump_k3_n2.py (k3_n2.masks), mhs64.c, mhs_full2.c, check_sub4.py,
s1_k3_n3.py, s1_k3_n3_greedy.py, climb.c, cand.py, run_s3.sh, run_s3_n8.sh, run_s3_n10.sh, run_s4.sh,
qdensity.py, check_claimF.py, check_image.py, s1_full2_ilp.py, and the outputs *.out (binaries rebuilt by `nice gcc -O2 -march=native`).
All jobs ran under fate with --mem 8G (one early K3 n = 2 run started outside fate was killed and rerun under
fate). Spot checks with ps showed at most 239 MB RSS for numeric jobs; Lean runs peak at 6.8 GB.

## Open points
- K3 below 4^n explicitly (some delta > 0 for this class alone) is open; it is a derandomisation problem
  over about 2^(n^2 + 9n) images and contains the structure that makes 3e7ee hard.
- Exact K3 minimum at n = 3 (between 9 and 64); FULL minimum at n = 2 (between 16 and 28; the gap is the case
  of sets spanning F2^6).
- Linear n-spaces (not affine) for ea3b on Stab(E); any ea3b statement for classes moving E.
- The full class: nothing new beyond the triage. Subfield-subplane K-line unions are excluded at n = 8 for FULL
  too (a K3 avoider is a FULL avoider); conic unions look like random line sets, so no evidence either way.
- Why subplanes are weak: not analysed. A lead: the union of K-lines through the points of an F-subplane is the
  F2-zero set of the quadratic map P -> P x sigma(P) (sigma the F-conjugation), so this is again a
  "quadric-variety" avoidance question of the ea3b type.
