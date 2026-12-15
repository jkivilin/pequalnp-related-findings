# Side project 321: heavy K-planes of an image of the product graph - results

Executor: Opus subagent, 2026-12-15, about 11:01-12:05 UTC. Nothing posted, no git, no third-party code; all
heavy runs under fate (12G cap until the coordinator's change, 8G after; peak RSS of any job 6.73 GB).
Statements and proofs: NOTES.md (L1-L11, F1, C2). Log: PROGRESS.md. Labels: [Lean], [hand], [num].

## Headline
No image with many heavy planes was found (stop condition (a) did not trigger). Part (i) of (M1') is NOT proved
for all images. What is new:
- (i) for the pair planes of the aligned and three-bases families reduces, by an exact second-moment identity and
  Markov, to one clean 2-dimensional conjecture C2: M2(B) = sum_{t != 0} R(t)^2 <= C 2^n for every basis B.
  C2 is proved for random bases in expectation (E M2 <= 5.51 2^n, n >= 10). Measured M2/2^n stays at 2.8-4.13 for
  every basis tried (random, polynomial, normal, subfield tensor, other primitive polynomial bases, hill-climbed),
  n = 6..20.
- (i) holds for all planes of random aligned bases (uses 320's R2, by hand there).
- The plan's S3c target in its structural form is false: heavy pair planes need no unit columns
  (t = x^a (1 + x^b) and its inverse), so the number of t with R(t) >= T is not explained by near-permutations; the
  right quantity is the mass sum_{R(t) >= T} R(t), which is tiny in all data.

## Per step
S1a [num] (num/spec.c, num/union.c, num/s1.py; out num/s1_aligned.out). Full K-plane spectrum by the dual formula
(5^n terms) for n = 6, 8, 10, 12, 14; every plane of ratio >= 2 recounted directly by meet in the middle (all agree);
incidence check in every run; identity (P) against direct N for n = 6. Planes with ratio >= n: exactly the three
(3/2)^n planes for every basis (polynomial, two random; type-I normal at n = 10, 12) at n = 10, 12, 14. Ratio >= 4 / >= 8 (all
of pair type): n = 12: poly 57 / 9, normal 75 / 39, random 3 / 3; n = 14: poly 225 / 21, random 3 / 3. Union of
the planes of ratio >= 4: 0.154 (poly), 0.183 (normal), 0.094 (random) of 4^n at n = 12. Max ratio of a plane with
three nonzero coordinates: polynomial 2.57 (n=10), 2.51 (12), in [3.9995, 4) (14; printed 4.000, ratio >= 4 count 0); type-I
normal 2.32 (10), 3.38 (12); random bases: below 2.
S1b [num] (num/rt.c, num/rt.py; out num/rt.out n = 6..18, num/rt20.out n = 20). Sum rule checked for every t, dual
formula for n <= 12. #t with R >= n: poly 4 (n=16), 18 (18), 26 (20, all x^(+-j)); normal-I 18 (18); random 0.
Their mass sum R / 2^n: <= 0.0017. n = 20 poly: #t with R >= 4 / 8 / 16 = 3000 / 342 / 32.
M2/2^n: random 2.8 -> 3.98, poly 2.96 -> 4.12 (n=18), 4.09 (n=20), normal 3.87 -> 4.13 (n = 6 -> 18). Top t: x^(+-j), beta^j with >= 9
unit columns; but at n = 18 many t with R >= 8 have no unit column (F1); num/sparse.py: k-sparse t, n = 12..24.
S1c [num] (num/s1.py general/stored; out num/s1_general.out, num/s1_stored.out). Random letters n = 6, 7: no plane
of ratio >= 2.1. Three random bases: only the three (3/2)^n planes above 2.4. 320 optima: n = 5 three planes at
(3/2)^5 (union 0.619 of 4^n), n = 6 planes at 8.86, 7.31, 3.98. Aligned image in two coordinate systems and rotated
by a random K-linear map: identical sorted spectra (n = 6, 7). Identity (P) passes for every n <= 6 image.
S2 [Lean] lean/plane_identity.lean (232 lines, 9,999 bytes, sha256 f261df11...), check twin
lean/check_plane_identity.lean (238 lines, 10,176 bytes). Mathlib only, no sorry, no native_decide, no warnings.
  SP321.plane_identity: the plan's T1 statement over Module.Dual K (Fin 3 → K) (the Fintype instance on the dual is an
  instance argument; Mathlib has none by default). SP321.plane_identity_dot: same with planes {s : w ⬝ᵥ s = 0}, w ≠ 0.
  SP321.smul_mem_image_iff: T2 (a • φ s ∈ S.image φ ↔ a • s ∈ S). SP321.N_image: the multiplier sets have equal size.
  #print axioms (check twin): all five main theorems [propext, Classical.choice, Quot.sound].
S3a [hand; num exact n <= 6] L1 pair planes = weighted line counts of a heavy plane (|S meet {A_i = t A_j}| = 2^n R(t));
L2 sum rule sum_{t != 0}(R(t) - 1) = 2^n - 2 (3/2)^n + 1; L3 M2 = 3 2^n + 1 - 4 (3/2)^n + sum_{c != 0} Q(c) with Q the
weighted collinear-pair mass of the heavy plane, Q(1) = (3/2)^n - 2 (5/4)^n + 1; L4 sum L(t)^2 = 2 3^n - 3 2^n + 1 +
sum of N over the interior of the heavy plane.
S3b [hand; num exact n <= 6] L5 R(t) >= independence polynomial of the unit-column graph at 1/4 >= 1.2^|U| (chains:
paths give ((1 + sqrt 2)/2)^m, cycles >= 0.9949 times that), = (5/4)^|U| without chains; L6 sum_{t != 0,1} |U(t)| =
n(n-1), so at most n(n-1)/d multipliers have d unit columns.
S3c [hand partial; conjecture] L7 random bases: E_B M2 <= 5.51 2^n (n >= 10). L8 Markov: heavy pair planes hold
<= 3 2^n M2 / T points; so C2 => (i) for pair planes with a constant threshold. L9 for every basis the part of R
from pairs of total weight <= w has total mass sum_{2<=j<=w} C(n,j)(2^j-2)2^-j < n^w (exact identity, checked).
F1 [num] the structural conjecture fails (sums of two shifts). C2 stated with data (above, NOTES).
S4 [hand; num exact n <= 8] L10: (V) sum over all planes (|S meet P| - q)^2 = q (sum N - (q-1)^2) for every image;
(H) the aligned version with the three heavy planes removed = q N_off + 3q V_L + explicit terms. Consequences: for
every aligned basis (i) follows from N_off <= C 4^n and V_L <= C 4^n; for random aligned bases E E2 <= 54 8^n
(n >= 12; uses 320 R2), so (i) holds for all but a 1/s fraction of bases with heavy mass <= 108 s 4^n / T. L11:
three-bases family, pair planes: L1-L3, L8 carry over; M2_ij/2^n measured 2.79-4.03 (n = 6..16).

## Compile measurements (/usr/bin/time -v under fate, lake env lean in pequalnp-proofs/lean)
plane_identity.lean: 2.21 s wall, peak RSS 6,730,108 kB. check_plane_identity.lean: 2.01 s, 6,728,188 kB.
Heaviest numeric runs: s1.py aligned n = 6..14, 61 s wall, peak RSS 2.55 GB; rt.py n = 20, 142 s, 0.79 GB.

## Files (bytes)
NOTES.md, PROGRESS.md, DONE.md; lean/plane_identity.lean 9,999, lean/check_plane_identity.lean 10,176;
num/spec.c 3,220, num/union.c 3,191, num/s1.py 12,740, num/run_s1.sh, num/watch.sh (spectra, S1a/S1c);
num/rt.c 3,457, num/rt.py 5,394, num/rt_detail.py 1,978, num/rpoly.c 1,832, num/sparse.py 2,359 (S1b, F1);
num/s3check.py 5,674 (L1-L6, L9), num/s4check.py 4,125 (L10), num/m2climb.c 4,259 + num/run_climb.sh,
num/structured.py 2,270, num/rt2.c 3,749 + num/three_m2.py 2,580 (C2 tests); outputs num/*.out; binaries num/bin/.
num/planes.py is the planner's step-1 script.

## Open / not done
- (i) of (M1') for general images, and C2 for all bases: open. No proof that #{t : R(t) >= n^c} is poly(n); the
  sparse-multiplier heuristic (F1) suggests it is quasi-polynomial in the polynomial basis (not proved), with negligible
  mass.
- Planes with three nonzero coordinates in the aligned case: only the random-basis result (L10) and numerics (max ratio
  just below 4 at n = 14); no deterministic bound. V_L <= C 4^n for every basis: open.
- Three-bases family beyond pair planes: not done. General images: only numerics at n <= 7 (S1c).
- L7, L10 (random-basis bounds) and L1-L11 are by hand, not in Lean; L10 relies on 320's R2 (by hand).
- The hill-climb over bases is a weak adversary: best M2/2^n 3.43 (n=8), 3.91 (10), 4.06 (12, the normal start,
  no gain); random starts climb only to 3.70 (10) and 3.83 (12); poly and normal starts barely move.

Note (2026-12-15): the sha256 above for plane_identity.lean refers to the file before watermarking; the archived copy carries a watermark (sha256 f3e9b0e5...).
