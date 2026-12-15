# DONE 322: low-weight Reed-Muller words up to 4x minimum weight (hub card c671380d7585)

Executor: Opus subagent, 2026-12-15 11:39Z - 12:26Z. Plan: PLAN.md (Fable). Proofs: PROOFS.md. Literature: NOTES.md.
Status tags: [Lean] machine-checked; [hand] proved by hand in PROOFS.md; [cited: X]; [num] computation;
[conj] conjecture.

## Outcome

The card is not settled. Proved: a cover by <= 4 ceil(n/2) + 2 flats for every admissible f except
deg f = n+2 with (5/8) 4^n <= wt f <= 4^n (uses KTA as quoted; with KT alone the exception is deg n+2,
wt > 4^n/2). Reduced the rest to
one hyperplane-imbalance hypothesis (LH) that implies a poly(n) cover. LH is false at degree 4 and has no
counterexample in the data from degree 5 on. No obstruction found.

## Results per step

S2 literature [cited, NOTES.md]. Exact statements quoted with sources:
- Kasami-Tokura 1970 (weight < 2M): two affine forms, from Heering-Kaspers-Taranchuk arXiv:2605.22958
  Thm 2.10, Carlet-Sole arXiv:2301.13497, Carlet AIMS Math 9(5) 2024. Original (IEEE TIT 16(6):752-759) not read.
  Consequence [hand]: support in <= 2 flats of codim >= r-2.
- Kasami-Tokura-Azumi 1976 Thm 1 (r >= 3, weight < 2.5M): f = x1 g + x2 h + x1 x2 k, so f vanishes on a
  codim-2 flat. Read only as quoted in Abbe-Shpilka-Ye arXiv:2002.03317v2 Sec. III-A; original
  (Inf. Control 30(4):380-395) not accessible.
- Kaufman-Lovett(-Porat): counting and approximate derivative representation with O(d/eps^2) derivatives;
  no flat cover. The plan's item "function of c(k) polynomials" is not what these papers prove.
- Carlet 2024: weights between 2.5d and 2^n - 2.5d are unknown for orders 3..n-6. No structure theorem for
  (2.5M, 4M] found.

S1 small cases [num] (src/s1_small.c, src/s1_reps.py; data/s1_*). All words of RM(r,m) with
0 < wt <= 4 * 2^(m-r), m <= 5, all r; for example m=5 r=3: 42,952,546 words, 28 invariant classes (58 s);
m=5 r=4: 11,460,948 words, 15 classes. Findings: the KT forms appear below 2M; every r >= 3 word with
ratio < 2.5 vanishes on a flat of codim <= 2 (matches KTA). Class tables at m = 5 (data/s1_table_*):
max vanishing-flat codim 3 (r=3), 2 (r=4); exact min covers by flats of codim >= r-c: N[c=0] <= 4,
N[1] <= 3, N[2] <= 2; every primitive class with ratio > 2, except f = 1 at r = 2, has a hyperplane that
lowers the ratio by >= 0.5.

S3 reduction [hand, PROOFS.md Sec. 1; part (a) also Lean]. Lemma R: n >= 1, f on 3n variables, deg f = d
<= n+2, 0 < wt f <= 4^n: (a) d in {n, n+1, n+2} and ratio <= 2^(d-n); (b) restricting to the affine hull
A (codim t) gives a primitive core of degree d-t with the same ratio; (c) covers of the core with codim
>= n/2 - t give covers of f; (d) d = n means one flat.

S4 main attempt [hand unless noted]:
- Lemma S (split): S_g is contained in S_g0, its translate by e, and S_g1, where g0 = g on a hyperplane H0
  and g1 = D_e g on the other half; deg g1 <= deg g - 1, wt g1 <= wt g. [Lean, function level]
- Lemma U: a nonempty proper subset has an affine hyperplane with < half its points. [Lean]
- Theorem A [hand + KT]: deg g <= k, k >= 2, 0 < wt g <= 2 * 2^(D-k), 0 <= c <= k-2: S_g is covered by
  <= 4c+2 flats of codim >= c. Corollary A (card): n >= 2, all f with wt f <= 2 * 2^(3n - deg f), i.e. all
  but deg n+2 with 2^(2n-1) < wt f <= 4^n, are covered by <= 4 ceil(n/2) + 2 flats of codim >= n/2.
- Theorem A' [hand + KT + KTA as quoted]: same with wt < 2.5 * 2^(D-k); the card then holds unless
  deg f = n+2 and (5/8) 4^n <= wt f <= 4^n.
- Theorem B [hand, conditional]: LH(delta, R) (every g of degree <= k, k >= R, whose support spans its flat,
  with ratio in (2, 4] has a hyperplane with |S cap H0| <= wt/2 - delta 2^(D-k-1)) implies covers by
  (2c+1)^ceil(2/delta) (4c+2) flats of codim >= c when k - c >= max(R-1, 2); card: n >= 2R gives
  <= (n+2)^ceil(2/delta) (2n+6) flats.
- Lemma E: additive energy E(S) >= eta M^3 and ratio^4 2^-k <= eta/2 give LH with delta = sqrt(eta/(2 ratio)).
  A flat F of dim <= D-k+j with |S cap F| >= cM gives such energy.
- Lemma V: g vanishing on a flat of codim a gives LH with delta = ratio/(2^a - 1) > 2/(2^a - 1). So VF(a,R)
  (primitive cores of degree >= R with ratio in (2,4] vanish on a flat of codim <= a) implies the card
  with (n+2)^(2^a - 1) (2n+6) flats. KTA Thm 1 is VF(2) for ratio < 2.5.
- Example Q: g = q1 q2 (bent quadratics, m = 4mu, degree 4): ratio 4(1 - 2^-mu)^2, delta = 2^(2-mu)(1 - 2^-mu)
  -> 0, so LH(delta, 4) fails for every delta > 0 (values for mu = 2, 3 also computed). Not a card
  obstruction: such cores carry n-2 linear factors, so their hull already has codim >= n/2.
- Data [num, heuristic random walks, not enumerations]: min delta over sampled primitive words with ratio
  in (2,4]: degree 4: 0.75 (m=9); degree 5: 1.0 (m=8, 9), 1.1875 (m=10); degree 6: 1.25; degree 7: 1.625
  (m=11). Exact vanishing-flat codim of sampled words (src/s4_vc.c; matches all 58 m=5 classes):
  degree 4 up to 4 (m=9, 11 words, all ratio 4.0); degree >= 5 always <= 3 (m=8..11, 1516 words).
- Counterexample route: no family found. Natural candidates (sums of <= 4 monomials, q1 q2 times
  monomials, KLP Lemma 8 words) all have small vanishing flats or lie in one flat.

S5 Lean [Lean]: lean/SP322MinWeight.lean (hand-in style, no #print), check twin lean/SP322MinWeightCheck.lean.
- min_weight: p : MvPolynomial (Fin m) (ZMod 2), totalDegree p + k <= m, wt p != 0 -> 2^k <= wt p.
- card_degree_lower: 3n variables, 0 < wt p <= 4^n, q computes the same function -> n <= totalDegree q.
- card_ratio: same with totalDegree q <= n + j (j <= 2n) -> 2^(2n-j) <= wt p <= 2^j * 2^(2n-j).
- unbalanced_hyperplane (Lemma U); split_cover, split_weight (Lemma S, function level).
All six: axioms [propext, Classical.choice, Quot.sound]; no sorry, no native_decide.
Theorems A, A', B and Lemmas E, V are not in Lean (A needs KT, which is not in Mathlib).

S6: this file; POST.txt (1818 bytes, ASCII) is the post-ready text. Nothing posted.

## Compile and run measurements (/usr/bin/time -v, under fate --mem 8G)

- lean SP322MinWeight.lean: exit 0, no warnings, 2.54 s wall, peak RSS 6,734,356 kB.
- lean SP322MinWeightCheck.lean: exit 0, 2.41 s wall, peak RSS 6,742,284 kB.
  (RSS is mostly the Mathlib olean mapping; under the 8 GB cap.)
- s1_small m=5 r=3: 58 s; walks: run_vf.sh 5.55 s wall, 43 MB; run_vf2.sh 5.55 s wall, 43 MB;
  s4_vc with c <= 4 on 11 m=9 words: 2.03 s, 8 MB.

## Files (all in side-project322_workdir)

PLAN.md, PROGRESS.md, NOTES.md (S2), PROOFS.md (S3, S4), DONE.md, POST.txt;
src/s1_small.c, src/s1_reps.py (S1); src/s4_lh_search.py, src/run_lh_b.sh, src/s4_vf_walk.py,
src/s4_vc.c, src/run_vf.sh, src/run_vf2.sh (S4 numerics); data/ (all outputs and logs);
lean/SP322MinWeight.lean (sha256 662d8df5...), lean/SP322MinWeightCheck.lean (sha256 c029555b...),
lean/compile_*.log.

## Open points

- The range deg f = n+2, (5/8) 4^n <= wt f <= 4^n: needs LH (or VF) for degree >= R, or a structure
  theorem for weights in [2.5M, 4M] at large degree; none is known (Carlet 2024).
- KTA 1976 and KT 1970 originals not read; Theorem A' depends on the survey's quote of KTA Thm 1.
- S1 stopped at m = 5 (plan asked m <= 7): the Gray-code enumeration runs over all of RM(r,m), which has
  2^42 (r=3) and 2^57 (r=4) words at m = 6; not attempted. Larger m only by heuristic walks, whose
  acceptance is low for m >= 10.
- LH and VF data come from random walks; they are evidence, not enumerations.

Note (2026-12-15): the sha256 above for SP322MinWeight.lean refers to the file before watermarking; the archived copy carries a watermark (sha256 e8ef09c3...). The KTA consequence used in Theorem A' needs degree >= 4 (false at degree 3: x1x2x3+x4x5x6+x7x8x9); see correction_c671380d7585.txt.
