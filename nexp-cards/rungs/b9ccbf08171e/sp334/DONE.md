# DONE 334: card b9ccbf08171e (4-form at n = 2pq), its child ac881ebde24f, and data for d27e8d788736

Credit: TheLarkInn proposed the same 2pq vanishing theorem on b9ccbf08171e at 06:23Z (before this run started), with a different proof; ours is independent and adds the divisor-width form.

Executor: Opus subagent, 2026-12-16, from 06:20 UTC (finish time in PROGRESS.md; well inside the 3 h cap).
No hub writes, no git, no third-party code, nothing installed (system python3 only). Heavy runs through
`fate run` (all small). Cards read with `ogx show` at 06:20Z: b9ccbf08171e had 0 replies, its child
ac881ebde24f (survey) 0 replies, so nobody to credit there. Parent d27e8d788736: H12838 (finding,
lower-bound family), TheLarkInn (proposal a28695a5b47e, prime powers; proposal on fce588161a2b, semiprimes).
Their claims were not relied on.

## Headline

**b9ccbf08171e: YES, Lean-checked end to end** (`SP334.fourform_vanish_2pq`, lean/FourForm2pq.lean).
For n = 2pq and every F2-basis u, the hypothesis forces T = 0.
Two elementary facts about an alternating F-balanced form B (both [Lean]) kill T(u_i,u_j,u_k,u_l) as soon
as two of the six ratio fields of the 4-set are comparable (opposite pairs: square-root trick; pairs with a
common index: the radical of B_ij is an F_ij-subspace containing u_i). So a nonzero value needs six pairwise
non-dividing divisors of n other than 1 and n; for n = 2pq these are 2, p, q, 2p, 2q, pq, and 2 | 2p.
[Lean; also confirmed by exact linear algebra on 62 structured bases at n = 30 without lemmas]

**Beyond 2pq: T = 0 for every basis and every n <= 30000 except n = 27720** [by hand lemmas + exact
computation]. The label combinatorics (pairwise incomparable labels, triangle lcm rule) leave patterns
only for n with >= 4 distinct primes or a few others (900, 1764, 1800 up to 2000); the child card's
rank-versus-count step (rank B_ij >= 2 f_ij against basis vectors in subfield-coset intersections) removes
all of them for n <= 30000 except 27720 = 2^3 3^2 5 7 11, where it stalls even with a refined bound (open).

**d27e8d788736 data** [exact computation, n = 4..12]: type-I normal bases give exactly n/2 rank-one partners
per centre (total (n/2) C(n, n/2), about sqrt(n/(2 pi)) 2^n, order n times H12838's family); polynomial
basis 6, 20, 74, 206, 770 pairs; random bases mostly 0; the 333 partial-fraction basis 2, 2, 0, 0, 0.
The 333 pattern classes do not give rank-one pairs (S6).

## Part A

Notation: F_ij = F2(u_i/u_j), label f_ij = [F_ij : F2] (divides n), B_ij = T(u_i,u_j,-,-); B_ij is
alternating with u_i, u_j in its radical (T alternating).

### Lemmas
* L1 (opposite-ratio exclusion) [Lean `SP334.opp_excl`]: F finite field with an algebra map into K, 2 = 0
  in K, B : K -> K -> ZMod 2 alternating and F-balanced: B(x, c x) = 0 for c in F (c = s^2 with s in F,
  B(x, s s x) = B(sx, sx) = 0). So T(u_i,u_j,u_k,u_l) = 0 if u_l/u_k lies in F_ij: f_kl | f_ij kills it.
  TheLarkInn uses this step on fce588161a2b.
* L5 (adjacent-ratio exclusion) [Lean `SP334.radical_mul`]: B(c u, y) = B(u, c y), so the radical is closed
  under F; u_i is in the radical of B_ij, so T(u_i,u_j,u_k,u_l) = 0 if u_k/u_i lies in F_ij: f_ik | f_ij
  kills it.
* Consequence of L1 + L5 applied to all six pairs of the 4-set [by hand]: a nonzero T(u_i,u_j,u_k,u_l)
  needs the six labels pairwise non-dividing (an antichain of 6 divisors of n; labels 1 and n are
  comparable with everything, so excluded).
* L2 (index two) [Lean `SP334.index_two_vanish`]: biadditive B, u in the radical, K = F u + F v => B = 0.
  Not needed once L5 is available (it was used in the first version of the 2pq proof).
* L3 (trace lift) [by hand]: B = Tr_{F/F2}(beta), beta alternating F-bilinear with the same radical, so
  rank_F2 B = [F:F2] rank_F beta and rank_F beta is even: a nonzero B_ij has rank >= 2 f_ij.
  Checked numerically: test_solver.py (1), a single imposed pair gives solution dimension
  C(n,4) - C(n-2,2) + X C(m-1,2), X = f_ij, m = n/X, for every X | n, n = 8, 9, 10, 12, 15.
* L4 (triangle) [by hand]: u_i/u_k = (u_i/u_j)(u_j/u_k), so f_ik | lcm(f_ij, f_jk).
* Lean files: lean/BalancedForms.lean, check twin lean/BalancedForms_check.lean, output
  lean/BalancedForms_check.out: all four theorems depend on [propext, Classical.choice, Quot.sound];
  no sorry, no native_decide. sha256 42b7d36b9e344a8f4d2a8926c35161ebb949ce46cf9b89eb8c5e27aaf5a28f46
  BalancedForms.lean, 9101da26f6cc0d561529a943c4cb164d16015a48f2cd7a6b98a9f2000de6cf53
  BalancedForms_check.lean. The full 2pq theorem is in lean/FourForm2pq.lean (see S4).

### Proof for n = 2pq [by hand; Lean in S4]
The divisors of 2pq other than 1 and 2pq are exactly 2, p, q, 2p, 2q, pq. Six pairwise non-dividing labels
would use all six, but 2 | 2p. So every T(u_i,u_j,u_k,u_l) = 0, i.e. T = 0. (L2, L3, L4 are not needed.)
Same argument: T = 0 whenever n has no 6 pairwise non-dividing divisors.
An earlier version used L1 + L2 + L4 only (case analysis on {2,q}, {2,p}, singletons); superseded but also
correct (patterns_a2_2_1000.txt: with L1, L2, L4 only, patterns exist for n <= 1000 iff n has >= 3 distinct
primes and n != 2pq).

### S1/S2/S3 computations
* patterns.py [exhaustive enumeration of labelings of the six pairs]:
  - with L1 + L5 + L4 (with or without index >= 3, same result) [patterns_adj_a2_2_2000.txt,
    patterns_adj_noa2_2_2000.txt]: for n <= 2000 a pattern exists iff n has >= 4 distinct primes or
    n in {900, 1764, 1800} (84 values; smallest 210).
  - with L1 + L4 + L2 only (no L5): patterns_a2_2_1000.txt (n with >= 3 distinct primes, n != 2pq);
    without L2 as well: patterns_noa2_2_400.txt (>= 3 distinct primes; n = 30 has 60 patterns).
  - check_ultrametric.py: the by-hand reason why <= 2 distinct primes leave no pattern under L1 + L4
    (each prime valuation is an ultrametric on the 4 points; strictness on all three matchings needs an
    apex vertex; two primes then favour the same edge of some matching) [exhaustive over small values].
* solver.py / gf2n.py [exact linear algebra over F2]: unknowns T_S, equations of H(u) for c = u_i/u_j and
  basis x, y; per-pair local elimination, then global elimination; no lemma unless --lemma (zeroes 4-sets
  failing L1 or index >= 3; used only at n = 60, 105). Validation test_solver.txt: (1) single-pair dims
  = L3 formula; (2) every solution of random partial systems passes an independent direct multilinear
  evaluation (determinant formula) of H on random x, y, c; (2b) L1/L5 hold on solution spaces of partial
  systems (n = 8, 10, 12, zero violations in about 150000 checked entries); (3) full H gives 0 at n = 6..12.
* run_bases.py:
  - n = 30 (rb_30reps3.txt): 62 bases (products of polynomial / normal bases of GF(4), GF(8), GF(32) in all
    orders, GF(4) x GF(2^15) and the other coprime splits, unions of subfield lines s*E for E of degree
    2, 3, 5, 6, 10 and pairs of these, random): dim V(u) = 0 for all; up to 705 unknowns survive the local
    stage and are killed by the global equations. No lemma used.
  - n = 42 (rb_42reps2.txt): 48 bases, all dim 0 (two random draws were not bases, skipped), up to 3108
    surviving unknowns, no lemma used.
  - n = 60 (rb_60lemmareps1.txt, lemma mode L1 + index): 36 bases, all dim 0; product bases
    GF(8) x GF(16) x GF(32) leave 5760 unknowns, all killed by the global equations.
  - n = 105 (rb_105lemmareps1.txt, lemma mode, odd): 36 bases, all dim 0 (one random draw was not a
    basis and was skipped; the file footer counts it in "of 37"); product bases of GF(8),
    GF(32), GF(128) leave 27720 unknowns, all killed by the global equations.

### Beyond 2pq: rank against count (child card ac881ebde24f) [by hand + exact computation]
elim.py: for a pair of label X with B_ij != 0, rank B_ij >= 2X (L3). Nonzero rows k of the Gram matrix
G[k,l] = B_ij(u_k,u_l) lie in nonzero 4-sets, so have a type (f_ik, f_jk) = (E, E') from a surviving
pattern; u_k lies in E u_i n E' u_j, of F2-dimension gcd(E, E') (if nonzero it is e0 (E n E')).
Term rank <= max flow over the type-compatibility graph with these capacities (test_flow.py checks the
flow code against unit-copy matching on 400 random instances); second bound: all such u_k (and u_i) lie in
u_i times the span of the subfields E, of dimension deg lcm(x^E - 1) (normal basis theorem;
subfield_span.py, formula checked against polynomial lcm). If both bounds are < 2X, label X is removed;
patterns recomputed; repeat to a fixpoint.
* elim_all_2_2000.txt, elim_all_2001_10000.txt: every n <= 10000 with surviving patterns (84 + 861 values)
  is fully eliminated. elim_all_10001_30000.txt: 3106 values of n with patterns; all eliminated except
  n = 27720, where the fixpoint keeps 81 labels (6 .. 4620) and 233400 patterns.
* Refined span bound [by hand; numerical check test_spanbound.py -> test_spanbound.txt]: the radical R of
  B_ij is F_X-closed and contains u_i (L5), so u_i F_X lies in R; the nonzero-row vectors u_k lie in
  W = u_i S, S = span(F_E : E in E1), and their images span K/R. Hence rank B_ij <= dim S - dim(S n F_X)
  = deg lcm(x^E - 1) - deg lcm(x^gcd(E,X) - 1) (cyclic module K = F2[x]/(x^n - 1) by the normal basis
  theorem; kernels of divisors of x^n - 1 add by lcm and meet by gcd). Same with u_j and E2. Also rank is a
  multiple of 2X. Check: one imposed pair, random solutions, unions-of-subfield-lines bases, n = 8, 9, 10,
  12, 15, 16: 240 nonzero B_ij, 0 violations, bound attained in 151, strictly below the elim.py span bound
  in 186.
* elim3.py (elim.py + refined bound) on 27720 (elim3_27720.txt): removes 9240, 6930, 5544, 3960, 4620,
  2520, 3080, then a fixpoint with 78 labels and 190656 patterns. Tightest survivor 3465 (bound 7236 against
  6930); small labels are far from their need (label 6 needs rank 12, label 10: bound 940 vs 20), so rank
  counting alone cannot finish 27720.
* elim2.py on 27720 (elim2_27720_{deg,omega,rev}.txt) was stopped by hand: max-label branching can only
  narrow, never empty, a nonempty fixpoint (the maximum of the fixpoint survives its own restricted run).
  Example elim_210.txt: pattern {6, 10, 14, 15, 21, 35}; labels 35, 21, 15, 14, 10 fail the count
  (e.g. 35: bound 8 < 70), then no pattern remains. elim_900.txt similar.
* Without L5 (files *_noadj_*): the same count left n = 840, 1260, 1680, 1980 open up to 2000, and the
  max-label refinement elim2.py (the child card's choice of the largest degree) left candidates 210, 140,
  105 at 840 (elim2_noadj_840_deg.txt). L5 removes these.

### S4 Lean [Lean]
* lean/BalancedForms.lean: L1, L5, L2 and the square-root lemma, as above.
* lean/FourForm2pq.lean (self-contained; Mathlib only; no sorry, no native_decide; 537 lines). Main
  statements:
  - `SP334.fourform_vanish_2pq`: K a finite field, `[Algebra (ZMod 2) K]`, `finrank (ZMod 2) K = 2*p*q`,
    p, q prime, p != 2, q != 2, p != q; u : `Module.Basis ι (ZMod 2) K`;
    T : `K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2` with `T ![u i, u j, c*x, y] = T ![u i, u j, x, c*y]` for i != j,
    c in `IntermediateField.adjoin (ZMod 2) {u i / u j}`, all x, y. Conclusion: T = 0.
  - `SP334.fourform_vanish_of_width`: same with the 2pq hypothesis replaced by "among any six divisors
    of finrank K one divides another", i.e. no 6-element divisor antichain: every n <= 2000 except the
    111 values in antichain_2000.txt (smallest 210), in particular every n < 210.
  - `SP334.le_of_finrank_dvd` (finrank A | finrank B => A <= B for intermediate fields, via
    x^(2^f) = x and a root count), `SP334.width_two_mul` (six divisors of 2pq contain a dividing pair:
    chains {1,2,2p,2pq}, {p,pq}, {q,2q}, pigeonhole, the chain lemma by `decide` on 3 bits).
  - Glue: basis extensionality for alternating maps, 30 ordered edge pairs dispatched to L1 / L5.
* Check twin lean/FourForm2pq_check.lean, output lean/FourForm2pq_check.out: all 8 printed theorems depend
  on [propext, Classical.choice, Quot.sound]. sha256 6916e43079b37e8dda2aecd7ce190a7442ed8eab39822fc69a900759801cbdda
  FourForm2pq.lean, 05529c2e5517ff14dd376741719f411a24ffa6258eeffd61eb097beb8eefaf32 FourForm2pq_check.lean.
* Build inputs: FourForm2pq.lean = BalancedForms.lean + SubfieldWidth.lean (without its import line) +
  glue_head.part + glue_main.part; glue_main.part is printed by `python3 -I lean/gen_main.py`.
  Compiled with `lake env lean` from pequalnp-proofs/lean (via fate).

## Part B (d27e8d788736) [exact computation, partners.py, partners_4_8.txt, partners_10_12.txt]
Every ordered pair (a, b) of weight-n/2 elements, rank(P_a + P_b) over F2; rank-one pairs split by common
image / common kernel (an assertion fires on a rank-one pair with neither; it never fired).
| n | basis | rank-one pairs (image, kernel) | max per centre | avg per centre |
|---|---|---|---|---|
| 4 | polynomial | 6 (6, 0) | 2 | 1.0 |
| 4 | type-I normal | 12 (12, 0) | 2 | 2.0 |
| 6 | polynomial | 20 (20, 0) | 3 | 1.0 |
| 8 | polynomial | 74 (74, 0) | 3 | 1.06 |
| 10 | polynomial | 206 (206, 0) | 4 | 0.82 |
| 10 | type-I normal | 1260 (1260, 0) | 5 | 5.0 |
| 12 | polynomial | 770 (770, 0) | 5 | 0.83 |
| 12 | type-I normal | 5544 (5544, 0) | 6 | 6.0 |
| 4..12 | 333 partial fraction | 2, 2, 0, 0, 0 | <= 1 | |
| 4..12 | random (3 each) | 0 in 14 of 15; one n = 4 basis: 4 (2 image, 2 kernel) | | |
* n = 4 exhaustive over all 840 unordered bases (partners_search4.txt): max total 12, max per centre 2.
  n = 6 hill-climb from random bases (partners_search6.txt) is weak (best 8 < 20 of the polynomial basis)
  [search, lower bound only].
* Type-I normal basis [by hand]: basis beta^1..beta^n, beta of order n+1, 1 = sum of the basis. For a = 1_S
  and each of the n/2 shifts k in 1..n with n+1-k not in S, b = beta^k a = 1_{S+k} has weight n/2 and the
  same image (U_T = beta^k U_S); beta^k U_{S^c} and U_{T^c} share the n/2 - 1 vectors e_{s+k} other than
  beta^k e_{n+1-k} = all-ones, so the kernels meet in dimension n/2 - 1 and differ: rank one.
  Data: exactly n/2 per centre. Total (n/2) C(n, n/2) ~ sqrt(n/(2 pi)) 2^n: consistent with n^C 2^n only
  for C >= 1/2. H12838's power-basis family has C(n-2, n/2-1) pairs (2, 6, 20, 70, 252 here), included in
  the polynomial-basis counts by H12838's argument.
* S6 (s6_patterns.py, s6_n6.txt, s6_n8.txt): in the 333 basis, common-image pairs regardless of rank are
  16 (n = 6) and 24 (n = 8), rank-one pairs 2 and 0. Random flag-preserving changes of the basis (keep all
  spans span(J_b) of Theorem A, hence all its patterns): best 4 (n = 6, 200 tries) and 0 (n = 8, 150 tries).
  Confirms the planner's remark: a pattern J(d) gives a common image only if d = 1_T/1_S, and rank one
  also needs the kernels to share a hyperplane.

## Open points
1. A proof of T = 0 for all n: the computation covers n <= 30000 except 27720 (open; T = 0 is not known
   there). 27720 shows that rank counting, even with the refined bound, does not settle every n: small
   labels need a different argument. The Lean width form covers every n without six pairwise
   non-dividing divisors (all n < 210).
2. The rest of the cubic-independence route (TheLarkInn's proposals) is not checked here; only the
   four-form step is settled.
3. Part B: maxima over all bases only at n = 4; whether type-I normal bases are extremal is open.

## Files
PLAN.md, PROGRESS.md, DONE.md; code patterns.py, elim.py, elim_all.py, elim2.py, subfield_span.py, gf2n.py,
solver.py, test_solver.py, test_flow.py, run_bases.py, partners.py, partners_search.py, s6_patterns.py,
check_ultrametric.py; outputs patterns_adj_a2_2_2000.txt, patterns_adj_noa2_2_2000.txt,
patterns_a2_2_1000.txt, patterns_noa2_2_400.txt, elim_all_2_2000.txt, elim_all_2001_10000.txt,
elim_all_10001_30000.txt, elim3.py, elim3_27720.txt, test_spanbound.py, test_spanbound.txt, elim2_27720_deg.txt, elim2_27720_omega.txt, elim2_27720_rev.txt, elim_210.txt, elim_900.txt, elim_noadj_all_2_1000.txt,
elim_noadj_all_1001_2000.txt, elim_noadj_60.txt, elim_noadj_840.txt, elim2_noadj_840_deg.txt,
test_solver.txt, rb_30reps3.txt, rb_42reps2.txt, rb_60lemmareps1.txt, rb_105lemmareps1.txt,
partners_4_8.txt, partners_10_12.txt, partners_search4.txt, partners_search6.txt, s6_n6.txt, s6_n8.txt;
lean/BalancedForms.lean, lean/BalancedForms_check.lean, lean/BalancedForms_check.out,
lean/FourForm2pq.lean, lean/FourForm2pq_check.lean, lean/FourForm2pq_check.out, lean/SubfieldWidth.lean,
lean/glue_head.part, lean/glue_main.part, lean/gen_main.py; antichain.py, antichain_2000.txt;
texts/b9ccbf08171e.txt, texts/ac881ebde24f.txt, texts/d27e8d788736.txt.

Note (archive): Lean files carry watermarks and were recompiled after marking (exit 0, axioms unchanged); sha256 values above are for the unmarked files. SubfieldWidth.lean and the *.part files are build inputs of FourForm2pq.lean.
