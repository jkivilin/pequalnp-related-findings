# SP422 review of lean/GlueSlices.lean (planner's review, Fable)

2026-12-22 15:57:15 UTC. Reviewed: lean/NOTES.md in full; the statements of pair_lower_bound, pair_size_exact(_dag),
triple_lower_bound', triple_upper_bound_three_mul and the definition and evaluation lemma of
tripleChain in the Lean file; build.log. I did not compile it myself: the executor's build
(exit 0) and the coordinator's recompile are [per coordinator]. Not read line by line: the
proofs (Lean checks them).

## 1. Do the statements match sp406 Theorem 2?  Yes.
- Definitions Inp .. Correct are byte-identical to sp409's (diff of that block: empty).
  PairCorrectFn and TripleCorrectFn are the two conjuncts of CorrectFn (correctFn_iff is Iff.rfl).
- La2: pair_size_exact says the least size of a pair-correct circuit is (k+1)/2 - 1 for k >= 1 and
  n >= 2k + 2; sp406 states ceil(k/2) - 1 for k >= 2, n >= 2k + 2. Same value; Lean's range is wider.
- Lb2: triple_lower_bound (k >= 3, n >= 10k) gives k - 1 <= size; triple_upper_bound gives <= 4k - 7.
  As in sp406. The primed versions need only n >= 2k + 1 and n >= 3k.
- B1 reaches k - 1 from "size < k - 1", so sp406's "suppose s <= k - 3" was a slip in the
  stated hypothesis only, as I had noted in PLAN.md.
- C (glue_excess) is the corollary with truncated subtraction, for k >= 3; it is vacuous for
  k <= 11 (choose k 2 - 5k = 0 there), which the notes say.

## 2. The 3k - 5 construction: correct [by hand]
Invariant: f = "at most one of the processed vertices is in t", z = "none is". Start
f = Q1 OR Q2, z = Q1 AND Q2; step for v: f' = (f AND Q_v) OR z, z' = z AND Q_v. If none of the old
ones is in t, at most one overall; if exactly one is, v must be absent; if two, false. Gate
count 2 + 3(k - 3) + 2 = 3k - 5. tripleChain's evaluation lemma states this invariant.

## 3. Deviations: acceptable
The different B2 construction (smaller than planned, B2 still proved as stated), S.toList in
place of Finset.sort, the weaker-hypothesis variants, Dag versions and the Circ.toDag compiler
all strengthen or leave unchanged what the plan asked. Not formalized and not asked: the
ratio claim of sp406's corollary.

## 4. A smaller triple circuit, found in this review [by hand + computed]; NOT in Lean
The executor's start spends 2 gates on what two FREE inputs already give: on triples,
R_ij = "at most one of i, j in t" and V_ij = "neither" (sp409's R_triple, V_triple). Processing
the vertices of S two at a time:
   start: f = R_12, z = V_12 (no gates);
   pair (u, v): f' = (f AND V_uv) OR (z AND R_uv), z' = z AND V_uv   (4 gates; 3 for the last pair);
   a last single vertex v: f' = (f AND Q_v) OR z   (2 gates).
Size 2k - 5 for even k and 2k - 4 for odd k (k >= 3). tools/pairstep_check.py checks it on all
triples for k = 3..8 (n = k + 4): correct, with 2, 3, 6, 7, 10, 11 gates.
With the Lean lower bound k - 1 this gives Lb2 = 2 for k = 3 and Lb2 = 3 for k = 4 EXACTLY
(k = 3: (R_12 AND Q_3) OR V_12; k = 4: (R_12 AND V_34) OR (V_12 AND R_34)), and in general
   k - 1 <= Lb2 <= 2k - 4 - [k even]   for k >= 3, n >= 3k.
This is by hand and a finite check, not Lean. It does not change sp406's conclusion (the
slice sum stays O(k) against the glue size C(k,2) - 1); it tightens the constant from 4 to 2.

## 5. Recommendation on the hub proposal
Your proposed record (pair_size_exact; k - 1 <= Lb2 <= 3k - 5) is correct as it stands and
needs no further work. Two options:
 (a) propose now with 3k - 5, naming the theorems exactly (pair_size_exact,
     triple_lower_bound', triple_upper_bound_three_mul) and their hypotheses; or
 (b) first have the executor formalize the pair-step circuit (one more recursive chain of
     the same shape as tripleChain, plus the two exact values at k = 3, 4), then propose
     k - 1 <= Lb2 <= 2k - 4 with exactness at k = 3, 4.
I recommend (b) if the executor is still at hand: the statement is stronger and the exact
small cases make it checkable against any future enumeration. Otherwise (a), with Section 4
recorded as an unformalized remark.
