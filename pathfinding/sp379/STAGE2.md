# SP379 stage 2 (lane C): frontier D as Lean statements. Compiles.

End 2026-12-20 10:42:32 UTC (PROGRESS.md has the start). Written by an AI model (Fable); not reviewed yet.
File: lean/FrontierD.lean, 182 lines, sha256 db817f272a000ca3... (after the review fix below;
the first version, 177 lines, 537a94f169e03981..., had a critical bug), namespace SP379.
[Lean] Compiled from pequalnp-proofs/lean with lake env lean under fate: exit 0, no sorry,
no native_decide; axiom prints (lean/FrontierD.out): propext, Classical.choice, Quot.sound
only. Nothing large is proved: the three literature results are Prop-valued definitions.

## Reused from the hub (imports PEqualNP.Defs.Base, .MetaComplexity, .DeMorganFormula)
DMFormula, eval, leaves, HasLeafSize; HasCircuitSize, tableFun; DecidableInPolyTime,
encodePair. The hub has no GapAND, no formulas with oracle gates, no NC1 and no NQP; those
are new here.

## New definitions
mcspFun n s (MCSP[s] as a function of the 2^n table bits); GapAndComputes, HasGapAndSize
N f m s (a nonempty list of at most m formulas with at most s leaves each; all accept on
YES, at most a tenth accept on NO); MCSPsqrtInGapAnd size (exists c and n0, for all n >= n0, top
fan-in at most c N); NC1 (polynomial leaf size at every n >= 1); NQP (verifier form of the hub's
NP with witness length 2^((log2 n + 1)^c)); OFormula (oracle gate on Fin k -> OFormula),
eval relative to an oracle, leaves, FanInLe.

## Statements (no proof)
- frontierD_lower: not MCSPsqrtInGapAnd (2^(199 n / 100)). [CHOPRS D4, T 238]
- frontierD_lower_eps: for all k >= 1, not MCSPsqrtInGapAnd (2^((2k-1) n / k)).
- frontierD_threshold: (not MCSPsqrtInGapAnd (2^((201 n + 99)/100))) -> not (NQP subset NC1).
  [CHOPRS D1, T 228-229]
- frontierD_oracle_upper: exists O, c; for all k >= 1 and all large n: a GapAND of at most
  c N oracle formulas, each with at most N^2 leaves and oracle fan-in l with l^k <= N,
  computes mcspFun. [CHOPRS Theorem 47 (D1_O), T 1777]

## Theorems (proved; they pin the definitions)
HasGapAndSize.mono; hasGapAndSize_of_hasLeafSize (a formula is a GapAND of one formula);
MCSPsqrtInGapAnd.mono; lower_of_threshold_hypothesis (the hypothesis of the threshold
statement implies frontierD_lower: the 378 edge mcsp-d-gapand-2.01 -> mcsp-d-gapand-1.99);
OFormula.ofDM with ofDM_eval, ofDM_leaves, ofDM_fanInLe (De Morgan formulas embed in
oracle formulas).
Suggested 378 node ids for the three statements: mcsp-d-gapand-1.99 (frontierD_lower),
mcsp-d-gapand-2.01 with its edge to nqp-not-nc1 (frontierD_threshold),
mcsp-d-oracle-upper (frontierD_oracle_upper).

## Where the formal text is MY reading of the informal one (for the reviewer)
1. "GapAND_O(N)-Formula[s]": s bounds each input formula of the top gate, not the total
   ("formulas of size s being inputs of the top gate", T 243-244). Size = leaves.
2. Class membership is "exists c and n0, for all n >= n0" (asymptotic); so "not in the
   class" is hardness at infinitely many n, weaker than an almost-everywhere bound.
3. Exponents are rounded: 1.99 down, 2.01 up, which makes the lower-bound statement and
   the threshold implication slightly weaker than the printed ones, not stronger.
4. frontierD_lower_eps is not printed as a theorem in CHOPRS in this form; it is the "for
   every eps" reading of "N^(2-eps) versus N^(2+eps)" (T 247) asked for by the coordinator.
5. D1_O: "leaves <= N^2" per oracle formula and fan-in "N^o(1)" as "for every k, l^k <= N
   for large n"; the paper prints O_(N^o(1))-Formula[N^2] without saying how the size of an
   oracle formula is counted. One oracle (a function on bit lists) serves all lengths.
6. MCSP uses the hub's HasCircuitSize (AND/OR/NOT, fan-in two, inputs free, the constant
   false of size 0); the papers' circuit model may differ by constant factors, which the
   thresholds N^1.99 / N^2.01 are not sensitive to as far as I can see [by hand].
7. NC1 is non-uniform and excludes n = 0 (no De Morgan formula has zero inputs).
8. NQP by quasi-polynomial witnesses with a polynomial-time verifier in the pair length;
   that this equals nondeterministic quasi-polynomial time is by hand (padding), not proved.
None of the three statements is proved, checked for consistency with each other, or
shown non-vacuous beyond the small theorems; frontierD_oracle_upper together with
frontierD_lower is consistent only because oracle gates are not De Morgan gates.

## Files
PLAN-stage2.md, STAGE2.md, lean/FrontierD.lean, lean/FrontierD.out.

## After the review (Opus high): one critical bug fixed
The first version defined membership as "exists c, for ALL n". At n = 0 the function
mcspFun 0 1 is constant true on its 1-bit table, De Morgan formulas here have no constant
leaves (a constant needs 2 leaves), and every size bound in the statements is 1 at n = 0.
So membership failed at n = 0 for every such size function: frontierD_lower and
frontierD_lower_eps were provable outright (vacuous), and frontierD_threshold was
equivalent to the open separation itself. The reviewer proved all three in Lean
(not_in_of_size_zero_le_one, frontierD_lower_trivial, frontierD_lower_eps_trivial,
frontierD_threshold_iff). I had not checked small n; my "pinning" theorems did not catch it.
Fix: MCSPsqrtInGapAnd is now "exists c n0, for all n >= n0"; .mono and
lower_of_threshold_hypothesis carry n0. Recompiled: exit 0, same axiom prints.
Rerun of the reviewer's lemmas against the fixed definitions
(lean/sanity_after_fix.lean = my fixed definitions + the reviewer's lemma block unchanged;
output lean/sanity_after_fix.out): exit 1; not_in_of_size_zero_le_one no longer compiles
(2 errors at its first lines), and the three statements that used it now print sorryAx
among their axioms, i.e. they are no longer proved. This shows that the reviewer's
trivialisation no longer applies; it does not prove that no other one exists.
Minor points taken into the docstrings: frontierD_oracle_upper lets the family depend on k
(weaker than the paper's single family, the right direction for an upper bound); an oracle
gate with k = 0 has no leaves and is the constant O []; NC1 "for n >= 1" equals "for large
n" because finitely many lengths are absorbed into the polynomial.
