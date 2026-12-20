# SP379 stage 2 plan (lane C): Lean statements for frontier D, compile only

Written 2026-12-20 10:41:48 UTC by Fable.

## Definitions check (done)
pequalnp-proofs/lean/PEqualNP/Defs has: De Morgan formulas with leaf size (DeMorganFormula:
DMFormula, eval, leaves, HasLeafSize); circuits, HasCircuitSize, tableIndex, tableFun, the
language MCSP (MetaComplexity); P, NP by verifiers (Base); SIZE, P/poly
(CircuitLowerBounds); oracle Turing machines (Oracle). It has NOT: GapAND, formulas with
oracle gates, NC1, NQP, MCSP[s] as a Boolean function on 2^n bits. So the file reuses the
first group by import and adds only the second.

## New definitions (lean/FrontierD.lean, namespace SP379)
- mcspFun n s: the function on 2^n bits "the table has a circuit with at most s gates"
  (HasCircuitSize of tableFun; classical decide).
- GapAndComputes F f, HasGapAndSize N f m s: a nonempty list of at most m De Morgan formulas,
  each with at most s leaves; all accept where f = 1; at most a tenth accept where f = 0.
- MCSPsqrtInGapAnd size: exists c, for all n, HasGapAndSize (2^n) (mcspFun n (2^sqrt n))
  (c 2^n) (size n).
- NC1 (non-uniform): polynomial leaf size at every length n >= 1 (DMFormula on 0 inputs
  has no formulas, so n = 0 is excluded). NQP: verifiers as in the hub's NP with witness
  length at most 2^((log2 n + 1)^c).
- OFormula N: literals, and, or, and an oracle gate on k subformulas (Fin k -> OFormula N);
  eval relative to an oracle List Bool -> Bool; leaves; fan-in bound.

## Statements only (Prop-valued defs, no proof; literature results)
- frontierD_lower (D4 as printed): not MCSPsqrtInGapAnd (N^1.99).
- frontierD_lower_eps: for every k >= 1, not MCSPsqrtInGapAnd (N^(2 - 1/k)).
- frontierD_threshold (D1): not MCSPsqrtInGapAnd (N^2.01) implies not (NQP subset NC1).
- frontierD_oracle_upper (D1_O): some oracle O and constant c such that for every k and all
  large n there is a GapAND of at most c N oracle formulas with at most N^2 leaves and
  oracle fan-in l with l^k <= N computing mcspFun.
Each carries the citation line and a note on what is my reading of the informal text
(per-formula size; leaf count for oracle formulas; rounding of exponents).

## Theorems with proofs (small; they pin the definitions)
- monotonicity of HasGapAndSize in m and s; a formula is a GapAND of one formula;
- MCSPsqrtInGapAnd is monotone in the size function, hence
  threshold hypothesis => frontierD_lower (the 378 edge mcsp-d-gapand-2.01 -> 1.99);
- every De Morgan formula embeds into OFormula with the same value and leaf count.

## Rules
No sorry, no native_decide; axioms printed; compile from pequalnp-proofs/lean with
fate run --mem 10G --name sp379 -- nice lake env lean FILE. Nothing large is proved.
