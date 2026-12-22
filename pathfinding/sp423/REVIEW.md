# SP423 review of lean/SelfReduction.lean (planner's review, Fable)

2026-12-22 16:16:30 UTC. Read: lean/NOTES.md in full; in the Lean file the definitions of Plan, arity, depth, cost,
eval / evalList, alpha, firstIdx, layerReal, blockPlan, and the statements of eval_eq_prod,
selfReduction, depthBudget. Not read line by line: the proofs (Lean checks them). I did not
compile it; the build results are the executor's and the coordinator's [per coordinator].

## 1. Statements against PLAN.md: they match, and are stronger in three places
- T1 = Plan.eval_eq_prod: for a device with dev L = L.prod for all L, every plan evaluates a
  list of the right length to its product. As planned.
- T2(a), (b) = alpha_closed, alpha_layer: as planned (index shifted: alpha 0 is a filler).
  T2(c): the first index D with alpha D >= 1 is proved EQUAL to
  ceil(ln((1+eps)/eps) / ln(k/(k-1))) + 1 (firstIdx_eq), where the plan asked for an inequality;
  it reproduces my four computed small cases (D = 2, 5, 10, 8).
- T3 = selfReduction: one statement giving, for every n, a plan of arity n, depth <= D - 1, cost
  <= C n^(1+eps), AND correctness for every monoid and device. Stronger than planned in that the
  constant is explicit (C = (D - 1) 2^(k+1), blockPlan_spec) and the plan blockPlan k eps n does not
  depend on the cost function c. Real exponents with ceilings; the fallback was not needed.
- T4 = depthBudget: for a budget of t device layers, cost exponent 1 + 1/(exp(t/k) - 1).
  Check by hand: eps = 1/(exp(t/k) - 1) gives (1+eps)/eps = exp(t/k), so k ln((1+eps)/eps) = t and the
  depth bound D - 1 <= t follows from firstIdx_sub_one_le. For t = 1 the exponent is at least k
  (k = 2: 2.54), where a single device already suffices: the statement is true but says
  nothing there; it has content from t = 2 on.

## 2. Is the model faithful?  Yes, for what it claims; three things to say in the public notes
- cost: a leaf of arity m costs c m and a node costs c (number of children) plus its
  children. This is the wire count of the composed circuit when c is the wire count of the
  given family, because blocks are disjoint and each device reads only its own block. That
  sentence is an informal bridge: there is no circuit model in the file, as its notes say.
- depth counts DEVICE layers (leaf = 1). The circuit depth is d_0 times that, d_0 the depth
  of the given family. The file does not mention d_0; say so next to depthBudget.
- eval takes the device as a black box on lists of any length, and correctness assumes the
  device is correct at EVERY length. That matches Chen-Tell's hypothesis (a family for all
  input lengths) but not a hypothesis "infinitely many lengths".
- node [] has depth 1 and cost c 0; harmless, the constructed plans have no empty node for
  n >= 1 (stated in the notes; I did not check the proof).
- hc requires c m <= m^k only for m >= 1, and k >= 2 as in Chen-Tell.

## 3. Deviations: acceptable
All seven listed deviations either strengthen the result or are bookkeeping (index filler,
greedy left-filled blocks with width ceil(n^(beta(i+1) - beta i)), compile label and memory cap).
The ceiling bookkeeping differs from Chen-Tell's wording, which the plan allowed.

## 4. What the public entry should and should not say
Say: a formalization of the counting and associativity core of a KNOWN theorem (Koucky 2009;
Allender-Koucky; Chen-Tell Theorem 19), in an abstract plan model. Not formalized: bit
encodings and rounding, the circuit class, the promise and its removal, Chen-Tell's
Corollary 20, and their displayed constant 2 e^2 exp(-d/(k d_0)). Do not describe it as "Chen-Tell's
Theorem 19 formalized": the exponent statement here is 1 + eps at D - 1 device layers with D
given exactly, and 1 + 1/(exp(t/k) - 1) at t layers; their displayed bound was not targeted
(my copy of their depth formula was unreliable, see PLAN.md).
Accepted for publication with those labels.
