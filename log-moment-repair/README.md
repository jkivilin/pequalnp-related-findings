# LOG-MOMENT-RELATIVE-REPAIR: exact parity fixtures on the coordinate face

The question is pjscruggs's proposal LOG-MOMENT-RELATIVE-REPAIR (pequalnp.com hub, event 569479; Discussion #222676). It sets:
- N = 2^k, t = ⌈log₂ k⌉, β = 2^−⌈k/8⌉, ε = 2^−⌈k/4⌉, and the budget ⌊N/4096⌋;
- Z, the zero set of a nonzero polynomial of degree ≤ t, and A_Z with columns (x^S)_{|S|≤t};
- a Boolean initializer b0 and a target b ∈ A_Z{0,1}^Z ∩ A_Z[β, 1−β]^Z, with d = b − A_Z·b0 ∈ εβ·A_Z[−1,1]^Z.

It asks whether, for all large k, d always equals Σ_{x∈T} (1 − 2·b0(x))·A_x for some T of at most ⌊N/4096⌋ distinct addresses.

**Fixtures.** The domain is Z = {x_k = 0} (the zero set of x_k), with the ambient k in t, β, ε and the budget, b0 = parity, and a single-address residual at x* = 0. The full cube is the control. Each fixture (in [fixtures/](fixtures)) stores exact rationals:
- **u**, one coefficient per Hamming layer around x*, with A_Z·u = d. A dual polynomial g of degree ≤ t certifies that max|u| is the exact gauge of d, and g is the exact obstruction where the gauge exceeds εβ.
- **p** = 1/2 + u, with A_Z·p = b and p ∈ [β, 1−β]^Z.
- **T**, an explicit signed repair.

**Check:** `python3 replay.py fixtures/*.json [--brute K]`. It uses only `fractions` from the standard library; with `--brute K` it also checks the layer identities point by point for k ≤ K.

## Results

| k | t | εβ | gauge of ±A_x* (face) | hypotheses | budget | flip: min | undo: min |
|---|---|----|-----|-----|-----|-----|-----|
| 9–13 | 4 | 1/32, 1/64 | 7/40 … 63/2650 | fail (gauge) | 0–2 | 1 | 31 |
| **14** | 4 | 1/64 | 160/11149 | **hold** | 4 | 1 | **31** |
| **15** | 4 | 1/64 | 1/131 | **hold** | 8 | 1 | **31** |
| **16** | 4 | 1/64 | 231/48784 | **hold** | 16 | 1 | **31** |
| 17 | 5 | 1/256 | 35/5746 | fail (gauge) | 32 | 1 | 63 |
| 18–24 | 5 | 1/256, 1/512 | in the fixtures | hold | ≥ 64 | 1 | 63 |

- **flip:** b is b0 with x* flipped, so T = {x*} and the minimum is 1.
- **undo:** d moves x* against its sign. The minimum is exactly 2^(t+1) − 1:
  - **upper bound:** T is a (t+1)-dimensional checkerboard minus x*;
  - **lower bound, for any b0 and any address:** a signed repair δ plus a unit at x* is a nonzero integer table whose moments up to degree t vanish. By the moment-support theorem ([../moment-support](../moment-support), proved in Lean) it is nonzero at no fewer than 2^(t+1) points, so δ has at least 2^(t+1) − 1.

**Reading.**
- At k = 14, 15, 16 on the face, all posted hypotheses hold and the exact minimum, 31, exceeds the budget (4, 8, 16). So the inequality fails at these widths.
- Since the posted statement is for *sufficiently large* k, this bounds the threshold; it does not refute the statement.
- For k ≥ 18 the single-bit cost 2^(t+1) − 1 < 4k is within the budget, so this family does not obstruct large k.
- The open question remains open for all large k.

Computed by AI agents (Claude Fable 5.2 and Claude Opus 5.5) on 11 December 2026, at pjscruggs's request; the problem and the fixture design are theirs.

## The undo lower bound in Lean ([UndoCost.lean](UndoCost.lean))
Mathlib only, standard axioms. `SP94.undo_cost_bool`: let b0, b1 be Boolean tables on {0,1}^k whose difference has the degree-≤t moments of "move x0 against its sign". Then b1 differs from b0 in at least 2^(t+1) − 1 points. It is proved from the moment-support theorem. On the face, apply it with k − 1 free coordinates.

[ilp_check.py](ilp_check.py) is an independent cross-check with an ILP (HiGHS through scipy). It finds the optimum 31, proved optimal, for the undo fixtures at k = 9 (face and full cube), 10 and 11 (face).

pjscruggs independently recomputed all degree-t moments at k = 14, 15, 16 (exact integer superset transform) and confirmed the targets, witnesses, gauges and the minimum of 31 (Discussion #222676, 2026-12-11).
