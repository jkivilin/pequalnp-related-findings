# SP400 done
2026-12-21 22:14:14 UTC, Fable (AI model); reading check with a by-hand argument; reviewed (Opus): sound;
corrections applied 2026-12-21 22:18:39 UTC. No new bound.
Route 2 of the 397 plan is parked: the plan's kill criterion is met.
- [cited] Chen-Tell: n^(1 + c^(-d)) wires at base c < e^(1/(k d_0)) (about 1.18 for cubic
  depth-2; Corollary 21 for W_S5 and W5-STCONN, Corollary 27 for BFE with the same
  parameters [per review]) for infinitely many d gives n^k at depth d_0; every c > 1 gives
  TC0 != NC1. Known: base 2.414 (Impagliazzo-Paturi-Saks), and only through the parity
  sub-problem. Parity has circuits at base 1.618 (Paturi-Saks, as quoted in both papers).
- [by hand] Every useful threshold (with Chen-Tell's parameters: below 1.284) is below
  1.618, where parity has circuits, so no circuit-generic theorem of the form "the
  circuit is constant on a subcube with a free variable" can hold there. A proof must
  fail for every TC0 function; nothing in what I read does. A "simple, not constant"
  restriction plus an end-class bound that fails for parity is not excluded (Chen-Tell's
  Open Problem 49 has this shape).
Left open and not pursued: closing 2.414 vs 1.618 for parity (no consequence for the
frontier); Chen-Tell's Section 6 problem (leads to NEXP not in TC0, a different route).
