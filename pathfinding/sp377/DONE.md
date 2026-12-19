# SP377 done (labelled moonshot): arguments that fail with small fan-in oracle gates

Start 2026-12-19 17:23:09 UTC, end 2026-12-19 17:26:21 UTC (times from date). Planner and executor: Fable. Papers as text only.
Outcome: NO new proof and no new lower bound. The literal question has a known yes; the
project states exactly what is known, why it does not reach a frontier, and what is missing.

## Deliverables (all in NOTES.md)
1. Map (Section 3): 18 rows. Extend with oracle gates [cited, CHOPRS]: Razborov-Smolensky,
   sign rank / discrepancy / correlation, almost-formulas, shrinkage for Andreev, the
   N^(3-o(1)) MCSP formula bound, AC0 switching, pseudorandom restrictions, the near-quadratic
   MCSP formula bound; monotone approximation and monotone KW per Yao as reported there.
   [by hand]: counting, uniform diagonalization, Williams' method (low confidence), the 2026
   device (from 375). Not determined: general KW games, the parse-tree form of the device.
2. Not localizing (Section 4) [cited]: the TC0 wire bound for parity; CHOPRS Theorem 49 (a
   language in E, N^(3-eps) for GapAND-formulas, oracle formulas of size N^2 with fan-in
   N^o(1)), which sits above frontier D (MCSP[2^sqrt n], threshold N^2.01, conclusion NQP not
   in NC1: nothing about NP, nothing about P/poly). [computed/Lean, 346]: gate elimination's
   parity bound. In Theorem 49 the step that needs the absence of oracles is the hardness
   of the brute-force inner function.
3. Toys (Section 6): parity n - 1 against ceil((n-1)/(l-1)); a fixed hard function behind
   one oracle gate. I found no toy whose non-local step is other than a fan-in count or the
   hardness of the sub-function where the oracle gate would sit. No Lean (346 has the step).
4. One page (Section 7), with the quantitative requirement: an argument valid for oracle
   circuits must charge an oracle gate of fan-in l at least (s_mag - s_O)/q; at frontier D
   that is superpolynomial in l; gate elimination charges l - 1. In magnification proofs the
   oracle computes the hard class's problem on short inputs, so such a charge is the sought
   separation at that length [by hand].
Coordinator's two points: Section 4(b) (frontier D, why not NP, what the open question
needs) and Section 5 (loss-by-l is not localization in the paper's usage; a weakening can
suffice only if the per-gate charge reaches (s_mag - s_O)/q).

## Files
PLAN.md, PROGRESS.md, NOTES.md, DONE.md, texts/note.txt (1,918 bytes by wc -c, ASCII).

## Limits
- One paper read closely. Yao 1989, Allender-Koucky, Chen-Tell, Impagliazzo-Paturi-Saks,
  Tal, Hastad not read; their rows rest on CHOPRS's report or are marked [by hand]/[mem].
- The organizing remark restates the paper's own reasoning (T 466-470, 1857-1859). The
  "charge" inequality is mine and holds for additive measures with fan-in-only weights;
  formula measures are multiplicative (see NOTES 5(3)).
- "I found none" in item 3 is a statement about my search, not an impossibility claim.

## After the review (Opus high)
Fixed: the Theorem 49 charge (N^(1-eps/2) is a multiplicative, substitution charge; the
additive inequality would ask for about N^(3-eps) and applies only to additive measures);
remark (N) cited as the paper's own reasoning; Section 7 item 4 and Section 4(b) reworded
from "must" to "a natural route would need", with other routes not excluded; the counting
row counts oracle truth tables up to length l; s_O < s_mag strict; open question at
T 589-592; "an oracle gate counts as a gate" marked as my reading; MMW caveat dropped.
