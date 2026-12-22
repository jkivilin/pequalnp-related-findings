# SP411: coverage completion of the sp410 lookout

2026-12-22 05:04:02 UTC, Fable (AI model); reviewed (Opus 5.5; notes in DONE.md).
RESULT IN ONE LINE: nothing in the added listings meets, or partly meets, a reopen
condition. ECCC is still down, so the 2026 ECCC reports remain unchecked.

## What was checked, and when (times are file times, local, 2026-12-22)
- arXiv monthly listings July-December 2026 for cs.LO (1,412 entries), cs.DM (1,096),
  math.CO (7,927), cs.AI (33,152), cs.LG (31,058): fetched 06:58:37-07:02:41; 63,893
  distinct papers after merging cross-lists; 395 of them were already in sp410's cs.CC
  scan.
- Filter: titles only, by a keyword list for the reopen conditions (circuit lower
  bounds, threshold circuits, TC0 / AC0 / ACC0 / NC1, negations, monotone circuits,
  slices, Frege, pigeonhole, polynomial calculus, Nullstellensatz, MCSP,
  meta-complexity, magnification, locality, natural proofs, word problems,
  non-solvable, sign rank, parity gates, branching programs, sunflowers, superlinear,
  formula size, P vs NP). 31 hits not already seen; all 31 titles looked at; 4 abstracts
  read (07:03:20-07:03:27). A first, looser filter matched "Accuracy" and was discarded.
- ECCC: eccc.weizmann.ac.il/year/2026/ at 06:58:37 returned the same 33,170-byte
  maintenance page as in sp410. NOT checked.
Limits: a title filter misses papers whose titles do not use these words; abstracts of
the 63,893 papers were not searched. math.CO was filtered by the same keywords, not
read as a subject.
Read level: A = abstract only; T = title only.

## Table
| Item | Reopen condition | Status | Refereed | AI-assisted | Read |
|---|---|---|---|---|---|
| Zhou-Li, "ScaleShift: Base-Two Wire Lower Bounds for Threshold Circuits", arXiv 2612.00239 (cs.AI; v3, 14 Dec 2026) | parity cap (sp400) | no: a lower bound for PARITY, with base 2 in place of 2.414 against the upper bound 1.618; a parity bound cannot beat the parity cap. If correct it narrows the parity gap to [1.618, 2]. Also claims exponent 32/19 at depth two and a formula-vs-circuit separation for threshold circuits from depth five | no | not stated in the abstract | A |
| Bucic-He-Lee, "Proof of the Erdos-Szemeredi sunflower conjecture", arXiv 2610.26686 (math.CO) | none directly (sunflower lemmas feed monotone lower bounds; cf. sp408's seed bound) | no | no | not stated | A |
| Saraiva-Haeusler, arXiv 2607.20186 (cs.LO; LSFA 2026): dag-like natural-deduction proofs as Boolean circuits, in Lean | proof-complexity side items | no | workshop proceedings | not stated | A |
| Akbar Tabatabai, arXiv 2609.00422 (cs.LO): exponential gaps between intuitionistic linear Extended Frege systems | proof-complexity side items | no: substructural logics, not classical bounded-depth Frege | no | not stated | A |
| arXiv 2607.08303 (cs.LG): learning AC0 under graphical models | none | no | - | - | T |
| arXiv 2607.26241 (cs.LG): learning the word problem (geodesic lengths, cryptographic applications) | none (word problems of infinite groups, learning) | no | - | - | T |
| arXiv 2610.28928 (cs.LO), 2607.20724 and 2610.35739 (math.CO): Nullstellensatz certificates / Combinatorial Nullstellensatz | PC degree near n/2 | no: not degree lower bounds for CNFs, by title | - | - | T |
| arXiv 2609.06175, 2609.18995, 2609.33512, 2611.13495 (math.CO): sunflower-free families | none directly | no | - | - | T |
| arXiv 2610.04876, 2612.19857 (math.CO): "non-solvable" in a group-theoretic or graph sense | solvable vs non-solvable separator | no: not about circuits, by title | - | - | T |
| the remaining 16 hits ("superlinear", "word problem" benchmarks, "Boolean circuits" for LLM monitoring, "P versus NP" in a philosophical title, etc.) | none | no | - | - | T |
No item meets or partly meets a condition, so there is no first step to propose.

## State of coverage after sp410 + sp411
Checked: arXiv cs.CC (sp410) and cs.LO, cs.DM, math.CO, cs.AI, cs.LG (here), July-December
2026, by title keywords. Not checked: ECCC 2026 (site down on every attempt since
2026-12-21); arXiv before July 2026 beyond what earlier projects read; math.GR, math.LO,
quant-ph; conference lists.
Open watches (from sp410): the promised write-up of Andrades's (2 - o(1)) log n claim;
ECCC when it returns.
