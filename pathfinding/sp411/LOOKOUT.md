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

## Addendum (2026-12-22 09:54:28 UTC): one paper my title filter missed
Pointed out by the user (through an AI search summary, itself unverified): Goeller-Manuel,
"A Circuit Complexity Trichotomy For Regular Languages", arXiv 2611.03615 (cs.CC, cs.FL).
It WAS in sp410's cs.CC title list, but the keyword filter there had no plain "circuit
complexity", so it was not flagged. Abstract read today (A):
| Item | Reopen condition | Status | Refereed | AI-assisted | Read |
|---|---|---|---|---|---|
| Goeller-Manuel, arXiv 2611.03615: the non-uniform unbounded-fan-in circuit size of every regular language is O(1), or between log n and log n log log n, or linear | solvable vs non-solvable word problems; threshold-circuit wires | no: it classifies GATE COUNT at unrestricted depth, where every regular language has O(n); the Chen-Tell frontier is about wires at constant depth for word problems, all of which fall in the linear class | no | not stated | A |
Consequence for coverage: the sp410 keyword list was too narrow. Titles containing
"circuit complexity" without another keyword in the sp410 cs.CC list were not looked at.
Koucky's "Circuit complexity of regular languages" (Theory Comput. Syst. 45, 2009): the
user found no free copy; it remains known to us through abstracts and summaries only.
Other sp410 cs.CC titles containing "circuit", "formula", "proof complexity" or "regular
language" that the sp410 filter skipped (34 in all; listed by the check of this addendum):
by title, four might bear on our notes and were NOT assessed: arXiv 2609.34029 "Optimal
Shallow Circuits for Majority", 2610.27127 "Short Point Lists for CNFs and Stronger
Constant-Depth Circuit Hardness", 2609.18484 "Rational Reductions and Regular Languages of
Constant Circuit Complexity", 2609.23228 "Many Proof Complexity Generators Inside One
Demi-Bits Generator". The rest are quantum, algebraic or unrelated by title.

## Addendum 2 (2026-12-22 09:56:14 UTC): the cs.CC titles the sp410 filter skipped
All 34 skipped titles re-read; six abstracts fetched 2026-12-22 11:55:37-11:55:48 local
(file times) and read (A). Nothing meets or partly meets a reopen condition.
| Item | Reopen condition | Status | Refereed | AI-assisted | Read |
|---|---|---|---|---|---|
| Li-Zhong, "Short Point Lists for CNFs and Stronger Constant-Depth Circuit Hardness", arXiv 2610.27127: depth-d AND/OR lower bound 2^(Omega((n log n)^(1/(d-1)))) for three explicit polynomial-time functions; a correlation bound improving the parity one | none of the reopen conditions. Bears on our hardness-profile chart (sp387, item "explicit-frontier": no explicit function above the parity curve): claimed above the parity curve by (log n)^(1/(d−1)) in the exponent; Chukhin 2026 (unrefereed) already claims (n log n/log log n)^(1/(d−1)) (sp417); the exponent 1/(d-1) itself is unchanged, so the conditions of sp385 (tau_D D unbounded; one fixed delta at every depth) are not affected | no (chart note) | no | one of the three functions is "OpenAI's polynomial evaluator"; AI use by the authors not stated | A |
| Lecomte-Ramakrishnan, "Optimal Shallow Circuits for Majority", arXiv 2609.34029: depth-d circuits of size 2^(O(n^(1/(d-1)))) for every symmetric function | none. An UPPER bound: Majority is not harder than parity for AC0 up to constants in the exponent; removes Majority as a candidate for exceeding the parity curve (sp387) | no (chart note) | no | yes: "a simple construction, found by GPT-6 Astra" | A |
| Goeller-Manuel, "Rational Reductions and Regular Languages of Constant Circuit Complexity", arXiv 2609.18484 | solvable vs non-solvable; wires | no: constant versus logarithmic gate count of regular languages; companion of arXiv 2611.03615 (Addendum 1) | no | not stated | A |
| Li-Ren-Zhong, "Many Proof Complexity Generators Inside One Demi-Bits Generator", arXiv 2609.23228 | proof-complexity side items; range avoidance (sp384) | no: turns demi-bits generators into proof complexity generators (Pajor's lemma) and gives hardness of Avoid in restricted settings; a conditional / structural result, not a lower-bound technique for our routes | no | not stated | A |
| Krajicek, "A proof complexity perspective on effectively zero-knowledge proofs", arXiv 2607.13540 | Krajicek's hypothesis | no: a different topic (zero-knowledge, proof complexity generators) | no (preliminary version) | not stated | A |
| Dawar-Dwivedi-Pago-Seppelt, arXiv 2611.23541: depth hierarchies for symmetric algebraic circuits | none (algebraic) | no | no (submitted) | not stated | A |
| the other 28 skipped titles (quantum circuits and proof systems, CNOT synthesis, tropical and noncommutative algebraic circuits, PCPs, formula minimization, and unrelated) | none | no, by title | - | - | T |
With this, every title in sp410's cs.CC list that contains "circuit", "formula", "proof
complexity" or "regular language" has been looked at. The limits stated above remain: a
title-level scan; ECCC unchecked.
For the coordinator: the two chart notes may deserve a line in the profile data of
sp387/sp389 (Li-Zhong as a claimed bound above the parity curve, after Chukhin 2026, see sp417; Lecomte-Ramakrishnan
as an upper bound for Majority), both unrefereed and abstract-only here.
