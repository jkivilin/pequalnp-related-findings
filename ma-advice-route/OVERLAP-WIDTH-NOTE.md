# Overlap-width thresholds for shifted lists (working note)

Written 2026-12-12 10:07. Nothing was posted. Status words: **exact** = computed exactly by a script here
(`overlap.py`, `search6.py`, under fate); **proved** = short argument given here (paper, not
machine-checked); **paper** = relies on a cited result; **unsure** = not settled.

A list is a multiset of q = 2^n rows of w bits. For a nonzero shift a, overlap(a) is the number
of list positions (with repeats) whose row, shifted by a, lies in the support.

## Verdicts

| item | verdict |
|---|---|
| pair counts [8,12,6,6,6,6,6,6] and multi-target sources [3,5,1,1,1,1,1,1] | **exact**, as claimed |
| no three of the lines y = mx + m² concurrent | **proved** (and exact for the slope sets tried) |
| the construction's overlap ≥ 5·2^(n−t−3) | **exact** for t = 3, 4, 5, 6 with no spare bits: the minimum over all nonzero shifts is **exactly 5** (by label shift: 7, 8, 5, 5, 5, 5, 5, 5), for every slope choice tried. So 5 is tight for this construction |
| a detail of the construction | its list is **not a set**: lines with equal labels meet, giving 4 repeated rows |
| (b) can 5 become 6 at width 2n − 3? | **yes for n = 4 and n = 5 (exact: explicit sets found); 7 is impossible for every n ≥ 4 (proved); for a list without repeated rows 5 implies 6 (proved).** For n = 6 a local search did not find one (best: 3 pair-covers short); inconclusive. For general n: **unsure** |
| the s = n − 1 counting | **proved** as stated; the inequality checked for q = 8 … 4096 and all d; for n = 3 exhaustively over all 490,314 multisets (largest minimum overlap is 2) |
| the s = n case (missing difference; two axes) | proved; the two-axes list checked for n ≤ 6 |
| the width table | consistent with the above for s ≥ 4; for s ≤ 3 it rests on "804428", which I could not find |
| the Williams step | **paper**, correct in substance; the numbering needs care (section 4) |
| "OpenGoat 803680, 804428" | **not found.** `ogx show` accepts only hex task ids; neither number occurs in the work folders |

## 1. The construction (a)

Rows: (x, mx + m², label) for eight distinct slopes m in GF(2^t), labels 0,0,0,1,1,2,4,7; width
2t + 3 = 2n − 3 with n = t + 3, and with spare bits every count is multiplied by 2^(n−t−3).
- For a shift (d, z) and lines j ≠ k with label(k) = label(j) ⊕ z, the line L_j and the shifted
  line L_k − d have different slopes and meet in exactly one point: one source on L_j.
- Two targets k, k′ of the same source line give the same source point only if that point,
  shifted, is the common point of L_k and L_k′. Lines m₁, m₂ meet at (m₁ + m₂, m₁m₂), and a third
  line through it has m₃² + m₃(m₁ + m₂) + m₁m₂ = 0, i.e. m₃ ∈ {m₁, m₂}. So no three are concurrent,
  and a source line with at most 3 targets loses at most one point.
- Hence overlap ≥ [8−3, 12−5, 6−1, …] = [5, 7, 5, 5, 5, 5, 5, 5]. **Exact:** the true minima by
  label shift are [7, 8, 5, 5, 5, 5, 5, 5], for t = 3, 4, 5, 6 and every slope choice tried. So
  the claimed bound 5·2^(n−t−3) > q/2^s = 4·2^(n−t−3) holds and cannot be raised for this list.
- The three label-0 lines meet pairwise and so do the two label-1 lines: 4 rows occur twice.
  This is harmless for the claim (overlap counts positions with repeats) but matters for (b).

## 2. (b) From 5 to 6 at width 2n − 3

**7 is impossible** (proved). Let the list have q − d distinct rows. Summing over nonzero
shifts, Σ overlap = q(q − d − 1). A shift whose overlap is odd must connect a repeated row to
another support row, so there are at most d(q − d − 1) such shifts; every other shift has even
overlap. If all overlaps were ≥ 7, the even ones would be ≥ 8, so
q(q − d − 1) ≥ 8(q²/8 − 1) − d(q − d − 1), which simplifies to q + d² + d ≤ 8. False for q ≥ 16.
So at width 2n − 3 with n ≥ 4 every list has a nonzero shift of overlap ≤ 6.

**Without repeated rows, 5 gives 6** (proved): for a set, if x and x ⊕ a are both rows then
both are sources, so every overlap is even.

**So the question is whether some set has every nonzero vector as a difference of at least
three unordered pairs.** The counting leaves room: q(q−1)/2 pairs for q²/8 − 1 shifts, four per
shift on average.
- n = 4 (width 5, 16 rows): **exact**, a set with minimum overlap 6:
  {1, 2, 3, 4, 6, 7, 11, 12, 17, 18, 19, 20, 26, 27, 29, 31}.
- n = 5 (width 7, 32 rows): **exact**, found by local search and re-verified:
  {1, 7, 9, 13, 18, 23, 25, 27, 28, 30, 36, 38, 41, 44, 47, 48, 56, 59, 72, 88, 91, 96, 97, 100,
  101, 103, 104, 113, 114, 123, 124, 125}.
- n = 6 (width 9, 64 rows; the first case of the eight-line construction): **not found, inconclusive.** Local search, six runs in total (three of 100 s, three of 180 s, about 30 million moves each in the longer ones): the best state had 3 missing pair-covers out of 1,533 required; no set with minimum overlap 6 was found. This is a heuristic search and proves nothing either way.
- General n: **unsure.** I have no construction. The eight-line list cannot be it as it
  stands, because of its repeated rows.
So at width 2n − 3 the largest achievable minimum overlap is exactly 6 for n = 4, 5, and at
most 6 always.

## 3. (c) The cases s = n − 1 and s = n

- **s = n − 1, width 2n − 2** (proved). If every nonzero shift had overlap ≥ 3: a shift not
  touching a repeated row has even overlap, so it needs two unordered pairs of distinct
  support rows; the at most d(q − d) shifts touching a repeated row need one. Each pair serves
  one shift, so 2(q²/4 − 1) − d(q − d) ≤ C(q − d, 2). But C(q − d, 2) + d(q − d) =
  (q − d)(q + d − 1)/2 ≤ (q² − q)/2 < q²/2 − 2 for q > 4. Exact: the inequality for all q from 8
  to 4096 and all d; and for n = 3 every one of the 490,314 multisets has a shift of overlap
  ≤ 2. With section 1 at t = n − 3 (overlap ≥ 5 > 2 at width 2n − 3) the critical width is 2n − 2
  for n ≥ 6.
- **s = n, width 2n − 1** (proved). There are q²/2 − 1 nonzero shifts and at most q(q − 1)/2
  pairs, so some shift is not a difference: overlap 0 ≤ 1. At width 2n − 2 the two-axes list
  {(x, 0)} ∪ {(0, y)} has every nonzero vector as a difference, overlap ≥ 2 (exact, n ≤ 6). So
  the critical width is 2n − 1.
- **1 ≤ s ≤ n − 2:** averaging gives width n + s (the average overlap over nonzero shifts is
  below q²/2^w), and section 1 gives the matching lower bound for 4 ≤ s ≤ n − 2. For s ≤ 3 the
  post refers to 804428, which I have not seen, so I do not vouch for those three rows.

## 4. The Williams step (paper)

The claim: under NEXP ⊆ P/poly, some accepting output of the transducer has its bits
computable by a polynomial-size circuit, so "ρ is not a row" is a coNP-type predicate over the
row index with a small lookup circuit, and has polynomial-size circuits because NP ⊆ P/poly.
This is right. In Williams's 2010 paper ("Improving exhaustive search implies superpolynomial
lower bounds", the copy in project 110's folder) the statement that does this is **Lemma 3.1**
("If NEXP ⊆ P/poly then every language in NEXP has universal witness circuits of polynomial
size", from IKW); **Theorem 3.1** there is the Tourlakis / Fortnow et al. reduction with
polylogarithmic-time clause lookup, which is what makes transcripts locally checkable. So
"Theorem 3.1" in the post should probably read "Lemma 3.1 (with Theorem 3.1)". The witness
property gives **one** easy accepting output per tag, which is enough because avoidance needs
**all** accepting outputs to be non-images. The size exponent of the lookup depends on the
transducer, which is why one transducer for all header exponents is the right formulation.

## 5. Scripts

- `overlap.py`: part A, the construction for t = 3 … 6 (pair counts, concurrency, exact minimum
  overlap by label shift, repeated rows); part B, a set with minimum overlap 6 for n = 4;
  part C, the counting inequality and the exhaustive n = 3 check; part D, the two-axes list.
- `search6.py`: local search for sets with every shift at overlap ≥ 6 (n = 5 found; n = 6 see
  above); every reported set is re-verified from scratch.

## Files

`DONE.md`, `PROGRESS.md`, `overlap.py`, `search6.py`, `search6_n6.py` and its output, and
the given files.
