# Several independently moving read heads (working note)

Written 2026-12-12 19:29. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = enumerated or simulated here (`heads.py`, under
fate); **memory** = from memory; "mine" marks my own remarks. Conditional on
NEXP ⊆ P/poly through project 185's argument, which is reused and not re-derived. The
paper by Beame et al. on permuted streams was not fetched; the post uses only the
idea, and everything it needs is proved below. Their local Lean checks were not seen.

## Verdicts

| item | verdict |
|---|---|
| (1) bad groups: window count | **correct** (proved; exact in simulations) |
| (1) the chain bound 2q − 1 per window | **correct and tight** (proved; exact: the longest chain over all pairs of regions is 7, 15, 31 for q = 4, 8, 16 when one head runs backwards) |
| (1) reversing a rank for a backward head; the secondary order | **legitimate**; the secondary order plays no role in the bound |
| (2) the clean-group splice and the encoding count | **correct** (proved) |
| (3) reuse of 185 | **correct** (proved): each written bit is again a mux by one z_j; fragment capacity O(t(M+1)) |
| (3) parameter order; is h²t³ the right dependence? | **yes for this argument**: q² ∝ h²t² words, times O(t) cuts. C′ is about 4B + O(1), fixed by the counting here (the hardware condition of 185 is weaker in the nonvacuous range) |
| (4) can t³ be reduced? | **not within this template** (mine, with one step from memory); see section 4 |
| answer to our two-head objection of 185 | **yes**: the permuted regions prevent the bit-by-bit comparison that broke the old template, for machines within the cap on monotone pieces |

## 1. Bad groups

- **Intervals.** A monotone piece of a head visits each region during one time interval,
  so there are at most t(M+1) intervals over all heads.
- **Windows.** For two heads, a nonempty intersection of an interval of each is charged
  to the one starting later; the earlier one then contains that start, and intervals
  of one head are disjoint, so an interval is charged at most once. Windows for the
  pair ≤ sum of their interval counts; over all pairs ≤ (h − 1)·t·(M+1). ✓
- **Rank pairs.** For j ≠ j′ the pair (u + j·v, u + j′·v) determines (u, v). ✓ (Script T1: q = 4, 8, 16, all pairs.)
- **Chain.** In a window with regions j ≠ j′ each head's primary rank is monotone in time,
  because the regions are sorted by the primary key first. After replacing a rank by
  q − 1 − rank for a head that moves backwards, both ranks are nondecreasing; distinct
  met groups have distinct pairs; so the rank sum strictly increases: at most 2q − 1
  groups. ✓ The secondary key only orders words inside a primary block and is not
  used.
- Script T2: the longest possible chain is the longest increasing (both heads forward)
  or decreasing (one reversed) subsequence of the permutation between two regions'
  orders. Over all ordered pairs of regions: forward 5, 12, 27 and reversed 7, 15, 31
  for q = 4, 8, 16. So 2q − 1 is attained.
- **Total.** Bad groups ≤ (h − 1)·t·(M+1)·(2q − 1) < q² as soon as q > 2(h − 1)·t·(M+1); the post's q ≥ 8ht(M+1) has room. ✓
- Script T3 (random trajectories with jumps and direction changes; q = 4, 8; 2 to 4
  heads; 3 to 8 regions; 40 runs of 400 steps): intervals ≤ pieces × regions; windows
  ≤ (h − 1) × intervals in every run; in every window the oriented rank sum strictly
  increases and at most 2q − 1 groups are met (observed ≤ 3); bad groups ≤ windows·(2q − 1).
  These toy sizes do not satisfy q ≥ 8ht(M+1); a clean group still existed in 39 of 40
  runs.

## 2. The clean-group splice

- For a clean group g, cut whenever a head enters or leaves a word of g, and at piece
  changes. A piece meets g's word in a region during one time interval, so there are
  at most 2·t·(M+1) + t cuts. Inside a segment the set of heads in g's words is constant,
  and by cleanness they are all in one region. ✓ (Script T4: at most one region at
  every time step; cut counts within the bound.)
- **Encoding.** Map a diagonal input to (its chosen g, all other words, the records at
  the cuts with segment labels). If (q² − 1)·N + O(log q + t(M+1)(s + n²)) < q²·N the map is not injective:
  two diagonals agree on g, on every other word and on the records, and differ only
  in word g. The choice of g may depend on the input in any way. ✓
- With N = L/(1000(M+1)·q²·log L) and q ≤ 16ht(M+1) the condition reads
  h²t³(s + n²) ≤ L/(c·(M+1)⁴·log L), so C′ ≥ 4B + 1 for fixed a and large n. ✓

## 3. Reuse of 185

- The mixed input puts X_g in region 0 and X_g or Y_g in region j by z_j; all other words are
  common. The fixed wiring compares corresponding words (same group, different
  positions), so z_j is exactly the chosen bit and diagonals are blank. ✓
- In a segment the heads read g-words of at most one region j, plus positions that are
  identical in all inputs; take the segment from the run of the word that region
  holds (label 0 or region 0 means X). Records include all head positions. The
  induction of 185 goes through, and every written bit is a mux by one z_j. ✓
- Fragments ≤ 2 × cuts = O(t(M+1)). The pipeline costs O(t(M+1))·poly(M, n) gates. In the range
  where the bound is not vacuous t ≤ (L/n^(C′))^(1/3), so this is far below L and puts no extra
  condition on C′. The verifier takes h, t, q in binary; q ≤ 2^n there. ✓
- Order: verifier and EXP problems → e → B → C′ (about 4B, from (M+1)⁴) → a. No circularity. ✓

## 4. Can t³ be reduced? (mine)

- The cube is t² (from q² ∝ (ht(M+1))² words, which shrinks N) times t (cuts, each costing
  s + n² bits of record).
- The t² looks forced in this template. Whatever orders the regions use, two orders of
  G words share an increasing or a decreasing chain of length ≥ √G (**memory**:
  Erdős–Szekeres), so a machine can make about √G groups bad per window; with
  W ≈ ht(M+1) windows a clean group is guaranteed only if G ≳ W². The grid achieves 2√G − 1,
  so it is optimal up to the factor 2.
- A bad group cannot be tolerated by the splice: a segment that reads the same group
  in two regions depends on two words, and for unequal words no original run exists.
- The factor t from cuts also looks forced: each monotone piece can enter the chosen
  word once per region.
- So an improvement needs a different idea, for instance choosing the differing word
  so that only few pieces ever visit it (an averaging over groups that I could not
  make work against jumping heads), or a hard family that is not a set of permuted
  copies.

## Script

`heads.py`: T1 rank pairs; T2 exact chain lengths; T3 trajectories and windows; T4 clean
group and cuts. `lemma_core.py`: field arithmetic (from project 174).
