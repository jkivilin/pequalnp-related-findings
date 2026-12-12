# From words to individual bits in the indexed selector (working note)

Written 2026-12-12 21:51. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here (`bits.py`, under fate);
**light** = read through, found consistent; "mine" marks my own remarks.
**Conditional** on NEXP ⊆ P/poly, through the stream model and splicing argument of
projects 185 and 189 B and Williams' Theorem 3.1, which are reused as checked
there and not re-derived. The result is a tradeoff under a predictability
hypothesis on first-region probes, as the post says.

## Verdicts

| item | verdict |
|---|---|
| (1) **the parameter order** | **no circularity** (proved): B, d, e, D → J, K, c₀ → F → C → a → n |
| (2) the matrix H: inner list, bias ≤ 2η, r = Nη³/16 | **correct** (proved; numbers exact); gate cost **light** |
| (3) simplifying the x schedules | **correct** (proved, given the switching proof of 201 A with general K and ε) |
| (4) disjoint controls, codimension O(log n) | **correct** (proved; constants recomputed) |
| (5) the y sampling | **correct** (proved) |
| (6) **the simultaneous programming** | **correct** (proved; exact on 3,000 abstract instances, all subsets) |
| (7) the ending | **light**: consistent |

## 1. Parameter order

Exponents of n, in the order they are fixed:
- B, d, e, D give J = Θ(n^(2B)), K = 4dJ³ = Θ(n^(6B)) and the local depth u = ⌈log₂ S⌉ = n^e·(1 + o(1)) (for fixed a and
  large n the output count contributes only O_a(log n)).
- The survival rate is Θ_D(u^(−(D−2)))·2^(−16)·ε/(K·O(u)) with ε = 1/(100J): W/N = n^(−c₀), c₀ = e(D − 1) + 8B + o(1). No F and no a
  enter: the switching parameter T = 8(Jr + u) affects depth and failure probability,
  not the rate. ✓
- F must exceed: c₀ + 2B (for W·η² ≫ J·r, since J·r = J·N·η³/16); 12000·d·B (for (K + 1)^(2000d)·η → 0); 2B (for J·η → 0 in the
  y sampling). All depend on B, d, e, D only. ✓
- C must exceed about 3F + 4B (for K·L/n^C = o(J·r)); depends on F and B only. ✓
- a enters through q alone (q ≈ L·η²/(16·b·J·polylog)): the thresholds are q·η ≥ 1, W/J² ≫ log K and r ≫ log n. ✓
- K is fixed before F, so the request "(K + 1)^(2000d)·η = o(1) with K depending on J" is not
  circular: J does not depend on F.
- Script G3: for (B, d, e, D) = (1, 1, 1, 2): c₀ = 9, F > 12,000, C > 36,007. The
  constants are enormous but finite (mine).

## 2. H

- Inner list: random multipliers fail for a fixed nonzero a with probability
  ≤ 2·exp(−m·η²/2) = 2·e^(−8b); the union over q values is far below 1 (script G2), and conditional
  expectations make it deterministic as in the earlier post. ✓
- A nonzero polynomial of degree < q·η vanishes on a fraction < η of the points and
  elsewhere the inner mean is ≤ η: bias ≤ 2η. ✓ r = b·⌊q·η⌋ and N·η³ = 16·b·q·η, so r = N·η³/16. ✓

## 3. Simplifying x

- The switching count of 201 A holds for any K and ε (per composition (16K/ε)^a·(16kp)^L). With
  r replaced by J·r: common tree O(J·r), failure against conditioning 2^(Jr + o(Jr)) is 2^(−Ω(Jr)). ✓
  The class costs 2^(−2L/n^C) = 2^(−o(Jr)).
- Nonlocal indices: ε·p·(live after the first mask) ≤ (1/(100J))·3J·W = .03W. ✓
- A segment has ≤ N/J² probes, so ≤ 2W/J² survivors. Bias 2η + η after masking needs
  W·η² ≫ r; removing O(J·r) queried positions changes it by O(J·r/W) = o(η) since W·η ≫ J·r. ✓

## 4. Disjoint controls

- The prediction is exact on the class and depends on the own bit only, and each
  bit value has probability ≥ .49: a listed segment touches the position with
  probability ≥ .49, so a segment is in ≤ (2W/J²)/.49 ≤ 5W/J² lists. Total length ≤ 20·d·J·W. ✓
- Lists longer than 2000d: ≤ .01·J·W; regions losing more than .2W: ≤ .05J + o(J). So ≥ .94J
  regions keep ≥ .8W − o(W). ✓
- Sequential exclusion: ≤ 2000·d·J earlier segments, each in ≤ 5W/J² lists: ≤ 10000·d·W/J = o(W). ✓
- Pigeonhole over ≤ (K + 1)^(2000d) lists: P_j on ≥ .7W/(K + 1)^(2000d) positions. **Pairwise disjoint: yes**, because
  every position whose list meets an earlier P_i was removed before P_j was chosen.
- Codimension: proportion β ≥ .7/(K + 1)^(2000d) − o(1) and β ≤ 2^(−c) + 3η; since η·(K + 1)^(2000d) → 0, 2^(−c) ≥ β/2,
  so c ≤ 2000·d·log₂(K + 1) + 2 = O(log n). ✓

## 5. y sampling

Per draw: dependence on earlier draws has mass ≤ 2^(−⌈log₂ J⌉−1) + 3η ≤ 1/J + 4η; being read by a segment
of P (≤ 2000·d·J segments, ≤ 2W/J² each) has mass ≤ (4000d + o(1))/J. Over at most J·r draws the
retained fraction is ≥ (1 − O_d(1/J))^(Jr) = 2^(−O_d(r)), using J·η → 0. Proved member by member and then
averaged, as in 203. ✓

## 6. Simultaneous programming

- Lift: per processed pair the x span (codimension O(log n)) meets the y span
  (codimension ⌈log₂ J⌉) in dimension ≥ r − O(log n); in all ≥ .94·J·r − o(J·r). Record O(K(s + n²)) = o(J·r). Some
  coset and record keep 2^(.94Jr − o(Jr)) > 2^(J + .87Jr) inputs, so two differ on more than .87J pair
  syndromes, all on processed pairs. ✓
- **Hybrid for a subset T of the differing pairs.** Input: x of the second input on
  T, x of the first elsewhere, y of the first everywhere. Path: the second run
  on the segments of P_j for j ∈ T, the first run on all other segments. Cut states
  agree at every cut (recorded).
  - A segment of P_j, j ∈ T (second run): it reads changed x positions of pair j′
    only if the segment is in P_j′; the lists are disjoint, so only j′ = j, where the
    input has the second x. It reads no changed y position (the y condition on
    the second run). ✓
  - Any other segment (first run): it reads changed x positions of pair j only
    inside P_j. For j ∈ T those segments belong to the second run, so it reads none
    of them here; for j ∉ T the input has the first x. The y is its own. ✓
  So every one of the 2^(number of differing pairs) choices is consistent at once. The
  interaction the brief asks about (the second run reading region j′ while it is
  used on P_j) is exactly what disjointness excludes. No condition on the first
  run's y reads is used.
- Pair j ∈ T has syndromes H·x²_j ≠ H·y¹_j, the others are equal: raw c is arbitrary on more than
  .87J ≥ .8J pairs, whose columns of G span, so a linear right inverse exists. ✓
- Script G1 (abstract runs with random read sets under the three hypotheses,
  2 to 5 pairs, every subset T): consistent in 3,000 of 3,000 instances. Controls:
  with overlapping lists it fails in 746 of 3,000; without the y condition in
  1,604 of 3,000.

## 7. Ending (light)

The verifier checks runs, lists, supports, read conditions, record and distance;
the predictor is used only in the existence argument. K = n^(6B+o(1)) is fixed before a.
Consistent with the earlier posts; Theorem 3.1 was not re-read.

## Script

`bits.py`: G1 simultaneous programming; G2 inner list; G3 exponent order; G4
constants.

## Correction (Opus verification, 2026-12-12)
Using J·r = J·N·η³/16 with J·N ≈ L/(log L)^8 and K = n^(6B), the condition K·L/n^C = o(J·r) reads n^(6B−C) = o(n^(−3F)/polylog), i.e. C > 3F + 6B (not 3F + 4B as above; G3 prints the latter). This doesn't affect the order: C is still chosen after F and B, and stays finite.
