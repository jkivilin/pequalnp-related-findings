# A sharp round bound for one known target row (working note)

Written 2026-12-12 14:32. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = computed here (`rounds.py`, under fate;
thresholds in base-2 logarithms, simulation in integers); "mine" marks my own remarks;
**unsure** = not settled. No hardness hypothesis is used.

## Verdicts

| item | verdict |
|---|---|
| (a) the lower bound: with D rounds and R₀·(1 + Q/D)^D ≤ B the adversary wins | **correct** (proved; simulated on 300 small instances) |
| (b) the threshold D ≥ a/2 + (log₂ a)/4 − O(1) | **correct**; the (log₂ a)/4 term is right. Exactly: no scheme with D ≤ a/2 + (log₂ a)/4 − 4.25 (to within ±0.25 from rounding), a scheme at D ≤ a/2 + (log₂ a)/4 + 0.5 |
| (c) the matching scheme | **correct** (proved); gap 4 rounds for n = 8..512 |
| (d) what it means for the general problem | the round bound transfers to the general problem unchanged; it says nothing once rounds are unrestricted. Its finalization is the step I named as missing in 154, but only for a known row and at a cost that multiplies per round (section 4) |

## 1. (a) The lower bound

- **τ.** For a test and the current zeros Z, τ is the least number of cells meeting the
  positive support of every trace not yet hit by Z (∞ if such a trace has no positives,
  0 if there is none). Adding one zero lowers a finite τ by at most one: a hitting set for
  the new family together with that zero hits the old family. ✓
- **A batch.** With R the budget for everything later, kill every test with τ ≤ R by adding a
  minimum hitting set, recomputing in between: at most q kills, at most qR zeros. A killed
  test is false whatever else happens. Survivors have τ > R. So a batch needs R(1 + q) in
  all, and the starting budget is R₀·Π(1 + q_j). ✓
- **After the last batch.** For a test that survived batch j, the zeros added later are the
  later kills (in total R_j − R₀) and the decoder's cells (2^s(2^s + 1)), so its τ is still
  > R_j − (R_j − R₀) − 2^s(2^s + 1) = TL + QT > TL. ✓
- **L disjoint traces.** While fewer than L are chosen, their positives are < TL cells, not a
  hitting set, so a further trace avoiding Z and them exists. A trace without positives
  may be repeated. ✓
- **Compatibility.** For two different tests, the negatives of the first test's chosen trace
  (≤ T cells) meet at most T of the second test's L disjoint positive supports:
  probability ≤ T/L. Over fewer than Q² ordered pairs: < Q²T/L < 1 with L = Q²T + 1. ✓
- **Final row.** Zeros: Z, plus the chosen negatives (≤ QT, inside R₀). Ones elsewhere. Chosen
  positives avoid Z and all chosen negatives, so every yes is true; every no was killed;
  the same record is produced, round by round. The decoder's cells for that record and
  every advice are in Z, so it reads zeros and outputs a zero. Other rows are zero. The
  number of zeros is at most R₀·Π(1 + q_j) ≤ R₀(1 + Q/D)^D ≤ B. ✓
- **Adaptive batch sizes.** Reserving the maximum of R₀·Π(1 + q_j) over allocations of the
  remaining tests to the remaining rounds works, because that maximum is at least
  (1 + q) times the same maximum after a batch of size q. ✓
- **Simulation** (script B2). 300 random instances on a small row (2 or 3 rounds, 4 tests,
  T = 2; tests with exactly computable τ: single cells, disjoint pairs, positive-negative
  pairs, empty positive support, empty tests; later rounds depend on earlier answers).
  In every instance all reported answers are true on the final row, the decoder's cells
  are zero, and the zeros stay within the starting budget (at most 55% of it).

## 2. (b) The threshold

log₂ R₀ lies between 6a and 6a + 1 (the term T·Q²·T dominates) and log₂(1 + Q/D) = 2a − log₂ D up
to 2^(−a). So the condition is D(2a − log₂ D) ≤ a² − 4s − 6a − O(1). With D = a/2 + δ and
log₂ D = log₂ a − 1 + o(1): δ = (log₂ a)/4 − 1/4 − 3 − 2/n + o(1). So the term (log₂ a)/4 is right and
the constant is about −3.25 for the lower bound and about +0.75 for the scheme.
Script B1 (binary search on the exact conditions in logarithms):

| n | a | no scheme with D ≤ | scheme with D = | a/2 + (log₂ a)/4 |
|---|---|---|---|---|
| 8 | 512 | 254 | 258 | 258.25 |
| 16 | 4,096 | 2,047 | 2,051 | 2,051.00 |
| 64 | 262,144 | 131,073 | 131,077 | 131,076.50 |
| 512 | 134,217,728 | 67,108,867 | 67,108,871 | 67,108,870.75 |

The gap is 4 rounds in every case.

## 3. (c) The scheme

Among the first B + 1 columns of a dense row one is a one. Each round splits the current
set into ⌊Q/D⌋ + 1 parts and asks "is there a one in this part" for all but the last
(depth 1, ⌊Q/D⌋ questions, at most Q in total); it continues in a part answered yes, or
in the last one, which then must contain a one. After D rounds one column is left when
(1 + ⌊Q/D⌋)^D ≥ B + 1, and the record determines it. ✓ So general tests of depth T gain at most
4 rounds over single-cell tests in the one-row problem.

## 4. (d) Relation to 154 and 147 (mine)

- **Transfer.** "One row dense, all others zero" is a legal matrix of the general problem,
  and a trace touching a positive elsewhere is simply invalid. So every scheme for the
  general problem needs D ≥ a/2 + (log₂ a)/4 − O(1) rounds (proved). The scheme of section 3
  does not transfer, as the post says.
- **Unrestricted rounds.** With D = Q the budget R₀·2^Q is far above B, and rightly so: one
  known row is found with r − 4s + 1 adaptive single-cell questions. So this argument cannot
  give anything for the fully adaptive problem; there the only resource that is short
  is Q against the number M of rows whose status is unknown (154, section 3.3).
- **What the finalization supplies.** In 154 I listed as missing: answer yes to a wide test
  without planting a witness, and still keep the record predictable. This post does
  exactly that for a known row: wide tests (τ above the remaining budget) are answered
  yes, and at the end one witness per test is chosen among L disjoint ones so that
  witnesses do not collide with each other, with the kills or with the decoder. In the
  words of note 147, "live refused branches" are avoided by never refusing a branch that
  cannot be killed.
- **Why it does not yet combine with 154.** Two obstacles.
  1. The price: between "killable within R" and "survives all later zeros" the budget
     multiplies by (1 + q) per round, which is affordable only for about a/2 rounds.
  2. The row: τ is defined inside the row that will be dense. With many candidate rows a
     test can be wide in some and killable in others, and one common answer must be given.
     Planting decoys (the rule of 154) removes the dependence on the row only for tests
     that have a legal plant.
  So the open core of the general problem can be stated as: tests with no legal plant
  whose truth depends on which row is made dense, handled without a budget that
  multiplies per test. I have no argument for it.

## Script

`rounds.py`: B1 thresholds; B2 simulation of the adversary.
