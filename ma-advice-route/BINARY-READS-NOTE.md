# Binary reads with locally computed schedules (working note)

Written 2026-12-12 19:55. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = enumerated here; **simulated** = a Monte Carlo
run (all in `reads.py`, under fate); **read** = the hub event 866703, fetched into
`hub-event/`; **memory** = from memory; "mine" marks my own remarks. Unconditional: no
complexity assumption anywhere.

## Verdicts

| item | verdict |
|---|---|
| (1) the code: character means ≤ 1/256 | **correct** (proved; exact at q = 8, 16 with scaled degree): the mean is (number of roots of P_c)/q ≤ (d − 1)/q |
| (2) the restriction (samples, tree test, fixing outside values) | **correct** (proved). "Determined by the outside values alone" is **not circular** (exact check on 40 toy instances) |
| (3) the two-sided lists; all constants | **correct** (proved; constants recomputed; assignment simulated) |
| (4) the span step: codimension ≤ 6, dimension ≥ r − 12, colours | **correct** (proved; recomputed) |
| (5) the branching-program application | **correct** (proved; toy check). The splitting is consistent with the label conditions |
| the lemma as a whole | **correct as far as I can check**, asymptotically (t/r → ∞ with a large hidden constant) |
| (6) removing the local schedule condition | hard for a known reason (mine, from memory): without it the model contains semantic read-once nondeterministic programs over a binary alphabet, where no strong lower bounds are known |

## 1. The code

For a nonzero coefficient vector c the character on column (u, v) is (−1)^(Tr(v·P_c(u))). For u not a
root of P_c it averages to 0 over v; for a root it is 1. So the mean is (roots)/q ≤ (d − 1)/q < 1/256,
and it is nonnegative. ✓ (Script B1: every character for q = 8 and 16 with degree < 3.)

## 2. The restriction

- **Samples.** A character's mean on a uniform t-subset deviates from its full mean by
  more than ε with probability ≤ 2·e^(−2ε²t); a union over 2^r characters and two sides
  needs t/r → ∞. ✓ Label counts: ≤ N/128 overall, so ≤ t/126 on a sample with high
  probability. ✓
- **Tree test.** For a blank and a position, the two forced paths are fixed before the
  sample is drawn, so the chance that one of them queries another sampled bit is
  ≤ 2D·t/N = o(1). By Markov all but o(t) sampled positions pass, with high
  probability. ✓
- **Fixing.** The three properties hold for most of the class for some samples; then
  some assignment of the outside values keeps the good class members at density
  ≥ 2^(−h−1) in its blank fibre, since the class has density ≥ 2^(−h) among blanks. ✓
- **Not circular.** Whether position i passes is decided by running its tree with the
  own bit forced, on the outside values, until a leaf or a query to another sampled
  bit. Nothing in that run depends on the sampled bits. So the passing set and, for
  a passing position, its two possible label sets are the same for every member of
  the fibre. The test was first stated for one blank only to bound how many
  positions fail; since good members exist in the fibre, the common passing set has
  (1 − o(1))·t positions. ✓ (Script B2: 40 random instances, all 64 assignments of the
  sampled bits: one verdict and one pair of label sets per position.)
- Removed and trimmed positions are fixed by averaging again; passing positions never
  queried them. Character means move by o(1). ✓

## 3. The lists

- **No popular label.** If a label were in more than m/60 lists on one side, then under
  independent uniform free bits its number of occurrences would dominate
  Bin(m/60, 1/2), mean m/120, and "at most t/126" would have probability ≤ e^(−m/52,920). Good
  class members have probability ≥ 2^(−r−h−1) under uniform free bits (the blank
  constraint costs at most r bits). So this needs m above about 36,700·(r + h + 1): true
  for t/r → ∞, with that constant. ✓
- **Assignment.** Lists padded to four labels; each label to a side independently. A
  position is usable with probability 1/16. Two positions sharing j labels have
  covariance (2^j − 1)/256 ≤ 15j/1024 for j ≤ 4 (equality at 4). The overlaps over ordered pairs on
  a side sum to ≤ 4m·(m/60). Per-side variance ≤ 15m/256 + m²/1024; the two sides together
  0.001953·m² + O(m) < (3m/64)² = 0.002197·m² once m is above about 480. Chebyshev on
  each side and a union bound: some assignment has ≥ m/64 usable positions on both
  sides. ✓ Usable positions on the two sides have disjoint lists by construction.
- Script B4 (m = 6,000, lists skewed towards 64 popular labels at the cap m/60): both
  sides reach m/64 in 300 of 300 random assignments.

## 4. The span

- For a set of usable columns spanning codimension k, summing the 2^k annihilator
  characters over all m columns counts the columns inside the span: at least m/64.
  So 1/64 ≤ 2^(−k) + 1/256 + o(1), which holds exactly for k ≤ 6. ✓
- The two spans meet in dimension ≥ r − 12. Each vector of the intersection is the
  syndrome of a change on usable x positions and of one on usable y positions; the
  pairs form a space of blank-preserving changes on which the syndrome is injective.
- The fibre is a union of cosets of that space; one coset holds ≥ 2^(r−12−h−1) good class
  members; with h ≤ ⌊3r/4⌋ − 15 that is at least 4 times the number of colours. Two
  members of a coset with the same colour differ by a nonzero change, so Hx ≠ HX, and
  they differ only on usable positions. Both are class members, so their label sets
  are the tree outputs, contained in the lists. ✓

## 5. The application

- An accepting path that reads each of the 2N bits at most twice has ≤ 4N tests;
  cutting every N/128 gives ≤ 512 segments. A bit's labels are the segments reading
  it: at most two; a segment has N/128 tests, so each label occurs ≤ N/128 times. So
  the splitting meets the label conditions (512 ≤ 1024). ✓
- Colours: the ≤ 511 boundary nodes, which fit in ⌊r/4⌋ bits when the size is at most
  2^(r/2044). ✓
- Splice on (x, Y): segments that carry a label of a changed x position (in either
  schedule) follow the first path, the others the second. A first-path segment
  cannot read a changed y position, and a second-path segment cannot read a
  changed x position, by the disjointness; so every read sees what its own path
  saw, and the boundary nodes agree. The path accepts (x, Y), although Hx ≠ HY. ✓
  (Script B5: 200 random pairs of segmented paths.)
- So, under the local schedule condition with depth D = o(N/r) and advice
  h ≤ ⌊3r/4⌋ − 15, such programs have size 2^(Ω(r)).

## 6. Removing the local condition (mine)

- The hub event (read) asks the same question for arbitrary schedules and notes the
  obstacle: recording the chosen positions can cost far more than r bits. The post
  buys exactly that information with shallow trees: after the restriction a
  position's labels depend on its own bit, so no positions need recording.
- Without the condition, a program in which every accepting input has an accepting
  path reading each bit at most twice includes the semantic read-once
  nondeterministic programs. For a binary alphabet, strong lower bounds for those
  are a long-standing open problem (exponential bounds were known only for alphabets of
  size ≥ 2¹³; Cook, Edmonds, Medabalimi and Pitassi (ICALP 2016) reached size 3; the
  binary case is open, Jukna's book, Research Problem 16.12). So the unconditional version
  would be new in that area, which fits the post's "unresolved".
- A modest intermediate target: schedules computed by trees of depth up to N^(1−ε), or
  by small-width programs, where a restriction still makes most label sets local.

## Script

`reads.py`: B1 code; B2 tree test; B3 constants; B4 assignment simulation; B5 splice.
`lemma_core.py`: field arithmetic (from project 174).
