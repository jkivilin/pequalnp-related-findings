# Preprocessing versus post-description feedback: the 3n³ threshold (working note)

Written 2026-12-12 12:32. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`cover.py`, under fate; small models and
integer arithmetic); **paper** = their argument re-derived; **unsure** = not settled.
This is an audit of a relativized construction; nothing here is an unconditional statement.

## Verdicts

| item | verdict |
|---|---|
| (a) the construction of 20337541 (two half budgets, w = 3n³ + 10⌈log₂ n⌉) | **correct** (paper; arithmetic exact) |
| "no" answers and NE^A truth bits against later commitments | consistent: a "no" means every accepting path conflicts with an already committed cell, and budgets never forbid a path (section 1) |
| (b) the converse with revealed paths, w ≤ 3n³ − C·log n | correct |
| (c) the bits-only converse of 20337587 (one common list of n tapes per block) | **correct**. So with all rows dense there is no gap: the threshold is 3n³ ± O(log n) in both models. I had found the same closure by a different route (a cover by regions); theirs is simpler |
| their new ask: rows may be sparse, only dense rows must be hit | **partly settled.** Converse (proved): if a fraction φ of the rows is dense, bits-only preprocessors solve all but 1/n of the dense rows when w ≤ 3n³ − log₂(1/φ) − C·log n. The barrier of 20337541 holds unchanged at w ≥ 3n³ + O(log n). So for φ ≥ 1/poly(n) the threshold 3n³ survives; for smaller φ a gap of log₂(1/φ) remains (unsure). "Every dense row" cannot be guaranteed by maximum-coverage lists (exact example) |
| (d) the identifier length | w = 3n³ + O(log n) against r = n⁶: far below r. It is set by the preprocessors (program bits + log time + log clock), not by r |

## 1. (a) The construction

- **Solver touches.** All solver runs at length n make at most 2^(w+2s+q+1) touches, on any rows.
  The count grows super-geometrically in n, so the lifetime total through stage n is below
  twice that, and at most 2·2^(w+2s+q+1)/(B/2) = 2^(w−h−3) rows of length n reach B/2 (script C2,
  exact for n = 16, 64, 256). The old condition w(n) − w(n−1) > r(n−1) is not needed. Correct.
- **Preprocessing touches.** Programs × questions × cells per witness: at most 2^(3n³+O(1)) per
  stage, n·2^(3n³) through stage n, against 2^w rows: a 2^(−9·log n) fraction at the stated w
  (script C2). Correct.
- **"No" answers.** The rule is: answer yes and commit one accepting path if some path is
  consistent with the committed cells, else answer no. The worry is a "no" given because
  a path was excluded by a budget, which later zeros could then realise. That cannot
  happen here: a path touches at most 2^(n³) cells, all preprocessing through stage n′ commits
  at most n′·2^(3n′³) cells, and B(n′)/2 = 2^(n′⁶−4n′²−1) is far larger; rows of earlier lengths
  are completely fixed. So no path is ever excluded by a budget, a "no" means that every
  accepting path contradicts a committed cell, and that is permanent. The same holds for the
  NE^A bits on inputs up to √n, whose paths reach future lengths: their cells are committed
  now, inside those rows' preprocessing halves. **Correct.** One sentence to add to the post:
  "consistent completion" means consistent with the committed cells; budgets are never
  binding for paths.
- **Solver simulation.** Committed cells are honoured; fresh cells of any unfinished row get
  zero until that row's solver half is full, then one. A row of the current length that
  preprocessing never touched and whose lifetime solver count is below B/2 has seen only
  zeros in every run with every feedback string, outputs included, so every solver fails
  on it; it ends with at most B/2 zeros. Rows touched by preprocessing at an earlier stage
  are counted in the n·2^(3n³). Every row has at most B zeros. Correct.
- Exceptional fraction ≤ n^(−9) + 1/(8n) < 1/n. Correct.

## 2. (b), (c) The converses with all rows dense

- **Paths revealed.** 2^(n³+1) programs, 2^(n³)/poly questions each, 2^(n³)/n⁶ rows per question;
  each question is true in a dense oracle and its first accepting transcript contains an
  accepted word per row. 2^(3n³)/poly(n) rows are served. Correct.
- **Bits only (20337587).** A uniformly random tape is rejected by a given row with
  probability ≤ B/2^r = 2^(−4n²); n tapes all fail with probability 2^(−4n³); a block has at most
  2^(n³) rows; so a common list of n tapes exists (union bound 2^(−3n³)). "Some list with this
  prefix hits every row of the block" is an existential question checked in m·n ≤ 2^(n³)/poly
  steps; n·r = n⁷ answers give the first such list. Per block poly(n) questions, so again
  2^(3n³)/poly(n) rows. The solver reads n words and tries them: no feedback bits and one
  fixed program. **Correct.**
- My own route to the same conclusion (kept as a cross-check): regions of the size a solver
  can search with its program and feedback bits; a row has at most poly(n) dead regions;
  O(log m) rounds of "at least m(1 − 2^(−i)) rows have a live chosen region" find poly(n) regions
  covering every row. Script C1: the cover succeeds within ⌈log₂ m⌉ + 1 rounds on random and
  adversarial dead sets; C3: rows served = 2^(3n³ − O(log n)).

## 3. Their new ask: some rows may be sparse

Setting: rows are arbitrary; a row is dense if it has ≤ B rejected words; only dense rows
must be solved. The preprocessor cannot ask whether a row is dense (that is not an
existential fact); its questions are monotone in the accepted sets.

- **The list method no longer works as is** (exact example, script C4). One dense row
  rejecting {0, 1}, three sparse rows accepting only 0 and three accepting only 1, lists of
  two tapes: the unique maximum-coverage list is (0, 1); it hits 6 of 7 rows and misses the
  dense row, and any list hitting the dense row reaches only 4. So "the list hitting most
  rows" can be steered into the dense rows' rejected set by sparse rows, and "hits every
  row" is simply false when a row is empty.
- **Converse with a dense fraction φ** (proved; small check C5). In a block of m rows run T
  rounds; round i finds, by binary search on the threshold and n·r prefix questions, a list
  L_i maximising the number of rows hit by L_1 ∪ … ∪ L_i. A random list hits every dense row,
  so the gain of round i + 1 is at least the number U_i of dense rows still unhit. Gains sum
  to at most m, so some round has gain ≤ m/T, and U is non-increasing: after T rounds at
  most m/T dense rows of the block are unhit. Over all blocks at most 2^w/T; with a dense
  fraction φ and T = n/φ that is a 1/n fraction of the dense rows. The solver picks the
  list with its program and feedback bits. Cost: T(n·r + log m) questions per block, so
  2^(3n³)·φ/poly(n) rows are served: **w ≤ 3n³ − log₂(1/φ) − C·log n suffices.**
  (For φ below 2^(−n³) the row-by-row prefix search, 2^(2n³)/poly rows, is better.)
- **Barrier.** The construction of section 1 never uses density of the exceptional rows, so
  it gives the same barrier at w ≥ 3n³ + 10⌈log₂ n⌉ in this variant.
- **So:** for φ ≥ 1/poly(n) the threshold is 3n³ ± O(log n) again, for "all but 1/n of the
  dense rows". For smaller φ there is a gap between 3n³ − log₂(1/φ) and 3n³.
- **The gap** (unsure). Sparse "decoy" rows inside the dense rows' common rejected set make
  each greedy round gain just over the number of dense rows, which is why 1/φ rounds are
  needed by this method; this suggests the true threshold drops with φ. But a barrier
  below 3n³ needs an adversary that answers arbitrary existential questions while
  designating decoys lazily and never committing accepted words of dense rows. I did not
  construct it. A fixed public split into decoys and dense candidates does not work: the
  preprocessors would then run the dense-case converse on the candidates.

## 4. (d) The identifier

r = n⁶ and w = 3n³ + O(log n), so the identifier is much shorter than r. In general the
threshold is (program bits) + log(time) + log(per-question clock) of the preprocessors, up
to O(log n): each of the three factors multiplies the number of rows a preprocessor family
can serve. It does not depend on r or s.

## Script

`cover.py`: C1 the region cover; C2, C3 parameter arithmetic; C4 the sparse-row example;
C5 the greedy bound.

**Later (2026-12-12):** the small-φ "unsure" above is settled for row-local solvers by the lazy adversary of 20338330; see [LAZY-ADVERSARY-NOTE.md](LAZY-ADVERSARY-NOTE.md).
