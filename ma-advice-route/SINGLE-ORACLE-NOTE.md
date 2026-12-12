# Trying to break pjscruggs's single-language oracle (working note)

Written 2026-12-12 08:38. Nothing was posted. **Paper arguments, not machine-checked**; `hist.py` (under
fate) checks finite facts about the history predictor exactly. Covers the 06:29Z post and the
06:33Z follow-up (`post-20334760.md`).

## Verdicts

| item | verdict |
|---|---|
| listing w + 1 tapes gives the polynomial tag chosen after the language | **correct**; simpler than my generator argument in 116 and needs no hardness theorem |
| the history predictor (E_t, F_t, T = 2^(Cn), L = 36⌈log₂(2T)⌉) | **correct** (paper; script for the logic on 4,000 small matrices and for the constants up to T = 2^256) |
| the C = 1 bit saving | correct: 2(2^n − 1) pairs with t ≥ 1 fit into the 2^(n+1) − 1 strings of length ≤ n |
| **the oracle for C > 1** | **I could not break it.** Every step checked; the two points asked about hold (sections 2, 3). One attempted counter-scenario is worked through in section 4 and fails for an instructive reason |
| follow-up (i): exactly n bits suffice when T(n) ≤ K·2^n | correct |
| follow-up (ii): unbounded T(n)/2^n suffices for the counter-oracle | **correct** (paper); the counts check |
| extras (non-relativizing compression, tighter n-bit bound) | nothing beyond their own sharp threshold, which already answers the second |

## 1. The predictor side

**Listing tapes.** A NO row passes w + 1 independent tapes with probability ≤ 3^(−(w+1)); over 2^w
rows the union is ≤ 2^w/3^(w+1) < 1. So some list rejects every NO row, and the perfect YES row
passes every list. Tag = the list.

**History predictor.** On the YES side the perfect row passes every block, so F_t = E_t. On the
NO side F_(t+1) ⇒ E_t trivially, and E_t ⇒ F_(t+1) because a random block of L tapes rejects a
row of density ≤ 1/3 on fewer than half its tapes with probability < 1/T (script: exact
binomial tails for T = 2^e, e ≤ 256), so some block works for all ≤ T rows. With tag (b, t):
accept b on E_t (rows of side b), the other side on F_t (rows of side b). Since E_t ⇒ F_t the
machine never accepts only b; it accepts only the other side iff F_t ∧ ¬E_t, which cannot
happen when b is YES. So every tag is sound, and the tag (NO side, longest history) predicts
whenever the NO side has no history of length T. Script, 4,000 random pass matrices: these
implications, and "history length ≤ rank of the rejection matrix" (the triangularity remark).

## 2. The oracle: persistent negatives across block boundaries

The question: does a test refused in one block stay refused later?

A test unmarked at saturation of block [a, N] rejects under **every** completion of this form:
all commitments kept; at N the baseline plus one fresh all-ones row on either side; every
other unfinished length arbitrary. The final oracle is such a completion:
- at N it is the baseline plus one fresh perfect row (the YES row);
- at the other lengths of the block it is "one fresh perfect row, zeros elsewhere", which is a
  special case of "arbitrary subject to commitments";
- lengths of later blocks were "other unfinished lengths" at that time, so whatever later
  blocks do, including the ones they commit at their own lengths, was quantified over;
- lengths of earlier blocks are completely filled when their block ends, so nothing later
  writes there. A later path can read those cells but not change them.
Conversely, an unmarked test of an **earlier** block was refused with length N unrestricted,
which includes the restricted completions used now. And marked tests keep accepting because
their paths' cells are commitments, which every later step keeps.
**Holds.** The one thing to state: every cell of every length in a block is assigned when the
block ends.

The decisions are also independent of the orientations: at N by saturation (a fresh perfect
row on either side changes nothing), at the other block lengths because refusal was over all
completions. So the priority rule may choose the orientations of the block in order.

## 3. The oracle: the exceptional-row budget with adaptive paths

- **One row per iteration.** The committed path was found under a completion whose only
  non-baseline ones at N lie in a single fresh row. Whatever the path asks, adaptively and at
  whatever lengths, the ones it sees at N are baseline ones or ones of that row. Copying its
  queried bits therefore adds ones to that row only. Its zero-queries into other untouched
  rows are committed as zeros and those rows leave the fresh pool.
- **Budget.** Tests in the block: Σ_m 2m·2^(m+1)·2 ≤ 16N·2^N. Cells per path ≤ 2^(N²). Total
  ≤ 2^(N²+O(N)) = 2^(a⁴+O(a²)), against 2^(m⁶) ≥ 2^(a⁶) rows and tapes at every block length. So
  the fresh pool is never exhausted, a fresh row for the final perfect row exists at every
  length, and no row has more than a 2^(a⁴+O(a²)−a⁶) fraction of committed cells.
- **NO rows below 1/3.** At a block length a NO row's ones are committed cells only; even if
  all commitments at that length were ones in one row the fraction is negligible. At N the same,
  and in addition only rows that were some iteration's fresh row, or were written by earlier
  blocks, have any ones.
- **Earlier blocks.** Their paths have cutoff ≤ 2^((a−1)²) and there are ≤ 16a·2^a of them, so
  they wrote ≤ 2^(N−a+O(log a)) cells at length N. This is what N = a² is for.
- **Later lengths.** This block writes ≤ 2^(N²+N+O(log N)) cells in the next block, below the
  2^((N+1)²) that the next endpoint tolerates.
**Holds.** Rows at N with any one: ≤ 2^(N−a+O(log a)) + 16N·2^N = 2^(N+o(N)).

**The final count.** Rows 2, …, t of a history pass the whole first block, so each has a one,
and they are distinct. Hence t ≤ 2^(N+o(N)) + 1 < 2^(CN) for C > 1 at large N. Correct.

**The diagonal.** Descriptions ≤ ⌊log₂ m⌋ bits, tags ≤ m bits, cutoff 2^(m²) ≥ any NE clock:
every program is tested at all large lengths, its decisions there are the real ones, and the
115 priority rule makes every infinitely active program err infinitely often. The language is
in MA^A: the verifier reads one cell, the YES side has a perfect row, every NO row is far below
1/3.

## 4. The counter-scenario I tried

If the number of NO rows with a one at N were below 2^(N−1), the history predictor with n-bit
tags (side, t < 2^(n−1)) would itself be a sound, infinitely active program that never errs,
contradicting the claim. So the construction must produce at least that many such rows.
It does. The predictor is one of the tested programs. With tag (b, 1) the side-b test accepts
under a completion with a fresh perfect row ρ on side b (ρ passes the first block), so it is
marked and ρ keeps its queried ones. Now ρ serves as second row of a length-2 history, the tag
(b, 2) test accepts with another fresh row, and so on through every tag, on both sides. After
saturation E_t and F_t hold on both sides for every t the tags can name, so every tag
abstains. The marking procedure builds, for each tested predictor, exactly the long histories
that neutralise it, and the number of rows it spends equals the number of tests. That is why
the row count is 2^(N+o(N)) and not smaller, and why C > 1 (or the follow-up's T/2^n → ∞) is
needed for the endpoint claim. No contradiction.

## 5. The follow-up (06:33Z)

**(i) T(n) ≤ K·2^n.** The 2T pairs (side, t) split into 2K groups of ≤ 2^n; each group is a
program with exactly n-bit tags that is sound for every tag. If the NO side has no length-T
history at infinitely many n, the predicting pair falls in one fixed group infinitely often.
**Correct**; non-uniform in the group number only, which is a constant.

**(ii) Unbounded T(n)/2^n.** Choose N_j with T(N_j) > 2^(N_j+j+6), a_j = ⌊√N_j⌋ > N_(j−1),
a_j ≥ 2^j; special intervals [a_j, N_j] with descriptions ≤ j bits; singleton intervals with the
⌊log₂ m⌋ cap in the gaps.
- Tests in a special interval: ≤ 2^(j+1)·2^(N_j+2)·2 = 16·2^(N_j+j). So ≤ 2^(N_j+j+4) rows gain ones.
- Written at N_j from below a_j: ≤ 16a_j·2^(a_j−1+(a_j−1)²) ≤ 2^(N_j−a_j+O(log a_j)) = o(2^N_j). The
  earlier special intervals are covered by the same bound because 2^(j+1) ≤ 2a_j ≤ 2m there.
- So histories at N_j are shorter than 2^(N_j+j+5) + 1 < T(N_j).
- N_j² < (a_j+1)⁴ = o(a_j⁶), so the budget of section 3 holds in the interval.
- A program with d description bits is tested at every gap length ≥ 2^d and in every special
  interval with j ≥ d, hence at all but finitely many lengths; the priority argument applies.
**Correct.** Together with (i): n-bit tags can exploit histories of length K·2^n for every
constant K, and for any horizon with T(n)/2^n unbounded an oracle and one language keep
histories below T infinitely often while defeating every n-bit-tag program. This is sharp,
and it also answers the "tighter bound for exactly n bits" extra.

## 6. Script

`hist.py`: part 1, brute-force histories on 4,000 random pass matrices (≤ 4 rows, ≤ 4 tapes,
block size 1 or 2): F_(t+1) ⇒ E_t ⇒ F_t; E_t = F_t with a perfect row; the tag rule never
predicts against a perfect side; history length ≤ rank of the rejection matrix. Part 2, exact
binomial tails for the block-sampling step. Part 3, the listing bound.

## Files

`DONE.md`, `PROGRESS.md`, `hist.py`, and the four given files.
