# Approximate AC0 schedules suffice for a splice (working note)

Written 2026-12-12 21:37. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = exhaustive at toy size (`switch.py`, under
fate); **read** = statement read in the fetched source (`paper-bkst-tr19-089/`: ECCC
TR19-089, Lemma 14; its proof, in their Appendix A, was not checked); **light** = read
through, found consistent; "mine" marks my own remarks. Unconditional (a statement
about a restricted class of branching programs with predictable schedules).

## Verdicts

| item | verdict |
|---|---|
| (1) the last-layer lemma: game, weights, **the weighted decoding**, the count | **correct** (proved; decoding exhaustive on 1,816 transcripts) |
| the constant 512 | **correct**; 256 would do (mine) |
| (2) the reduction via BKST Lemma 14 | **correct** (the lemma read; parameters recomputed) |
| (3) conditioning | **correct** (proved) |
| (4) choosing changes, codimension ≤ 6, the final count | **correct** (proved; all constants recomputed) |
| the variable-prefix corollary | **light**: consistent |

## 1. The last-layer lemma

- **Game.** A bad index j has an attached output that depends on a live variable other
  than j; then some setting b of j leaves it nonconstant. The first term not
  falsified under ρ and j = b has l ≥ 1 other live variables (with none it would be
  satisfied and the output constant). One step costs 1 + l queries, so a ≤ L.
- **Losing.** The restriction loses if no strategy for choosing j gives depth ≤ t.
  Then at every losing state each choice of j has replies that keep the state
  losing or exceed the budget. Fix such replies.
- **Weights.** Choosing j uniformly among the current bad indices makes the transcripts
  of one losing restriction a probability distribution: the actual probabilities
  Π 1/|bad| sum to 1. Each has more than ε·p·M bad indices at every step, so each
  probability is below (ε·p·M)^(−a). It is this bound that enters the count, and it is right
  that the bad set is the current one: the sum is 1 for any rule that depends only
  on the history. ✓ (Script S2.)
- **Decoding.** The encoded restriction ρ′ has, at each queried star, the hypothetical
  value of j or the bit satisfying the chosen term. The decoder holds σ = ρ′ with the
  earlier steps already replaced by their actual replies.
  - Every term before the chosen one was falsified by ρ, the earlier actual replies
    and j = b. All of these are present in σ, so it is still falsified.
  - The chosen term is satisfied in σ: its fixed literals were true and its live
    ones were written to satisfy it.
  - Later steps only write variables that were still live then, so they do not
    touch this step's variables.
  So the chosen term is the first satisfied term of the recorded output under σ.
  The recorded slots give the l variables, the recorded actual bits are restored,
  and at the end all queried positions return to stars. ✓
- Script S3 (exhaustive): 30 random instances (6 variables with two DNFs of width
  ≤ 2 per index; 7 variables with one DNF of width ≤ 3), every restriction, exact
  minimax game, every sequence of choices: 149 losing restrictions, 1,816
  transcripts. The decoder, given only ρ′ and the record, returns the original
  restriction every time, and the code map is injective.
- **Count.** For fixed step lengths: (MK)^a·k^L records of indices, outputs and slots, times 4^(a+L) for two
  sets of bits; measure ratio (2p/(1−p))^(a+L) ≤ (4p)^(a+L); weight (ε·p·M)^(−a). The product is
  (16K/ε)^a·(16kp)^L ≤ (256·K·k·p/ε)^L using a ≤ L, and the 2^(L−1) compositions of L give (512·K·k·p/ε)^L. ✓ With the stated p this is 2^(−7L), and
  the sum over L > t/2 is below 2^(−t). ✓
- (mine) The encoded bits need not be recorded: the decoder reads them from ρ′ (the
  script's decoder does). That saves 2^(a+L), so 256 would do in place of 512. The lemma
  is unaffected.
- Script S5: at toy size the exact losing mass is far below the bound (for example
  9·10⁻¹⁰ against 0.14), so the comparison only shows consistency.

## 2. The reduction

- **Lemma 14 (read).** For an AC⁰ circuit of size s and depth D with m outputs, q a
  parameter and p = 1/(m^(1/q)·O(log s)^(D−1)): for all t, Pr[f|ρ ∉ DT(2t) ∘ DT(q)^m] ≤ s·2^(−t). With D = d − 1, q = u = ⌈log₂ S⌉
  and m ≤ S (so m^(1/q) ≤ 2), the survival probability is Θ(u^(−(d−2))), the failure probability S·2^(−T),
  the common tree has depth 2T and the local trees depth u. ✓ as used.
- T = 8(r + u): 2T ≤ 32r when u ≤ r; when u > r the common queries go into the local trees
  (depth ≤ 33u). Either way width O(u). ✓
- Last layer: k = O(u), K = 1024, ε = .001, so p = Θ(1/u) and ρ = Θ(u^(−(d−1))); t = 48r against 2^(32r) leaves
  leaves failure 2^(−16r). ✓ W = ρN ≫ r is the hypothesis r·(log S)^(d−1) = o(N).
- Bad indices: the lemma's M is the number of live variables after the first
  mask, at most 3ρ₁N with high probability, so ε·p·M ≤ .003W. ✓

## 3. Conditioning

- A uniform member of C costs a factor 2^(r+h+r/8) ≤ 2^(1.375r) against a uniform string; the
  switching failures are S·2^(−8r−8u) and 2^(−16r), so they stay o(1). ✓
- Biases on the mask: Hoeffding and a union over 2^r characters, W ≫ r. Label caps
  W/126 and errors .0011W: concentration for each fixed member, the masks being
  independent of it. ✓
- For fixed masks the outside values and the common leaf partition the blanks, so
  averaging keeps good members of density ≥ 2^(−h−r/8−1) in some cell. ✓

## 4. Choosing changes

- Marginal error > .01: at most .0011W/.01 = .11W indices. Less likely bit below .49: each
  costs 1 − H₂(.49) ≈ 2.9·10⁻⁴ bits of entropy and the deficit is O(r), so O(r) indices (with a
  constant near 5,000; still o(W)). At least .88W per side remain. ✓
- At a retained index each bit value occurs together with a correct prediction
  with probability ≥ .48, so each predicted set is an actual schedule (≤ 2 labels):
  lists of size ≤ 4. A label in more than W/60 lists on a side would have expected
  actual count above .48·W/60 = W/125 > W/126, against the cap that holds for every member. ✓
- Selection: mean ≥ .88W/16 = .055W; variance ≤ (15/1024)·(4W²/60) = W²/1024 < .001W²; Cantelli with gap
  .0394W gives failure ≤ .39 per side, .77 for both: a choice with ≥ W/64 on both
  sides exists. ✓
- Codimension: 1/64 ≤ 2^(−k) + 1/256 + o(1) forces 2^(−k) ≥ 3/256, so k ≤ 6. ✓
- Lift of dimension ≥ r − 12 on ≤ 2r positions; expected errors ≤ .02r; a third of the
  members have ≤ .03r (Markov). Record: (2·H₂(.015) + .03)·r = .255r < .26r. ✓
- A coset holds ≥ 2^(r−12−h−r/8−O(1)) low-error members; with h ≤ r/4 the exponent exceeds the record
  plus colour, .51r, by .115r. Two members with the same record and colour differ
  by a nonzero lift (different syndromes) and agree wherever either is wrong, so
  every changed position has a correct prediction at both endpoints and its
  actual schedules lie in its list, on its own side. ✓

## Script

`switch.py`: S1 exact game; S2 transcripts and weights; S3 encode/decode; S4 record
counts; S5 losing mass against the bound.
