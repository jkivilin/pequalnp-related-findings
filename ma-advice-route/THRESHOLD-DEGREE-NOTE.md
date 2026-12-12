# A threshold-degree obstruction for the asymmetric question (working note)

Written 2026-12-12 23:24. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = enumerated here with exact fractions on
a toy (`resample.py`, under fate); **read** = statement read in a fetched source
(`paper-ptf/`: the cited OpenAI preprint, abstract and Theorem 1 only, proof not
read, no code run; `hub-item/`: 5cfe17ebbb6e); **from memory** = Kane's bound as quoted
in that preprint's introduction, not checked at the source; "mine" marks my own
remarks. The last part reuses project 203's argument as checked there.

**Dependence.** For growing D the result rests on Theorem 1 of the cited preprint
(dated 2026-09-25, a recent claim of the asymptotic Gotsman–Linial bound that I
did not verify). For fixed D, Kane's earlier bound suffices, as the post says.
Apart from that the statement is unconditional, about a restricted class of
labelings.

## Verdicts

| item | verdict |
|---|---|
| (1) the influence input | **read**: I(f) ≤ 8d·√n for degree-d polynomial threshold functions on n uniform bits, any 1 ≤ d ≤ n, sgn(0) = 1 |
| (2) **the conditioned resampling** | **correct** (proved; exact on six toy instances) |
| "by symmetry this holds for bin 1 itself" | **correct**: see section 2; exact equality over all 2,187 assignments in each toy instance |
| (3) **the error accounting** | **correct** (proved) |
| (4) obtaining the pair | **correct** given project 203; constants recomputed |
| (5) the general version | **correct** (the hybrid is a restriction by constants, identifications and negations) |

## 1. Influence input (read)

Theorem 1 of the preprint: for a real multilinear p of degree ≤ d on {−1, 1}^n and f = sgn(p) with
sgn(0) = 1, the average sensitivity is ≤ 8d·√n. The hub item (read) is the asymmetric
splice question of project 203 with the specific code (d = ⌊q/2²²⌋, 64 tags, cap N/32).

## 2. The conditioned resampling

Fix the x-site i and its value. Assign the other 2N − 1 coordinates independently
and uniformly to K bins; bin 1 is live and also holds i.
- **Product structure.** Hx + Hy is the sum of the bins' contributions. The blanks with
  x_i fixed are the disjoint union, over contribution vectors summing to the
  required value, of products of the bins' fibres. So given the contributions
  the bins are independent and uniform on their fibres. ✓ (Exact, T1.)
- **Hybrid.** With two independent fillings per bin and a selector bit per bin,
  each original bit is a constant, a selector or a negated selector. A
  polynomial of degree ≤ D stays of degree ≤ D after this substitution (several bits
  of one bin share a selector, which only lowers the degree). The hybrid input
  is a uniform blank. So the predictor becomes a threshold function of degree
  ≤ D on K independent fair bits, with total influence ≤ 8D·√K. ✓
- **Influence = resampling.** Flipping selector k replaces the filling of bin k by
  an independent one from the same fibre. So with ρ_k = Pr[answer changes when bin k is resampled],
  Σ_k ρ_k ≤ 8D·√K in expectation over the fillings. ✓ (Exact, T3.)
- **Bin 1 (the point to look at hard).** Resampling a bin means: take a set T of
  coordinates and redraw the bits on T uniformly given all bits outside T. This
  operation depends on T alone, not on how the complement is split into other
  bins. For k ≠ 1, T is bin k. For k = 1, T is bin 1 without i (x_i is held fixed and is not
  redrawn). In both cases T is a uniformly random subset of the other 2N − 1
  coordinates, each included with probability 1/K, and in both cases x_i is
  among the bits held fixed outside T. So E[ρ_1] = E[ρ_k] for every k, where the expectation is
  over assignments, and therefore E[ρ_1] ≤ 8D/√K. ✓ The fact that bin 1 "contains" i does not
  break the symmetry, because i is never part of the redrawn set; it only
  labels which random set is called live.
- Script T2 (toy: 4 + 4 bits, 2 checks, K = 3, random degree-2 threshold
  functions, six instances): over **all** 3⁷ assignments the mean of ρ_k is
  exactly the same for k = 1, 2, 3.
- **Modal predictor.** Given the partition, the outside bits and the own bit, two
  fillings of the remaining live bits are independent draws from one fibre,
  so the answers are i.i.d. with some bias θ, and min(θ, 1 − θ) ≤ 2θ(1 − θ): the modal value errs with
  probability at most the disagreement probability. ✓ (Exact, T4.)

So for every live x-site and tag there is a predictor depending only on the own
bit (once mask and outside bits are frozen) whose mean disagreement with the
threshold predictor is ≤ 8D/√K = o(1), which needs D²/K → 0; W = N/K ≫ r needs K·r/N → 0. Both are possible iff
D = o(√(N/r)). ✓

## 3. Error accounting

- Over a uniform blank and the random mask, the expected number of (live
  x-site, tag) pairs where the own-bit predictor differs from the threshold
  predictor is ≤ 64·W·8D/√K = o(W). ✓
- **The good class.** The product argument is run for the threshold predictors
  under the uniform law on all blanks; it never refers to the true labels. On
  a class G of density γ > 0 the same expected count is at most o(W)/γ = o(W). The original
  o(1) mean error of the predictors on G contributes o(W) more, because the mask
  is independent of the blank. So on G the own-bit predictor has o(W) expected
  errors against the true labels. ✓ Not conditioning the product argument on G
  is what keeps the product structure; the price is only the factor 1/γ.
- A predicted list longer than two is wrong for every record with that own
  bit (true lists have ≤ 2 tags), so emptying it creates no new erroneous site. ✓
- Freezing: by averaging there are a mask and outside bits whose fibre keeps a
  constant fraction in G with the caps and o(W) list errors per kept record. ✓

## 4. The pair

- Character means on the live mask ≤ δ + o(1) with δ = 2⁻²² (root fraction d/q, then sampling with W ≫ r). ✓
- Sites with marginal error above the square root of the mean error are o(W).
  The rest are grouped by the union of their two own-bit lists, ≤ 4 of 64 tags:
  679,121 possible unions, and 1/679,121 = 1.47·10⁻⁶ > 2⁻²² = 2.4·10⁻⁷ by a constant, so the common-list
  columns span codimension O(1). ✓
- Basis errors o(r) for most records, so the record costs r/4 + o(r) bits. ✓
- y sampling: P meets ≤ 4·(W/32) sites; per draw ≥ 1 − 4/32 − 2⁻¹⁰ − δ = .874 > .85. ✓
- Count: 1 − log₂(1/.85) − 1/4 = .515 > 0. ✓ The pair has changed x sites with labels inside P and
  changed y sites avoiding P on both records, which is more than the hub
  question asks.

## 5. The general version

The hybrid is obtained from the predictor by fixing bits to constants and
identifying the others, possibly negated, with K variables. So any class
closed under these operations with o(K) total influence on K bits, for some
growing K = o(N/r), works the same way. ✓

## Script

`resample.py`: T1 product structure; T2 symmetry over all assignments; T3
selector influences; T4 modal predictor.
