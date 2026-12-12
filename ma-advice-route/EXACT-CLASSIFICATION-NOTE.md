# Exact classification on n + 2 examples (working note)

Written 2026-12-12 15:36. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** / **numerical** = computed here (`exact.py`, under
fate); "mine" marks my own remarks; **unsure** = not settled. NEXP ⊆ P/poly appears only as
one side of the equivalence being checked; no hardness hypothesis is used as a premise.
The hub receipt b1efb5e55907 is not readable (REFUSED unknown-task) and is not assessed.

## The directions

Let Ξ′(c) be: "for all sufficiently large n there are disjoint sets P, Q of b = ⌈(n+2)/2⌉ distinct
promised circuits each, such that every program of ≤ n bits (time 2^n, input 1^n, Z_n, the
circuit) misclassifies at least one of the 2b circuits".
- **Forward:** NEXP ⊆ P/poly ⟹ Ξ′(c) for some c.
- **Converse:** Ξ′(c) for some c ⟹ NEXP ⊆ P/poly (under separation one program is right on every
  promised circuit at infinitely many n).
- So the equivalence is exact; exhibiting, for every c and infinitely many n, an n-bit
  perfect classifier for every admissible sample **would prove NEXP ⊄ P/poly**. A
  reformulation, not evidence either way.

## Verdicts

| item | verdict |
|---|---|
| (a) scaling to N = n⁷, δ = n⁻² | **correct** (proved; the product program fits from about n = 100) |
| (b) sampling: one forced mistake | **correct** (proved); ½·exp(3(n+3)/n²) < 1 from n = 7 on, and it tends to 1/2 |
| (c) generic upper bound m + O_c(log² n) | **correct** (proved; the greedy covering exact on two small cases). The constant in O_c is about 2K(c + 6) with K ≳ c + 7 |
| (d) what the O(log² n) gap means | a **dichotomy** (mine, proved from the three facts): on worst-case samples the promise is worth either almost all of the n + 2 bits (under separation, infinitely often) or fewer than O_c(log² n) + 3 bits (under containment, eventually). There is no intermediate regime, so "saving O(log² n) bits" is not an easier target than full derandomisation. I see no route that uses the promise for a few bits only |

## 1. (a) Scaling

- Trials: 100n²M² give comparison error e^(−200n²), far below δ/4.
- Margin δ/8 gives majority degree k ≥ 32δ⁻²·ln M = 32n⁴·ln M. The product test carries k codes
  of ≤ n bits: O(n⁵·log n) bits, within N = n⁷ from about n = 100 (script X1; false at n = 30).
  Its time is k runs of 2^n steps plus reading Z_n out of Z_N: 2^(O(√N + n)) < 2^N.
- The amplification total 4/M and the contradiction 8/M < 4/(3r) are unchanged.
- Duality and conditioning as in 20341265: removed mass < 3δ = 3/n², so each test mean
  differs by ≤ 3/n² between the two conditioned laws; atoms ≤ n⁻⁶/(1 − 3/n²) ≤ 2n⁻⁶. ✓
- The circuits C_(l,x) keep the 2^(−n) promise (majority of 100n + 1 copies) and polynomial size.

## 2. (b) Sampling

- For a program h let p = Pr[h accepts a positive draw], q = Pr[h rejects a negative draw].
  p + q = 1 + (difference of the two means) ≤ 1 + 3/n². ✓
- Perfect on b + b independent draws: p^b·q^b ≤ ((p + q)/2)^(2b). ✓
- Fewer than 2^(n+1) programs and 2b ≥ n + 2: the sum is ≤ ½·(1 + 3/n²)^(2b) ≤ ½·exp(3(n+3)/n²). Script
  X2: 0.92 at n = 7, 0.74 at n = 10, 0.516 at n = 100; above 1 only for n ≤ 6. Repeats cost
  ≤ (2b)²·2n⁻⁶ = o(1). So some sample of distinct circuits defeats every program. ✓
- "One mistake for every program" is the barrier at this size; the converse is as stated
  under "directions".

## 3. (c) The generic upper bound

- **Hash.** Fewer than m² pairs, each colliding at ≤ n^c of the p > n^(c+6) points: an injective
  point exists. O_c(log n) bits.
- **Blocks.** At most m/s + 1 ≤ 2K·log₂ n + 2 blocks; each endpoint and size costs O_c(log n)
  bits: O_c(log² n) in all. ✓
- **Covering lists** (script X4, exact). At most C(p, s)·2^s ≤ (2p)^s requirements; a uniformly
  random function meets a given one with probability 2^(−s), so the function built bit by
  bit by conditional expectations covers ≥ 2^(−s) of what remains; after
  2^s·⌈2s·log₂(2p)⌉ functions nothing remains. Small cases: 7 functions for p = 7, s = 2 (bound
  64), 14 for p = 6, s = 3 (bound 176), each covering at least the 2^(−s) fraction.
- **Bits.** s + O(log n) per block, m + O(K·log² n) over all blocks, plus the bookkeeping:
  m + O_c(log² n). In numbers the overhead is about 2K(c + 6)·log₂² n (script X3: 99,000 bits at
  n = 10⁶, c = 1, K = 16, where log₂² n = 397).
- **Time.** Regenerating the list for one block size costs 2^(O(s·log p)); with
  s ≤ n/(K·log₂ n) and K above about c + 7 this is below 2^n (X3). The program uses only the
  circuit it is given. ✓
- **Arbitrary labels need more than n bits at 2b items** (proved): for uniform random strings
  with preassigned balanced labels p + q = 1, and 2^(n+1)·2^(−2b) ≤ 1/2 (X5).

## 4. (d) What the gap means (mine)

Write m = 2b ∈ {n + 2, n + 3} and let ℓ(n) be the least program length that classifies
every admissible sample of size m perfectly (admissible = promised circuits of size ≤ n^c).
- Always ℓ(n) ≤ m + O_c(log² n) (section 3; no promise used).
- Under containment ℓ(n) > n for all large n (section 2).
- Under separation ℓ(n) = O(1) at infinitely many n (converse).
So ℓ(n) is either above n eventually, or bounded infinitely often. In terms of bits saved
by the promise relative to the generic encoding: fewer than O_c(log² n) + 3 eventually, or
all but O(1) infinitely often.
- **Consequence.** Proving that the promise saves O_c(log² n) + 3 bits, for every c at
  infinitely many n, already proves the separation, and then the converse says that it
  saves almost everything. So the small number is not a sign that little needs to be
  done: the threshold is produced by the union bound over 2^(n+1) programs against 2^(−m)
  per program, and it moves with any rescaling of the sample size.
- **Is there a route that saves only a few bits?** Generic tricks save O(log n) at most
  (for instance the labels are balanced, worth about ½·log₂ m bits), below the O(log² n)
  overhead, and they do not use acceptance probabilities at all. Anything that uses the
  promise has to evaluate the circuits on deterministic inputs that work for all 2b of
  them, which is the derandomisation question for these circuits. I found nothing in
  between.

## Script

`exact.py`: X1 scaling; X2 the sampling sum; X3 bit and time accounting of the generic
bound; X4 the greedy covering on small cases; X5 arbitrary labels.
