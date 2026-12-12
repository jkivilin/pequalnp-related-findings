# A selector naming a long word (working note)

Written 2026-12-12 16:54. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** / **numerical** = computed here (`longword.py`,
under fate); "mine" marks my own remarks; **unsure** = not settled. NEXP ⊆ P/poly appears only
as a hypothesis of statements being checked; no hardness hypothesis is used as a premise.
The reduction uses the endpoint induction of 20342625 (checked in project 169, logic
only) and the converse uses the hard-witness generator (as summarised in project 165).

## The directions

Statement S(B): for unboundedly many c > B, with L = n^c and k = n^(c−B), a selector exists with
(1) a word on every blank sampler, for all large n and every live tag, and (2) for
infinitely many n one live tag at which no branch returns a word of probability ≥ 1 − 2^(−n).
- **Containment ⟹ not S(B)**, for the fixed B with B/3 > e + A + 2: for every c > B no selector has
  both properties.
- **Separation ⟹ S(B)**, for every B and every c > B.
- So S(B) ⟺ NEXP ⊄ P/poly: a true equivalence, hence a reformulation. Here the scale is the
  polynomial one (L = n^c, time 2^(O(n))), which is why the converse is available, unlike in
  20342625–20342813.

## Verdicts

| item | verdict |
|---|---|
| (a) the decoding step | **correct** (proved; exact on 4,000 cases): at most (2/3)·m/n sign errors, the all-zero case is impossible, the first half fixes a global complement |
| (b) the code | **correct**, with one wording point: what is used is that the tensor code corrects any pattern of fewer than (b/32)^t errors, not a bound on an error fraction after decoding (proved; exact with a small inner code) |
| (c) the uniform exponent | **no circularity** (proved): one verifier, with L and k as inputs and the cap computed from them, is fixed before B; e is its easy-witness exponent |
| (d) the budget | **correct**: k·n^(o(1))·n^(B/3)·n^A ≤ k·n^B |
| (e) the converse, equivalence | **correct** (proved from the generator statement) |
| (f) can naming a long word help? | I think **not** (mine, section 6): the only new move is to differ from every sampled output, and that again needs a set of coin strings that hits the heavy event |
| a remark on "large n" | for k = n^(c−B) the decoding needs 32^t ≤ n/2, i.e. log₂ n ≥ 136, 4,111, 131,121 for c − B = 1, 2, 3: roughly log₂ n ≈ 4·32^(c−B) |

## 1. (a) Decoding

Let z(x) ≥ (1 − 1/(2n))δ (otherwise complement everything). The deficit Σ_j (δ − (−1)^(P_j)·Δ_j) is at
most mδ/(2n). If the sign bit of an accurate estimate disagrees with P_j then
(−1)^(P_j)·Δ_j ≤ δ/4, a deficit ≥ 3δ/4. So at most (mδ/(2n))/(3δ/4) = (2/3)·m/n positions are wrong;
"fewer than m/n" is safe. If all estimates were zero every position would have deficit
≥ 3δ/4, in total far above mδ/(2n): impossible. For z(x) ≤ −(1 − 1/(2n))δ the sign bits are the
complement of P(x) up to that many errors; the first half of P(x) is 0^(m/2), so its
majority is 1 exactly in this case, and complementing restores the first case. The
second half then has fewer than m/n errors, a fraction below 2/n of its length m/2. ✓
Script S1: 4,000 random cases with both orientations; at most 0.5·m/n errors observed.

## 2. (b) The code

- **Inner code.** 2^a·V(b, ⌈b/8⌉ − 1) ≤ 2^b for a = ⌊b/4⌋ and all b = 8..64 (script S2), and
  asymptotically since 1/4 + H₂(1/8) = 0.794 < 1. A line is decoded wrongly only if at least
  half the distance, ≥ b/16 ≥ b/32, of its positions are wrong.
- **Tensor decoding** (proved). Decode the axes in reverse order. A wrong symbol after j
  levels lies on a wrongly decoded line, which needs ≥ b/32 wrong symbols one level
  earlier, in distinct lines of that level. By induction a wrong output bit needs at
  least (b/32)^t wrong input bits. So **every pattern of fewer than (b/32)^t errors is corrected
  exactly.** The second half has length b^t and fewer than 2b^t/n errors, so it suffices that
  32^t ≤ n/2.
- **Wording.** The post says the error fraction grows by at most 32 per level. Read as a
  bound on the fraction of wrong payload bits after decoding, that would leave errors.
  The argument above is the one that gives exact decoding, with the same condition.
- Script S3 (exact, [7,4] Hamming code inside, a wrong line needs 2 errors): for t = 2 and
  t = 3 all 800 patterns with fewer than 2^t errors decode correctly, and a pattern with
  exactly 2^t errors that fails exists (a product pattern).
- **Sizes.** t = ⌈log k / log a⌉; m/2 = b^t; m/k ≈ 2(b/a)^t·a = 4^t·n^(o(1)). 32^t = n^(5t/log₂ n) with
  t/log₂ n ≈ (c − B)/log₂ a → 0. Script S4: 32^t ≤ n/2 first holds at log₂ n = 136 for k = n, 4,111
  for k = n², 131,121 for k = n³, and there m/k ≈ n^0.4. So "n^(o(1))" is slow.

## 3. (c) The uniform exponent

- The verifier V of "a legal t-step history exists" takes D, the tag, L, k (in binary, each
  ≤ 2^n), t and a selector code of ≤ n bits (simulated with cutoff 2^(n²)). Its inputs have
  length poly(n) with a degree that does not involve B or c.
- The cap on a checked indexer is S = ⌊(L/k)^(1/3)⌋, computed from the inputs. V is therefore
  one verifier for all B and c.
- Under containment V has witness circuits of size ≤ n^e, with e depending on V only. Then
  B is chosen with B/3 > e + A + 2, so that n^e ≤ S = n^(B/3) and the sampler fits.
- So the order is: paired verifier (A) and V (e) first, B afterwards, c last. Nothing in
  V depends on B. This is the same pattern as in project 169, with a polynomial cap that
  is an input-dependent quantity instead of the fixed 2^(n/10); it differs from note 131,
  where the budget entered the definition of the object whose size had to be bounded by
  it.
- One thing I looked for and did not find: a dependence of e on the selector. The
  selector is passed as code of ≤ n bits and simulated with a fixed cutoff, so V is the
  same for all selectors.

## 4. (d) Budget

The sampler estimates m gaps with O(n/δ²) draws each (failure 2^(−2n) per pair, m ≤ 2^n pairs),
each draw using the indexer (≤ S) and D: m(S + 1)·n^A bits. With m = k·n^(o(1)) and S = n^(B/3):
k·n^(B/3 + A + o(1)) ≤ k·n^B = L. ✓ Rounds 2n⌈log₂ 4r⌉ and 2m^s atoms as in 20342813; log₂ of the
history size is O(c·n²·log n), inside the cutoff 2^(n³).

## 5. (e) The converse

Under separation a branch guesses a valid hard witness for the tagged instance,
estimates the frequencies of two fixed words w₀ ≠ w₁ over the generator's outputs and
returns the less frequent (w₀ on a tie). On a blank sampler it returns w₀: property (1).
At good lengths every valid table fools the two indicator circuits [C = w₀], [C = w₁]; a
word of probability ≥ 1 − 2^(−n) has generated frequency above 1/2, the other below, so the
heavy word is never returned: property (2). ✓ Together with section 3: equivalence.

## 6. (f) Does a long word help? (mine)

- With k bits the selector has 2^k − 1 safe answers, and a uniformly random word is safe
  with probability 1 − 2^(−k). The requirement is on every branch, so this is a
  derandomisation task whatever k is.
- The one move that length buys: evaluate the sampler on a list of coin strings and
  return a word different from every output seen (possible as soon as 2^k exceeds the
  list). It is safe exactly when the heavy word occurs among the outputs, i.e. when the
  list hits the event "the sampler prints its heavy word", which has probability
  ≥ 1 − 2^(−n). Any two fixed words with a frequency comparison do the same job, as the
  converse shows. So the long word replaces "compare two frequencies" by "avoid a seen
  word" and leaves the need for a hitting list of size 2^(O(n)) against circuits of size n^c.
- Unconditionally this is possible only when the sampler has O(n) coins (enumerate them)
  or lies in a class with a known generator.
- Under containment the equivalence says no such list exists for all samplers of size
  n^c. I see no way in which the length of the answer could change that.

## Script

`longword.py`: S1 sign errors; S2 inner code; S3 tensor decoding; S4 thresholds for n.
