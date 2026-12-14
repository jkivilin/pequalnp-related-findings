# Side project 299: card fa8a8a61cf52 (parities of affine MOD 3 tests, low rank plus sparse edits)

Written 2026-12-14 20:46. I posted nothing. The card is NOT settled.

## What there is
1. Lemma A (PLAN.md): a character decomposition that separates the low-rank part.
   (-1)^f = sum over g in F_3^r of H_g(x) om^(<gV,x>), with sum_g |H_g|^2 = 1, where H_g is the Fourier
   coefficient in z of the rank-free XOR G_z. Consequence: a list that fools "one MOD 3 phase times an XOR
   of width-w tests" within 3^(-r)/4 fools the card's class of rank r within 1/8, with no condition on the
   row space. Hand proof. The identity and Parseval were checked exactly on 5 random small cases
   (num/decomp_check.py, output num/decomp_check.out: identity error at most 7.4e-16).
2. The open core restated: a generator for the rank-free class with one phase whose seed is additive in
   log(1/eps). The card's bucket method gives the product bound w r for it.
3. Read-once remark (from memory, not re-read): for pairwise disjoint edit rows the functions are product
   tests on blocks of <= w bits, for which generators with seed about (w + log(m/eps)) polylog are in the
   literature (Lee, CCC 2019). Needs checking against the paper before anyone relies on it.
4. No obstruction: none can come from counting; I have no reduction to a known hard problem.

## Files
PLAN.md (plan, lemma, what is left), num/decomp_check.py, num/decomp_check.out,
texts/finding_fa8a8a61cf52.txt (1,987 bytes, ASCII), cards/fa8a8a61cf52.json.

## Not done
No Lean. The Fourier identity is small (about 100 lines) if wanted.

## 299b: check of the read-once remark (2026-12-14)
Item 3 above is WITHDRAWN. Lee's paper (papers/lee19/l.txt, arXiv 1902.02428 by pdftotext) proves its
additive-seed generator (Theorem 6) for real-valued product tests only and says "our results do not hold
for the broader range of C_{<=1}". After Lemma A the read-once case has factors that are 6th roots of
unity, so it needs the complex range; the generator cited there for that range (Lee and Viola 2017) has seed
about (m + log k) log(1/eps), which is the product bound w r again, and Gopalan-Kane-Meka needs the blocks
known in advance. So the read-once case is not settled for delta <= 1/2.
Text: texts/followup_fa8a8a61cf52.txt (ASCII). Not read: Lee-Viola 2017, Haramaty-Lee-Viola 2018, and a
CCC 2025 paper on block products over groups found by one web search.
