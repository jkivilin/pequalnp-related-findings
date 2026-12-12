# A depth versus size bound for one explicit language (working note)

Written 2026-12-12 20:04. Nothing was posted. A focused check; the lemma of 20346696 is used as
checked in project 191 and is not re-derived. Status words: **proved** = argument
re-derived here (paper, not machine-checked); **exact** = computed here (`inner.py`,
under fate); "mine" marks my own remarks. Unconditional. The linked note on balanced
codes (ECCC TR24-159) was not fetched; the concatenation is proved directly below.

## Verdicts

| item | verdict |
|---|---|
| (1) inner code: expected violations < 2q·e^(−8b) < 1 | **correct** (proved). The exponent is 8b: m·ε²/2 = 2²⁴·b·2⁻²⁰/2 |
| (1) derandomisation by conditional expectations | **correct** (proved; exact at scaled size). It uses the exact conditional expectation, not a pessimistic estimator, so monotonicity is automatic; polynomial time in N |
| (2) every nonzero row combination has mean ≤ 1/512, for every row prefix | **correct** (proved; exact at scaled size) |
| (2) Θ(N) rows | **correct**: rows/N → 2⁻³⁴ |
| (3) the parameter choice | **correct** (proved); 191's proof uses only what the post lists |
| (4) the language and the quantifier order | **no issue found** (proved) |
| the bound (1 + h + log₂ S)(D + 1) = Ω(N) | **follows**, in the same restricted model as 191 (one accepting path per yes instance, each data bit read at most twice, the local schedule condition) |

## 1. Inner code

- For a ≠ 0 and uniform v, Tr(a·v) is a uniform bit, so the m signs are independent and
  uniform. Hoeffding: Pr[|sum| > m·ε] ≤ 2·e^(−m·ε²/2) = 2·e^(−8b) for ε = 1/1024, m = 2²⁴·b. With q − 1 values of a
  the expected number of violations is below 2q·e^(−8b) = 2·(2/e⁸)^b < 1. ✓
- Given a prefix v_1, …, v_i, the remaining signs for each a are still independent and
  uniform, so the conditional probability of a violation is an exact binomial tail
  at the current sign sum, and the conditional expected number of violations is the
  sum over a. The best next element has conditional expectation at most the
  average, which is the current value. At the end the value is an integer below 1,
  hence 0. Work: m steps, q candidates, q values of a, tails with m-bit integers:
  polynomial in N = q·m. ✓
- Script N2 (q = 16, bound 1/4, m = 112, exact integers): the expectation starts at
  0.088, never increases, and ends at 0; the final list attains the bound (28/112).

## 2. Concatenation

Column (u, j) holds Tr(v_j·P(u)). For a nonzero combination, P is a nonzero polynomial of
degree < ⌊q/1024⌋. At a root u all m columns give +1: a fraction < 1/1024 of the columns.
At a non-root, a = P(u) ≠ 0 and the mean over j is at most 1/1024 in absolute value. Total
≤ 1/512. ✓ A row prefix H_r only restricts which combinations occur, so the bound holds
for every r; in particular the rows of every prefix are independent. Rows:
b·⌊q/1024⌋ against N = 2²⁴·q·b columns. ✓ (Script N3: all 4,095 nonzero polynomials of degree
< 3 over GF(16) with the list from N2: largest mean 0.339 ≤ 2/16 + 1/4.)

## 3. Parameters

If A·(D + 1) = o(N) along a subsequence, with A = 1 + h + log₂ S, then for r = ⌊√(A·N/(D + 1))⌋:
A/r and r·(D + 1)/N both equal √(A(D + 1)/N)·(1 + o(1)) → 0, and r → ∞. So r = o(N) is below the number
of rows eventually; the colours (513 boundary nodes, O(1 + log S) bits) and h are o(r);
and t = the geometric mean of r and N/(D + 1) has r = o(t) and t(D + 1) = o(N). ✓
What 191's proof uses (checked against our note): the character bound for all
nonzero row combinations (1/256 there, 1/512 here, which only helps), r rows with
colours ≤ r/4 bits and h ≤ 3r/4 − 15, and a sample size t with t/r → ∞ and t·D/N → 0. Nothing
about N = q² or the particular outer code. ✓

## 4. The language

- Input: r in a fixed-width tag, then x and y; accept iff r is a valid prefix length
  and H_r·x = H_r·y. H is computable in time polynomial in N (field by exhaustive search,
  the list by the procedure above), so the language is in P. Successive N have
  bounded ratio, so padding is harmless. ✓
- Fixing the tag bits of a size-S program gives, for each r, a program of size ≤ S for
  H_r·x = H_r·y with the same accepting paths on the data bits. ✓
- Quantifier order: the program is given first and handles every r; the proof then
  picks r from its S, h and D. That is legitimate precisely because r is part of the
  input, and it is why the language had to change from the full-syndrome test. ✓
- The schedule condition is assumed for each fixed r separately (trees and advice
  may depend on r), as the post says. The lower bound is non-uniform as usual.

## 5. Remark (mine)

The gain over 191 is the range of D: any D = N^(1−ε) now forces size 2^(Ω(N^ε)) when h = o(N^ε),
because the prefix length is tuned to D. The model's locality assumption is
unchanged, as the post states.

## Script

`inner.py`: N1 arithmetic; N2 derandomised inner code; N3 concatenation.
`lemma_core.py`: field arithmetic (from project 174).
