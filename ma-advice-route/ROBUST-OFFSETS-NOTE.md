# Robust tests with shared XOR offsets (working note)

Written 2026-12-12 20:16. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = enumerated here; **simulated** = the decoder
run at toy size (all in `decode.py`, under fate); **light** = read through, found
consistent; "mine" marks my own remarks. The claim is an equivalence with
NEXP ⊄ P/poly, so a reformulation; the separation appears only as one side, and no
hardness hypothesis is used as a premise. Williams's Theorem 3.1 and the hard raw
witnesses of 20341878 are used as checked before (projects 169 and 165). The
Arora–Barak chapter was not fetched; the decoding is proved directly here.

## Verdicts

| item | verdict |
|---|---|
| (1) the column conditioning | **correct** (proved) |
| (2) **the soft-decision local decoding** | **correct** (proved; charge inequality exact for length 16; decoder simulated over GF(64), 18 runs, including runs with a third of the symbols decoded wrongly by the inner code) |
| (2) the case β = 0 | **fine**: right symbol, charge 1 ≤ 4ρ since ρ ≥ 1/4; wrong symbol, charge 1 ≤ 4e since e ≥ ρ ≥ 1/4 |
| (3) the partition calculation and the Markov step | **correct** (proved; numbers recomputed) |
| (4) the backward direction | **correct** (proved, given Theorem 3.1) |
| (5) the format | **consistent** (light) |
| the equivalence | **correct as far as checked**; one asymptotic remark on Chebyshev below |

## 1. Column conditioning

The column index j has log₂ J = O(a·log n) bits and lies inside the ℓ = n/2 ignored bits. If a
circuit C of size n^a had error below 2/9 on column j, then for some value of the
remaining ignored bits it has error below 2/9 as a function of (w, v); hardwiring j
and those bits gives a circuit of size ≤ n^a approximating ⟨v, F(w)⟩. That C sees the full
address does not matter: the table ignores the prefix, and the averaging is over
inputs of C that the table does not depend on. ✓
For the partition step this gives what is needed: for fixed C and b, the address
b ⊕ s_j is uniform in the column, so test j fails with probability ≥ 2/9, independently
over j.

## 2. The decoder

- **Curve.** For distinct nonzero t, t′ the map (U, V) ↦ (tU + t²V, t′U + t′²V) has determinant t·t′·(t′ − t) ≠ 0, so
  the points are pairwise independent and uniform. ✓ (Script O2.) F restricted to the
  curve has degree ≤ 2m.
- **Chebyshev.** The q − 1 symbol error fractions are in [0, 1], pairwise independent, with
  mean below 2/9. Pr[average ≥ 0.23] ≤ 4,133/(q − 1). This tends to 0, as the post says; it is
  below 1/3 only for q above about 12,400 (m above about 48 with q = 256m). ✓ asymptotically.
- **Charges.** β = max(0, 1 − 4ρ). Right symbol: expected charge 1 − β ≤ 4ρ = 4e. Wrong symbol: 1 + β; if
  β = 1 − 4ρ this is 2 − 4ρ ≤ 4e because e + ρ ≥ 1/2; if β = 0 it is 1 ≤ 4e because e ≥ ρ ≥ 1/4. ✓
  (Script O1: all 65,536 received words of the length-16 Hadamard code and all 16
  true symbols, ties included; the inequality is attained.)
- **Threshold.** The expected total charge is ≤ 4·(sum of the e_t) < 0.92(q − 1), so some threshold
  has erasures + 2·errors < 0.92(q − 1) ≤ q − 1 − 2m, using 2m ≤ 0.08(q − 1). Only the distinct values of β
  matter, so there are at most q patterns. ✓
- **Berlekamp–Welch.** With l retained symbols and e_r errors among them, the charge bound
  gives 2e_r ≤ l − 2m − 1, so e_r ≤ u. The locator padded to degree u, times the true
  polynomial, is a solution. For any solution, A − E·P has degree ≤ 2m + u and vanishes at
  ≥ l − u > 2m + u points, so A = E·P. ✓
- **Validation.** The concatenated code has relative distance ≥ (1 − 2m/(q − 1))/2 > 0.46, and the
  truth is within 0.23 of the received word, so no other candidate within 0.23
  exists. ✓ Then O(m) repetitions, majority, union over the 2^m Boolean points. ✓
- Script O3 (GF(64), m = 2: outer length 63, degree ≤ 4, inner length 64; the condition
  2m ≤ 0.08(q − 1) holds; 18 runs with random f, x, U, V):
  - independent flips, mean bit error 0.19 to 0.22: inner decoding wrong on 0 or 1
    symbols;
  - a third of the symbols partly replaced by other codewords, mean error 0.17 to
    0.20: inner decoding wrong on 14 to 18 symbols;
  - heavy noise on a third of the symbols, mean error 0.21 to 0.23: inner decoding
    wrong on 20 or 21 symbols.
  In every run the procedure (all thresholds, budget ⌊(l − 2m − 1)/2⌋, division,
  validation against the whole word) yields exactly one validated candidate, the
  true curve polynomial, and its value at 0 is f(x).
  Caveat: at this toy size plain hard-decision decoding would also succeed (at
  degree 4 and length 63 it corrects up to 29 errors). The soft decisions matter
  at the real parameters, where the margin is only 0.08; the simulation tests that
  the procedure as described is sound, not that the erasures are needed.

## 3. Partition

Weights 3 for an error and 12 for a correct answer: expectation 12 − 9p ≤ 10 per column for
p ≥ 2/9; the product over J = 8K independent columns has expectation ≤ 10^(8K); at most J/16 = K/2
errors force a product ≥ 3^(K/2)·12^(15K/2) = 3^(8K)·2^(15K). Markov, then a union over ≤ 2^K circuits and ≤ 2^n
rows: 2^n·(2·10⁸/(3⁸·2¹⁵))^K = 2^(n − 0.1043K) ≤ 2^(−K/20) for K ≥ 20n. ✓ (Script O4.) Rows need not be independent.

## 4. Backward direction

Under containment Theorem 3.1 gives, for the fixed verifier, an accepted table with
a circuit of size n^e at every live input. For a > e that circuit has no error in any
row, against "more than J/16 fail". ✓

## 5. Format (light)

n = 2ℓ, ℓ = (m + 1)·log₂ q. The verifier reads f from the table at Boolean w and one basis
vector v, checks it with the raw verifier, and recomputes the whole table: time
2^(O(n)), independent of a. Lengths not of this form are rejected, and the property is
asked for infinitely many n only. ✓

## 6. Remark (mine)

As the post says, this direction constructs nothing: the hard tables exist only
under separation. Compared with the earlier single-row statements, what is new is
that one random choice of offsets works for all rows and all small circuits at
once, with failure probability 2^(−K/20).

## Script

`decode.py`: O1 charge inequality; O2 curve; O3 decoder; O4 constants.
