# Separate overlap conditions for controls and data: linear rank cost (working note)

Written 2026-12-12 12:38. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`layout.py`, under fate, a small exhaustive
model with q = 4, r = 2); **paper** = their argument re-derived, relying on notes 137 and 138
(the controlled bound and its strengthening) and on the standard hybrid argument.

## Verdicts

| item | verdict |
|---|---|
| (a) "each ternary character factors over earlier outputs, each missing a column" | **correct** (proved; exact in the small model). Each factor only has to miss *some* current control column, and it does: an earlier output differs from the current one in a digit and so never reads the current array of that column. That earlier outputs share columns with each other is irrelevant |
| "earlier outputs have binary degree ≤ r − 1 in the current data" | correct for every fixing of the controls, with any number of shared blocks (the XOR over blocks keeps the maximum) |
| the main degree after summing over corners | ≤ d·(r − 1) ≤ D in the data. Correct |
| parameters: k = C·2^r(R + log₂ N), saving 2·exp(−k/(8·2^r)) against 3^R·N; seed k·q·(L + r⌈log₂ 2r⌉) = (R + log N)·2^(O(√log N)); L < q eventually | correct |
| (b) the bucket-hashing corollary | correct (paper); the hash seed belongs to the generator's seed, which is what "never needs the decomposition" means |
| (c) relation to project 142 | **complementary**, neither contains the other (section 3) |
| proposal 1f52c428dbb8 | not readable: `ogx show` answers "REFUSED unknown-task" |

## 1. (a) The steps

- **Layout** (exact, S1). Outputs are labelled by r digits over GF(q). Two outputs differ in
  some digit j, so the second uses another array in column j; and two polynomials of degree
  < r agree in at most r − 1 points, so they share at most r − 1 data positions per block.
  Checked for all 16 outputs of the small model.
- **Hybrid.** Fix everything outside the current output's seed (its r control arrays and its
  L data bits per block) and the uniform suffix; the advantage is at most half the
  correlation of the current output with a difference of two tests.
- **Ternary part** (proved). The residue partition is Σ_res 1[λ(G) = res], and each indicator is
  an average of 3^R characters, so the total mass is 3^R. A character is Π_a′ ω^(e_a′·G_a′): a
  product of unit functions, one per other output. The factor of a′ does not depend on the
  current control column in which a′ differs. The box step of note 137 cancels every unit
  function that ignores one control column, whatever its dependence on the data and on the
  other columns. So the ternary part of the corner product is a constant for each pair of
  control settings. This is the strengthening recorded in note 137; no degree bound on the
  ternary side is used.
- **Binary part** (proved). With the controls fixed, an earlier output is an XOR over blocks of
  (a majority with at most r − 1 live bits, the rest frozen) times a constant: degree ≤ r − 1
  in the current data. A polynomial of degree d in the outputs then has degree ≤ d(r − 1) in
  the data, at every corner, hence also the corner sum. The field-control argument needs
  the degree in the data only; the dependence on the controls is unrestricted.
- **Small model** (exact, S2/S3). q = 4, r = 2, L = 3, k = 1, 2, thirty random freezes: every
  other output is independent of one of the current control columns and has degree ≤ 1 in
  the current data; in 5,760 corner products with random ternary characters over the other
  15 outputs the ternary part never depends on the data, and the corner sum of a random
  quadratic in the outputs has degree ≤ 2.
- **Parameters.** Per character 2·exp(−k/(8·2^r)) = 2·exp(−C(R + log₂ N)/8); times 3^R characters,
  two fixed-bit tests and N hybrids this is below N^(−A) for C > 8(ln 3 + (A + 2)·ln 2).
  r = ⌈log_q N⌉ ≈ √log₂ N, so 2^r and q are 2^(O(√log N)); L = 64r²d² + 1 is polylogarithmic and
  below q for large N; the control field has size in [2r, 4r). Seed k·q·(L + r⌈log₂ 2r⌉).
  Correct. As in project 142 this is asymptotic: L < q needs 64·r²·d² < 2^(√log₂ N).
- **Final AC⁰[2] circuit.** Approximating it pointwise by a polynomial of polylogarithmic
  degree in the outputs gives the same statement. Correct.

## 2. (b) The corollary

- t-wise independent hashing of the N positions into Θ(w) buckets, t = O(log N): a row of E
  with ≤ w entries puts ≥ t of them in one bucket with probability ≤ C(w, t)·(c·w)^(−t) ≤ (e/(ct))^t,
  which is N^(−A′); union over rows and buckets. Correct.
- One independent copy of the generator per bucket; hybrid over buckets with the others
  fixed. Inside a bucket every equality is (a combination of at most R basis forms of the
  low-rank part) + (at most O(log N) further bits) + constant. So after reading R ternary
  forms each equality is a junta of O(log N) bits, and the XOR of all of them is a binary
  polynomial of degree O(log N) chosen by the residues: the class of section 1. Correct.
- "Never needs the decomposition": the hash seed (O(log² N) bits) is part of the seed; all but
  a negligible fraction of hash seeds are good for the given E, and the bound holds for
  each good one. Correct. Cost (R + 1)·w·2^(O(√log N)).

## 3. (c) Against project 142

- 142: adaptive tests of polylogarithmic depth, queries on an AC⁰ bank (congruences, SYM,
  THR) and AC⁰[2] queries; seed 2^(O(√log N)); the number of ternary conditions is limited
  by the depth and by the mass (3^R against exp(−h^(1/3))). It needs the other outputs to be
  juntas of the current seed, so that the bank can be simplified by restrictions.
- 143: R arbitrary affine ternary forms read directly on the outputs, with seed linear in
  R, then a low-degree binary polynomial. Here the other outputs are **not** juntas of the
  current seed (they read whole shared control arrays and an XOR over all blocks), so an AC⁰
  bank over the outputs is not small in the seed and the switching step of 142 is not
  available. In exchange nothing has to be simplified: characters of forms on the outputs
  factor over outputs.
- So 143 gains the linear dependence on R and loses bank queries; 142 the reverse.
  Combining them would need a layout where other outputs miss a control column and are
  also juntas of the current data and controls; I did not look for one.

## Script

`layout.py`: S1 the layout; S2 the hybrid facts; S3 the corner products.
