# Space versus passes for the indexed selector (working note)

Written 2026-12-12 19:25. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = simulated or enumerated here (`splice.py`, under
fate); **light** = read through, found consistent; "mine" marks my own remarks. The
bound is conditional on NEXP ⊆ P/poly, which is the hypothesis of the statement
checked, not a premise of ours. Williams's Theorem 3.1 is used as read in project
169 (not re-read today).

## Verdicts

| item | verdict |
|---|---|
| (1) template, records, collision | **correct** (proved). The counting needs n^(C−B) > c·(a + g)·log n, so C > B + 1 already suffices for it |
| (2) **the write-only buffer argument** | **correct** (proved; toy simulation: 32 colliding pairs, all 256 mixed inputs). Nothing is missing from the records |
| (2) mixed tapes, at most 2H fragments | **correct** (proved; counted in the simulation) |
| (3) simultaneous indexing, e fixed before the parameters | **correct** (proved, given Theorem 3.1) |
| (4) hashing a list that depends on the seed | **correct** (proved; exact over GF(16), all 65,536 seeds; the character bound exhaustive over GF(8)) |
| (5) **parameter order** | **no circularity** (proved): verifier and EXP problems → e → B → C → a |
| (5) is the hardware term consistent with C > B + 2? | **consistent, but C > B + 2 is not what fixes C** (mine). The hardware forces C ≥ c₁·B + c₂ with c₁ > 1 from the per-stage cost poly(M, n); both conditions are lower bounds on C, so they do not conflict. The headline exponents (C, and C + B + 2 for passes) should be read with that larger C |
| the conditional bound as a whole | **correct as far as checked** |

## 1. Template and collision

- A record holds the configuration (s bits), block, time (n² bits for T = 2^(n²)), output
  length, completed query count and pending length: O(s + n²) bits, at H + 2 boundaries.
- If (H + 1)(s + n²) ≤ L/n^C the record sequence has O(L/n^C) bits, against N ≈ L/(1000·n^B·(a + g)·log n) bits
  of X. For fixed a and large n this needs only C > B + 1. So two words X ≠ Y have
  identical record sequences. ✓

## 2. The write-only buffer argument

- **Induction.** On the mixed description (X in block 0; X or Y in block j by z_j), run each
  segment as in the original run of the word its block holds. The fixed part of the
  description is the same in all three inputs; inside a segment only one variable
  block is read; at each cut both original runs have the same configuration; the
  streams are never read, so the configuration does not depend on their contents.
  If every oracle answer is 0, as in the originals, the concatenation is the real
  computation. ✓
- **Stream positions.** Output length, completed query count and pending length agree at
  every cut, and queries have a fixed length. So each segment writes the same
  positions of the output and of the query buffer in both runs, and a query is
  asked at the same moments. Each written bit is the bit of one of the two runs,
  chosen by the z-bit of the segment's block: affine in z. ✓
- **Is anything missing?** No. The pending length and the completed count are exactly
  what makes the positions line up; the time keeps the total within T; the head
  address is part of the configuration.
- **New queries.** A tape written inside one segment equals a tape of one of the two
  original runs, whatever its address bits are; those ≤ 2T tapes are answered 0 for
  every address. A tape assembled from several segments can be new. The circuit
  knows z, so it rebuilds exactly those mixed tapes (each bit a mux by one z_j) and
  answers 0 on them as well. So no spliced query gets a nonzero answer. ✓
- **Fragments.** A mixed tape with f fragments contains f − 1 cuts, and writing intervals
  of different queries are disjoint, so Σ (f − 1) ≤ H and Σ f ≤ 2H. ✓
- Script S1 (toy machines: random transition tables, random access to 4 blocks of 8
  bits, a write-only output, a write-only query buffer of length 5 cleared at each
  answer, 300 steps). For 32 pairs X ≠ Y of diagonal inputs with identical records
  but different streams, found among 4,000 random machines (up to 99 cuts), and
  every switch vector z: the real run on the mixed input has the same records, and
  every output bit and query bit equals the predicted mux. 161 queries lie in one
  segment; 327 are mixed, with 1,061 fragments, never more than twice the cuts.

## 3. Indexing

One verifier takes n, the program, the tag and all sizes and capacities in binary;
it builds the template, checks the two runs and the records within T, and checks
the auxiliary arrays. Its input length is poly(n) with a fixed exponent whatever B,
C and a are (M = n^B ≤ 2^n is a legal input). So the lookup size n^e is fixed first. ✓

## 4. The hashing lemma

- For a character with field part c ≠ 0, averaging over v leaves the single u with
  c·u equal to the element representing the linear phase in v, so the pair sum is at
  most Q of Q²; two pairs give Q⁻². With c = 0 the mean is 0. ✓ (Script S2, GF(8): all
  characters, largest pair sum exactly Q.)
- An affine subspace therefore has discrepancy ≤ Q⁻² between (w, α) and (w, t). For each c
  the event "t = c and D(w)(c) = 0" is one; summing over c costs 1/Q. The event D(w) = 0 has the
  same probability on both sides, and root counting gives (R − 1)/Q for independent t.
  Total ≤ R/Q. ✓
- (3T)²·R < Q for T = 2^(n²), Q = 2^(4n²). ✓
- Script S2 (GF(16), all 65,536 seeds, 12 affine differences of four kinds, R from 3
  to 8): the probability is ≤ R/Q, at most 0.42 of the bound.
- Why the product form is needed (mine): the tapes are affine in all of z, including
  the seed words, so with α equal to a seed word the event D(w)(α) = 0 would not be a
  root-counting event.

## 5. Hardware and parameter order

- **What is programmed.** The switch vector z is itself the configuration: the short
  programs, Λ, the field modulus and the seed are stored by choosing X or Y in each
  block. The arrays behind Λ describe the pair (X, Y) and the common segment
  structure, which do not depend on z; the mixed tapes are recomputed from z inside
  the circuit. So nothing depends on itself. ✓
- **Linearity.** The Horner hash is linear over F₂ in the tape bits, so the hash of a
  mixed tape is the XOR of fragment contributions, each a mux of two precomputed
  values by one label bit. ✓ A match is confirmed by exact comparison with x, so hash
  collisions with unlisted tapes cannot cause a wrong 0. ✓
- **Order.** The two EXP problems take Λ's description, the field data, the point and
  short indices: inputs of length poly(n) with exponent depending on e only. So B (for
  M = n^B configuration bits) depends on e only. Then C, then a. ✓
- **The hardware term and C** (the point raised by the coordinator; mine).
  - The fragment pipeline has 2·⌊L/n^C⌋ stages and each stage contains universal
    evaluators for programs of up to M = n^B bits, so a stage costs n^(c₁·B + c₂) gates for
    absolute c₁ > 1 and c₂. With wire fields the pipeline takes about
    (L/n^C)·n^(c₁·B + c₂)·(a + g)·log n bits, which must be a small fraction of L.
  - So the hardware needs C ≥ c₁·B + c₂ + 1, more than the B + 2 of the counting step.
  - Both are lower bounds on C, the post says "take C large enough for this last
    term and the counting argument", and a larger C only helps the counting. So
    there is **no inconsistency and no circularity**.
  - What should be made explicit: the C of the theorem is about c₁·B + c₂, not B + 3,
    and the pass bound's exponent C + B + 2 is correspondingly about (c₁ + 1)·B.
  - The R term, (R + 1)·poly(M, n) ≤ a fraction of L = R·n^(g(a)), is absorbed by taking a large last. ✓
- Passes: p sequential scans make H ≤ (p + 1)(M + 1), giving (p + 1)(s + n²) > L/n^(C + B + 2). ✓

## 6. Their next targets (mine, short)

- **Polylogarithmic loss.** The loss has two sources: M = n^B blocks (needed to hold the
  n^e-bit lookup as configuration) and the per-fragment hardware. Both come from
  storing the programs in z. A polylogarithmic loss would need the collision's
  description in polylogarithmically many bits, which Theorem 3.1 does not give.
- **Two heads.** With two input heads the machine can compare block j with block 0 bit
  by bit in logarithmic space, that is, compute z itself, so a mixed input is no
  longer indistinguishable from the diagonals and this template fails outright. A
  two-head version needs a different hard family, as in the classical two-head
  crossing-sequence problems.

## Script

`splice.py`: S1 toy splicing; S2 hashing lemma. `lemma_core.py`: field arithmetic (from
project 174).
