# A linear conditional bound for partial compression (working note)

Written 2026-12-12 16:36. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **paper** = statement read in the fetched paper; **exact** /
**numerical** = computed here (`linear.py`, under fate); "mine" marks my own remarks;
**unsure** = not settled. NEXP ⊆ P/poly appears only as the hypothesis of the statement being
checked; no hardness hypothesis is used as a premise. Fetched: `paper-williams-natural/`
(Williams, Definitions 3.2, 3.3 and Theorem 3.1 read).

## The direction

- **Proved by the post (if correct):** NEXP ⊆ P/poly ⟹ there is α > 0 such that every fixed
  nondeterministic polynomial-time machine with blank-completeness and outputs of fewer
  than αL bits has, for every live tag at all large L, a collision between a circuit of
  density ≤ 1/L and one of density ≥ 1 − 1/L.
- **Contrapositive:** a machine with fewer than αL output bits, for every α > 0 (or for the α
  of the theorem), that is collision-free on some live tag at infinitely many L **would
  prove NEXP ⊄ P/poly**.
- **One-way only.** At this scale (circuits of length L, tags of about log L bits) the
  converse is not available: separation gives generators from superpolynomial, not
  exponential, hardness. The post says so; I agree.

## Verdicts

| item | verdict |
|---|---|
| (a) merging rule, loss ≤ 1/8 | **correct** (proved) |
| (b) one round | **correct** (proved; grid step exact on 187,462 random pairs and a full lattice; gap identity exact on 2,000 cases) |
| (c) population H = 2m^(s(s+3)/2) | **correct** (proved) |
| (d) fitting the test circuits | **correct** as an accounting (proved); "large L" means roughly n = log₂ L above a few hundred to a thousand |
| (e) the last induction: hidden circularity? | **none found** (proved, with Theorem 3.1 as read). The reason it is not the circularity of note 131 is given in section 5 |

## 1. (a) Merging

A split raises Σ w·log₂(1/w) by 1, a merge of deleted mass W lowers it by 2W; r splits, so
Σ W ≤ r/2. A merge changes the value by W·(difference of means), at most W/(4r) in absolute
value on a good tag. Total ≤ 1/8; the value starts ≥ 2/3 and would have to end at 0. ✓

## 2. (b) One round

- **Counting.** Fewer than m/1024 bits per output: at most 2^(m/1024) strings each, 2^(m/16) vectors of
  64 outputs. Some vector is shared by ≥ 2^(15m/16) masks; an open ball of radius m/4 has
  ≤ 2^(0.8113m) points (script V1: log₂ = 824.6 at m = 1024). So two masks of one fibre differ in
  ≥ m/4 positions. On an empty D all 64 test circuits of every mask are identically zero
  (thresholds are positive), so blank-completeness supplies the outputs. ✓
- **Grid.** If a(P) − a(Q) ≥ δ/8, the interval contains at least four multiples of δ/32; at
  most one on each side is within δ/64 of an end and at most one is zero, so a nonzero g
  with both margins exists (script V2, exact). With estimator error < δ/64 the test at g
  (the "+" test for g > 0, the "−" test for g < 0) accepts with probability ≥ 1 − 1/L for one
  mask and ≤ 1/L for the other, with equal outputs: excluded on a good tag. So
  |a(P) − a(Q)| < δ/8. ✓
- **New pair.** Positions common to P and Q cancel:
  gap = m(a(P) − a(Q))/|P △ Q| (script V3, exact), below (δ/8)·4 = δ/2. ✓ The two new sets are
  disjoint and of equal size h·|P △ Q|.

## 3. (c) Population

s rounds halve δ from 1 to ≤ 1/(4r). Round i turns m pairs into one and then keeps one of
at most m^i possible sizes: a factor m^(i+1). The product over i = 1..s is m^(s(s+3)/2) pairs, twice
that many atoms. ✓ log₂ H ≈ n·s²/2 with s ≈ d·log₂ n: within the cutoff 2^(n²) once
(d·log₂ n)² ≤ 2n (script V4: true at n = 1000, false at n = 200 for d = 3).

## 4. (d) Fitting

- **Estimator.** One sample per block, block means average to a(P); variables in [−1, 1];
  Hoeffding: 2·exp(−Tδ²/8192) ≤ 2e^(−8n) for T ≥ 65536n/δ², far below 2^(−n) ≤ 1/L (script V6). The
  rejection sampling adds at most 2^(−8n) per draw and keeps the circuit blank on empty D.
- **Mask lookup.** One lookup per block: for the low address compute all 2^(h′) ≤ 2^(n/4) possible
  chunk contents once; a multiplexer over the (m/T)/h′ chunks selects by the actual chunk,
  whose content is expressed by which precomputed wire is connected. O(m/n) + T·2^(n/4)·poly(n)
  gates; with wire names of O(n) bits that is O(m) + o(L) bits.
- **Other parts.** T copies of D and of the index circuit (≤ 2^(n/10)): o(L).
- So the description is C·m + o(L) ≤ L for m ≤ L/K with K above an absolute constant, and
  α ≤ 1/(2048K) keeps outputs below m/1024. α is absolute. ✓ (V6: the o(L) part is 2^402
  against L = 2^1000; at n = 60 it does not fit yet.)

## 5. (e) The last induction

**Theorem 3.1 as read.** For a typical polynomial-size class C: NEXP ⊂ C ⟺ NEXP has C witnesses
⟺ NEXP has oblivious C witnesses. "V has C witnesses of size s(n)" means: for **all** x in the
language there is a circuit C_x of size ≤ s(|x|) whose truth table V accepts (Definition
3.2), for every good predicate V. So under containment, for the one verifier V of
"a legal t-step history exists for (D, tag, L, t)", every accepted input has a witness with
a lookup circuit of size ≤ |x|^(c_V).

**The induction** (proved).
1. Legality of a history, as V defines it: every completed round's input array has a
   checked index circuit of size ≤ 2^(n/10); the last array is explicit, with no such
   obligation. This definition mentions only the fixed cap.
2. If a history reaches step t, V accepts (D, tag, L, t); so some history reaching step t
   has a lookup circuit of size ≤ poly(n)^(c_V) ≤ 2^(n/10) for large n. Restricting addresses to
   the fixed slot of its last array gives an index circuit below the cap.
3. With that index circuit the test circuits of every mask fit in L bits and, D being
   empty, are identically zero; blank-completeness and the counting of section 2 give
   the next move. The extended history is legal: the old endpoint now has its checked
   index circuit, the new endpoint is explicit.
4. So a history reaching step t + 1 exists; induct from the root. Finished histories are
   padded by idle steps.
Nothing requires a prescribed history to be succinct, only that some history of each
length is.

**Why this is not the circularity of note 131.** There a bound that had to be fixed in
advance (a tag budget, polynomial) was compared with a circuit size whose exponent
depended on that very budget. Here the bound fixed in advance is the cap 2^(n/10), the
verifier is defined from it, and the exponent c_V produced afterwards only has to
satisfy poly(n)^(c_V) ≤ 2^(n/10), which holds for large n whatever c_V is. The price is the scale:
the argument lives at circuit length L = 2^n with all "small" objects of size 2^(n/10), and
that is also why the converse is lost.

**Points I checked for other leaks, and found none.**
- V depends on the compressor, the verifier of the paired language and the cap, all fixed
  before c_V; t and L are inputs, so c_V does not depend on them.
- The NEXP bound: witnesses of size 2^(O(n·log² n)), checked in time polynomial in their
  length (compressor branches run in time poly(L) = 2^(O(n))).
- The use of containment inside the soundness of the predictor is legitimate: the whole
  statement is under containment, and the diagonal only needs the predictor to be sound
  at all large lengths.
- On the NO side the index-circuit requirement only restricts transcripts, so it cannot
  help a false candidate.
**Residual caveat.** I verified the logic, not an implementation: the layout of the witness
("fixed slots", padding to a power of two) and the exact notion of step are described
only in outline in the post.

## Script

`linear.py`: V1 counting; V2 grid; V3 gap identity; V4 population; V5 loss; V6 sampling
and sizes.
