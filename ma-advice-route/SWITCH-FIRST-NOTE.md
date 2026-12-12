# Switching before the layout: the mixed generator with linear rank cost (working note)

Written 2026-12-12 12:47. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`switch.py`, under fate; exhaustive tiny
cases and integer arithmetic); **paper** = their argument re-derived, relying on notes 137,
138, 142, 143 and on results quoted from memory (Håstad's switching lemma with its
canonical trees, the hybrid argument) and on CHLLTV Theorem 4.5 as read for note 132.

## Verdicts

| item | verdict |
|---|---|
| (a) the mask: is the bucket's restriction "d rounds of density 1/Q with fair assignments" | **yes for truly random labels and masks** (proved; exact tiny case). With pseudorandom labels and masks nothing about the restriction's law is claimed or needed: they enter only through the bad event |
| the base of the hybrid is exactly uniform | yes, for every fixed labels and masks (exact) |
| the coupling between pseudorandom labels and the vectors in a hybrid step | sound: the other vectors are fixed strings, the labels and masks are drawn once and used on both sides of the comparison |
| (b) the switching-failure event as a circuit | **AC⁰ of quasi-polynomial size and fixed depth** in the label and mask bits (paper; I did not build the circuit). Theorem 4.5 then has polylogarithmic seed, and the error transfers |
| (c) a product of ≤ t other outputs misses a whole control column | correct, already with t(l − 1) + 1 columns (proved; exhaustive for Q = 8, l = 2, t = 2) |
| degree growth in the data, K, the seed | correct: seed (R + 1)·2^(O((log N)^(2/3))) |
| the claim as a whole | **correct as far as a paper audit goes**; asymptotic, as they say (below) |

## 1. (a) The mask and the hybrid

- **Base.** With independent uniform vectors every output bit mask_i ⊕ vector[label_i][i] uses
  its own fresh bit, so the output is uniform for every fixed (labels, masks). Script W1:
  all 64 fixings of a tiny case.
- **One step.** Bucket β is switched from uniform to generated; all other vectors are fixed
  strings chosen to keep the advantage (they are independent of labels and masks). For
  fixed (labels, masks) the test becomes a restricted test of the live coordinates, those
  with label β; a dead coordinate has the value mask_i ⊕ (table entry of its label).
- **Truly random labels and masks** (proved; exact). A coordinate is live with probability
  Q^(−d). A dead one has a fair value independent of everything, because its mask bit is
  uniform and used nowhere else; this is what "the mask hides later digits" means: the
  table entry depends on the whole label, the masked value does not. Digit by digit, a
  coordinate survives round i with probability 1/Q independently. So it is d independent
  rounds of density 1/Q. Script W2: N = 3, Q = 2, d = 2, five random frozen tables: the joint
  law of (live set, dead values) over all labels and masks is exactly the product law.
- **Pseudorandom labels and masks.** The error of the step is at most
  Pr[bad] + max over good (labels, masks) of the layout generator's error on the restricted
  test. The second term is a pointwise statement. The first is under the generator of
  labels and masks, and is within its error of the truly random probability, provided
  "bad" is a test it fools. Nothing else is asked of that generator. **Sound.**
- Sum over the Q^d = N^(o(1)) buckets.

## 2. (b) The bad event

- Inputs: the label digits and mask bits. Liveness of a coordinate is an AND; its dead value
  is a lookup in a table indexed by the label (a DNF of size Q^d = N^(o(1))) XORed with one
  mask bit.
- First level: a gate over literals fails iff its canonical tree has a path of more than t
  queries. A path is a transcript of at most t (term, values) steps; "the chosen term is the
  first one not falsified" is an AND over earlier terms of ORs of dead-and-wrong literals.
  The number of transcripts is at most (N·2)^t = 2^(O((log N)^(4/3))). So: an OR of ANDs of small
  circuits, quasi-polynomial size, fixed depth.
- Higher levels: the terms of a gate are the accepting paths of its children's trees, which
  depend on the restriction. Take all potential paths (at most (2N)^t of them) with a
  presence flag each, computed as above; "first non-falsified term" then ranges over
  present terms. Each level adds a fixed number of layers; d is fixed.
- So the bad event is in AC⁰ (the only XORs are of two bits), size 2^(polylog N), depth O(d).
  Theorem 4.5: seed Õ(log^(2Δ)(s)·log³(1/ε)), polylogarithmic for s = 2^(polylog N) and ε = N^(−A).
  The classical generators for AC⁰ would also do.
- Under true randomness each gate fails with probability ≤ (5t/Q)^t = 2^(−t(l² − log₂ 5t)) =
  N^(−C(1 − o(1))); union over polynomially many gates.
I checked the logic of this construction but did not implement the circuit; the equivalence
"some valid transcript of length > t exists iff the canonical tree is deeper than t" is the
definition of the canonical tree.

## 3. (c) The layout

- **Columns** (proved; exact). Labels are polynomials of degree < l over GF(Q); two differ at
  all but ≤ l − 1 evaluation points. For ≤ t other outputs the points where some of them
  agrees with the current one number ≤ t(l − 1), so with t·l + 1 columns (even t(l − 1) + 1) some
  column has every factor on a foreign array. Script W3: Q = 8, l = 2, t = 2: all 124,992
  choices have such a column with 3 and with 5 columns; with 2 columns some do not.
- So a monomial of degree ≤ t in the outputs is independent of an entire current control
  column, and by note 137 every phase built from such monomials cancels in the box product.
  The box has j = t·l + 1 columns, so the loss is 2^j = 2^(O(l²)).
- **Data.** Another output shares ≤ l − 1 positions per block with the current one, so with the
  controls fixed it has binary degree ≤ l − 1 in the current data; an approximant of degree
  d′ in the outputs has degree ≤ d′(l − 1). D and L = 64D² + 1 stay polylogarithmic; L < Q and
  j ≤ Q hold for large N.
- **Blocks and seed.** K = C′·2^j(R + 1)·log N gives a saving N^(−C′(R+1)/8), against mass poly(N)^R
  and the hybrids. One vector costs K·Q·(L + j⌈log₂ 2j⌉) bits; Q^d vectors; labels and masks
  polylog. Total (R + 1)·2^(O(l²)) = (R + 1)·2^(O((log N)^(2/3))). Correct.
- **How asymptotic** (script W4, with C = 8, three levels, A = 2): at log₂ N = 1,000 the
  switching bound already holds but the seed exponent (about 1,200) exceeds log₂ N; at
  log₂ N = 10,000 it is about 5,800 against 10,000. So the generator is non-trivial from
  roughly log₂ N of a few thousand on, earlier than the 2^(√log N) version of project 142
  with its K² > 18d(A + 3).

## 4. What this adds to 142 and 143

It keeps 142's bank queries and 143's linear dependence on the depth R, because the bank is
simplified on the generator's output coordinates before any layout is involved. The price
is the exponent (log N)^(2/3) instead of (log N)^(1/2), coming from j = Θ(l²) control columns.

## Script

`switch.py`: W1 the base hybrid; W2 the restriction law; W3 the column pigeonhole; W4
parameters.
