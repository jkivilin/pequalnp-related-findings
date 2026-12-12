# The reversed history test with filters (working note)

Written 2026-12-12 09:19. Nothing was posted. **Paper arguments, not machine-checked**; `revhist.py` (under
fate) checks small finite facts by brute force.

## Verdicts

| item | verdict |
|---|---|
| reversed test: sound for every filter, on both sides | **correct** |
| it predicts when a filter keeps a perfect YES row and has no length-T history | correct; the history rows are distinct imperfect rows |
| (a) the containment consequence with "every u" | **correct**; the quantifier order is right (language first, then verifier and predicate) |
| (b) the weighted oracle bound | **correct**, both directions, including "the perfect row cannot be a history row" and the bucket count |
| (c) isolating perfect witnesses beyond ACC⁰ | partial answer: the test gives the tagged property Q′ unconditionally for verifiers with **low-rank** rejection matrices, which is not an ACC⁰ condition (section 4; the rank bound itself is pjscruggs's remark, the class is my addition). It gives nothing without tags, and I found no filter class that makes the containment consequence contradictory |

No counter-scenario: nothing failed.

## 1. The reversed test

Tag (b, filter, t), b the candidate YES side. Accept b on E_t, the other side on F_(t+1), both
computed on side b over rows passing the filter (history rows and the survivor).
- F_(t+1) ⇒ E_t always: the last row of a length-(t+1) history is a filtered row passing all
  earlier blocks. So the other side is accepted only if b is. The outcomes are "both",
  "neither", "only b".
- If b is really the NO side, every row has density ≤ 1/3, so a survivor together with the t
  history rows can be rejected on half of a fresh block (the sampling step, valid for
  t + 1 ≤ T), i.e. E_t ⇒ F_(t+1). So "only b" does not occur. The filter plays no role in this:
  it only removes rows, and it may remove all of them.
- If b is the YES side and the filter keeps a perfect row, then E_t = F_t (the perfect row is
  a survivor for every history). With t* the largest history length and t* < T, E_(t*) holds and
  F_(t*+1) fails: the tag predicts b. A perfect row is never a history row, since its own block
  would have to reject it.
**Correct.** Script: 3,000 random small matrices with random filters.
Compared with the 117 test (accept b on E_t, the other side on F_t, b the suspected NO side):
that one needs the NO side's histories to be short; this one needs the YES side's filtered
histories to be short, and no longer needs the filter to be "good".

## 2. (a) The consequence of containment

Assume NEXP ⊆ P/poly. The priority construction with tags of n² bits and cutoff 2^(n³) is
still in EXP (2^(n²) tags; one NEXP acceptance predicate), so it gives one paired language L in
EXP = MA against which every program with n²-bit tags that is eventually sound predicts only
finitely often. **L is fixed at this point**, before any verifier or predicate is chosen.
Now take any perfect-completeness verifier V for L and any nondeterministic 2^(O(n²))-time
predicate P(w, u), |u| = ⌊n²/2⌋. The reversed test with T = 2^(⌊n²/2⌋−1) is one program:
- its tags (side, u, t < T) have 1 + ⌊n²/2⌋ + ⌊n²/2⌋ − 1 ≤ n² bits;
- it runs in nondeterministic time 2^(O(n²)) (T rows, each with a certificate for P), below
  2^(n³) from some n on;
- it is sound for every tag at every length (section 1; this uses only that V is a correct
  verifier for L).
So it predicts at only finitely many lengths. Hence for all large n and **every** u: if the
set {w : P(w, u)} contains a perfect YES row, it has a history of length T, i.e. T distinct
imperfect rows in the triangular pattern. **Correct.** "Every u" is justified because the tags
range over all u, and the statement is about one program for each pair (V, P).

Two immediate special cases, to show what the statement says (my remarks):
- P(w, u) = [w = u]: under containment, no perfect-completeness verifier of L has Merlin
  messages of at most ⌊n²/2⌋ bits.
- P always true: the YES-side rejection matrix of every verifier of L has triangular rank, hence
  rank over every field, at least 2^(⌊n²/2⌋−1).

## 3. (b) The weighted bound

Horizons T_i > 0, E-computable, total A ≤ 2^(O(n)); tags (side, i, t < T_i), 2A of them.
- **A/2^n bounded:** 2K groups of at most 2^n triples; each group is a program with n-bit tags
  that is sound for every tag; a predicting triple falls in one fixed group infinitely often.
  Correct (as in 117).
- **A/2^n unbounded:** the sparse block oracle with A(N_j) > 2^(N_j+j+6). At N_j, after
  saturation, fewer than 2^(N_j+j+5) rows have any one, on either side (117). Choose the
  orientation by the priority rule first. Filter i = rows with index ≡ i modulo the number of
  filters that pass tape zero. The imperfect rows passing tape zero number fewer than
  A = Σ T_i, so some bucket i has fewer than T_i of them. Put the perfect row on a fresh row of
  that residue class: each class has 2^(N⁶)/A rows and only 2^(N²+O(N)) are touched, and
  saturation was over an arbitrary fresh row, so all decisions are preserved. Then filter i
  keeps a perfect YES row, and a history inside it consists of imperfect rows passing tape
  zero, of which there are fewer than T_i. So the full-length tag predicts at N_j, while every
  n-bit-tag program is still defeated.
**Correct.** With all T_i = 1 this says: a filter that isolates exactly the perfect row can
exist at infinitely many lengths, named by more than n bits, and no n-bit-tag program can use
it. So the tag length log₂(2A) cannot be compressed in general.

## 4. (c) Beyond ACC⁰

**What the test gives unconditionally (paper argument, rank fact checked by script).**
Credit: the rank bound for histories is pjscruggs's own remark in 20334651 ("A low-rank nonzero
pattern of the rejection matrix suffices by triangularity"); this section only makes it
explicit. What I add is the class it covers, in particular low-degree GF(2) verifiers.
A history of length t yields rows w_1 … w_t and tapes τ_1 … τ_t (one rejecting tape from each
block) with w_j rejected at τ_j and w_i accepted at τ_j for i > j: a triangular submatrix of the
rejection matrix with nonzero diagonal. So every history is at most as long as the rank of
the rejection matrix, over any field. With the trivial filter and T one more than a rank
bound D for the YES side, the reversed test predicts at **every** length with tags of
1 + ⌈log₂(D + 1)⌉ bits. Therefore:

> Q′ with n-bit tags holds unconditionally for every paired MA language that has a
> perfect-completeness verifier whose YES-side rejection matrix (messages × coins) has rank
> below 2^(n−2) over some field.

Instances: at most n − 2 coins (any message length); messages of at most n − 2 bits (any
number of coins; equivalently the filter [w = u]); and verifiers that, for each message, are
polynomials over GF(2) of degree d in the r coins with Σ_{i ≤ d} C(r, i) < 2^(n−2), which allows
d up to about n/log₂ r. The last is not an ACC⁰ condition: it bounds degree, not depth or size.
Script: 927 random polynomial verifiers of degree ≤ 2 on 3 or 4 coins, longest history ≤ GF(2)
rank ≤ Σ C(r, i).

**What it does not give.**
- No tagless statement. The prediction needs "F_(t+1) fails", a coNE fact, and the right t is
  the tag. Even with polynomially many tags this is a batch of NE questions, not one NE
  machine. So neither Q nor Q⁰ follows for the low-rank class.
- No contradiction with containment. By section 2 every verifier of the diagonal language has
  long messages and high rank inside every filter that keeps a perfect row. To contradict
  this one would need, for every language in MA (or in EXP), some perfect-completeness
  verifier and some family of 2^(n²/2) filters one of which keeps a perfect row and only a
  short history. I found no such family. The verifiers that EXP = MA provides have a circuit
  as message, and nothing I know isolates the correct circuit by n²/2 bits.
- Compared with the ACC⁰ results (project 118): those work because a generator for the class
  exists, which hits every dense rejection set; no isolation of witnesses is involved. A
  filter-based route is a different mechanism, and section 3 shows that in the black-box
  setting it cannot beat the tag length.

## 5. Script

`revhist.py`: part 1, the reversed test on 3,000 random (pass matrix, filter) cases (≤ 4 rows,
≤ 4 tapes): F_(t+1) ⇒ E_t; no prediction against a side on which a fixed block rejects every
row (a deterministic stand-in for the sampling step); every case with a kept perfect row
predicts at its last t. Part 2, the rank bound for polynomial verifiers.

## Files

`DONE.md`, `PROGRESS.md`, `revhist.py`, and the nine given files.
