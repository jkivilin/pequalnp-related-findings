# One last pair and a logarithmic retrieval bound (working note)

Written 2026-12-12 15:47. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = computed here over F₂ or in logarithms
(`lastpair.py`, under fate); "mine" marks my own remarks; **unsure** = not settled.
NEXP ⊆ P/poly appears only as a hypothesis of statements being checked; no hardness
hypothesis is used as a premise.

## The directions

Statement 1: "there is one D such that for every c, at infinitely many n, every balanced
m-sample of promised circuits of size ≤ n^c has an exact program of m + ⌊D·log₂ n⌋ bits".
Statement 2: "there is one A such that for every c, at infinitely many n, a program of
length ≤ n^A and time 2^(n^A) maps circuits to n^A bits with disjoint images on the two promises".
- **1 ⟹ NEXP ⊄ P/poly** and **2 ⟹ NEXP ⊄ P/poly** (the joint-output step: under containment,
  for every D, respectively A, there is a c for which the statement fails at all large n).
- **NEXP ⊄ P/poly ⟹ 1 and 2** (one constant-size classifier at the good lengths; one output
  bit).
- So each of 1 and 2 is equivalent to the separation. They are reformulations. What is
  new is the place of c: generically one pays about c·log₂ n bits above m (sections 2, 3),
  and statement 1 asks for a cost that does not grow with c.

## Verdicts

| item | verdict |
|---|---|
| (a) the joint-output step | **correct** (proved; arithmetic exact) |
| (b) the two common indices, and the retrieval bound m + (c + C)·log₂ n | **correct** (proved; the linear algebra exact on 400 toy instances). C is absolute but large (the unary counts alone are about 18·K·log₂ n bits at η = 0.1), and "eventually" starts late: the table argument needs w = ⌊η√(n/B)⌋ well above log₂ of the table count |
| (c) the lower bound m + (c − 1/2)·log₂ n − O(1) | **correct** (proved; the constant is about −3.3) |
| (d) their next target | a c-independent compression (statement 2) is exactly the separation; I see no partial version that is easier (section 4): **unsure** how to approach it |

## 1. (a) The joint-output step

- **Span.** Indicators [program outputs o] for programs of length, output length and log
  time ≤ n^H. A product of k = O(n⁴·log M) indicators carries k programs and k targets:
  O(n^(H+4)·log n) bits, below N = n^(2H+10) (script J1: n^13.1 against n^24 at H = 7); time
  2^(O(√N + n^H)) = 2^(O(n^(H+5))) < 2^N. The amplification and duality of 20341265 go through
  unchanged with δ = n⁻².
- **Exact matching.** The two laws annihilate the span, so for every such program and every
  output value the two probabilities are equal: the whole output distributions agree.
- **After conditioning.** Each law moves by its discarded mass in total variation, in total
  < 3δ = 3/n²; pushing forward through a program does not increase it. No dependence on the
  alphabet. ✓
- **Statement 2 for H > A.** The two conditioned laws live on opposite promises and their
  images under the program are within 3/n² < 1 in total variation, so the images
  intersect. ✓
- **Statement 1 with H = D + 6.**
  - Fewer than 2^(m+1)·n^D programs; each is right on b − 1 + b − 1 draws with probability
    ≤ ((1 + 3/n²)/2)^(m−2): expectation ≤ 8n^D·e^(3(m−2)/n²) (J1: equality of the two expressions).
  - Markov: more than 33n^D survivors with probability < 1/4 (the post's 32n^D ignores the
    factor e^(3(m−2)/n²) → 1; immaterial).
  - The survivors, hardwired, are one program of ≤ 33n^D·(m + D·log₂ n) = O(n^(D+1)) bits and
    time 33n^D·2^n printing their joint answers: inside the class for H = D + 6.
  - A maximal coupling of its two output laws gives a positive and a negative circuit
    with equal joint answers with probability ≥ 1 − 3/n²; each coincides with an earlier
    draw with probability ≤ (b − 1)·2n⁻⁶. Every survivor answers both alike and errs on one.
  - Total failure probability about 1/4 + o(1) (J1). ✓
**Correct.** So under containment, for every D there is c such that eventually some sample
defeats all programs of m + D·log₂ n bits.

## 2. (b) The retrieval bound and its two common indices

- **Hashing.** An injective evaluation point mod the first prime above n^(c+4) exists (m² pairs,
  ≤ n^c collisions each). Pair differences have at most m²(c + 5)·log₂ n prime divisors,
  fewer than n³ (script J4), so one of the first n³ primes q keeps the residues distinct.
  Only the point costs about c·log₂ n bits; everything after has absolute exponents.
- **Binning.** Pairwise independence gives Σ Var(t_i) ≤ m, so some affine map has
  Σ (t_i − m/B)² ≤ 3n. With w = ⌊η√(n/B)⌋: Σ |d_i| ≤ B + √(B·Σ(t_i − u)²)/w = O_η(B) by
  Cauchy–Schwarz; r_i = t_i − a_i ∈ [w, 2w). ✓
- **First index: the tables.**
  - For a subset of size t ∈ [a + w, a + 2w) a random table has at most 2^(a−t) ≤ 2^(−w) expected
    nonzero right-kernel vectors of the private block and 2^(t−a−h) ≤ 2^(−w) left-kernel vectors
    of the combined block (h = 3w). A witness is a set of XOR equations on disjoint bits,
    so conditional expectations are computable.
  - With weights doubled on bad subsets the total weight after L tables is at most
    J·(1 + 2^(1−w))^L. A subset bad on k tables has weight 2^k, so
    k ≤ log₂ J + 1.45·L·2^(1−w). With log₂ J = O(n/K) and w → ∞ this is below L/B = n²/B.
  - The B bins give B subsets, each bad on fewer than L/B indices: some index is good for
    all bins. ✓ It costs 2·log₂ n bits.
  - Script J3: the inequality holds at n = 10⁹ (5·10⁷ against 5·10¹⁴) and fails at n = 10⁶
    with K = 64, η = 0.1, where w = 2; so "eventually" needs 2^w ≫ L.
- **Second index: G.**
  - Full column rank of P_i makes its left kernel r_i-dimensional; full row rank of [P_i, H_i]
    makes y ↦ y·H_i injective on it. The images are subspaces U_i of F₂^h, described by a
    tuple of h×h generator matrices: at most 2^(Bh²) tuples.
  - A random Bh × (R + 1) matrix kills (2^R − 1)/2^(R+1) < 1/2 nonzero vectors of ⊕U_i in
    expectation; by conditional expectations some G kills fewer than (remaining)/2 in
    total, hence is injective on more than half of the remaining tuples. After Bh² + 1
    rounds none remain. The list depends on B, h, R only. ✓ Its index costs O(log n) bits.
- **Independence of the m rows** (proved; script J2, exact). A vanishing combination has, bin
  by bin, zero private part, so it lies in the left kernels; its shared part is u·G with
  u ∈ ⊕U_i, so u = 0, and injectivity on each bin gives zero. On 400 random toy instances
  with three bins the m rows of width m + 1 are independent whenever G is injective, and
  a payload reproduces random labels; a non-injective G gave dependent rows in 295 trials.
- **Payload** Σ a_i + R + 1 = m + 1 bits. Metadata: the point, the index of q, the affine map,
  the unary counts, two indices: (c + C)·log₂ n.
- **Rebuild time.** 2^(O(n/K)) for the tables up to the chosen index, 2^(Bh² + R) = 2^(9η²n + o(n)) for
  the G list: within 2^n for large K and small η. ✓ (J3.)
**Correct.**

## 3. (c) The lower bound

Fix m − 2 keys. For a balanced pattern on them let its pool be the programs realising it.
For two further keys y ≠ z the sample with y positive and z negative is balanced, so some
program of the pool separates them: the answer columns of the remaining keys are distinct,
and the pool has at least log₂(2^(n^c) − m + 2) ≈ n^c programs. Pools of different patterns are
disjoint, and there are C(m − 2, b − 1) ≈ 2^(m−2)/√(πm/2) patterns. So more than 2^(m−2)·n^c/√(πm/2)
programs are needed: length ≥ m + (c − 1/2)·log₂ n − O(1). ✓ Script J5: the difference is −3.33
at three parameter choices.

## 4. (d) Where this leaves the question (mine)

- For arbitrary keys the cost of exact classification is m + (c ± O(1))·log₂ n: the excess
  over m is the logarithm of the key length. That is the price of telling keys apart.
- Under containment the promise does not remove this dependence on c: for every D some c
  defeats m + D·log₂ n bits. Under separation the cost is O(1). Again there is no middle.
- Statement 2 asks for a c-independent "fingerprint" of n^A bits that separates the two
  promises. Any such map is a deterministic classifier with arbitrary decoding, so its
  existence at infinitely many n for every c is the separation itself. A weaker target
  would be a fingerprint for one restricted verifier or gate class; the proposal text
  mentions this, and existing short hitting lists already give it for classes with known
  generators. I have nothing beyond that.

## Script

`lastpair.py`: J1 joint-output arithmetic; J2 the linear algebra of the retrieval rows;
J3 counts and exponents; J4 bad primes; J5 the lower bound.
