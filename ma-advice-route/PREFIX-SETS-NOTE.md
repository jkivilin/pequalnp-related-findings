# Two uniform prefix sets with equal test counts (working note)

Written 2026-12-12 15:24. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **paper** = statement read in a fetched paper (IKW
Theorem 11, read in project 158); **exact** = computed here (`prefix.py`, under fate);
"mine" marks my own remarks; **unsure** = not settled. NEXP ⊆ P/poly appears only as one side
of the equivalence being checked; no hardness hypothesis is used as a premise. The hub
proposal f0702db5ef18 was not available and is not assessed.

## The directions

Let Π(c) be: "for all sufficiently large n there are D, i, A, B as displayed".
- **Forward:** NEXP ⊆ P/poly ⟹ Π(c) for some c (compress + forcing + loss charging).
- **Converse:** Π(c) for some c ⟹ NEXP ⊆ P/poly (generator tests).
- So NEXP ⊆ P/poly ⟺ ∃c: Π(c). Showing that no such (D, i, A, B) exists for infinitely many n,
  for every c, **would prove NEXP ⊄ P/poly**. The equivalence is exact, so this is again a
  reformulation and not evidence either way.

## Verdicts

| item | verdict |
|---|---|
| (a) compress | **correct** (proved; counting and Vandermonde steps exact on small cases) |
| (b) forcing | **correct** (proved) |
| (c) loss charging | **correct** (proved; exact on 200 random runs) |
| (d) converse | **correct** (paper + proved): the generated gap is 0, the true gap is then ≤ 2/M ≤ 1/(2r) < 4/(3r) |
| (e) review question | **yes for the natural examples, and unconditionally whenever the remaining suffix is short** (mine, proved): gaps of 5/8 exist against all monomial tests of degree < i; tests that use D as data remove them; and no gap at all is possible when r − i ≤ n − O(log n). In general the question is the equivalence itself: **unsure** |

## 1. (a) Compress

- **Collision.** L = 8m⌈log₂ 2m⌉ gives L > m·log₂(L + 1) (script E1: m = 2..1999 and 10⁴..10¹²), so two
  different subsets of L atoms have the same integer sum vector. The constant coordinate
  makes them equally large; removing the intersection keeps sums and sizes, and both
  remainders are nonempty. All test counts are equal because sums are integers.
- **Vandermonde.** The bits of the first 2^(n+1) field powers have equal integer sums, hence
  Σ_(x∈A∪B) x^e = 0 in GF(2^r) for those e. If N = 2|A| ≤ 2^(n+1), the N×N Vandermonde matrix of the N
  distinct elements would annihilate the all-ones vector; it is invertible. So |A| > 2^n. ✓
  (script E2: in GF(16) none of the 9,948 sets of 2, 4 or 6 elements has its first N power
  sums all zero; in a toy with the first 8 powers no disjoint pair of size ≤ 4 has equal
  sums.) Zero-padding embeds prefixes of one length injectively.
- **Merge.** Deleting A and doubling B keeps total mass and every weighted test count at that
  depth. At most r + 1 weight levels, fewer than L atoms per level after merging, the
  support at most doubles per split: O(rL) merges per depth, O(r²L) in all. ✓
- **Transcript.** Masks, test values and field powers: 2^(O(n)) to write and check; the
  continuation densities are not part of it. ✓

## 2. (b) Forcing

- Candidate input: the census certificate and a message whose rejection circuit has a
  valid transcript ending with no accepted atom. Other input: the census only. The first
  implies the second for every tag.
- On YES the perfect message has an empty rejection circuit, so every valid transcript
  ends with no accepted atom, and valid transcripts exist for every guessed table (the
  collision step never fails). So on YES both tests agree for every tag, and an
  exclusive answer is always correct. ✓
- At the true count the table is exact. If on the NO candidate no message had such a
  transcript, the pair would predict; eventually it does not. On NO every rejection
  circuit has density ≥ 2/3. ✓

## 3. (c) Loss charging

- Value Φ = Σ w·F(x): unchanged by a split; a merge with deleted mass W changes it by
  −W·(E_A F − E_B F). Start: density of D ≥ 2/3. End: 0, since no final atom is accepted.
- Entropy Ψ = Σ w·log₂(1/w): +1 per split (total mass 1); a merge changes it by −2W (the A
  atoms leave, the B atoms double). Start 0, end ≥ 0, r splits: Σ W ≤ r/2.
- So Σ W·gap ≥ 2/3 with Σ W ≤ r/2 and W ≥ 0: some merge has gap ≥ 4/(3r), whatever the signs of
  the others. ✓ Script E3: both identities hold exactly on 200 random runs with r = 10.
- That merge supplies (D, i, A, B): disjoint, 2^n < |A| = |B| ≤ L ≤ 2^n·n^c, equal counts for every
  test. ✓

## 4. (d) Converse

With M = n^q ≥ max(size of D, 4r) and seed exponent below 1/(3q): for each seed the test
"complete x by the first r − i generated bits and evaluate D" has o(n) bits and runs in
2^(O(√n)) steps. Equal counts for every seed give E_A = E_B for the generated densities. For a
fixed prefix, v ↦ D(xv) is a circuit of size ≤ M, fooled within 1/M. So the true gap is at
most 2/M ≤ 1/(2r) < 4/(3r) (script E5), at the infinitely many n where a slice is hard. ✓

## 5. (e) The review question (mine)

- **Monomial tests allow large gaps** (proved; script E4). A = even strings, B = odd strings of
  length i (sizes 2^(i−1), take i = n + 1); all monomial counts of degree < i agree. Let D
  accept xv when x is even, or when v lies in a fixed third of the suffixes. Density 11/16
  ≥ 2/3, gap 5/8.
- **Tests with D as data remove this example** (proved; E4). x ↦ D(x·v₀) for one hardcoded v₀
  outside the third accepts all of A and none of B. In general a gap means that a random
  suffix separates the counts in expectation, so some fixed suffix does.
- **Short suffixes: no gap at all, unconditionally** (proved). If r − i ≤ n − O(log n), every suffix
  can be hardcoded, and the tests x ↦ D(xv) over all v force Σ_A F = Σ_B F exactly. So in any
  instance of Π the gap sits at a depth with more than n − O(log n) bits still to come.
  (With time 2^n a test can also compute F_i(x) exactly at such depths and compare it with a
  hardcoded threshold, which equalises the whole distribution of F on A and B.)
- **Long suffixes.** The test must produce the suffix from at most n bits in time 2^n, possibly
  depending on x and on D. Seeds for pairwise-independent choices of suffixes are longer
  than n, so only pseudorandom suffixes are available, and that is the converse. A gap
  that survives all tests therefore needs D to distinguish every suffix generator with
  n-bit seeds computable in time 2^n, also those that read D. Whether such D exist for
  infinitely many n is the equivalence itself. I have no unconditional argument beyond
  the short-suffix case.

## Script

`prefix.py`: E1 collision count; E2 Vandermonde; E3 bookkeeping; E4 the monomial example;
E5 converse arithmetic.
