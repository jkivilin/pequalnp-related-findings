# Preprocessing certificates with unrestricted cross-row decoding (working note)

Written 2026-12-12 14:29. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = integer / base-2-logarithm arithmetic
(`certs.py`, under fate); "mine" marks my own additions; **unsure** = not settled. No
hardness hypothesis is used.

## Verdicts

| item | verdict |
|---|---|
| (a) the theorem: no scheme works if every accepting preprocessing branch probes ≤ k distinct positives in each row | **correct** (proved step by step; all parameter inequalities exact for n = 4..64) |
| the last paragraph (≥ ⌊B/(2T)⌋ disjoint fresh sets per failed target; one "no" with ≥ ⌊B/(2TQ)⌋ witnesses in each of ≥ (M − m)/Q rows) | correct (proved) |
| (b) can the many disjoint large certificates be ruled out? | **not by this condition alone** (mine, proved): natural tests have them. What I can add: a decoder-side necessary condition (section 3.2), and a scheme showing that the per-row bound k is not the source of hardness: if all rows are dense, a scheme with **one** positive per row and branch wins (section 3.3). The general case at depth T: **unsure** |

## 1. (a) The argument

- **W(∅).** Summing over records, targets, advice and first-positive slot sets:
  2^Q·M^m·2^(sm)·β^(−m)·(1 + 1/α)^P. P/(mα) = (2^s + 1)/2^d ≤ n⁴ + 1 (exact). Per target the exponent
  is at most 1 + ⌈5a/2⌉ + s − 4n⁴ − 4a + 1.443(n⁴ + 1), about −2.56·n⁴ (script A1: −734 at n = 4,
  −173,482 at n = 16). So W(∅) < 1/4 with enormous room. ✓
- **Contained edge.** α-exponent 0 and ρ ≥ m: the term is ≥ 1. ✓
- **The rule and heredity.** Legality is hereditary by definition. A frozen path keeps its
  positives in S and its negatives at zero, so every yes stays true on "S, zero elsewhere".
  A "no" stays true: an accepting path on the final base has positives inside S (legal with
  the earlier commitments by heredity) and negatives outside S, so it was eligible when the
  question was asked. |S| ≤ H, W(S) ≤ 1/4 + C·H = 1/2. ✓
- **Fewer than m successful targets.** Schedules range over all records, so m successful
  runs on the base are a retained schedule whose edge lies in S, giving W(S) ≥ 1. ✓
- **Loads.** Σ_x load(x) = Σ_E |E|·term ≤ P·W(S) ≤ P/2; heavy cells ≤ 2HPβα^k, which is B·2^(−367) at
  n = 4 and B·2^(−27,567) at n = 16 (script A2; uses k·d ≤ r − 4n⁴ − 16a). ✓
- **Light fresh sets.** For A ⊆ S and F' ⊆ F (≤ k light cells of one row), a term changes only if
  E meets F', by a factor ≤ α^(|F'∩E|)·β ≤ α^k·β (one new row at most), and term_E(A) ≤ term_E(S).
  So W(A ∪ F') − W(A) ≤ βα^k·Σ_(x∈F') load(x) ≤ C|F'|, and every subset of S ∪ F is within the
  bound. ✓ (The answer to the brief's question: yes, a term gains at most one row, and
  α^(|F∩E|) ≤ α^k.)
- **The dense row.** Zeros of row i: heavy cells, frozen probes (≤ H) and the decoder's cells
  on the base for all advice (≤ 2^(2s+1)); in total below B (script A2). With an unchanged
  record every run of decoder i replays and fails. Frozen witnesses survive, so the first
  changed answer is a "no" turned "yes" by a path whose new positives F lie in row i, are
  light and are not frozen probes. If |F| ≤ k, that path was consistent and legal at the
  time (S_j ∪ F ⊆ S ∪ F), so the rule would have said yes. Hence |F| > k: an accepting branch
  with more than k positives in one row. ✓ The dense completion itself is never required
  to be legal, as they say.
- **k.** k = 1.000·r/s at n = 4, 1.046 at n = 16, 1.005 at n = 64 (script A3). The scheme of
  project 147 puts ⌈r/d'⌉ > k positives per copy, and n copies, in its helper row, so it is
  outside the class; and this legality family does not have the property that scheme
  needs (a reserve of more than k cells in a row being jointly legal). No conflict with
  note 147.
**Correct.**

## 2. The last paragraph

Each changed-answer trace has ≤ T new positives in row i; turning them into zeros and
refilling keeps the row dense for ⌊B/(2T)⌋ rounds (the other zeros are o(B)), and each round
yields a fresh set disjoint from the earlier ones, each flipping one earlier "no" on the
base by itself. Pigeonhole over Q questions, then over rows. ✓ (script A4: 2^3839 witnesses
per question at n = 4.)

## 3. (b) The wide certificates (mine)

### 3.1 The condition alone is not contradictory

A test "some row of a group G has an aligned block of w cells, all ones" (w ≤ T, w > k) is
false on a sparse base, and each row of G offers U/w disjoint witnesses. So tests with
≥ B/(2TQ) disjoint witnesses of more than k positives in each of many rows exist at depth
T. Against the rule of the post such a test is answered yes (a block is planted) as long
as planting is legal; the paragraph's "no" arises only where every witness is illegal.
So a contradiction would have to use why they are illegal.

### 3.2 A decoder-side consequence (proved)

Let e_i(E) be the number of positives of E in row i outside S.
**Lemma.** For a winning scheme and every failed target i,
Σ_E term_E(S)·α^(e_i(E)) > ⌊B/(2TQ)⌋ / (4Hβ), and in particular some schedule has
e_i(E)·d > r − 4n⁴ − 10a − 4s − 3, so e_i(E) > k.
*Proof.* For a fresh set F in row i put Δ(F) = β·Σ_(E∩F≠∅) term_E(S)·α^(|F∩E|). As in section 1,
W(A ∪ F') − W(A) ≤ Δ(F') ≤ Δ(F) for A ⊆ S, F' ⊆ F, so S ∪ F is legal when Δ(F) ≤ C. For disjoint
F_1, …, F_ν in row i and a fixed E, Σ_l α^(|F_l∩E|) over the l with F_l ∩ E ≠ ∅ is at most
α^(e_i(E)) (α ≥ 2). So Σ_l Δ(F_l) ≤ β·Σ_E term_E(S)·α^(e_i(E)). If this were ≤ ν·C, some F_l would be
legal, and the "no" it flips would have been a yes. With ν = ⌊B/(2TQ)⌋ and Σ_E term_E(S) ≤ 1/2
the bound on e_i follows (script A5: e_max ≥ 296 against k = 256 at n = 4). ∎
So the certificate condition can be moved to the decoders: for every failed row some
family of m decoders must, on some answer pattern, discover more than k new ones in that
row. This gives a second restricted class with a lower bound: **schemes whose schedules
discover at most k new positives in any single row** — with no restriction on the
preprocessing at all. It is a real restriction: a decoder that probes its own row more
than k times violates it on the all-ones pattern. So it does not close the general case.

### 3.3 The per-row bound is not where the hardness is (proved)

**All rows dense.** Put L = ⌊n/4⌋ + 1 and split the rows into groups of g ≤ T/L rows. For a
group, the L-tuples of columns that are all zeros in some row number at most g·B^L < U^L
(since log₂ g ≤ a < 4sL). So some L-tuple has a one in every row of the group. The test
"some tuple with prefix p has a one in every row of G" has depth ≤ g·L ≤ T, and each accepting
branch probes **one** positive per row. A prefix search finds the first good tuple with
L·r questions per group; in total 2^111 ≤ Q = 2^128 at n = 4, 2^6174 ≤ 2^8192 at n = 16 (script
A6). The decoder reads its group's tuple from the record, probes L ≤ 2^s cells and outputs
a one. No advice is used.
**Dense or all-zero rows.** First find the number of dense rows of the group by a search on
"some tuple covers at least τ rows", then the tuple. Still one positive per row.
So within the class of the theorem a scheme wins as soon as the eligible rows are known,
or the other rows are empty. The lower bound lives entirely on rows that are neither:
on the base they carry a few ones (the set S), which is what makes covering tests
ambiguous. Likewise a single known dense row needs only r questions with one positive
each. The quantity that matters is Q < M: fewer record bits than rows, with unknown
eligibility.

### 3.4 What I could not do

- Rule out wide certificates in general: for that the rule would have to answer yes to
  wide tests without a legal planted witness, and then keep the record predictable when
  the chosen row is made dense. In the language of note 147 these are the refused
  branches that become live when their missing positives lie in one row; they can be
  killed by zeros only when a small hitting set exists, and wide means it does not.
- Construct a winning scheme at depth T. The covering tests of 3.3 are defeated by a few
  decoy ones per group (two private rows per column of the best tuple), so some new idea
  for telling dense rows from decoys within depth T would be needed, and a path sees
  only T cells.

## Script

`certs.py`: A1–A6 (parameters of the post; the lemma's threshold; the all-dense scheme).
