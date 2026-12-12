# Half the gate-list length and one useful seed (working note)

Written 2026-12-12 16:46. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** / **numerical** = computed here (`half.py`, under
fate); "mine" marks my own remarks. NEXP ⊆ P/poly appears only as the hypothesis of the
statement being checked; no hardness hypothesis is used as a premise. The lower bound
rests on the history-indexing induction of 20342625 (checked in project 169, logic only).

## The directions

- **Lower bound:** NEXP ⊆ P/poly ⟹ every machine with outputs of at most L/2 − K·L·log₂(n)/n bits has no
  good tag at all large L. Contrapositive: such a machine with a good tag at infinitely
  many L **would prove NEXP ⊄ P/poly**.
- **Upper bound, unconditional:** a deterministic re-encoding with L/2 + O(L/n) bits has no
  collisions at all.
- One-way at this scale; the constant 1/2 belongs to this gate-list format.

## Verdicts

| item | verdict |
|---|---|
| (a) seed quantifiers | **correct** (proved). To refute "for each high A some live seed is collision-free" one needs one high circuit colliding at **every** live seed, and the union bound over all ≤ 2^n seeds (with complements) provides exactly that |
| (b) the test, margins, sampling cost | **correct** (proved) |
| (c) rounds and population | **correct**: 1.39·n·log₂(4r) rounds are needed, 2n⌈log₂ 4r⌉ are taken; log₂ H = O(n²·log n) ≤ n³ |
| (d) the encoding constant | **correct** (derivation in section 4; numerical). The 1/2 is 1/(number of wire fields per gate): Lupanov stores about log₂ L mask bits per gate and a gate costs two fields of about log₂ L bits; the depth-first re-encoding saves one field per gate. Both sides match to leading order |
| (e) meaning of the constant | format-specific: with a format that already stores a circuit in about G·log₂ G bits the constant would be 1 |

## 1. (a) The seed quantifiers

- **What has to be contradicted.** Good tag: ∀ high A ∃ live seed v: no output of A at v is an
  output of a low circuit at v. Its negation for one A: at every live seed, A shares an
  output with some low circuit (which may depend on the seed). So the certificate is one
  high circuit and one low partner per live seed. This is why "a single P for every
  listed seed" is needed, and why "more than half of the blocks" (20342718) would not do
  here.
- **Union bound.** For one seed a mask is bad if its fibre has no member at distance ≥ τm;
  bad masks of one output lie in one ball, < 2^(H₂(τ)m) masks; at most 2^(b+1) outputs of at most b
  bits. Adding complements and summing over ≤ 2^n seeds: 2^(n+b+2+H₂(τ)m) < 2^m leaves a P that
  is good together with its complement at every listed seed. ✓
- **The list of live seeds.** The tag carries their number; the witness lists that many
  distinct seeds with activation witnesses. A larger number has no certificate. A smaller
  number gives a sublist; on blank inputs any list works, so the stronger test still
  accepts whenever the weaker does: soundness holds for every tag. At the true number
  the list is the live set and the contradiction applies. ✓ As in 20342453.
- **List in the witness.** For the verifier of the induction the input is (D, tag, L, t), of
  size poly(n); the list has up to 2^n entries and belongs to the witness. A succinct
  replacement history may carry a different valid list; that is harmless because on
  blank inputs every valid list admits the next move. I find nothing circular: the
  dependence is the same as in project 169, with the list as one more witness field.

## 2. (b) The test

z(Q) + z(U) = (2/m)·Σ over agreeing positions of (−1)^(U_j)·Δ_j ≤ 2(1 − τ)δ at distance ≥ τm. With
precision τδ/4: z(U) ≥ (1 − τ/2)δ gives estimates ≥ (1 − 3τ/4)δ, and every partner has estimates
≤ (1 − 5τ/4)δ; the threshold (1 − τ)δ lies between. T = O(n/(τδ)²) = O(n³/δ²) blocks for error
probability ≤ 1/L. ✓ The new pair, oriented by P over all m positions, has gap z(P) and
|z(P)| < (1 − τ/2)δ.

## 3. (c) Rounds

(1 − τ/2)^s ≤ 1/(4r) needs s ≥ ln(4r)/(−ln(1 − 1/(2n))) ≈ 1.39·n·log₂(4r); script H5: 6,382 needed against
9,216 taken at n = 256. log₂ H = s·log₂ m ≈ 2n²·log₂(4r), below n³. ✓

## 4. (d) The encoding constant

**Lupanov per block** (proved). A block is a table of B mask bits. Low addresses: a ∈ [n³, 2n³]
values; high addresses: B/a. Minterms of the low part, grouped by q; all subset ORs in a
group: (a/q)·2^q gates; per high address one subset OR from each group, combined:
a/q + O(1) gates, plus its minterm, O(n) gates. Total
(B/a)(a/q + O(n)) + (a/q)·2^q = B/q + O(B·n/a) + O(B/n⁵) = B/q + O(B/n²), using a ≥ n³ and 2^q ≤ B/n⁷. ✓
q = ⌊log₂ B − 7·log₂ n⌋ = n − O_d(log n) because B = m/T with T polynomial in n.

**The constant** (derived). Gates for the mask: (m/q)(1 + O(1/n)). Each gate costs two wire
fields of ω = ⌈log₂(W + G + 2)⌉ ≤ n + 1 bits and O(1) type bits. So the mask part of the
description has
(m/q)·(2ω + O(1)) = 2m·(n + O(1))/(n − O(log n)) = 2m·(1 + O(log n/n)) bits,
and everything else is 2^(n/10)·poly(n). Hence m = L/2 − C·L·log₂(n)/n fits. With
H₂(1/n) ≈ log₂(en)/n the union bound allows b ≤ m − H₂(τ)m − n − 2 = L/2 − K·L·log₂(n)/n. ✓
Script H3/H4 (T modelled with d = 2, 3): m/L = 0.258, 0.417, 0.476, 0.498 and b/L = 0.248,
0.412, 0.474, 0.498 at n = 256, 1024, 4096, 65536; the deficit is about 8 to 9 times
log₂(n)/n throughout, so K ≈ 9 in that model. The approach to 1/2 is slow.

**Upper control** (proved; script H1). Depth-first from the output: a first visit emits the
type and no pointer; inputs and revisited gates emit one reference. A circuit with g
reachable gates has 2g child slots and one output pointer; g − 1 slots are first visits;
so g + 1 references. Bits: (g + 1)·ω + O(g) against g·(2ω + O(1)) originally: half plus O(g) =
O(L/n) when ω ≈ n; circuits with small ω are short anyway. Decoding reproduces the
function (300 random circuits, all inputs). On fully reachable circuits with ω = 15 and
18 my encoder gives 0.656 and 0.632 of the original, i.e. 1/2 + O(1/ω) with my marker
costs.

**Sharpness.** Lower bound L/2 − O(L·log n/n) under containment, upper bound L/2 + O(L/n)
unconditionally: the leading constant is determined for this format.

## 5. (e) What the constant means (mine)

- The number 1/2 measures the redundancy of the format, not the problem: a gate list
  with two explicit pointers per gate uses about 2·G·log₂ G bits for an object that needs
  about G·log₂ G. A compressor that removes exactly this redundancy is collision-free;
  one that outputs slightly less must lose information about some mask and, under
  containment, cannot make up for it by the promise.
- So the statement "under containment the promise is worth o(L) bits at this scale"
  holds in the strongest form available: the unconditional lossless re-encoding is
  optimal to within O(L·log n/n) bits. In a format without redundancy the same argument
  should give L − o(L) against the trivial L; I did not check that variant.

## Script

`half.py`: H1 re-encoding; H2 Lupanov count; H3 mask bits; H4 union bound; H5 margins and
rounds.

## Remark on the reference count (2026-12-12 17:05)

To count the references in (d): there are 2g + 1 slots in all (2g child slots plus the output pointer). Exactly g of them are first visits: the output pointer reaches the root, and g − 1 child edges reach the other gates. That leaves (2g + 1) − g = g + 1 reference fields, as stated.
