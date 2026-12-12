# Sparse incidence lists from Hilbert functions (working note)

Written 2026-12-12 22:09. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here over GF(2) on small sets
(`hilbert.py`, under fate); **light** = read through, found consistent; "mine" marks
my own remarks. The lemma and the linear-size-path result are unconditional
(the latter under a stated restriction on schedules); the individual-bit
extension is **conditional** on NEXP ⊆ P/poly through project 204's argument, reused
as checked there.

## Verdicts

| item | verdict |
|---|---|
| (1) the Hilbert-function inequalities | **correct** (proved; exact on 300 sets up to 8 bits) |
| (2) **the common information set argument** | **correct** (proved; the key inequality exact on 398 cases; the lemma exhaustive at n = 4) |
| (3) **the use on rare classes: "among blanks"** | **correct**: 2^(−0.2642r) among blanks; see section 3 for how the conversion works |
| (3) lists, splice and the count .27 + .17 + .03 + .25 | **correct** (0.7191 < 1) |
| (4) the individual-bit extension | **correct** (numbers recomputed; no new circularity) |
| size of the constants | finite but astronomically small (mine): for d = D = 1 the required bias is below 2^(−10¹⁷) |

## 1. Hilbert-function inequalities

- Upper bound: H_A(t) ≤ Σ_(i≤t) C(n, i), and (1 − z)·Σ_t z^t·Σ_(i≤t) C(n, i) = (1 + z)^n. ✓
- Split at a coordinate into sections of sizes a ≥ b. Restriction to the larger
  section is onto its degree-t space; the kernel contains g·(literal of the
  smaller section) for g of degree ≤ t − 1 on the smaller section. So H_A(t) ≥ H_large(t) + H_small(t − 1) and
  F_A ≥ F_large + z·F_small. ✓
- a^λ + z·b^λ ≥ (a + b)^λ for a ≥ b ≥ 1: with v = a/b ≥ 1 it reads (v + 1)^λ − v^λ ≤ z; the left side decreases in v
  (λ < 1) and equals 2^λ − 1 = z at v = 1. ✓ The induction always puts the larger section
  first, so v ≥ 1 holds. Base: one point, F = 1.
- Script H1: 300 random sets on 3 to 8 bits, six values of z, every coordinate
  and degree; the scalar inequality for all 1 ≤ b ≤ a < 60.

## 2. The common information set

- **Minimiser.** Φ(B) = F_B/|B|^β over nonempty B ⊆ C. From |B|^(λ−β) ≤ Φ(B) ≤ Φ(C) ≤ (1 + z)^n/|C|^β one gets density ≥ 2^(−βh/(β−λ)). ✓
  B depends on C, z, β and the field only, not on the predicates.
- **Embedding.** g ↦ f_i·g maps degree-t functions on B_i = B ∩ {f_i ≠ 0} injectively into degree-(t + D)
  functions on B that vanish off B_i (well defined because f_i vanishes on B \ B_i;
  injective because f_i ≠ 0 on B_i; reducing to multilinear form does not raise
  degree). ✓
- **One information set.** Pick S ⊆ B with |S| = H_B(t + D) on which restriction of the whole
  degree-(t + D) space is injective. The image of the i-th embedded subspace is
  injective on S and lives on S ∩ B_i, so H_(B_i)(t) ≤ |S ∩ B_i|. Each point of S lies in at most L sets:
  Σ_i H_(B_i)(t) ≤ L·H_B(t + D). ✓ Using the same S for all i is what makes the overlap count work.
- **Weights.** Σ_i F_(B_i) ≤ L·z^(−D)·(1 − z)·Σ_t z^(t+D)·H_B(t + D) ≤ L·z^(−D)·F_B, and minimality gives F_(B_i)/F_B ≥ (|B_i|/|B|)^β. ✓
- **Fields.** Nothing above uses F₂. The Hilbert function is unchanged under
  field extension, so a union of tests can be replaced by one generic
  combination over a large enough extension without changing B. ✓ (The
  minimiser may differ between characteristics; the post says "one field".)
- Script H2: Σ_i H_(B_i)(t) ≤ L·H_B(t + D) for 398 random sets and families (D = 1, 2; 3 to 6 bits), every t;
  equality occurs. Script H3: n = 4, 25 random C, every nonempty subset
  searched for the minimiser, four (z, β): the density bound holds (with
  equality in some cases) and Σ Pr_B[E_i]^β ≤ L·z^(−D) for 2,998 random families.

## 3. Rare classes: how "among blanks" comes out

- The lemma is applied in the cube of all 2N bits to the largest advice
  class C. Blanks have density 2^(−r) there, the selected blanks 2^(−r/8) of them, the
  class 2^(−r/8) of those: h = 1.25r, **including** the r bits of the blank constraint.
- The lemma returns B ⊆ C with density ≥ 2^(−h·β/(β−λ)) in the cube. With β = 1/2, z = 1/256: λ = 0.005625,
  β/(β − λ) = 1.01138, so 2^(−1.2642r) in the cube.
- B consists of blanks, and blanks are exactly a 2^(−r) fraction, so among blanks
  B has density ≥ 2^(−0.2642r) ≥ 2^(−.27r). ✓
- So the conversion is only "divide by the density of blanks". The lemma's loss
  is multiplicative on the whole ambient deficit, λh/(β − λ) = 0.0142r, which is affordable
  because the ambient deficit is O(r) and λ is small. (The brief's 1.0058 is λ/1
  rather than β/(β − λ); the right factor is 1.0114, still within .27.) A deficit much
  larger than r would not survive this step.
- Lists: unlisted incidences ≤ Σ_(Pr<τ) Pr ≤ √τ·Σ Pr^(1/2) ≤ √τ·2dN·256^D < 10⁻⁴N; total list length ≤ 2dN/τ, so ≤ .02N long lists and
  ≤ .01N positions with miss probability > .01: at least .97N remain. ✓
- One list P on ≥ .97N/(T + 1)^k positions; bias < .5/(T + 1)^k gives codimension ≤ k·log₂(T + 1) + 2. ✓
- Here the lists are fixed (not bit-dependent) and misses play the role of
  errors: expected missed basis positions ≤ .01r, half the class has ≤ .02r, record
  (H₂(.02) + .02)r = .1614r. Two members with the same record have no miss on any changed
  position, so each path reads them only inside P. ✓
- y: P has ≤ k intervals of ≤ N/(100k) probes; per draw ≥ 1 − .01 − 2⁻¹⁰ − .001 = .988. ✓
- Count: .27 + .17 + log₂(1/.98) + .25 = .7191 < 1; the border nodes of the ≤ k intervals of P cost 2k⌈log₂(size + 2)⌉. ✓

## 4. Individual bits

- h = J·r + o(J·r): density among blanks ≥ 2^(−0.01138·Jr) ≥ 2^(−.012Jr). ✓ (Same conversion.)
- Drops: ≤ 2·10⁻⁵·JN long lists and ≤ 10⁻⁴·JN high-miss positions, below .001JN; fewer
  than .01J regions lose more than .1N. ✓
- A segment of ≤ N/J² probes is listed at ≤ N/(τJ²) positions; exclusion ≤ kJ·N/(τJ²) = kN/(τJ) = o(N). ✓
- No masks, so the bias is 2η and the condition is η·(K + 1)^k → 0, i.e. F > 6B·k with k
  a constant depending on d and D only: fixed before F, no circularity. The
  conditions W·η² ≫ J·r of 204 disappear. ✓
- Record (H₂(.002) + .002)·Jr = .0228·Jr < .024·Jr; y sampling 2^(−O(k·r)) = 2^(−o(Jr)); lift .98·Jr − o(Jr); .98 − .012 − .024 = .944 > .87. ✓

## 5. Remarks (mine)

- **Constants.** τ must satisfy 2d·256^D·√τ < 10⁻⁴, so for d = D = 1: τ ≈ 4·10⁻¹⁴, k ≈ 3·10¹⁵, T ≈ 10¹⁸, and
  the matrix needs bias below .5/(T + 1)^k ≈ 2^(−1.6·10¹⁷). The rate r/N and the exponent r/(8k) in
  the size bound are correspondingly tiny constants. The statement 2^(Ω_(d,D)(N)) is
  correct; the constant is not of practical size.
- **Closing caveat of the post** (noted): the hypothesis is about membership
  predicates; testing equality of a parity-computed segment name with an ID
  can need degree about the name length, so the result does not cover
  schedules given by names of low-degree bits.

## Script

`hilbert.py`: H1 Hilbert-function inequalities; H2 information-set inequality;
H3 the lemma at n = 4; H4 numbers.
