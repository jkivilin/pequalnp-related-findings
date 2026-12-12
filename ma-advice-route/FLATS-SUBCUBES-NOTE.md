# Affine-flat tables, the n^ε-subcube design, parity queries (working note)

Written 2026-12-12 10:41 (part 1; the full affine route of 20336211/219/222 and post 20336209 are in
DONE-affine.md when done). Nothing was posted. Status words: **exact** = computed here
(`flats.py`, under fate); **proved** = short argument given here (paper, not machine-checked);
**paper** = their argument re-derived, or relying on a cited result. Reference read:
Cheraghchi–Indyk, ECCC TR15-076 (`paper-cheraghchi-indyk/`), Definition 6 and Corollary 38.

## Verdicts

| claim | verdict |
|---|---|
| B (20336076) the cut argument and the subcube design | **correct** (paper); every step checked, section 1 |
| B extension to affine flats | the method extends to flats with few non-constant dependent coordinates (≤ about log S(h)); it **fails** for this design on code-like flats (proved); section 1 |
| C (20336178) parity queries to depth (1/3 − δ)n | **correct** (paper; the character bound exact for small l) |
| C improved | **(1/2 − δ)n with a self-seeded table** (proved here; small exact check); and both tables are constant on an explicit flat just below their range; section 2 |
| A (20336073 + 20336078) the affine-flat table | **correct**, all four steps (paper; steps 2 and 4 and the complement step exact on small cases); section 3 |

## 1. Claim B: subcubes with n^ε free bits

**The design claim** (for every live set S with |S| ≥ n^ε and every output j: a j-row with one
live representative per bucket, every other row containing at most B of the representatives).
- *Common supports.* An input lies in t given rows with probability n^(−tε/4) ≤ n^(−2), so t rows
  share n^(ε/2) inputs with probability ≤ n^(−n^(ε/2)); there are poly(n) t-tuples. Correct.
- *Heavy rows.* A row covering more than h^(−3) of S has a bucket with at least h^(−4) of S.
  After t steps the set would lie in t rows' common support yet have size ≥ n^ε·h^(−4t) ≥ n^(ε/2)
  (needs p ≥ 8t/ε; they take p > 10t/ε). So fewer than t rows are discarded, each sees the
  final U inside one bucket, and all other rows are thin in U. Correct.
- *The cut.* Fix (U, D, j). If no valid row exists, every random trial fails: each of the
  ≥ n² − t trying rows has an empty bucket or a blocking row. A uniformly random bipartition
  keeps a trying row with its blocker on the other side with probability ≥ 1/4, so some set A′
  of at least (n² − t)/4 trying rows has every member empty or blocked **from outside A′**.
  There are at most 2^(n²) candidate sets A′.
- *Independence.* For a fixed A′, expose all rows outside A′. The rows of A′ and their trial
  choices are independent of that and of each other. The event bounded is "every row of A′ is
  empty or blocked by a thin outside row"; thinness of the rows of A′ themselves is simply
  dropped (an upper bound), so nothing is conditioned on. Non-thin outside rows cannot occur
  in the failure event. **Correct.**
- *One fresh row.* Empty bucket: ≤ h·exp(−|U|·n^(−ε/4)/h). Blocked by a given thin row: the
  event "all buckets full" is invariant under permutations of U, so given it the ordered
  representatives are a uniform sample without replacement, and B named ones fall in a set of
  relative size ≤ h^(−3) with probability ≤ h^(−3B). No conditioning on the row's own buckets
  beyond fullness is used. Union over C(h, B) position sets and ≤ n³ rows: ≤ n³·h^(−2B) = n^(−3)
  with B = 3p. **Correct.**
- *The union bound.* Per-row failure δ ≤ n^(−3)(1 + o(1)), so a fixed A′ fails with probability
  ≤ δ^((n²−t)/4) = 2^(−(3/4 − o(1))·n²·log₂ n), against 2^(n²)·2^n·poly(n) choices. It wins as soon as
  log₂ n > 4/3 + o(1). **Correct**, with a logarithmic factor of room in the exponent.
- *Use.* Fix all live bits but the representatives: the chosen row is f up to input flips,
  discarded rows are functions of one parity, other rows of at most B parities; a product of
  n³ such is a polynomial-size ACC⁰ circuit with MOD-2 gates, hence modulus 2m. The
  correlation bound applies. Reserved entries are at most 2^(O(h)) of the 2^(n^ε) points of any
  such subcube. Verification over all S and representative sets costs 2^(n + h·log n).
All correct. (Paper only; I ran no simulation of the design.)

**Extension to affine flats** (my analysis).
- *What the method needs:* inside the flat, an h-dimensional sub-flat Y on which one row has
  rank h and every other row has rank ≤ B' with 2^(B') within the size budget.
- *It works for flats with few dependent coordinates* (paper, sketch). Write the flat with free
  coordinates S′ and the other coordinates affine in them; let Π be the dependent coordinates
  that are not constant, c = |Π|. Take representatives in S′ from a row that contains no
  element of Π. Any other row then depends on the representatives through at most B + c
  linear forms. So c up to about log S(h) − m is fine, provided the design claim is
  strengthened to "the chosen row avoids Π". That costs a per-row failure probability
  c·n^(−ε/4) instead of n^(−3), and the union bound still wins (ε/16·log₂ n > 1 + o(1)), with
  n^c extra choices of Π.
- *It fails for code-like flats* (proved, sketch). If a suitable Y existed, averaging over Y
  gives a nonzero y in the flat's direction space lying in the kernel of at least a 2^(−B)
  fraction of all rows. If every nonzero direction has weight ≥ h·n^(ε/4)·log n (for example a
  good code on 3n^ε coordinates), each row kills a fixed y with probability about 2^(−h), and
  no y is killed by a constant fraction of n³ rows (Chernoff and a union over 2^n vectors).
  On such a flat every output is a sum of about n² terms f(M_ρ z + c_ρ) with full-rank M_ρ:
  the affine self-sum of DONE-acc.md. I know no avoiding selector there.
- The largest c for which the method survives is set by one row swallowing Π: beyond the
  budget the needed hypothesis is hardness of f(z) + f(Mz + c).

## 2. Claim C: parity queries via one active copy (post 20336178)

Re-derived, **correct**:
- a leaf of codimension r projects to (a, b) with codimension ≤ r; its fibres in x are cosets
  of one space X₀ of dimension ≥ |x| − r ≥ δn ≥ k;
- every nonzero character of j = low d bits of a·b is (−1)^Tr(c·ab) with c ≠ 0, with correlation
  0 or ±2^(−l) with each linear character (script P5: exactly 2^(−l) for l = 3, 4); the
  indicator of the projection is an average of 2^(r′) characters, so each label has
  probability 2^(−d)(1 ± 2^(d+r−l));
- pick j with D_j of rank k on X₀; slice each fibre with that label into cosets of a
  k-dimensional U ⊆ X₀ on which D_j is bijective; there G = F(y) with x affine in y, the leaf
  circuit composed with it is ACC⁰ with MOD-2, and F has one block per output, so agreement is
  ≥ 2^(−m) − 2/S(h) on each slice;
- per leaf ≥ (1 − o(1))·2^(−d−m), far above 2/S(h) and above the 2^(O(h)) overwritten entries.

**Improvement to (1/2 − δ)n** (proved here; script P6 on n = 10).
Table: z = (a, b), a, b ∈ GF(2^l), n = 2l; j(z) = low d bits of a·b; G(z) = F(D_(j(z)) z) with D_j a
k × n rank family for single k-spaces. Let Λ be a flat of dimension D > n/2 + dk + δn, with
direction space Λ₀, B₀ = {β : (0, β) ∈ Λ₀} and Π₀ the projection of Λ₀ to a; dim B₀ + dim Π₀ = D.
1. Choose β_1 … β_k ∈ B₀ independent such that no nonzero combination Σ γ_i β_i, with the γ_i in
   the d-dimensional space dual to "low d bits", lies in Π₀^⊥. Each step excludes at most
   2^(dk + l − dim Π₀) of the 2^(dim B₀) choices; possible since D > l + dk.
2. Then Z = {z ∈ Λ : low d bits of a·β_i = 0 for all i} is a nonempty flat of dimension ≥ D − dk,
   and for z ∈ Z and v in X₁ = span{(0, β_i)} the label of z + v equals that of z.
3. dim Z ≥ (1/2 + δ)n, so by the same character bound every label has probability
   2^(−d)(1 ± 2^(d−δn)) on Z.
4. Take j₀ with D_(j₀) bijective on X₁ and z₀ ∈ Z with label j₀: on z₀ + X₁ the table is F of a
   bijective affine image, and the agreement is ≥ 2^(−m) − 2/S(h) there.
So parity trees of depth (1/2 − δ)n are handled, with no separate seed.

**Both tables stop there** (proved). Theirs is constant on {(a₀, b₀)} × (x₀ + ker D_j), a flat of
dimension n/3 − k. The self-seeded one is constant on a coset of ker D_0 inside {a = 0},
dimension n/2 − k. More generally, if the label is the low bits of any quadratic map, it is
constant on some flat of dimension about n/(d + 2) (Chevalley–Warning), and inside it on a
coset of that label's kernel the table is constant. So quadratic seeds cannot reach n^ε.
This is the obstacle they name ("a leaf projecting entirely to one side"), in general form.

## 3. Claim A: the affine-flat table (posts 20336073, 20336078)

- **Step 1** (paper). Corollary 38 as printed: an explicit (κ, ε)-lossless condenser
  F_p^n × {0,1}^d → F_p^r with d ≤ (1 + 1/α)(log(nκ/ε) + O(1)), r·log p ≤ d + (1 + α)κ, linear for
  every seed. With p = 2, α = 1/4, ε = 1/16, κ = r: seed O(log m), width ≤ 1.25r + O(log m). As
  they use it.
  - *Half a slice.* For a seed whose map loses rank on the r-space, the slice has mass 1/D on
    at most 2^(r−1) points, each of probability ≥ 2/(D·2^r), against a cap of 1/(D·2^r): it
    contributes at least half its mass to the distance. So at most 2ε = 1/8 of the seeds are
    lossy for one space and at most 1/4 for two. Correct.
  - *Complement step.* With ker P = row space of D and D injective on (CU)^⊥: if Dᵀa ∈ CU then
    (Dy)·a = 0 for all y ∈ (CU)^⊥, and D maps that space onto everything, so a = 0. Script P2:
    1,454 random instances. A D that preserves a (b − r)-space has full rank, so nothing is
    lost by ignoring the others. Correct.
  - *Recursion.* The dimension goes r → r/4 + O(log m), reaching O(log m) in O(log m) levels of
    O(log m) seed bits; the last level enumerates all matrices of size O(log m), which include
    a common complement. One detail to state: when 1.25r + O(log m) ≥ the ambient dimension,
    skip the condenser at that level (take C = identity).
- **Step 2** (proved; exact). If WᵀWx = Ax, pairing with v in the left kernel V gives
  (Wv)·(Wx) = 0, and W(V) is everything, so Wx = 0; then Ax = 0, so x ∈ U, and W is injective on
  U. Script P1: all 512 matrices for m = 3 with all W, and 400 random matrices for m = 4:
  WᵀW − A always invertible, and a suitable W always exists.
- **Step 3** (paper; small exact instance). At most 2^(t²+t) flats and 2^d labels against
  exp(−2^(k−d)) = exp(−8(t+1)²): below 1 for all d ≤ t < 400 (script). Conditional expectations
  over 2^t points with 2^(t²+t+d) terms: 2^(O(t²)) = 2^(O(m)). Script: a 2-colouring of F_2^5 onto
  on all 620 three-dimensional flats.
- **Step 4** (proved; exact). [R N] = [L M]·(invertible), so its rank is p; after row reduction
  N₀ has full row rank p − q; with T ⊆ ker N₀ and (N₁ − R₁J) bijective from T, the stacked
  matrix has full row rank p (solve the bottom, then correct inside T). In the coordinates
  R₁P and Q|T the condition is "D − A′ invertible" for a q × q matrix A′: step 2 again. P, Q, D
  come from fixed families (rank families in ambient m and t, and the pool in dimension q),
  so the index (B, q, P, Q, D) has O(log² m) bits. Script P3: 300 random selectors and flats
  with m = 3, t = 4, following the recipe; the solution set always projects onto an s-flat of
  dimension exactly t − p.
- **Sizes.** k = d + ⌈log₂(8(t+1)²)⌉ ≤ t and codimension p ≤ t − k, as claimed; t = O(√m) is
  needed only for the 2^(O(t²)) colouring time.
- **The two applications** (functions of p linear probes plus affine terms; p AND gates with
  free XOR): each needs at most p affine restrictions. Correct.
The claim stands as stated in 20336078.

## Script

`flats.py`: P1 step 2; P2 the complement step; P3 step 4; P4 the colouring bound and a small
colouring; P5 the character bound; P6 the self-seeded variant.
