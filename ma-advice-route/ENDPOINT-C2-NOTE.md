# The sparse ball test at the endpoint C = 2 (working note)

Written 2026-12-12 23:10. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = built or computed here in exact arithmetic
(`endpoint.py`, under fate); **from memory** = a literature fact not fetched (the
Brun–Titchmarsh inequality; the linked notes were not fetched); "mine" marks my own
remarks. Unconditional. The post claims polynomials with a support bound, no
circuit construction and no separation; nothing more is assessed here.

## Verdict

**I found no error. The construction is correct**, and the exact cost
computation below shows that it already fits under the cap 2^(n²) at concrete
sizes (n = 64, 101, 128, 165, 293, 512, 549, 1024, 1061 among those tried), not only
asymptotically.

| item | verdict |
|---|---|
| (2) graphs over GF(q_r) | **correct** (proved; exact) |
| (3) **the single-chunk flags**; the identity Σ α_i·C(j, i) ≡ 1 | **correct** (proved; exhaustive on 2,538 cases; identity for j ≤ 400) |
| (4) **regrouping in the recursion** | **correct** (proved; the full recursion built as explicit terms for six small parameter sets and evaluated on every ball point) |
| padding, degree ≤ R − h, support ≤ 2^h·(charge) | **correct** (proved; exact on 22 bits) |
| (5) the cost p^t·(1 + O(1/log² n)) | **correct** (proved); exact values 1.51·p^t at n = 64 down to 1.18·p^t at n = 1024, so the O(1/log² n) constant is large |
| (1) **the simultaneous prime selection** | **correct** (proved, with Brun–Titchmarsh from memory): one p works for all s at once |
| (7) consistency with 211 A and 202 | **no conflict** |

## 1. Graphs

Coordinates are points (a, b) of GF(q_r)², a naming the group (m = r·B ≤ q_r groups) and b the
position in the group (size ≤ q_r). A graph of a polynomial of degree < r meets each
group at most once. Through j ≤ r points with distinct abscissas pass exactly q_r^(r−j)
such graphs, an odd number; through two points of one group none. So the graph
terms sum to [no repeated group] at weight ≤ r. Fitting R coordinates needs q_r ≥ R/(r·B). ✓

## 2. Flags inside one group

For an input with w ones in the group, occupying j chunks:
- the "exactly i occupied chunks" part of G_i is [j = i] (inclusion–exclusion over the 2^i
  sub-patterns of each i-pattern; each term allows ≤ i·B coordinates);
- the single-chunk part is α_i·C(w, i) if j = 1, and 0 if j ≥ 2 or the group is empty (C(0, i) = 0).
So G_i ≠ 0 forces w ≥ i, and Σ_(i=2..r) G_i = [j ≥ 2] + [j = 1]·Σ_i α_i·C(w, i). With α_i = 1 for even i, Σ_(even i ≥ 2) C(w, i) = 2^(w−1) − 1, odd for
w ≥ 2 and 0 for w = 1. Total: [w ≥ 2]. ✓ The mixed case (several ones in one chunk plus
other chunks) has j ≥ 2 and is caught by the first part alone. (Script E1, E2.)

## 3. Regrouping (the step asked about)

The correction is the XOR over nonempty sets Σ of groups and values i_Γ ≥ 2 (Γ ∈ Σ) with b = Σ i_Γ ≤ r of
Π_Γ G_(i_Γ)(x_Γ) · F_(r−b)(x on the unselected coordinates).
- On an input of weight ≤ r, a nonzero product of flags forces w_Γ ≥ i_Γ in each selected
  group, so at least b ones are in selected groups and **at most r − b on the
  unselected coordinates**. F_(r−b) equals 1 at every weight ≤ r − b on whatever coordinate set it
  is built on, with any grouping. So the factor is 1 whenever the flags are
  nonzero. ✓ The new grouping is irrelevant to this; only the weight bound is used.
- Dropping the tuples with Σ i_Γ > r loses nothing: their flag products vanish at weight ≤ r.
- So the correction equals Σ_(Σ≠∅) Π_(Γ∈Σ) [w_Γ ≥ 2] = 2^ρ − 1 for ρ repeated groups: odd iff ρ ≥ 1. With the
  graphs: 1 at every weight ≤ r. ✓
- Term format: the factors live on disjoint coordinate sets, so allowed sets
  add to ≤ b·B + (r − b)·B and degrees to ≤ b + (r − b). ✓
- Script E3: the recursion flattened into explicit terms for (N, B, r) = (18, 2, 2),
  (20, 2, 3), (13, 1, 3), (12, 1, 4), (14, 3, 3), (9, 1, 5) (up to 8,341 terms): the XOR
  is 1 on every input of weight ≤ r (3,547 inputs in all), and every term obeys
  |S| ≤ r·B and degree ≤ r.

## 4. Padding

A term "ones inside S" × g with |S| ≤ t·B ≤ h and deg g = d is replaced by (indicator of V) × g, V spanned by
the unit vectors of S and h + d − |S| vectors of weight t + 1 with disjoint supports outside S. On
the ball nothing changes (using any extra vector costs weight t + 1). The
indicator has degree R − h − d, the product degree ≤ R − h and support ≤ 2^(h+d). ✓
- Script E4 (R = 22, h = 4, t = 2, 109 terms): ANF degree exactly 18 = R − h, value 1 on the
  whole ball, support 700 ≤ 2,320.

## 5. Cost

- A flag G_i costs ≤ C(L, i)·2^i + L·2^i with L = ⌈q_r/B⌉ chunks; a drop b uses ≤ b/2 of the r·B groups:
  (C₁·√(rB)·q_r/B)^b ≤ (C₂·p·√(t/B)·√(t/r))^b using q_r = O(p·t/r). ✓
- b·ln(t/r) ≤ ∫ over [r − b, r] of ln(t/x), so along a path from t to s the factors √(t/r)^b multiply to ≤ e^((t−s)/2). ✓
- Total ≤ p^t·(1 + Σ_(j≥2) (C₃·√(t/B))^j) with t/B ≈ 1/log² n. ✓
- 2^h·n^(2t) ≤ 2^(n²−1) by the rounding condition, and (p/n²)^t = exp(O(t/n)) → 1. ✓
- **Exact (script E5).** With the least primes q_s ≥ R/(sB) (no asymptotic argument needed
  for a fixed n) and the recursion Cost(r) = q_r^r + Σ_b W_b·Cost(r − b) in exact integers, W_b the
  coefficient of x^b in (1 + Σ c_i·x^i)^(rB):

| n | t | rounding slack | log₂(support bound) − n² | Cost/p^t |
|---|---|---|---|---|
| 64 | 10 | 8.00 | −6.91 | 1.51 |
| 101 | 15 | 2.25 | −1.19 | 1.50 |
| 128 | 18 | 4.00 | −3.06 | 1.44 |
| 256 | 32 | 0.00 | **+0.79** | 1.33 |
| 512 | 56 | 16.00 | −15.36 | 1.24 |
| 1024 | 102 | 8.00 | −7.45 | 1.19 |

  So for n = 64 (R = 2²⁴, h = 3,968, t = 10) there is a polynomial of degree ≤ R − h, equal to 1
  on the radius-10 ball, with support ≤ 2^(n² − 6.9). It fails at n = 256, where n/log₂ n is an
  integer and the rounding condition has no slack, exactly as the post's
  condition predicts. (mine) The bound was computed, the polynomial itself
  was not built at this size.

## 6. Prime selection: one p for all s

- For s < t/2: Bertrand gives a prime in [R/(sB), 2R/(sB)], and s·ln(2t/s) ≤ 0.7t ≤ 1.4(t − s). ✓ No condition on p.
- For t/2 ≤ s < t: with z_s = R/(sB) − p (√X ≤ z_s ≤ p(t − s)/s), a prime in [p + z_s, p + C·z_s] suffices. If that
  interval has none, it lies inside a gap (a, a + g) between consecutive primes
  with g ≥ (C − 1)·z_s ≥ (C − 1)·√X and p ≤ a < p + z_s, so p ∈ [a − g/(C − 1), a].
- **Simultaneity.** The set of bad p (bad for at least one s) is therefore
  contained in the union, over prime gaps of length ≥ (C − 1)√X below 9X, of the
  intervals [a − g/(C − 1), a]. This union is indexed by gaps, not by s: a p that fails for
  several s is still counted once per gap it points to, and each gap is
  counted once. By Brun–Titchmarsh (from memory: an interval of length y has
  at most 2y/ln y primes) each interval holds O(g/((C − 1)·log X)) primes, and the gaps are
  disjoint with total length ≤ 8X: O(X/((C − 1)·log X)) bad primes. For C large this is a small
  fraction of the ≈ X/ln X primes in [X, 2X]. ✓ So a single p works for all s at once.
- Rounding: 2n − 2t·log₂ n ≥ 1 fails only when n/log₂ n is within 1/(2·log₂ n) above an integer: O(1) values
  of n per value of t, O(√X/log X) values in all, each owning O(√X/log X) primes: O(X/log² X). ✓
- p ∈ [(n + 3)², (n + 4)²) gives p ≥ n² + 6n + 9 ≥ R/(tB) = n² + (2 + o(1))·n, and p = n² + O(n). ✓

## 7. Consistency

- 211 A excludes covering for every fixed C < 2; its bound at C = 2 is 2^(−o(n)) and says
  nothing. No conflict.
- 202 gives threshold C = 3 inside the class invariant under within-block
  permutations. This construction is not in that class (graphs of
  polynomials single out coordinates), so C = 2 here does not contradict it;
  it shows the symmetric class is strictly more restrictive.
- The hub conjecture d4c291310ac9 is at C = 1 and is unaffected.

## Script

`endpoint.py`: E1 identity; E2 flags; E3 recursion as explicit terms; E4 padding
on 22 bits; E5 exact cost at real parameters.
