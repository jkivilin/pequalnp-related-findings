# Avoiding a word in affine-payload samplers; the low-rank span lemma (working note)

Written 2026-12-12 17:12. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **paper** = statement read in a fetched paper; **exact** =
computed here by enumeration (`affine.py`, `lemma174.py`, under fate); "mine" marks my own
additions; "from memory" marks facts not looked up; **unsure** = not settled. NEXP ⊆ P/poly
appears only inside claim 3; no hardness hypothesis is used as a premise. Fetched:
`paper-viola-d/` (Viola, Theorem 2 read).

## Verdicts

| item | verdict |
|---|---|
| (a) claim 1, the minor test for (h+1)d < n | **correct** (proved; exact on 200 instances) |
| (b) claim 2, the tight example | **correct** (exact, n = 3..9) |
| (c) claim 3, hitting lists ⟹ separation | **correct** (proved); one direction only |
| (e1–e3) addendum 1, the histogram selector for h = O(n) | **correct** (paper + proved). The error per point is ε or 2ε depending on how "ε-fools" is normalised; either way the final bound is below 3/4 |
| (f1) addendum 2, the lemma | **correct; I could not break it** (proved; exhaustive checks on 400 families with every internal claim asserted). The bound D·d is attained |
| (f2) the selector for k > (h+1)² | **correct** (proved; exact on 60 samplers) |
| (d), (e4), (f3) codimension beyond the thresholds | answered in part by their own addenda; my additions: a general-degree extension by low-degree left-kernel vectors (proved, exact), and the reason the span method stops at about h² (section 6). Below quadratic: **unsure** |

## 1. (a) The minor test

- M(u) has rank h and y + p(u) ∉ im M(u), so [M(u) | y + p(u)] has rank h + 1 and some
  (h+1)×(h+1) minor is 1 at u.
- The minor is a sum of products of h entries of M and one entry of y + p: degree ≤ (h+1)d.
  (With p constant it is ≤ hd.)
- A function that is not identically zero and has a multilinear representation of degree
  ≤ D is 1 on at least 2^(−D) of the cube; reduce r_i² = r_i first.
- Where the minor is 1, y + p(r) ∉ im M(r), so the sampler cannot print y whatever the free
  wires do. So Pr[output ≠ y] ≥ 2^(−(h+1)d) > 2^(−n); a bypass of density below 2^(−(h+1)d) − 2^(−n) is
  tolerated. ✓
- Script Y1: 200 random instances (5 to 8 tape bits, h ≤ 2, d ≤ 2): the minor exists and y is
  outside A(r) on at least twice the guaranteed fraction.

## 2. (b) The tight example

h = n − 1, d = 1: rows e_i + r_i·e_(i−1) and r_n·e_(n−1), offset r₁·e₁. Script Y2 (n = 3..9, all tapes): rank
n − 1 everywhere; the zero word is outside A(1ⁿ) and inside A(r) for every other tape; the
honest wires print zero with probability exactly 1 − 2^(−n). So at (h+1)d = n "any word outside
one local image" can be heavy. ✓ (A different word, e_n, is safe here; see section 6.)

## 3. (c) Hitting is different

With h = 1, p = 0, M = (1, r₂, …, r_k)ᵀ and v = ¬Q the zero word is printed exactly when Q holds.
A list of tapes, generated in 2^(O(n)) time from n and c alone, that contains for every such
sampler with a heavy word a tape printing it, hits every Q of density ≥ 1 − 2^(−n) of that
size. With Q the OR of n copies of the rejection circuit of a message (density
≥ 1 − 3^(−n) on the NO side): the perfect message has Q ≡ 0 and survives the list; at good
lengths every false message is hit. The pair "some message survives the list" on the
candidate side against "true" on the other is sound and, on NO at good lengths, active.
- **Direction:** such lists at infinitely many n (for one sufficiently large c) ⟹ NEXP ⊄ P/poly.
  The post claims only this direction, and so do I.
- So for this class avoiding is unconditional (section 1 with (h+1)d = 2) while hitting
  would separate.

## 4. Addendum 1: the histogram selector

- **Theorem 2** (read): if Y₁, …, Y_d independently ε-fool degree-1 polynomials, their sum
  ε_d-fools degree-d polynomials with ε_d = 16·ε^(1/2^(d−1)); seed length O(d·log n + d·2^d·log(1/ε_d)).
  At ε_d = 2^(−h−3) this is O_d(log n + h). ✓ With h = O(n) and d fixed, enumerating z and seeds
  costs 2^(O(n)).
- **Point indicators.** 1[F = y] = 2^(−(h+1))·Σ_S (−1)^⟨S, F + y⟩ and every ⟨S, F_z⟩ has degree ≤ d. The
  2^(h+1) terms each move by at most the sign error, so each point probability moves by at
  most that error: no exponential loss. If "ε-fools" bounds the acceptance probability
  rather than the sign expectation, the sign error is 2ε. ✓
- **The choice.** The estimated histograms are empirical distributions, so their sum over
  z has total mass exactly 2^h on 2^(h+1) prefixes; some prefix has mass ≤ 1/2. Its true total
  Σ_z Pr[F_z(r) = y] is ≤ 1/2 + 2^h·ε = 5/8 (or 3/4 with 2ε). The sampler with adaptive hidden
  wires prints the prefix only if F_z(r) = y for z = v(r), so its probability is at most
  that sum. ✓ Far below 1 − 2^(−n).
- It needs d·2^d·h = O(n) for the time bound, so d is at most about log(n/h).

## 5. Addendum 2: the lemma and the quadratic selector

**The lemma** (proved; I tried to break each step).
- dim W_i = dim V_i − dim V_(i−1): W_i is the image of the annihilator of V_(i−1) under φ ↦ φ∘C_i, and
  its dimension is that of C_i(U) modulo V_(i−1). ✓
- For a member u of rank ≤ D: if a form of W_i is nonzero at u then C_i u ∉ V_(i−1); V_(i−1) contains
  the earlier columns of this same A(u), because u ∈ U; so column i raises the rank of
  A(u). At most D such i. ✓ (The point raised in the brief is fine: V_(i−1) being the span
  over all of U only makes it larger.)
- Vandermonde: the unknowns are the coordinates of f_i ∈ W_i ⊗ K, in number Σ dim W_i = dim V_last
  > De; the equations are D identities between K-linear forms in e variables, De scalar
  equations. So a nonzero solution exists. At a low-rank u at most D of the f_i(u) can be
  nonzero and they satisfy D Vandermonde equations with distinct nodes: all vanish. ✓
- A nonzero f_i has a nonzero binary component g in a field basis; f_i(u) = 0 for binary u
  forces g(u) = 0. So ker g keeps every low-rank u and has dimension e − 1. ✓
- At most d restrictions; each step is linear algebra over a field with about as many
  elements as columns. Polynomial time. ✓
- **Exhaustive tests** (script Z1). 400 families (k ≤ 9 rows, d ≤ 5, up to 6 columns, D = 1, 2;
  random, sparse, and with planted low-rank members), with all u enumerated: the returned
  space has dimension ≤ D·d and contains the column space of every member of rank ≤ D; the
  kept parameter space contains every such u; the three internal claims above are
  asserted at every step and never fail; 404 restriction steps occurred. The returned
  space can be larger than the true span (by up to 9 dimensions in these runs): it is an
  upper bound, as claimed, not the span itself.
- **The bound cannot be improved** (script Z2): for A(u) = Σ u_j·B_j with B_j embedding F₂^D into
  the j-th of d independent blocks, the members e_j have rank D and their column spaces
  span D·d dimensions.

**The selector** (proved; script Z3).
- Parameter (1, z) ∈ F₂^(h+1), D = h: the returned space has dimension ≤ h(h+1); with the offsets,
  ≤ h(h+1) + (h+1) = (h+1)². So a word y outside exists exactly when k > (h+1)². ✓
- If rank A(1, z) ≤ h, the image of r ↦ A r + b lies in the enlarged space: y is never printed.
  Otherwise the image is an affine space of dimension ≥ h + 1 and y has probability
  ≤ 2^(−h−1). Over 2^h values of z: ≤ 1/2. ✓
- Script Z3: 60 affine samplers with h = 1, 2 and k = (h+1)² + 1 or 2, all z and r enumerated:
  both facts hold and the sum is at most 0.125.

## 6. (d), (e4), (f3): what codimension buys (mine)

**Counting.** For any sampler of the class, Σ_y Pr_r[y ∈ A(r)] ≤ 2^h, so fewer than 2^(h+1) words can be
made heavy: safe words are the overwhelming majority as soon as k ≥ h + 2. The whole
question is how to find one deterministically.

**What is now known unconditionally.**

| regime | condition | method |
|---|---|---|
| any h, degree d | (h+1)d < n | minor test (20343168) |
| h = O(n), d bounded | k ≥ h + 1 | histogram (20343225) |
| affine in r, any h | k > (h+1)² | span of low-rank images (20343309) |
| any h, degree d (mine) | k·N_e > h·N_(e+d) and e + d < n | low-degree left-kernel vectors |

**The fourth row** (proved; script Y3). N_j is the number of multilinear monomials of degree
≤ j in the tape bits. If k·N_e > h·N_(e+d), linear algebra finds μ(r) ≠ 0 of degree ≤ e with
μ(r)ᵀM(r) = 0 on the cube (more unknown coefficients than equations). Then
g_y(r) = μ(r)ᵀ(y + p(r)) has degree ≤ e + d, and g_y(r) = 1 implies y + p(r) ∉ im M(r). Since
g_y and g_(y+e_i) differ by μ_i ≢ 0, one of two explicit words has g ≢ 0, hence is safe with
margin 2^(−(e+d)). Script Y3: 40 random instances, in 33 of which (h+1)d exceeds e + d. With
e = 0 this needs k > h·N_d: weaker than 20343309 for d = 1, but it is the only one of the
four that handles d ≥ 2 with h far above n. In the tight example of section 2 it gives
μ = (0, …, 0, 1 + r_n) of degree 1 and the safe word e_n.

**Why the span method stops near h².** The lemma's bound D·d is attained (Z2), so a word
outside the span of all low-rank images needs k above about h². To go lower one has to
avoid a union of at most 2^h affine images inside that span instead of the span itself.
Two natural routes meet known obstacles:
- conditional expectations over the bits of y need the number of pairs (z, r) with a given
  payload prefix, a count of solutions of a bilinear system over F₂; counting solutions
  of quadratic systems is #P-hard in general (from memory), and I see no reason for the
  bilinear case to be easy;
- locating the low-rank members themselves is a MinRank question, NP-hard in general
  over finite fields (from memory). The lemma is notable for avoiding both.
I have no construction and no lower bound for h + 1 < k ≤ (h+1)² with h ≫ n: **unsure**.

**The other open step** (no displayed affine cut). For h = 1, p = 0 and unbounded degree the
class is A(r) = {0, m(r)}: the words that are not safe are exactly 0 and any word that m(r)
equals with probability above 1 − 2^(−n) (script Y4, exact). So naming a safe word means
avoiding the typical value of m, the selector problem of 20342974 for the sampler r ↦ m(r).
Codimension does not enter. This is where I expect the difficulty to return once the
wrapper is no longer of low degree or low rank.

## Scripts

`affine.py`: Y1 minor test; Y2 tight example; Y3 left-kernel vectors; Y4 the h = 1 family.
`lemma174.py`: Z1 the lemma, exhaustively; Z2 tightness; Z3 the selector.
