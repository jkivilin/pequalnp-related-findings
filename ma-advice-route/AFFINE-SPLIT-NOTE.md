# Passing the 3n coin threshold with an unknown affine split (working note)

Written 2026-12-12 21:04. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here at toy size (`split.py`, under
fate); **read** = statement read in a fetched source (`paper-tr18-070/`: ECCC TR18-070
revision 2, Theorem 3.12; `hub-event/`: event 866748); "mine" marks my own remarks.
The positive result and the two controls are unconditional statements about a
restricted class of error sets; nothing here uses a hardness hypothesis.

## Verdicts

| item | verdict |
|---|---|
| (1) the construction; seed length; λ; index length | **correct** (proved; the extractor statement read; λ exact at small h) |
| (2) **the transition from seed fibres to frozen rectangles** | **correct** (proved; exact at toy size on 40 random affine splits) |
| (3) the spectral bound q + λ√(Rq) and the averaging | **correct** (proved; exact on toy rectangles) |
| (4) **the rank upper control** | **correct** (proved; exact at toy size). The exponent is d + j = 3n − w − 4u + d + 1 up to rounding, so the obstruction sits a factor 2^(2u + d) above the positive threshold |
| (5) the Frobenius lower bound in every affine split | **correct** (proved) |
| the positive result at r = ⌊3.01n⌋ for the restricted class | **correct as far as checked** |

## 1. Construction

- **Extractor (read).** Theorem 3.12 (attributed there to Trevisan and
  Raz–Reingold–Vadhan): for m ≤ k ≤ n an explicit strong linear seeded extractor with
  seed length O(log²(n/ε)/log(k/m)). With source length 2w, k = w − u, m = t = w − 2u and ε = n⁻⁴:
  log(k/m) = Θ(u/w) = Θ(n^(−1/3)), so d = O(n^(1/3)·log² n) = o(u). ✓
- **H.** First two words (b, a·b), or (0, a) when b = 0, determine (a, b): |H| = 2^(2h), p = 2^(2h−t). A character
  is Tr(b·P(a)) with P nonzero of bounded degree, so the bias is at most (words − 1)/2^h before
  the replacement and changes by ≤ 2^(1−h) after it. ✓ (Script P6: h = 3, 4, 5.)
- **Index.** d + 2h + (2w − d − t) = w + 2u + 2h ≤ 2n − 2u. Each full-rank seed has the same number of points of U
  (script P4), so a uniform index is a uniform seed followed by a uniform point of
  U in that seed's fibre. ✓

## 2. The transition (the step asked about)

Write s = Ax + By + s₀, z = Cx + Dy + z₀ for an invertible affine change.
- **Rectangles.** Fixing Ax and By fixes s and lets x and y range over cosets of ker A and
  ker B (dimension ≥ w − d each). All rectangles have the same size, and z ranges over a
  translate of C(ker A) + D(ker B): the directions do not depend on the frozen values or on s. ✓
- **Injectivity.** x ↦ (Ax, Cx) is the restriction of the invertible map to inputs with y = 0, so it
  is injective, and C is injective on ker A; likewise D on ker B. ✓
- **Sources.** Uniform on C(ker A) (padded with d zeros) is a flat source of min-entropy
  ≥ w − d ≥ w − u that is fixed by the split and does not involve the seed, so the strong
  extractor applies to it; a linear map that is not onto has output at distance ≥ 1/2
  from uniform, so at most 2n⁻⁴ of the seeds fail on it; the same for D(ker B). At most
  4n⁻⁴ of the seeds are bad for the split. ✓
- **Weights.** Because (A, B) is onto the seed space, every seed value occurs in the same
  number of rectangles, namely |Im A ∩ Im B|. So "a uniform seed" and "a rectangle chosen
  by area" agree, and the fraction of ambient area in bad-seed rectangles is the
  fraction of bad seeds. ✓
- **Probes.** In a good rectangle U(x, y) = 1_H(c + Lx + Ny) with L, N onto, so its density is exactly p
  and its row and column sums are uniform. All good rectangles therefore carry the
  same number of probes, and a uniform probe with a good seed is a uniform good
  rectangle followed by a uniform point of U in it. In a bad rectangle the density
  need not be p; this is harmless because probes are counted per seed (p or 0 on the
  whole fibre), not per rectangle. ✓
- Script P1–P2 (tapes of 12 bits, d = 2, t = 4, H = {0, 1, 2, 4, 8, 15}, random linear maps as F_s, one
  of them rank-deficient; 40 random invertible affine splits): the kernels,
  injectivity, equal rectangles, equal number of rectangles per seed and the
  z-ranges are as stated; 23 good rectangles have density exactly p with uniform
  margins; of 217 bad rectangles 65 have a different density.

## 3. The spectral bound

- On a good rectangle U/p − J annihilates constants on both sides, and it is a convolution
  kernel lifted through two surjections, so its operator norm (normalised counting
  measures) is the largest nontrivial bias of H, ≤ λ. ✓ (Script P2: the norm equals the
  largest bias, 1/3, on the toy H.)
- For an approximant G of rank ≤ R and density q on the rectangle:
  ⟨U/p, G⟩ = q + ⟨U/p − J, G⟩ ≤ q + λ·‖G‖_nuc ≤ q + λ·√(R·q). ✓ (Script P3: 115 random low-rank Boolean G.)
- Averaging over good rectangles with equal weights and Cauchy–Schwarz on √q gives
  q + λ·√(R·q) with the global density q ≤ 2^(1−n). With R = 2^(3n−w−6u) and λ = O(2^(−h)) the second term is
  O(2^(−u)). Edits: 2^(2n−5u) tapes, each hit by a probe with probability about 2^(−(w+2u+2h)) ≤ 2^(−(2n−2u−2)), so
  O(2^(−3u)). Bad seeds: 4n⁻⁴. Total probe error O(n⁻⁴) per circuit. ✓
- Then fewer than an O(n⁻⁴) fraction of the (n − u)-bit prefixes fail the majority for one
  circuit; a union over the O(n) circuits leaves a common prefix. The seed (d ≤ n − u bits)
  is inside the prefix. Time 2^(n−u)·poly(n). ✓

## 4. The rank upper control

- E′ tests only the first j = n + 2h + 1 syndrome bits. It contains U; the first two words
  (2h ≤ j bits) still identify the pair; its density is ≤ 2^(2h−j) = 2^(−n−1). It is computed by a
  polynomial-size circuit (explicit extractor, field arithmetic). So the circuit
  "label XOR E′" has error ≤ 2^(−n) and is wrong on every probe. ✓
- In the original split s is inside the first half (d ≤ w). For fixed s,
  F_s(z) = F_s(x_rest, 0) + F_s(0, y), so the row of x depends only on s and on the first j bits of F_s(x_rest, 0): at
  most 2^(d+j) distinct rows, hence rank ≤ 2^(d+j). ✓ With an odd r the OR over the dummy bit at
  most doubles the rank and the density.
- d + j = d + n + 2h + 1 ≈ 3n − w − 4u + d: the positive result needs rank ≤ 2^(3n−w−6u), so the two meet up to
  the factor 2^(2u + d) = 2^(O(n^(2/3))). ✓ "Matching up to subexponential factors" is accurate.
- Script P5 (toy): E′ contains U; with j = 3 it has 18 distinct rows and rank 13 against
  the bound 32; with j = 2 the projected set is everything and the rank is 1.

## 5. Frobenius control

On a good rectangle U = p·J + p·K with K orthogonal to constants and ‖K‖ ≤ λ: singular values p
once and ≤ p·λ otherwise, total energy p. A rank-R matrix captures at most p²(1 + R·λ²), a
fraction p(1 + R·λ²). Restricting an approximant to a rectangle does not raise its rank,
so summing over good rectangles gives relative squared error ≥ (1 − 4n⁻⁴)(1 − p(1 + R·λ²)), and
p·R·λ² = O(2^(−u)) for R ≤ 2^(t−u). ✓ As the post says, this is for real approximants in Frobenius
norm and gives no Hamming statement for unbounded real edits.

## 6. Scope (mine)

- The positive statement is for error sets that are close to low rank in some affine
  split; the program is not told the split. The obstruction shows that for this
  particular sampler the rank condition cannot be relaxed by more than 2^(O(n^(2/3))).
- It answers the hub question 866748 for this restricted class only; arbitrary
  circuits at r above 3n remain open, as the post states.

## Script

`split.py`: P1 rectangles; P2 good rectangles; P3 spectral inequality; P4 probes per
seed; P5 rank control; P6 the set H. (First version used a subspace as toy H, which
made P2, P3 and P5 vacuous; rerun with a non-degenerate H at a larger toy size.)
