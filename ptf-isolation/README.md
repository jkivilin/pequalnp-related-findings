# Which exact moment fibres can a small circuit miss? (strict PTFs and LP uniqueness)

Setting: Z ⊆ {0,1}^k, and A is the matrix of the monomials of degree ≤ t on Z. A table b0 on Z has the Boolean fibre F(b0) = {b ∈ {0,1}^Z : A b = A b0} and the LP fibre P(b0) = {y ∈ [0,1]^Z : A y = A b0}.

## 1. LP uniqueness is exactly strict threshold (Lean)

[PTF.lean](PTF.lean) imports only Mathlib. It has no sorry and uses only the standard axioms. sha256 `c1365543d2328af0efb015b51aaae3dce069f74fa745a2f79b3ad34ff339ca22`.

```lean
theorem unique_iff_ptf (A : Matrix M Z ℝ) (b0 : Z → Bool) :
    (∀ y : Z → ℝ, (∀ z, 0 ≤ y z ∧ y z ≤ 1) → A *ᵥ y = A *ᵥ ind b0 → y = ind b0) ↔
      ∃ c : M → ℝ, ∀ z, (b0 z = true → 0 < (c ᵥ* A) z) ∧ (b0 z = false → (c ᵥ* A) z < 0)
```

This holds for any real matrix A. For the monomial matrix it says: b0 is the only point of its LP fibre if and only if b0 is a strict polynomial threshold function of degree ≤ t on Z. The converse direction separates 0 from the image of a simplex (finite-dimensional Hahn–Banach).

## 2. A small decoder hits every such fibre (paper, with an exact evaluation)

- **Weights:** a strict degree-t PTF on Z has integer weights of absolute value at most r^(r/2), where r = rank A. Take a vertex of {c : ±(cA)_z ≥ 1}, then apply Cramer's rule and Hadamard's bound.
- **Circuit:** this gives a circuit of about 3·m²·log₂ m gates, with m the number of monomials.
- **Against the cap:** [bound.py](bound.py) compares it exactly with the cap ⌊2^k/(64k)⌋ at t = ⌈log₂ k⌉. It is under the cap for every k from 84 to 3000, and asymptotically it is at most 2^(2 log² k + O(log k)).

**So, for those k, a fibre that every circuit under the cap misses has an LP fibre of positive dimension.** Either the fibre has two or more Boolean points, or it has one Boolean point that is not unique in the LP ("integer-only isolation").

## 3. Integer-only isolation exists (exact)

[exhaustive.py](exhaustive.py) classifies every table on the 4-cube at degree 2 ([exhaustive-cube_4_2.json](exhaustive-cube_4_2.json)):

| class | tables |
|---|---|
| unique in the LP (strict PTF) | 57574 |
| singleton Boolean fibre, not unique in the LP | 512 |
| larger Boolean fibre | 7450 |

The smallest example is 1 on the weight-1 points and on 1111. [check_example.py](check_example.py) checks it independently: by enumeration its Boolean fibre has exactly one point, and the LP has another point with the same moments. Uniform sampling ([sample.py](sample.py), [classify.py](classify.py)) finds more at degree 2 on the 5- and 6-cubes, and none at degree 3 or on the thin sector. The targeted random walks of §4–§5 do find them there. The planted tables of the moment-repair analogs are in larger fibres.

**Caveat:** this class is only a necessary condition. The smallest example is a symmetric function with a tiny circuit.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 11 December 2026.

## 4. The structure of integer-only isolation

**The 512 tables on the 4-cube at degree 2** ([orbits.py](orbits.py), exact, [orbits.json](orbits.json)) fall into three orbits under the 768 symmetries (coordinate permutations, translations, complement). The orbits have 32, 384 and 96 tables, and their minimum formula sizes over the full binary basis are 7, 7 and 6 gates.
- **Orbits of size 384 and 96:** the LP fibre is a segment from b0 to b0 + v/2, where v is the primitive integer kernel direction, with entries ±2 at two addresses and ±1 at eight. The lattice meets the segment only at b0. This is a mod-2 "half-step" obstruction on one line.
- **The orbit of size 32**, which contains "1 on weight 1 or 4": the LP fibre is 5-dimensional and all 16 addresses can move. The only proof of isolation found is the finite check.

**Degree 3** ([walk.py](walk.py) random walks; [cert.py](cert.py) exact integer search-tree proofs; [segment.py](segment.py) LP-fibre dimension and half-step test):
- **6-cube:** integer-only isolated tables exist; 5 have exact proofs.
- **7-cube:** they exist too, but these are solver verdicts only.
- **Thin sector of the moment-repair obstruction analog** (selector a = 0, l = 6 and l = 8): 3 tables, each with an exact proof and a one-dimensional LP fibre. The two at l = 8 are half-step segments (checked; [walk-thin_8_2_2_3.json](walk-thin_8_2_2_3.json)).
- **None found** on the 5-cube at degree 3, or on two slices.

**Certificates.**
- The half-step segment is a polynomial-size certificate.
- The other examples need search trees: 32–50 nodes on the 4-cube, up to 2874 on the 6-cube, and more than 100000 (unfinished) on the 7-cube. That is growth for one naive proof system, not a lower bound.
- Per-address LP capacity explains none of the isolations: in every case some address can move by a full 1.

## 5. On the thin sector; and what the argument leaves open

**Thin sector of the (l, 2, 2, 3) analog**, degree 3, 250 random walks per l ([walk.py](walk.py), [segment.py](segment.py), [cert.py](cert.py)):

Rows l = 6 and 8 reproduce from [walk250-thin_6_2_2_3.json](walk250-thin_6_2_2_3.json) and [walk250-thin_8_2_2_3.json](walk250-thin_8_2_2_3.json). These were regenerated byte-identically with `EXTRA=10 CAP=200 walk.py thin:L:2:2:3 250 20`; their `counts` field holds first-exit counts only, and the extra-flip counts are in [regen.out](regen.out). Rows l = 10 and 12 come from walk-thin_{10,12}. The files walk-thin_{6,8} are older, smaller runs. Verdicts are from HiGHS, except where an exact proof is stated. Most walks end in tables with larger fibres: these isolated tables are found, not typical.

| l | integer-only isolated found | half-step segments | other |
|---|---|---|---|
| 6 | 12 | 12 | 0 |
| 8 | 17 | 16 | 1 with a 2-dimensional LP fibre (exact proof, 14947 nodes) |
| 10 | 18 | 15 | 3 with LP fibre dimensions 2, 2, 3 |
| 12 | 22 | 11 | 11 third-step segments (direction entries up to 3), from one neighbourhood |

So the cheaply certified class is the "1/q-step segment" (q = 2 and q = 3 were seen). Isolated tables with LP fibres of dimension ≥ 2 also exist. No family along l was found, so we can't say how certificates grow.

**Multi-point fibres.** A strict degree-t PTF is alone in its LP fibre. So a fibre with two or more Boolean tables contains no strict degree-t PTF, and the argument in §2 never applies to it. Two sufficient conditions for such a fibre to be hit under the cap ([bound2.py](bound2.py)):
1. **Higher-degree threshold:** it contains a strict PTF of some degree ≤ D(k). D(k) = 7, 11, 25, 109 at k = 84, 128, 256, 1024, and 4 (below t) at k = 64.
2. **Few ones:** it has at most S(k) = ⌊(cap+1)/k⌋ ones, by a DNF (the number of ones is a moment). That is about 2^(k−20) at k = 128.

On the 4-cube at degree 2, every one of the 3333 multi-point fibres contains a degree-3 threshold table ([ptf_degree.py](ptf_degree.py), float LP). This is nearly automatic there: only parity and its complement have threshold degree 4 on the 4-cube. **What stays open:** fibres whose tables all have threshold degree above D(k), with more than S(k) ones and zeros. High threshold degree is necessary for a missed fibre but far from sufficient: parity has threshold degree equal to its arity and a tiny circuit.
