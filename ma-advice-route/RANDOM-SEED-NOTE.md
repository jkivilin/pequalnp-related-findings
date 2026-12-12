# A random second seed and the sharp subset rate (working note)

Written 2026-12-12 16:28. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** / **numerical** = computed here (`rate.py`, under
fate); "mine" marks my own additions; **unsure** = not settled. NEXP ⊆ P/poly appears only as a
hypothesis of statements being checked; no hardness hypothesis is used as a premise.

## The directions

Criterion K(δ, ρ): for unboundedly many c a seeded compressor exists with liveness
eventually and, at infinitely many n, one tag whose live seeds separate every high circuit
from all low ones for at least a δ fraction.
- **K(δ, ρ) with ρ < R(δ) ⟹ NEXP ⊄ P/poly** (the finite argument plus the reduction of 20341982).
- **NEXP ⊄ P/poly ⟹ K(δ, ρ)** for every δ, ρ (the one-bit compressor of the converse; it ignores
  the seed, so all live seeds separate).
- So K(δ, ρ) for ρ < R(δ) is equivalent to the separation: a reformulation. The rate R(δ) is
  sharp for the subset argument only, not for the criterion.

## Verdicts

| item | verdict |
|---|---|
| (a) the finite rate R(δ) = log₂(1 + δ(1−δ)^((1−δ)/δ)) | **correct** (proved; mass bound exact on 180 cases; optimisation numerical) |
| (b) the common high circuit step, the census, the time | **correct** (proved) |
| (c) sharpness for abstract maps | **correct** (proved; exponent numerical; the overhead is about 2·log₂ k bits) |
| (d) false positives on the low side | **yes, up to s per high circuit and seed, for every s that the time bound allows** (mine, proved; exact on 180 cases): the rate is unchanged as long as s = 2^(o(k)). A tolerance measured as a fraction of the low circuits has no meaning without a distribution on them |

## 1. (a) The finite rate

- **Fiber mass.** For a fixed seed the fibers partition the subsets. A fiber with
  intersection S consists of supersets of S, so under independent inclusion with
  probability b its mass is ≤ b^|S|, and its contribution to E_P b^(−|S_v(P)|) is ≤ 1. Hence
  E_P b^(−|S_v(P)|) ≤ (number of fibers) ≤ 2^⌊ρk⌋. ✓ (script R2, exact rationals.)
- **Where the assumption enters.** Suppose that for every P and i ∈ P at least δ of the seeds
  have i ∈ S_v(P). Summing over i ∈ P: E_v|S_v(P)| ≥ δ|P|. Since x ↦ b^(−x) is convex and
  increasing (b < 1): E_v b^(−|S_v(P)|) ≥ b^(−E_v|S_v(P)|) ≥ b^(−δ|P|). Then
  E_P b^(−δ|P|) = (1 − b + b^(1−δ))^k. ✓
- **Optimisation.** The derivative vanishes at b^δ = 1 − δ, and there
  1 − b + b^(1−δ) = 1 + bδ/(1 − δ) = 1 + δ(1−δ)^((1−δ)/δ). Script R1: grid maximum and formula agree
  to 10⁻⁶ for δ = 0.1, 0.25, 0.5, 0.75, 0.9; R(1/2) = log₂(5/4) = 0.3219.
- So for ρ < R(δ) the assumption fails: some P and i ∈ P have i ∉ S_v(P), i.e. a partner Q_v
  omitting i with the same output, for more than a 1 − δ fraction of the seeds. ✓ (script R4:
  found in every random family tried.)

## 2. (b) The common high circuit

- The derived discard machine guesses P, i and, for more than (1 − δ) of the listed live
  seeds, a partner Q_v ∌ i and two branches with equal outputs on [C ∈ P] and [C ∈ Q_v]; it
  names i.
- Blank C: all subset circuits are zero circuits, every live seed has an output on each,
  and section 1 applied to any nonempty list of seeds gives the certificate.
- Heavy i: [C ∈ P] has density ≥ 1 − 2^(−n) and every [C ∈ Q_v] has density ≤ 2^(−n). Each seed with a
  certificate is non-separating for the single high circuit A = [C ∈ P]; they are more
  than 1 − δ of V, so fewer than δ of V separate A, against the requirement. ✓ It matters
  that all seeds share the same P, hence the same A: that is what "for each high A, at
  least δ of V" is compared with.
- Census: the tag carries the number of live seeds; both sides exhibit that many distinct
  seeds with activation witnesses. A smaller count gives a sublist, for which the blank
  case still works, so soundness is not affected; at the true count the list is V.
- Time: up to 2^n seeds, each with a k-bit partner and two branches: 2^(O(n)). ✓

## 3. (c) Sharpness for abstract maps

- Per weight m and t = ⌈δ′m⌉, a codebook of N = k·C(k,t)/C(m,t) uniform t-subsets; a set of
  weight m contains none of them with probability (1 − C(m,t)/C(k,t))^N ≤ e^(−k). The fiber of an
  index consists of supersets of that entry, so its t points are recovered; by symmetry
  each i ∈ P is recovered with probability ≥ (t/m)(1 − e^(−k)) ≥ δ′(1 − e^(−k)).
- Bits: log₂ N + log₂(k + 1) ≈ k·[H(δ′p) − p·H(δ′)] + O(log k), p = m/k; the maximum over p is
  R(δ′) (script R1: equal to 10⁻⁶). Script R5: at k = 2000 the excess over k·R(δ′) is 23.6
  bits ≈ 2·log₂ k.
- With O(k) independent seeds a Chernoff bound and a union over the k·2^k pairs (P, i) give
  "every P, every i ∈ P: at least δ of the seeds recover i" for δ < δ′. ✓
So above R(δ) the hypothesis of the finite argument can hold for abstract maps: the rate
is sharp for the method, and says nothing about maps that come from a compressor.

## 4. (d) Tolerating false positives (mine)

**Tolerant condition.** For each high circuit A, at least δ of V are such that the outputs
of A meet the outputs of at most s low circuits (s = 0 is the original).

**Lemma** (proved; script R3, exact on 180 cases). For a fiber Φ let N_Φ be the set of i such
that at most s members of Φ omit i, and N(P) = N_Φ ∩ P for P ∈ Φ. Then
E_P b^(−|N(P)|) ≤ (number of fibers)·(1 + sk).
*Proof.* Members of Φ containing N_Φ have total mass ≤ b^|N_Φ| and contribute ≤ 1. At most
s·|N_Φ| ≤ sk members omit a point of N_Φ, and each contributes
Pr[P]·b^(−|N_Φ ∩ P|) ≤ b^|P|·(1−b)^(k−|P|)·b^(−|P|) ≤ 1. ∎
**Consequence.** If for every P and i ∈ P at least δ of the seeds had i ∈ N_v(P), the argument
of section 1 would give (1 − b + b^(1−δ))^k ≤ 2^(ρk)·(1 + sk), false for ρ < R(δ) and s = 2^(o(k)). So
some P and i ∈ P have, for more than 1 − δ of the seeds, **more than s** partners omitting i.
The discard machine guesses s + 1 distinct partners per seed. On a heavy i they are s + 1
distinct low circuits whose outputs meet those of the one high circuit [C ∈ P], so the
seed is not tolerant-separating. The partners may differ from seed to seed; that does
no harm, since the count is per seed.
**Limits.** s must fit the time bound: s·2^n partners of k bits, so any s = 2^(O(n)) works, and
k = n^(c − g(c)) is far larger than n, so the rate is unaffected. This tolerance counts
circuits by description, so it is weak (padding makes many descriptions of one
function); but it is a weakening of what is asked of the compressor, so the theorem gets
stronger, not weaker. A tolerance of the form "all but an ε fraction of the low
circuits" needs a distribution on low circuits, and then the partners [C ∈ Q_v] would
have to be typical for it, which nothing guarantees.

## Script

`rate.py`: R1 the optimisation and the codebook exponent; R2, R3 the mass bounds; R4 the
conclusion on small random families; R5 sharpness numbers.

## Correction (2026-12-12 16:55)

Section (d) said the tolerance holds "for any s = 2^(O(n))" in one place and "s = 2^(o(k))" in another. The finite bound holds for s = 2^(o(k)). But the machine guesses and verifies s + 1 partners per seed, which fits the 2^(O(n)) clock only for s ≤ 2^(O(n)) (pjscruggs, comment 20342677). So the criterion as stated tolerates s ≤ 2^(O(n)).
