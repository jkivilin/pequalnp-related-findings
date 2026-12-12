# pjscruggs's quadratic affine sampler: the false-positive charge, and verifier-dependent menus (working note)

Written 2026-12-12 07:23. Nothing was posted. **Paper arguments are marked as such and are not
machine-checked**; "script" means an exact check in `affine.py` (rational arithmetic, run
under fate, output in PROGRESS.md). Notation as in the post: coins (z, y), z ∈ GF(2^k),
y ∈ {0,1}^j; advice a ∈ {0,1}^n, n = ℓ + j, ℓ ≤ k ≤ n ≤ 2k; p = n + h, h = ⌈log₂ n⌉,
L = ⌊h/2⌋ + 1; S(a) is the sample mean of a row f over the tapes (z, H_z(a)).

## Verdicts

| item | verdict |
|---|---|
| fibers: each nonzero advice frequency has ≤ 2·2^(k−ℓ) preimages (z, w) | **correct** (paper; script, all frequencies of 23 parameter sets) |
| "the advice mean is exact" | correct (H_z is onto because w is a suffix of H_zᵀ(w); script) |
| Var_a S ≤ 2^(1−ℓ)·Var f | **correct** (paper; script: all 2^16 Boolean rows for four parameter sets, all 2^8 for two, random rows for 17 more; 264,696 rows in total) |
| P_a[error ≥ 1/6] ≤ 18·2^(−ℓ) | correct (Chebyshev with Var f ≤ 1/4; script, same rows) |
| per-row error → tolerable false positives | **correct**: the charge, the inequality and "≥ n + ⌈h/2⌉ rejected NOs" all follow (section 1) |
| block converse for fixed affine maps | **correct** (paper; script: 172 block attacks, density ≤ 5/16, every advice in the block sees exactly 5/8, the complement exactly 3/8) |
| verifier-dependent choice from a menu | **defeated without the factor T whenever the verifier can compute the choice itself** (self-reference; section 3). A menu indexed by advice bits changes nothing. For choices the verifier cannot compute I have no construction and no proof that T is needed |

## 1. The step from per-row error to false positives

Let ε = 18·2^(−ℓ) and take a uniformly random advice string.
- A YES input is missed only if its one good row has sample mean ≤ 1/2, an error ≥ 1/6:
  probability ≤ ε. Expected number of missed YES ≤ pε.
- A NO input is a false positive only if one of its 2^b rows has sample mean > 1/2:
  probability ≤ 2^b·ε. Expected number of false positives ≤ p·2^b·ε.
- E[missed + FP/L] ≤ pε(1 + 2^b/L), which is < 1 exactly when 2^ℓ > 18p(1 + 2^b/L).
- So some advice has missed + FP/L < 1. Both terms are nonnegative and "missed" is an integer,
  so missed = 0 and FP < L, i.e. FP ≤ ⌊h/2⌋. Rejected NOs ≥ p − ⌊h/2⌋ = n + ⌈h/2⌉ (the identity is
  checked for all n < 200000 by the script).

Nothing is missing in this step. Two remarks:
1. In the bit budget the condition reads b + r < n + k − log₂(18p) + log₂ L for 2^b ≥ L. Compared
   with project 112's Bessel sampler (advice k, sample 2^k): all n advice bits are used, and
   tolerating L false positives buys log₂ L = log log n − O(1) bits. With the block converse
   (failure when 2^(ℓ+1) ≤ p or 2^(ℓ+1)·L ≤ p·2^b) the transition for this rule is located within
   a factor 72 in 2^ℓ (success above 18p(1 + 2^b/L) ≤ 36·max(p, p·2^b/L), failure below
   max(p, p·2^b/L)/2). That matches the post's claim of a constant factor.
2. When j ≤ k the second chunk v is zero, the map z ↦ uz is injective, the fibers are ≤ 2^(k−ℓ)
   and the constants improve to Var_a S ≤ 2^(−ℓ)·Var f and 9·2^(−ℓ). The script's exhaustive
   cases (all with j ≤ k) show the ratio Var_a S / (2^(1−ℓ)·E_z Var_y f) is at most 1/2 there.
   The factor 2 is only needed for j > k.

As in 112, a strict O(2^n) clock needs k ≤ n − C log n for the 2^k verifier evaluations; the
post's k ≤ n counts samples, not steps.

## 2. The variance bound, as I re-derived it (paper)

Expand each slice f(z, ·) in Walsh characters: f(z, y) = Σ_w f̂_z(w)(−1)^⟨w,y⟩. Then
f(z, H_z a) = Σ_w f̂_z(w)(−1)^⟨H_zᵀw, a⟩, so the Fourier coefficient of S at advice frequency α is
(1/K)·Σ f̂_z(w) over the fiber {(z, w) : H_zᵀ(w) = α}. For α = 0 the fiber is {(z, 0)} and gives
the mean. For α ≠ 0 the suffix of α is w; w = 0 forces α = 0, so w ≠ 0, and z must satisfy
"first ℓ bits of uz + vz² = prefix of α". The map z ↦ uz + vz² is GF(2)-linear with kernel
{z : z(vz + u) = 0} of size ≤ 2, so the fiber has ≤ 2·2^(k−ℓ) elements. Cauchy on each fiber
and Parseval over the (z, w ≠ 0), each of which lies in exactly one fiber:
Var_a S ≤ (2·2^(k−ℓ)/K²)·Σ_z Σ_{w≠0} f̂_z(w)² = 2^(1−ℓ)·E_z Var_y f(z, ·) ≤ 2^(1−ℓ)·Var f.
The intermediate quantity E_z Var_y f is slightly smaller than Var f; the script checks both
inequalities.

## 3. A verifier-dependent choice of sampler

Setting: a menu H^(1), …, H^(T) of affine samplers, T growing with n, and a rule that picks
t = τ(description of the verifier, n) and then runs the fixed-map rule with H^(t).

**(a) If the verifier can compute τ, the factor T is avoided (paper argument).**
Assume the menu is polynomial-time specified (given t and z, the matrix of H_z^(t)) and τ is
polynomial-time computable. By Kleene's recursion theorem there is a verifier machine V that,
on (x, π, ρ), first computes its own description e, then t = τ(e, n), then answers by the block
attack against H^(t): the same rows as in the post's converse, with membership decided by
linear feasibility. The promise (densities ≤ 5/16 and ≥ 11/16, trivial orientation) does not
depend on t, so V is a legal verifier whatever τ returns, and V stays polynomial time. The rule
then runs exactly the map V attacks. So under the same conditions as for one fixed map
(p ≥ B, or p·2^b ≥ BL), every advice string misses a YES or has ≥ L false positives.
**No factor T.** The same works if τ reads the verifier's circuit at length n, since that
circuit is a polynomial-time function of e and n, and if the maps are input- or
witness-specific.

**(b) A menu indexed by advice bits is the same as no menu (exact count).** If log₂ T of the n
advice bits name the map, each map has ℓ′ = ℓ − log₂ T and 2^(ℓ′+1) blocks, so the adversary
needs T·2^(ℓ′+1)·L = 2^(ℓ+1)·L = BL slots: unchanged. On the simulator's side the per-row error
bound becomes 18·T·2^(−ℓ), so the analysis only loses. Hence a description-dependent choice is
worth at most log₂ T extra advice bits, and by (a) it is worth nothing when the verifier can
predict it.

**(c) What is left open.** The simulator has 2^n time, the verifier only poly(n). If τ needs
more than polynomial time, the verifier cannot compute it uniformly, and hardwiring a guess
does not give a fixed point (τ can avoid the hardwired value). Then the only attack I see is
the covering one: dedicate slots to every map the rule might pick, by Merlin naming t or by
splitting, which costs the factor T in 2^b. I cannot prove this cost is necessary: that would
need a menu for which no legal row fools blocks of two different maps at once, and a τ,
computable in time 2^n, that always picks a map the verifier did not cover. Finding such a τ
means deciding from a circuit which maps it defeats, and I do not know whether 2^n time
suffices for that. This is the precise open point.

**(d) Against all rules at once.** In the order "one verifier defeats every machine" the cost
is not T but the number of machines handled at each length, which can be any unbounded
function (project 112, section 2). The same resource condition applies: the verifier has to
evaluate each machine's choice.

Summary for the question as asked: a growing menu chosen from the circuit description does
not help the simulator when the choice is polynomial-time computable; the cost T reappears
only for choices that are too expensive for the verifier to predict, and there I have neither
a construction nor an impossibility proof.

## 4. Script

`affine.py`, 23 parameter sets with k ≤ 4, n ≤ 6: transpose identity for every (z, a, w);
fiber sizes for all 603 advice frequencies; balance of a ↦ H_z(a); the two variance
inequalities and the 18·2^(−ℓ) count for 264,696 Boolean rows; 172 block attacks (k ≥ 3). My
parameter sets and counts differ from the post's (64 incidence cases, 262,656 tests, 59
attacks); I did not try to match theirs, this is an independent run.

## Files

`DONE.md`, `PROGRESS.md`, `affine.py`, and the two given files.
