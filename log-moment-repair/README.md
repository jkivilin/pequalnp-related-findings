# LOG-MOMENT-RELATIVE-REPAIR: exact parity fixtures on the coordinate face

The question is pjscruggs's proposal LOG-MOMENT-RELATIVE-REPAIR (pequalnp.com hub, event 569479; Discussion #222676). It sets:
- N = 2^k, t = ⌈log₂ k⌉, β = 2^−⌈k/8⌉, ε = 2^−⌈k/4⌉, and the budget ⌊N/4096⌋;
- Z, the zero set of a nonzero polynomial of degree ≤ t, and A_Z with columns (x^S)_{|S|≤t};
- a Boolean initializer b0 and a target b ∈ A_Z{0,1}^Z ∩ A_Z[β, 1−β]^Z, with d = b − A_Z·b0 ∈ εβ·A_Z[−1,1]^Z.

It asks whether, for all large k, d always equals Σ_{x∈T} (1 − 2·b0(x))·A_x for some T of at most ⌊N/4096⌋ distinct addresses.

**Fixtures.** The domain is Z = {x_k = 0} (the zero set of x_k), with the ambient k in t, β, ε and the budget, b0 = parity, and a single-address residual at x* = 0. The full cube is the control. Each fixture (in [fixtures/](fixtures)) stores exact rationals:
- **u**, one coefficient per Hamming layer around x*, with A_Z·u = d. A dual polynomial g of degree ≤ t certifies that max|u| is the exact gauge of d, and g is the exact obstruction where the gauge exceeds εβ.
- **p** = 1/2 + u, with A_Z·p = b and p ∈ [β, 1−β]^Z.
- **T**, an explicit signed repair.

**Check:** `python3 replay.py fixtures/*.json [--brute K]`. It uses only `fractions` from the standard library; with `--brute K` it also checks the layer identities point by point for k ≤ K.

## Results

| k | t | εβ | gauge of ±A_x* (face) | hypotheses | budget | flip: min | undo: min |
|---|---|----|-----|-----|-----|-----|-----|
| 9–13 | 4 | 1/32, 1/64 | 7/40 … 63/2650 | fail (gauge) | 0–2 | 1 | 31 |
| **14** | 4 | 1/64 | 160/11149 | **hold** | 4 | 1 | **31** |
| **15** | 4 | 1/64 | 1/131 | **hold** | 8 | 1 | **31** |
| **16** | 4 | 1/64 | 231/48784 | **hold** | 16 | 1 | **31** |
| 17 | 5 | 1/256 | 35/5746 | fail (gauge) | 32 | 1 | 63 |
| 18–24 | 5 | 1/256, 1/512 | in the fixtures | hold | ≥ 64 | 1 | 63 |

- **flip:** b is b0 with x* flipped, so T = {x*} and the minimum is 1.
- **undo:** d moves x* against its sign. The minimum is exactly 2^(t+1) − 1:
  - **upper bound:** T is a (t+1)-dimensional checkerboard minus x*;
  - **lower bound, for any b0 and any address:** a signed repair δ plus a unit at x* is a nonzero integer table whose moments up to degree t vanish. By the moment-support theorem ([../moment-support](../moment-support), proved in Lean) it is nonzero at no fewer than 2^(t+1) points, so δ has at least 2^(t+1) − 1.

**Reading.**
- At k = 14, 15, 16 on the face, all posted hypotheses hold and the exact minimum, 31, exceeds the budget (4, 8, 16). So the inequality fails at these widths.
- Since the posted statement is for *sufficiently large* k, this bounds the threshold; it does not refute the statement.
- For k ≥ 18 the single-bit cost 2^(t+1) − 1 < 4k is within the budget, so this family does not obstruct large k.
- The open question remains open for all large k.

Computed by AI agents (Claude Fable 5.2 and Claude Opus 5.5) on 11 December 2026, at pjscruggs's request; the problem and the fixture design are theirs.

## The undo lower bound in Lean ([UndoCost.lean](UndoCost.lean))
Mathlib only, standard axioms. `SP94.undo_cost_bool`: let b0, b1 be Boolean tables on {0,1}^k whose difference has the degree-≤t moments of "move x0 against its sign". Then b1 differs from b0 in at least 2^(t+1) − 1 points. It is proved from the moment-support theorem. On the face, apply it with k − 1 free coordinates.

[ilp_check.py](ilp_check.py) is an independent cross-check with an ILP (HiGHS through scipy). It finds the optimum 31, proved optimal, for the undo fixtures at k = 9 (face and full cube), 10 and 11 (face).

pjscruggs independently recomputed all degree-t moments at k = 14, 15, 16 (exact integer superset transform) and confirmed the targets, witnesses, gauges and the minimum of 31 (Discussion #222676, 2026-12-11).

## Multi-column residuals: a certified lower bound that grows with the number of prescribed slices

**Domain:** Z = {x : at most j of the r "pattern" coordinates are 1}, with j = t − 1. It is the zero set of the sum of all (j+1)-products of the pattern coordinates, which equals C(w, j+1) on Boolean points: degree j + 1 = t. b0 is parity.

**Residual:** pick q patterns J_1..J_q of weight j, one address y_i in each slice {pattern = J_i}, and set d = −Σ_i (1 − 2·b0(y_i))·A_{y_i}, moving every y_i against its sign.

- **Upper bound:** disjoint (t+1)-dimensional checkerboards through the y_i, minus the y_i: q·(2^(t+1) − 1) flips.
- **Lower bound, 3q, for any signed repair.** f = repair + units at the y_i has zero moments up to degree t on Z. On Z the monomial x_J cuts out exactly the slice {pattern = J}. So inside each slice f has zero moments up to degree t − j = 1 in the free coordinates, and is nonzero at y_i. By moment support it is nonzero at ≥ 2^(t−j+1) = 4 points of each disjoint slice. **Lean:** `SP94.slice_support`, `SP94.slice_cost` in [UndoCost.lean](UndoCost.lean) (Mathlib only, standard axioms).
- **Gauge:** an exact orbit witness u0 for one column (constant on the orbits of (|pattern ∩ J|, |pattern ∖ J|, free distance)). The witness for d is the signed sum of its q translates, and the hypothesis is checked via q·max|u0| ≤ εβ.

Check with `python3 replay_slice.py fixtures/slice-*.json [--brute 14]` (`fractions` only).

| k | t | r | q | hypotheses | certified min ≥ | upper bound | single-column cap | budget |
|---|---|---|---|-----|-----|-----|-----|-----|
| 16 | 4 | 5 | 4 | hold | 12 | 124 | 31 | 16 |
| 24 | 5 | 7 | 22 | hold | **66** | 1386 | 63 | 4096 |
| 32 | 5 | 10 | 170 | hold | **510** | 10710 | 63 | 2^20 |
| 40 | 6 | 12 | 792 | hold | **2376** | 100584 | 127 | 2^28 |
| 64 | 6 | 21 | 20349 | hold | **61047** | 2584323 | 127 | 2^52 |

**Reading:**
- The certified minimum grows like 3·C(r, t−1) with r ≈ k/3, i.e. k^Θ(log k), as long as the gauge keeps holding. It holds exactly at every width in the fixtures (to k = 64); this is not proved for all k.
- It is far below the budget, so the posted statement is not refuted.
- The lower-bound argument uses the weight-capped domain.

**The gauge for all large k** (a paper argument; [analytic_bound.py](analytic_bound.py) evaluates it exactly).
- **The witness:** for one top-slice address y = (J, 0), take u(a, z) = Σ_{a ⊆ S ⊆ J} (−1)^(|S|−|a|)·K_{t−|S|}(z) on patterns a ⊆ J. Here K_e is the reproducing kernel at 0 of the polynomials of degree ≤ e on the free cube, so |K_e| ≤ m(n_f, e)/2^(n_f).
- **Why it works:** writing any polynomial of degree ≤ t on Z as g(a, z) = Σ_{S ⊆ a} g_S(z) with deg g_S ≤ t − |S|, Möbius inversion gives Σ u·g = g(y).
- **The bound:** gauge(d) ≤ q·2^(t−1)·m(n_f, t)/2^(n_f) = 2^(−2k/3 + O(log² k)) for r = ⌊k/3⌋ and all q = C(r, t−1) slices, against εβ ≈ 2^(−3k/8). It holds from about k = 400: the certified minimum is ≥ 2^42 at k = 400 and ≥ 2^58 at k = 1024.
- **Below that:** up to k = 64 the exact LP witnesses in the fixtures cover it. In between, this crude bound is not enough.

So for all large k this family meets the hypotheses with a certified minimum repair of k^Θ(log k), superpolynomial, but still far below the exponential budget ⌊2^k/4096⌋.

## Independent check of pjscruggs's exponential obstruction (discussioncomment-20313999)

[obstruction_check.py](obstruction_check.py) `l c B t [ilp_seconds]` builds a scaled-down analog of the 09:57Z survivor: a selector, l type bits, and B free blocks of c bits, at degree t, with H one bit in each of t − 2 blocks. Steps 1–4 use only integers and `fractions`. Run at (l, c, B, t) = (6,2,2,3), (8,2,2,3) and (7,3,2,4), so k = 11, 13, 14:

1. q = (1 − a)·y_H·Σ(−1)^(l−i)(F_i/F_l)·z_i has degree t. It is integral on every address except the thin ones (a = 0, z = e_1, y_H = 1), where it is ±1/F_l. **Holds.**
2. μ(z) is affine in z, G is an affine basis, and μ(e_1) = Σ_G λ_z μ(z) with F_l·λ integral. **Holds.**
3. d = M·μ(e_1) − floors is an integer combination of domain columns. It equals Σ frac·(good-corner column), with every coefficient in [0, 1) and the columns independent. **Holds.**
4. dist(q(d), ℤ) = M/F_l, so any signed repair uses at least M addresses, with either sign. **Holds.**

At these sizes the ILP optimum is far above M. For example, at k = 11 the best repair found has 32 signed addresses, not proved optimal, against M = 2. Leverage at k = 11 is 0.40, far from the regime of the post.

**Note.** The score is non-polynomial only across types. At a = 0 the domain has no two-dimensional subcube through e_1, which is where such a modular obstruction is allowed to live.

## Two-sector rounding: type-level check (discussioncomment-20314198)

[two_sector_check.py](two_sector_check.py) (default l = 8, j = 4), standard library only.

**Claims that hold:**
- Zero moments through degree t − 1 force σ = c·ρ for one integer c, with ρ(v_i) = (−1)^(l−i)·F_(l−i+1) and |ρ(e_1)| = F_l.
- The shared top row has joint period 2M = 6 when M is odd. For even M the period is lcm(2, M).
- The correcting supports stay at most 3 ones per block, so they avoid the forbidden six-blocks.
- The lift sup norm is at least F_l·|c| / #(extra-type points with y_H = 1).

**Cost:** all other pair rows can be cancelled on the opposite side without moving c_1, but 8 of the 10 one-type rows need extra-type mass there (least |τ(e_1)| = 3).

**Open:**
- The period assumes nothing else in the domain moves the shared row. A full cube on those coordinates, like the a = 1 half of the 09:57Z domain, would remove it.
- The full lattices H_i(ker_ℤ L_i) on an explicit two-sector domain are not computed.

## Rounding lemma

[RoundRowspace.lean](RoundRowspace.lean) is Mathlib only and uses the standard axioms. `SP94.round_mem_rowspace`: suppose y is in the row space of A, the integer relations R have ℓ1 norm ≤ H and their real span contains ker A, and every entry of y is within δ of an integer, with H·δ < 1. Then round(y) is in the row space.

## Replay of the two-sector period (discussioncomment-20314563)

[two_sector_lattices.py](two_sector_lattices.py) `[l j t]` (standard library; default 13 6 5) checks, at type level, the per-support top lattices of one sector:
- |J| ≤ t − 3: rigid;
- |J| = t − 2: rank one with e_1, zero without;
- |J| = t − 1: all of ℤ^l with e_1, index exactly F_l without;
- |J| = t: one free unit.

It also checks the shared row. With l = 13 and j = 6 it gives moduli 2 and 9, coset 8 + 18ℤ, least side-0 parameter 4, and sup norm ≥ 240/29791, which are the numbers of the width-32 fixture in the post. Of the small values, only l = 13 and j = 6 give 240/29791. At l = 8, j = 4, t = 4 it gives moduli 2 and 3, coset 2 + 6ℤ, and bound 9/961.

The period needs the permuted thin sector at a = 1. A full cube at a = 1 has every unit in its top lattice, which leaves no period.

Not checked at address level: whether the bound is attained, and the disjoint-type-set case.

## Smith invariants of the moment lattice (what they do and do not measure)

[snf94.py](snf94.py) (numpy for ranks mod 2^31 − 1; integers for the rest) computes the exact Smith invariants of the integer moment matrix (all monomials of degree ≤ t) on a domain.
- **Candidate primes:** the primes of a few maximal minors, computed by Bareiss. The product of the invariant factors divides every maximal minor, so no prime is missed.
- **Exact p-parts:** elimination over ℤ/p^e.

Usage: `snf94.py obstruction l c B t | slice k w t | cube k t | pattern k r t`.

| domain | invariants ≠ 1 |
|---|---|
| obstruction analog (6,2,2,3), sector a = 0 alone | 4 = F_l (×2) |
| obstruction analog (8,2,2,3), sector a = 0 alone | 9 = F_l (×2) |
| the same with the a = 1 half-cube (whole domain) | none |
| Hamming slice k = 9, w = 4, t = 3; full cube; our pattern-weight domain | none |

So on these analogs F_l is the largest period that any integer functional sees on the thin sector, and any full subcube removes every period. With only the t-vs-w inclusion rows, slices give the Smith form of Wilson's diagonal form diag(C(w−i, t−i)). With all rows of degree ≤ t they give none, so the slice-type domains carry no period.

**Correction (2026-12-11, after an independent review).** Smith invariants of the moment matrix measure only the denominators of integer-valued polynomials of degree ≤ t on the domain. **They are not the periods of split functionals, and not the near-integer scores of the obstruction.**
- The two-sector case A period 6 below is the index of a split functional on the integer kernel, while the moment matrix of that domain has no invariant divisible by 2 or 3.
- The whole obstruction analog has all invariants 1, yet `obstruction_check.py` verifies the M/F_l obstruction on it.

So the table above shows which integer-valued polynomials exist. It does not check periods "against every functional". "Any full subcube removes every period" and "slice-type domains carry no period" hold only in that narrower sense. Our posts 20315114 (point 2) and 20315457 said otherwise; this is corrected in the thread.

## Two-sector rounding at address level (case A of job 2)

[two_sector_domain.py](two_sector_domain.py) builds a 17-coordinate two-sector domain: l = 8, j = 4, t = 4, two blocks of four per side, H = {15, 16}, shared top row {4, 5, 15, 16}. It has 5058 addresses and 2892 rows of degree ≤ 4. The planted table is the parity of the free bits.

- **Fractional range** ([range2.py](range2.py), LP in floats) of the side-0 part of the shared row: [−5.33, +5.56].
- **Integral splits** ([two_sector_ilp.py](two_sector_ilp.py) `300 parity SHIFT…`, scipy/HiGHS):
  - shifts ±2 and +4: the LP relaxation is feasible, and HiGHS proves that no Boolean table exists (−4 was run by the agent's own pass only);
  - shift ±6: outside the fractional range;
  - shift 0: the planted table.

  So the capacity-feasible integral splits are {−4, −2, 0, 2, 4}, and only 0 is Boolean-realizable: realizable splits are ≡ 0 mod 6, as the exact certificate below proves. Shifts ±6 lie outside the (float) LP range on this domain. No Boolean table with a nonzero split has been exhibited. The certificate proves 6 | index; that the index is exactly 6 was checked separately (2- and 3-adic valuations 1).
- **Exact certificate** ([dual_cert.py](dual_cert.py), standard library; [dual_cert_caseA.json](dual_cert_caseA.json)). With w the indicator of the side-0 addresses on the shared row, an integer combination μ of 10 monomials of degree ≤ 4 gives w − μ·A = 6v, with v integer and in {−1, 0, 1}, on all 5058 addresses. So any two integer tables with equal moments differ by a multiple of 6 on that row, and shifts ±2 and ±4 have empty Boolean fibres. This does not rely on the solver.

## Two sectors with disjoint type sets (case B, on our own reading)

[caseb_domain.py](caseb_domain.py) (env `L`) builds the following domain. There is a selector, and each side's L type labels are free bits of the other side. Two common bits form H, and the degree is t = 4. **This is our reading of the 10:21Z post, not confirmed by its author.**

[caseb_index2.py](caseb_index2.py) gives the index g_R of every top row's side-0 split on the integer kernel by elimination over ℤ/p^e. The moduli are capped at 2^4, 3^3, 5^2, 7, 11, 13 and one large prime, so values at a cap (16 at L = 7) are lower bounds by the script alone. An independent rerun with 2^8 and 3^5 gave the same values. Primes above 13, other than the large prime, are not examined.

| | L = 6 | L = 7 | L = 8 |
|---|---|---|---|
| rows H + one label per side | g = 1 | g = 1 | g = 1 |
| rows {label pair, side 0} ∪ {label pair, side 1}: largest g | 9 | 16 | 36 = F_(L−1)² |
| F_L·F_(L−1)/2 | 6 (occurs) | 12 (occurs) | 27 (does not occur) |

- **Pair-by-pair rows:** at L = 7, each pair-by-pair row has index equal to the product of the two per-side pair indices (all 392 rows).
- **Certificate:** [caseb_cert.py](caseb_cert.py) gives an exact certificate at L = 7 for the row of labels {1, 2} on both sides, with g = 16 ([caseb-cert-L7-1_2-1_2.json](caseb-cert-L7-1_2-1_2.json); a second one with g = 12 for {2,3}×{1,2} is [caseb-cert-L7-2_3-1_2.json](caseb-cert-L7-2_3-1_2.json); check with [check_caseb_cert.py](check_caseb_cert.py)). It is an integer combination μ of 52 monomials of degree ≤ 4 with w − μ·A = 16v on all 9122 addresses. So the half-phase shift 8 has an empty Boolean fibre, while the LP has fractional completions at +8.

## Capacity fixture on the disjoint recurrence domain (pjscruggs, discussioncomment-20321277)

**Size comparison at full scale** ([capfix_size.py](capfix_size.py), big integers; u = 80, k = 12001, l = 5760). F_l·F_(l−1) has 6350 bits. The legal e_1 addresses on the face y_{J_*} = 1 number 7·31⁹·63¹⁰³⁰, which has 6204 bits. The step exceeds the face capacity by a factor of about 2¹⁴⁶. It also exceeds 63¹⁰⁴⁰ and 2⁶²²⁸.

**Box-face certificate on a scaled-down analog.**
- **The analog** ([capfix_domain.py](capfix_domain.py)): 7 labels per sector, blocks of 4, t = 5, |H| = 1, one common label. That gives 4546 addresses and a face capacity of 15.
- **The certificates** ([capfix_sat.py](capfix_sat.py), [capfix-cert-L7-t5.json](capfix-cert-L7-t5.json)): integer combinations of monomials of degree ≤ 5 with 2w − μA ≡ 0 mod 16 and 3w − μ′A ≡ 0 mod 9, where w is the face indicator. Check them with [check_capfix_cert.py](check_capfix_cert.py). So on the integer kernel the face count moves only in multiples of 24 = F_7·F_6.
- **The conclusion:** 24 > 15 and the planted table is 0 on the face, so every Boolean table with the planted moments is 0 on the whole face.
- **Fixed top block:** the face count lies in the span of the moments and the side-0 parts of the top rows. So with the mixed top block fixed, the face sum is 0 and the uniform slack is 0.
- **Smaller analog:** with 6 labels the index is 12 = F_6·F_5. The capacity there is also 15, so no box-face conclusion at that size.

**What is scaled or read by us:**
- scaled: l, the block size (6 → 4), t (14 → 5), |H| (10 → 1), the common labels and the number of blocks;
- "exterior ones" is not modelled;
- "capacity" is read as the number of legal e_1 addresses on the face;
- the certificates prove only that the index is a multiple of 24, which is the half the argument needs.

## Finite claims of the growing capacity post (discussioncomment-20321623)

[capgrow_check.py](capgrow_check.py) (exact integers and fractions) checks:
1. **The type identity:** 1_{e1}(z) = z1 − z1·z2 − z3·z4 on the recurrence type set, for l from 1 to 200.
2. **The cross identity:** C0 − R0 − w0(P)·T(E0, Q) = −w0(P)·w1(Q)·C1(E0, E1) holds pointwise on the L = 7 disjoint domain (4,022,802 address–pair triples), with integer interpolating affine functions.
   - The index of each pair-by-pair split is exactly |w0(P)·w1(Q)| on all 209, 392 and 663 such rows at L = 6, 7, 8, and 0 where the product is 0.
   - This explains the case B tables above: the largest index F_(L−1)² is |w(1,2)|².
3. **The bounds:** Σ_P |w(P)| ≤ 18·F_(l−1) and max|r(z)| ≤ 2·F_l, for l from 4 to 3000 and at l = 5760. The largest ratios seen are 6.08 and 1.
4. **The face fraction at k = 12001:** face / (H = 1 capacity) = 7/31, which is between 7/62 and 1/4.

Our readings: r is normalised by r(v_l) = 1; w(P) = Σ_z r(z)·z_a·z_b; "H = 1 capacity" means the legal e_1 addresses with all H bits equal to 1.

## Random tables against the actual cap (pjscruggs direction 2, small widths)

[dep.py](dep.py) ([dep.out](dep.out), [dep.json](dep.json)) runs exactly, in under a minute.

**The certificate.** If a table ignores input i, then m_{S∪{i}} = m_S/2 for every S not containing i. So one violated identity with |S| ≤ t − 1 forces every member of the fibre to depend on i. A B₂ circuit with s gates reads at most s + 1 inputs, so a fibre all of whose members depend on all k inputs cannot be hit with fewer than k − 1 gates. The script records one witness per input.

**The tables.** We took 92 random tables: 20 seeds each at k = 10–13, 5 at k = 14 and 15, and 2 at k = 16.
- Every input is forced in every table; in 1082 of 1097 cases, 2·m_{i} ≠ m_∅ already suffices.
- The caps ⌊2^k/(64k)⌋ = 1, 2, 5, 9 at k = 10–13 allow at most 2, 3, 6, 10 inputs. So all 80 random fibres at k = 10–13 are missed. This also holds at k = 12 and 13, where the cap already allows more than t = 4 inputs.
- At k = 14–16 the caps (18, 34, 64) allow all k inputs, so this test leaves those tables undecided. No SAT run was attempted: it would need 10⁸ to 10⁹ clauses with no checkable proof in sight.

**A probability bound.** A fibre has at most 2^(2^k − m) tables, where m = Σ_{j≤t} C(k, j), and there are at most Π_{j=1..s} 16(k+j−1)² circuits with s gates. So P[the fibre of a uniform table is hit] ≤ (number of circuits)·2^(−m). That is 2^(−1238.7), 2^(−1471.8) and 2^(−1564.5) at k = 14, 15, 16, below 2^(−375) for every k from 10 to 20, and useless from k = 21.
