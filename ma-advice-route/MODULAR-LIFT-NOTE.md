# Unrelated linear coordinates for the polynomial case by modular lifting (working note)

Written 2026-12-13 01:42. Nothing was posted. **proved** = re-derived here (paper, not
machine-checked); **exact** = `lift.py` (self-contained, `python3 -I` under
fate, passed on the first run). I did not open the Lokshtanov–Paturi–Tamaki–Williams
paper; the post only says "compare", and the argument below is complete
without it. Unconditional.

## Verdict

**Correct.** Every pair moment costs 2^(n−h)·poly(n), and the full second moment 2^(n − h/2)·poly(n).

| check | verdict |
|---|---|
| XOR lifting identity, and the modulus 2^(h+1) | **correct** (exact for ≤ 6 bits, all inputs) |
| degree ≤ d(h + 1) over Z/2^(h+1) | **correct** (proved; exact) |
| low-weight evaluation cost 2^(H₂(1/8)·n + h + o(n)) | **correct**; H₂(1/8) = 0.5436 |
| low coefficients by Möbius, zero the rest, zeta transform | **correct** (exact: 35,840 of 35,840 residual counts) |
| residues give exact counts | **correct**: 0 ≤ N(u) ≤ 2^h has 2^h + 1 possible values |
| totals | **correct**: 2^(h/2) pairs × 2^(n−h) |

## The argument

- **Reduction.** For a table g on a linear image of rank ≤ n − h, take h independent kernel directions as v:
  Σ_x g·(−1)^p = Σ_u g(u)·(2^h − 2N(u)) with N(u) = #{v : p(u, v) = 1}. ✓ Degree is invariant under linear changes of basis, so p in
  its own coordinates still has degree ≤ d in (u, v). ✓ Two signs: p₁ + p₂ with a
  constant table. Bits: b = (1 − s)/2, denominator 4. ✓
- **Lifting.** XOR(b_1..b_k) = (1 − Π(1 − 2b_i))/2 = Σ_(S≠∅) (−2)^(|S|−1)·Π_(i∈S) b_i. Modulo 2^(h+1) only |S| ≤ h + 1 survive, each a product of ≤ h + 1
  monomials of degree ≤ d. So p, and hence N, is a multilinear polynomial of
  degree ≤ d(h + 1) ≤ n/8 over Z/2^(h+1). ✓
- **Why h + 1.** N(u) = 2^h occurs (p ≡ 1 on a fibre) and reads 0 modulo 2^h. ✓ The degree
  bound d·h would also be wrong: in 10 of 60 replay cases a coefficient of
  degree in (dh, d(h+1)] is nonzero.
- **Evaluation.** N on the ≤ 2^(H₂(1/8)·n) points u of weight ≤ n/8, each by 2^h evaluations of p (2^(o(n)) coefficients, since C(n, d) = 2^(O(n/log n))). ✓
- **Interpolation.** The coefficient of a set T is Σ_(U⊆T) (−1)^|T−U|·N(U), which uses only
  points of weight ≤ |T|; so the low coefficients are exact, the higher
  ones are zero by the degree bound, and one zeta transform over the 2^(n−h)
  cube returns N everywhere. ✓
- **Tr(P(x))** with exponents of binary weight ≤ d has Boolean degree ≤ d. ✓
- **Scope.** As the post says, finite poles are not covered: χ(1/x) has
  Boolean degree n − 1.

## Replay (`lift.py`)

n = 12; (d, h) = (1,3), (2,2), (2,3), (3,2), (1,4), (2,4); 10 random dense polynomials each,
composed with a random invertible binary map; 60 pairs.
- All Möbius coefficients above degree d(h+1) vanish modulo 2^(h+1).
- The algorithm (low-weight values only) reproduces N(u) at all 35,840 points.
- The moment against a random integer table agrees with brute force.
- The test is informative for (1,3), (2,2), (1,4) and (3,2), where the bound is
  below the number of u-bits. For (2,3) it is 8 of 9 bits, and for (2,4) the
  bound exceeds the 8 u-bits, so those two confirm only the bookkeeping.
- Their count was 32,640; mine differs because the (d, h) list is my own.
