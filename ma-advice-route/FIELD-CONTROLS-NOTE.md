# Field-valued controls: 2^r loss, and why the root is inherent (working note)

Written 2026-12-12 11:57. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`field.py`, under fate, integer and rational
arithmetic); **paper** = their argument re-derived; "from memory" marks facts not looked up.

## Verdicts

| item | verdict |
|---|---|
| the corner identity | **correct** (proved; exact on the same 262,404 pairs, and in the field, so for every linear π) |
| "a monomial meeting all columns exhausts its degree budget on control bits" | **correct**, also with log₂ Q bits per column: the count is of bit variables, one from each of r columns |
| uniformity of the product given no zero difference | correct |
| ρ = (1 − 1/Q)^r·Q/(2(Q − 1)) ≥ 1/4 | correct (exact for r ≤ 3; least value 0.305 over r ≤ 64 with 2r ≤ Q < 4r) |
| the bound p^(1/2^r)·(1 − ρ/2)^(k/2^r) ≤ p^(1/2^r)·exp(−k/(8·2^r)) and the range c < 1 | correct |
| our strengthening from note 137 | still holds: Z may be any product of unit functions each ignoring some control column |
| (b) proposal d2f6b753828b | **not found**: `ogx show d2f6b753828b` answers "REFUSED unknown-task" |
| is the 2^r root inherent to box Cauchy–Schwarz? | **yes for this method** (proved for the present family; in general it is the log n barrier of number-on-forehead bounds, from memory). r = log² n needs a different technique |

## 1. (a) The steps

Block i has controls u_(i1) … u_(ir) ∈ GF(Q) and data y_i; H = XOR_i Maj_L(y_i)·π(Π_j u_(ij)); the box
is over the r control columns, each column being k field elements.
- **Corner identity** (proved). π is F_2-linear, so the XOR over corners of π(Π_j u_j^(ε_j)) is π of
  the field sum Σ_ε Π_j u_j^(ε_j) = Π_j (u_j⁰ + u_j¹). Script F1: the field identity itself, for all
  pairs of control arrays with (r, Q) = (1, 2), (2, 4), (3, 8): 4 + 256 + 262,144 = 262,404 pairs,
  the same count as in the post.
- **Monomials** (proved). A term that contains no bit of control column j cancels between the
  corners ε and ε + e_j, whatever else it contains. A multilinear monomial of degree ≤ r that
  contains a bit from each of the r columns has exactly one bit per column and no data bit.
  The number of bits per column plays no role. So the non-main part of the corner product
  does not depend on y. Script F3: for (r, Q) = (2, 4) the four such monomials contain no data
  bit, and for 300 random ternary polynomials of degree ≤ 2 the corner product is the same
  for both values of a data bit, for every pair of control arrays.
- **Survival** (proved; exact). The differences u_j⁰ + u_j¹ are independent and uniform. If none
  is zero their product is uniform on the nonzero elements, of which Q/2 have π = 1. So
  ρ = (1 − 1/Q)^r·Q/(2(Q − 1)). Script F2: the exact live fraction equals ρ for every nonzero
  functional (1/2, 3/8, 49/128 for r = 1, 2, 3). With Q ≥ 2r, (1 − 1/Q)^r ≥ 1/2, so ρ > 1/4.
- **Bound.** As in note 137: inner bound p·2^(−s) with s ~ Bin(k, ρ), E = p(1 − ρ/2)^k, root 2^r.
  k = ⌊n/(w(L + r·log₂ Q))⌋ is n/polylog for r = O(log n), so k/2^r = n^(1−c)/polylog for
  r = c·log₂ n: any fixed c < 1. **Correct.** The gain over 20337058 is exactly that a block is
  live with constant probability instead of 2^(−r).

## 2. (b) The proposal and the 2^r root

- `cd ~/sources/pequalnp && ./og2/ogx show d2f6b753828b` (read-only) returned: "REFUSED
  unknown-task: no task starts with d2f6b753828b: not in your task folders, the open board,
  your recent work or any published task of the hubs you attached; and no finding with this
  id or front is published on pnp". So I could not read it.
- **Where the root comes from.** The box inequality for r columns is
  |E F| ≤ (E over pairs of the 2^r-corner product)^(1/2^r). The corner average of a function of n
  bits cannot be smaller than about 2^(−O(n)) in any useful case, so the method can never give
  a bound below 2^(−O(n/2^r)): it is empty for r ≥ log₂ n.
  - For the present family this is exact: the per-block corner value is at least 1 − ρ ≥ 1/2 −
    1/(2(Q − 1)), so the bound is never better than about 2^(−k/2^r), whatever Q, L and π are.
    The post's exp(−k/(8·2^r)) is within a constant of the best this target can give.
  - For two columns it is a theorem for every target (proved): the corner average is the
    fourth power of the Schatten-4 norm of the ±1 matrix, at least 1/N for alphabet size N, so
    the box bound is at least N^(−1/4).
  - In general this is the known barrier at log n players for number-on-forehead lower
    bounds, which rest on the same inequality (from memory).
- **So the two-degree case** (main degree polylog and other moduli at degree log² n) cannot be
  reached by adding controls and box steps. It needs a bound that is polynomial in both
  degrees at once, i.e. an analogue of CHLLTV for two characteristics; I know of none (see
  the literature notes in 135 and 137).
- Fewer columns than the degree do not help: a monomial of degree ≤ r can then meet every
  column and still contain data bits, and it no longer cancels.

## Script

`field.py`: F1 the corner identity in the field; F2 the survival probability and ρ ≥ 1/4;
F3 the monomial claim.
