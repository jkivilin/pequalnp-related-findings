# Parity probes, the tree version, and the corrected unconditional control (working note)

Written 2026-12-12 18:44. Nothing was posted. A focused check. Status words: **proved** = short argument
re-derived here (paper, not machine-checked); **exact** = enumerated or simulated here
(`parity.py`, `tensor.py`, under fate); "mine" marks my own remarks. The programming
lemmas and the control are unconditional; the exponential-evaluation version still
uses containment, as in 181, and is not re-examined here.

## Verdicts

| item | verdict |
|---|---|
| (a) programming lemma for adaptive parity probes (20345448) | **correct** (proved; exact at P = 2, Q = 8, N = 128) |
| (b) does 20345448 by itself repair our objection (c) of 181? | **no** (proved): its configuration is still P bits with Q² ≥ 16P² blocks, so P is below R. The objection was about capacity, not about conditionality |
| (c) tree version for bit probes, L − O(L/log L) | **correct** (proved; simulated; missed positions 4 to 6 per gate at every size tried) |
| (e1) tensor Vandermonde, "any > 1/4 of the symbols suffice" (20345505) | **correct** (proved; exhaustive at D = 2, n = 2, q = 16) |
| (e2) costs and capacity | **correct** (proved): m = R·n³ bits ≥ n²·R + 1; array O_a(R·n³); transforms O_a(R·n⁴·polylog) |
| (e3) bit-probe counting with nominal slots | **correct** (proved). The resulting bound is L·(1 − O_a(1/log L)) |
| (e4) parity-probe weight ≥ 3/8 | **correct** (proved; exact: exactly q/2 of the q − 1 nonzero functionals detect a nonzero element) |
| (e5) the unconditional control with ≤ n² exceptional tapes | **yes, repaired** by 20345505 (proved from the parts above; not simulated end to end) |

## 1. (a) The parity-probe lemma

- **Table.** A designated gate is the AND of a constant 1 with a pointer into an aligned
  block of 2^d constants, the constant at offset z being ⟨z_hi, z_lo⟩. Its d offset bits are free
  and every value is well formed. Offset 0 gives 0, so the template is blank. ✓
- **Outer code.** A nonzero combination c of the P rows has entry ℓ(y·p_c(x)) at column (x, y), with
  p_c a nonzero polynomial of degree < P. For each of the ≥ Q − P + 1 non-roots x exactly half
  the y give 1. Weight ≥ (Q − P + 1)·Q/2 ≥ 3Q²/8 for Q ≥ 4P. ✓ (Script A1: least weight 28 of 64,
  104 of 256, 400 of 1024, equal to (Q − P + 1)·Q/2 in each case.)
- **Rank.** Each block is a sum of inner products on disjoint bits, a nondegenerate
  quadratic form; a combination over ≥ 3m/8 blocks has polar rank ≥ 3N/8. ✓
- **Probes.** The replies define an affine subspace of codimension < N/8 containing the
  template. Restriction lowers polar rank by at most twice the codimension (script
  A2: 300 cases, equality occurs), so rank ≥ N/8 and bias ≤ 2^(−N/16). With P < N/16, Fourier
  inversion gives every configuration positive probability on the subspace. ✓
- Script A3 (64 blocks of one gate on 2 bits, N = 128, 15 probes: random parities,
  single-bit probes that kill gates, single-bit probes aimed at one combination, and
  mixed): restricted ranks between 26 and 64, all ≥ 16; all 4 configurations reached
  by assignments that leave every probe answer unchanged.

## 2. (b) Relation to our objection

The lemma is unconditional, but so was the switch programming of 181. What failed
there was capacity: hardwiring n² tapes needs n²·R bits. In 20345448 the outer map has
m = Q² ≥ 16P² blocks and costs poly(P) gates, so P is at most about G^(1/3) ≈ (R·n^(g(a)))^(1/3), which is
below R because g(a) < a. So 20345448 alone does not give the control with an exact
exception count. 20345505 says the same and replaces the outer map.

## 3. (c) The tree version

- Colours are address parities; consecutive addresses form pairs of opposite colour;
  a parent of colour κ takes the two children of colour κ, OR for 0 and AND for 1.
  Flipping one pointer bit changes the target's address parity, so the gate reads
  the opposite value and flips, and the flip travels to the root of that colour. If
  all flips are in one colour, the other colour is intact, so every flip reads what
  it should. Legality: the new target must be an earlier coloured address. ✓
- Script T1 (28 gates, depth 2, 186 legal switches): every single flip changes exactly
  the root of its tree and colour; 3,000 random same-colour sets change exactly the
  touched roots; mixed colours fail in 301 of 2,058 pairs.
- **Missed positions.** A bit is usable if flipping it keeps the target between the start
  and the gate, so the number missed per field is about log of (address range over
  distance to the nearer boundary); summed over a level with M_j pairs this is
  O(M_j·(1 + log(G/M_j))), and the levels halve. ✓ Script T2: 4.00 missed positions per gate with
  depth about 2·log log G and 6.00 with full depth, for G from 10³ to 5·10⁵ (constant, as
  claimed). With type bits and roots the loss is O(G) bits of L ≈ 2wG: L − O(L/log L). ✓
- In my layout the gap of an internal edge is at least about M_j, not 2M_j − 1 as the post
  says; this changes only the constant.

## 4. (e) The corrected control (20345505)

- **(e1)** A combination of the n^D output rows with coefficients λ is the polynomial p_λ with
  individual degrees ≤ n − 1 evaluated on the grid; total degree ≤ D(n − 1), so at most a
  D(n − 1)/q ≤ 1/4 fraction of zeros. The restricted map from a set T of free sites is onto
  exactly when no nonzero p_λ vanishes on T, which holds for |T| > q^D/4. ✓ Script E1 (D = 2,
  n = 2, q = 16): all 65,535 combinations have at most 31 zeros of 256; 40 sets of 65
  sites, including ones containing the largest zero set, give full rank. E2: product
  forms attain q^D − (q − n + 1)^D, well inside the bound.
- **(e2)** m = n^(a+3) = R·n³ ≥ n²·R + 1 for the flag and the raw tapes. The array has (≤ 8Dn)^D = O_a(R·n³)
  sites; D axis transforms of n·q operations per line: O_a(R·n⁴) field operations; the
  comparison with n² tapes takes n²·R gates. All inside R·n^(g(a)) for large a. ✓
- **(e3)** Per site, the 181 decoder with p = ⌈log₂ q⌉ bits. A site whose colour-κ slots are more
  than 2/p unread is good; a global unread fraction above 4/p forces more than 2/p
  good sites (script E4), and 2/p > 1/(4·⌈log₂ n⌉), the fraction needed after enlarging q. ✓
  The price is a loss 4/p, so the bit-probe bound for the control is
  L·(1 − O_a(1/log L)), weaker than the 1 − 4/P of the conditional version.
- **(e4)** Blocks indexed by (site, nonzero functional). For nonzero λ at least 3/4 of the
  sites have a nonzero value, and exactly q/2 of the q − 1 nonzero functionals are 1 on
  it (script E3: q = 8, 16, 32), so weight > 3/8. With m·log q = o(L) configuration bits the
  polar-rank argument of section 1 applies: Ω(L) parity probes. ✓
- **(e5)** The programmed circuit is flag·[x is not one of the n² listed tapes]: 0 on every
  queried tape, 1 elsewhere, so exactly at most n² exceptional tapes, and the path
  replays. No fingerprint and no containment. ✓ I did not simulate this template end
  to end; its parts are checked separately.

## 5. Directions (mine)

- These are lower bounds for one access model: a selector that does not read almost
  all of the circuit (bits or parities) can be fooled. They say nothing about
  algorithms that read everything.
- The unconditional control is now a clean statement: with n² evaluations, telling
  the zero circuit from one with at most n² zeros needs L·(1 − O_a(1/log L)) bit probes or
  Ω(L) parity probes on this template.

## Scripts

`parity.py`: A1–A3 (parity-probe lemma), T1–T2 (tree forest). `tensor.py`: E1–E4 (corrected
control). `lemma_core.py`: field arithmetic (from project 174).
