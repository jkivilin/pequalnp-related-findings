# The sharp leading size of robust tests (working note)

Written 2026-12-12 20:22. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = enumerated here; **light** = read through,
found consistent (all computations in `sharp.py`, under fate); "mine" marks my own
remarks. Part (i) is unconditional. Part (ii) assumes the separation as the
hypothesis of the statement checked; it is not a premise of ours. The linked notes
(Lupanov lookup, hardcore lemma) were not fetched; what is needed is proved here or
is the standard argument, as marked.

## Verdicts

| item | verdict |
|---|---|
| (1) the hashing | **correct** (proved; three-wise uniformity exact) |
| (2) **the weighted library** | **correct** (proved; the symmetry step exact; a small library tested exhaustively) |
| (3) **the leading gate constant** | **correct** (proved; recomputed): H·P + o(t/log t) with H·P ≤ ((1+η)/(1−η))·(1 − H₂(δ − 2η) + o(1))·t/log₂ t |
| (i) the unconditional fitting side | **correct**, asymptotically; the lower-order terms are small only for astronomically large t |
| (4) the upper side under separation | **correct** (light, standard steps) |
| (iii) one row per witness gives separation | **correct** (as in 193) |
| (5) meaning | see section 5 |

## 1. Hashing

- For an affine map h(v) = M·v + c with uniform M, c and distinct x, y, z: y − x and z − x are distinct
  nonzero vectors over F₂, hence independent, so M(y − x), M(z − x) and h(x) are independent
  and uniform. ✓ (Script U1: every triple, all 256 maps F₂³ → F₂².)
- Exact collision of a given input with another: ≤ t/(H·A) = o(1). Others in its bucket
  (same high address and low group): mean ≤ t·(1/P + 1/A)/H ≤ l/(1 + η) + o(1), variance ≤ mean, so
  "at least l others" has probability O(1/(η²·l)) = o(1). ✓
- Each input is discarded with probability o(1), so some map discards at most η of
  the weight. A bucket with more than l inputs loses all of them; the others keep at
  most l inputs at distinct low addresses. ✓
- Cost: log₂(H·A) parities of n bits, O(n·log t) gates, which is o(t/log t) for s = n^a, a ≥ 2. ✓

## 2. The weighted library

For one group (about log⁴ t low addresses), N = ⌈t^(1−η/2)⌉ functions must serve every weighted
assignment: at most l positions of the group, a label and a positive integer weight
(a multiplicity, at most t) at each.
- **One assignment, one random function.** On u ≤ l positions the function makes exactly
  k = ⌊(δ − 2η)·u⌋ errors with probability C(u, k)·2^(−u) ≥ 2^(−l(1 − H₂(δ − 2η)))/poly(l). ✓
- **Symmetry with weights.** Given exactly k errors, the error set is uniform among the
  k-subsets, so each position is in error with probability k/u and the expected
  weighted error is (k/u)·(total weight) ≤ (δ − 2η)·(total weight). ✓ (Script U2: exact for 1,135
  (weights, k) cases.) Markov: the weighted error is ≤ (δ − η)·(total) with conditional
  probability ≥ η/(δ − η), a constant.
- **Enough trials.** Success probability ≥ c_η·t^(−(1−η))/polylog(t), because l·(1 − H₂(δ − 2η)) ≤ (1 − η)·log₂ t. With
  t^(1−η/2) independent functions the failure probability for one assignment is
  ≤ exp(−t^(η/2)/polylog(t)).
- **Union bound.** Assignments per group: at most (A + 1)^l position choices, 2^l labels, t^l
  weights, below (1 + 2At)^(l+1) = 2^(O(log² t)). No discretisation is involved: the weights are
  the integer multiplicities themselves. The union bound holds with room. ✓
- Script U3 (a group of 6 addresses, at most 4 positions, weights 1 to 3, tolerance
  0.3: 24,336 assignments): random libraries of 8, 16, 32, 64 functions leave
  1438–5555, 126–465, 0–39 and 0 assignments uncovered. The hardest assignment is
  fit by 1/8 of all functions.
- Total error: ≤ (δ − η)·(retained weight) + η·(total weight) ≤ δ·(total weight). ✓

## 3. The gate count

- Low minterms O(A); library functions as ORs of minterms: P·N·(group size) =
  polylog(t)·t^(1−η/2); high minterms O(H·log H) = O(t/log² t); hash O(n·log t). All o(t/log t). ✓
- Per high address: OR the chosen function of each of the P groups (P − 1 gates; the
  supports are disjoint), AND with the minterm (1), and one OR into the output chain
  (1): P + 1 gates. Total H·P + H. ✓
- H·P = H·⌈(1 + η)·t/(H·l)⌉ ≤ (1 + η)·t/l + H, and 1/l ≤ (1 − H₂(δ − 2η))/((1 − η)·log₂ t)·(1 + o(1)). So the size is
  ((1 + η)/(1 − η))·(1 − H₂(δ − 2η) + o(1))·t/log₂ t. With t ≤ (1 − ε)·s·log₂ s/R and log₂ t ≥ log₂ s this is at most
  (1 − ε)·((1 + η)/(1 − η))·((1 − H₂(δ − 2η))/R)·s·(1 + o(1)) < s for small η. ✓
- Script U4: for (δ, ε) = (0.1, 0.1) the constant is below 1 for η up to 0.0076; (0.25, 0.05):
  0.0027; (0.4, 0.2): 0.0055; (1/16, 0.5): 0.031. A sample count at t = 2⁴⁰ gives
  H·P = 0.612·t/log₂ t against the formula's 0.610.
- **How asymptotic it is** (mine). The library term polylog(t)·t^(1−η/2) is below t/log t only when
  t^(η/2) exceeds about log⁷ t. With the η these margins allow, that needs log₂ t above
  roughly 15,000 to 250,000. The statement is correct as an asymptotic one; it says
  nothing at any size one could compute with.

## 4. The upper side (light)

- Odd r: the XOR of r copies at a diagonal point is g, so the verifier can recover g
  from the table. ✓
- Hardcore step: if every density-1/8 distribution had a size-s circuit with
  correlation > 1/m, minimax and sampling O(m²·ℓ) voters would give a circuit wrong on
  fewer than 1/8 < 2/9 of the inputs. Standard. ✓
- XOR: conditioning on the first copy drawn from the hardcore part gives correlation
  ≤ 1/m + (7/8)^r, which tends to 0 slowly (0.23, 0.06, 0.004 for m = 2¹⁰, 2²⁰, 2⁴⁰). ✓
- Rows: for a fixed circuit and row the J error bits are independent with mean
  ≥ 1/2 − o(1); a radius-δ ball has at most 2^(H₂(δ)·J) strings, each of probability ≤ (1/2 + o(1))^J. ✓
- Circuits: at most 2^(s·log₂ s + O(s)) functions by the depth-first encoding (s + 1 indices of
  log₂ s + O(1) bits). Union with ≤ 2^n rows: exponent −(ε − o(1))·s·log₂ s. ✓

## 5. Meaning (mine)

- The threshold is the counting threshold: s·log₂ s bits describe a size-s circuit, and
  a list of J tests at error δ carries R·J bits. Below it some circuit always fits;
  above it, hard tables defeat all circuits. So the lower side is tight and
  unconditional, and it shows that no test-list criterion at this error fraction
  can use fewer than about s·log₂ s/R tests.
- It does not obstruct the programme: polynomially many tests are allowed anyway. It
  fixes the constant and removes any hope of a cleverly short list.
- As the post says, the upper side is a reformulation: it needs an unconditionally
  hard witness source.

## Script

`sharp.py`: U1 hashing; U2 symmetry; U3 library; U4 constants; U5 upper-side numbers.
