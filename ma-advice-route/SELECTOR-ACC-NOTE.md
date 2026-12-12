# The ACC⁰ selector table with large outputs (working note)

Written 2026-12-12 10:26. Nothing was posted. All of this is **paper** (re-derived here, not
machine-checked, no script); Chen–Ren TR20-010 is quoted from the copy in
side-project118_workdir/paper-tr20-010 and from project 118's reading of it.

## Verdicts

| item | verdict |
|---|---|
| the restriction per leaf survives adaptivity | **correct** |
| the advice value | correct. At every hard length the true bit is 1, so hardwire 1; "recurring" is true but not needed |
| XOR of m outputs as a DNF at fixed depth | correct: size 2^m·poly(n) = 2^(O(log² h)) < S(h) = 2^(log³ h), depth + 2 |
| S(h) = 2^(log³ h) is allowed in Lemma 6.3 | yes: the paper lists 2^(log^k n) among its "nice" functions (l. 2222), and the #SAT algorithm for ACC⁰ covers the fourfold iterate |
| "at good lengths every admitted table works" | correct |
| the claim as a whole | **correct**: an unconditional table with m = ⌈log² n⌉ outputs (any fixed polylog) that every depth-n^(1−ε) bit-query tree with polynomial-size ACC⁰ leaves matches with probability 2^(−m) ± 2/S(h) − 2^(O(h)−n) > 0, at infinitely many n |
| their question: adaptive leakage beyond single bits | **partly**; see section 3 |

## 1. The restriction argument

Selector: a decision tree of depth D ≤ n^(1−ε) on input bits, any size, with an ACC⁰ circuit
C_ℓ at each leaf ℓ. Pr[match] = 2^(−m)·Σ_S Σ_ℓ E[1_ℓ(x)·χ_S(C_ℓ(x))·χ_S(G(x))].
- A leaf is a subcube, so given the leaf the unread bits are uniform and independent. This is
  the only place adaptivity enters, and it holds for every tree.
- Each coordinate has n/(h·m) = h^(p−1)/(p² log² h) blocks, more than D = h^(p(1−ε)) since pε > 1.
  So for S ≠ ∅ and i ∈ S, some block B of coordinate i is unread at ℓ.
- Blocks are disjoint and each belongs to one coordinate, so after fixing every bit outside B,
  χ_S(G(x)) = ±(−1)^(f(x_B)), and χ_S(C_ℓ) is an ACC⁰ function of x_B of size 2^m·poly(n) and
  depth + 2. Its correlation with f is at most 2/S(h) in absolute value at a hard h.
- Averaging over the fixed bits and over leaves (weights sum to 1): each S ≠ ∅ contributes at
  most 2/S(h), so |Pr[match] − 2^(−m)| ≤ 2/S(h).
The tree size never enters. **Correct.**

## 2. The table and its verification

- **Advice.** In Chen–Ren's construction the bit says whether the promise holds at the length
  (bit 0: reject everything). A length where the bit is 0 is trivially easy, so every hard
  length has bit 1. Hardwire 1. No pigeonhole over values is needed, and the fixed value never
  differs from the true bit at a hard length.
- **Good lengths.** There the promise holds with bit 1: every h-bit input has a certificate
  for its true value and none for the other. So every admitted table carries the same f, the
  admitted tables differ only in the certificate paths stored in the reserved 2^(O(h)) entries,
  and all other entries are recomputed. Each admitted table is matched with probability at
  least 2^(−m) − 2/S(h) − 2^(O(h)−n) > 0. **Correct.**
- **Other lengths.** With bit 1 hardwired there may be no admitted table, or admitted tables
  with a wrong f. The statement asks nothing there (it is "infinitely often", and an empty
  set at other lengths is allowed), so the Q⁰-versus-Q defect of project 118 does not arise.
- **Cost.** 2^h certificates of length 2^(O(h)) and 2^n entries with n/h lookups: 2^(O(n)).
- Lengths not of the form h^p: admit nothing.

## 3. Adaptive leakage beyond single bits

The proof needs one thing of a leaf: given the leaf, **some block of a coordinate in S is
still uniform and independent of the rest**, and the leaf's output characters restricted to
it are in the class f is hard for.

| queries | handled? |
|---|---|
| any functions of single blocks, or of at most c blocks each, of **unbounded complexity** | **yes**, same proof, depth D with c·D below the number of blocks per coordinate (an unread block is still uniform and independent) |
| global ACC⁰ queries | yes up to depth log S(h) − m − O(1), about log³ h: the tree is then one ACC⁰ selector of size 2^D·poly. Not beyond by this argument |
| parities of input bits (GF(2)-linear queries) | yes up to depth about log S(h); **not** beyond by this argument |
| arbitrary queries | **no, and none can be**: one query that returns an output bit of G lets the selector flip that bit and avoid G everywhere. Avoiding needs one known bit, not a match |

Why parity queries stop the restriction argument: a leaf is an affine subspace of codimension
≤ D. With pivots eliminated, some block B is free, but the pivot blocks become affine images
of it, so χ_S(G) restricts to (−1)^(f(x_B) + Σ_j f(M_j·x_B + c_j)). Hardness of f does not give
hardness of that sum: for f(x) = g(x_1 … x_(h−1)) + x_h, as hard as g, the sum f(x) + f(x + e_h)
is constant. For D ≤ log S(h) the extra terms depend on at most D linear forms and are
absorbed into the circuit. I know no actual avoiding selector with parity queries.
**Hypothesis in the way:** hardness of f(x) + Σ_j f(M_j·x + c_j) for affine maps, or simply a
hard function with size bound 2^(h^δ) (then depth h^δ follows for parity and for global ACC⁰
queries alike).

## Files

`DONE-acc.md`; no new script.
