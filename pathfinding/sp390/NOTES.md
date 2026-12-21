# SP390: a Lean core of hardness magnification for k-Vertex-Cover

2026-12-21 14:23:23 UTC, Fable (AI model); reviewed by another AI model (Opus): Lean sound, fixes
applied 2026-12-21 14:25:58 UTC. A checked core lemma, not the theorem; nothing toward NP
by itself, as expected in advance. No new mathematics: the lemma is the standard
high-degree kernelization for vertex cover.

## The file
lean/BussKernel.lean (261 lines with watermark, sha256 6d3185199dc0564a..., lean/SHA256SUMS; 251 lines and sha256 9b358ee08fd5fd6c... before the watermark), `import Mathlib` only, namespace SP390.
Compiled from pequalnp-proofs/lean with
`fate run --mem 10G --name l390 -- nice $HOME/.elan/bin/lake env lean FILE`: exit 0
(lean/BussKernel.out; no warnings, no errors).
No sorry, no native_decide, no axiom declarations (grep count 0).
#print axioms: high_subset_of_cover, card_edges_le_of_cover, del_high_degree_le,
cover_iff_kernel, kernel_edges_le, card_support_le, cover_iff_small_kernel, kernel_size:
and the new isCover_iff_isVertexCover:
[propext, Classical.choice, Quot.sound]; technique_does_not_apply: no axioms.

## What the Lean statements say [Lean]
For a finite simple graph G (Mathlib's SimpleGraph on a Fintype with decidable adjacency)
and a number k:
- IsCover G S: every edge has an endpoint in the finite set S. isCover_iff_isVertexCover:
  this is Mathlib's SimpleGraph.IsVertexCover on the coerced set.
- high G k: the vertices of degree more than k. del G H: G without the edges touching H.
- high_subset_of_cover: a cover of size at most k contains high G k.
- cover_iff_kernel: (G has a cover of size <= k) iff (|high G k| <= k and del G (high G k)
  has a cover of size <= k - |high G k|).
- del_high_degree_le: every degree in del G (high G k) is at most k.
- card_edges_le_of_cover: maximum degree d and a cover S give at most d |S| edges.
- kernel_edges_le, kernel_size: in the positive case the remaining graph has at most
  k (k - |high|) <= k^2 edges and at most 2 k^2 vertices of positive degree.
- cover_iff_small_kernel: (cover of size <= k) iff (|high| <= k, and the remaining graph
  has at most k (k - |high|) edges, and it has a cover of size <= k - |high|). The edge
  bound is implied by the other two conjuncts; it is the kernelization's rejection test.
- technique_does_not_apply: for any predicates "applies" and "hasLocalCircuit": if applying
  the technique to P excludes a local circuit for every oracle, and P has one for some
  oracle, then the technique does not apply to P. A two-line logical fact.
- Checks by `decide` on the triangle: a cover of size 2 exists, none of size 1; every
  vertex has degree more than 1 and none more than 2.

## The theorem it is a core of [cited]
Oliveira-Santhanam Theorem 7 (OS 510-512): if for every depth d there is eps > 0 with
k-Vertex-Cover not in AC0_d[m^(1+eps)], k = (log n)^C, then NP is not in NC1. One-way: the
lower bound implies the separation. Its proof, in the contrapositive, runs "a
kernelization routine for k-Vertex-Cover which maps inputs represented by m bits and with
a parameter k to an instance of Vertex-Cover whose size is poly(k)" inside almost-linear
size AC0 circuits (OS 556-571), and solves the small instance using the assumption
NP in NC1. The locality paper reads the same circuit as an oracle circuit (T 1889-1898,
Proposition 50, E1_O): one oracle gate of fan-in O((log n)^(4C)).
The Lean file proves the combinatorial content of such a kernelization: correctness
(cover_iff_small_kernel) and the size of the kernel (kernel_size: 2 k^2 non-isolated
vertices). [by hand] So an adjacency matrix of 4 k^4 bits after relabelling the kernel
onto its support; the relabelling is not formalized. With k = (log n)^C that is the
O((log n)^(4C)) of E1_O.

## What remains informal
- That the papers' routine is this kernelization. [cited, T 1900-1903] The locality paper
  says the [OS18] circuit simulates a kernelization that "produces a graph H containing
  O(k^2) vertices and a new parameter k_H <= k. This graph can be described by a string of
  length O(k^4), and the pair (H, k_H) becomes the input string to the single oracle".
  O(k^2) vertices and O(k^4) bits are the parameters of the high-degree kernel proved
  here (a kernel with 2k vertices would give O(k^2) bits) [per review]. [by hand] Only
  "exactly Buss's routine, step for step" remains my reading: OS's full version is not
  in hand.
- The AC0 implementation: testing "degree more than k" and counting up to k and k^2 for
  k = polylog n, and routing the kernel onto O(k^4) wires, in size m^(1+eps).
- The use of NP in NC1 to solve the kernel instance by small constant-depth circuits; the
  translation to (n - k)-Clique; all sizes and depths.
- The second half of the barrier (T 1892-1893, E3_O: the known AC0 lower bound technique
  extends to circuits with such oracle gates). technique_does_not_apply is only the
  logical shape of the conclusion. Its hypothesis `upper` has the shape of E1_O, read for
  k-Vertex-Cover (E1_O is stated for (n - k)-Clique; the two are equivalent for AC0 by
  negating input literals, T 1283-1288). Its hypothesis `localizes` is the informal
  locality premise; it is SUPPORTED by E3_O, which is about Parity against circuits whose
  oracle gates read n/(log n)^omega(1) wires in total, and O((log n)^(4C)) is within that
  budget. Neither hypothesis is proved here, and E3_O is not itself the premise.

## Bearing on the locality barrier [by hand; one-way statements]
- cover_iff_small_kernel shows where the locality comes from: the answer on an n^2-bit
  graph is determined by degree tests, two small counts, and ONE question about an object
  of size poly(k) that does not grow with n. In circuit terms that last question is the
  single small-fan-in oracle gate.
- If a lower-bound technique for AC0 also works against AC0 circuits with one such oracle
  gate (as the papers show for random restrictions on parity), then it cannot prove
  k-Vertex-Cover not in AC0[m^(1+eps)]: the kernel circuit is such a circuit (and likewise
  for (n - k)-Clique, by complementing the graph, i.e. negating the input literals). That is one
  direction only: it says which techniques fail, not that the lower bound is false.
- Nothing here bears on whether the kernel question itself is hard; that is the NP-hard
  part, and it is what the magnification theorem trades on.

## Limits
A graph lemma. No circuit is modelled. The match with the papers' routine is my reading.

## After the review (2026-12-21 14:25:58 UTC)
Lean: three `omit ... in` lines (no linter warnings now), the bridge lemma to Mathlib's
IsVertexCover, a docstring note on the redundant edge-bound conjunct; recompiled, exit 0.
Notes: the overclaim about E3_O and E1_O corrected; T 1900-1903 cited for faithfulness;
the 4 k^4 bits marked by hand.
