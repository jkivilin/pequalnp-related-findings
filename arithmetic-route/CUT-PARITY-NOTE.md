# Parity of mod-3 cuts: ⊕P-completeness, counting width, and the degree-3 obstruction (working note)

Written 2026-12-12 13:49. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`cut.py`, `model.py`, under fate);
**paper** = their argument re-derived, or a statement read in a fetched paper; **unsure** =
not settled. "Mine" marks my own reading or construction.
Papers fetched into their own folders, read at the cited statements:
`paper-ado-1901.07825/` (Atserias–Dawar–Ochremiak, Lemmas 1 and 5),
`paper-werby-2612.00731/` (Werby, Theorems 3.3 and 5.3, Corollary 5.4).

## Verdicts

| item | verdict |
|---|---|
| their two remarks on our 148 post | **both right; our 148 text needs two corrections** (section 1) |
| claim 1: P is ⊕P-complete on connected bipartite graphs of maximum degree 3, any girth | **correct** (gadgets exact; 250 graphs by full enumeration, 316 split graphs) |
| claim 2, the construction: supports ≤ 2 base vertices, translations are isomorphisms between twists, the two graphs differ only at support = the defective edge | **correct in my model of it** (exact on base K4: 24,486 vertices with paths contracted) |
| claim 2, the game step | **correct** (proved; simulated: 2,400 moves on a Petersen base with 2 pebbles, partial isomorphism kept after every move). One detail to state: the new defect edge must be chosen in the giant component of B − (S ∪ U), not only off S ∪ U |
| claim 2, the conclusion via Lemmas 1 and 5 | correct (paper); it is the argument of Werby's Corollary 5.4 |
| (b) degree 3 for the symmetry bound | **the translation method cannot work at maximum degree 3** (proved): in a connected graph of maximum degree 3 a nontrivial automorphism of odd order never fixes two adjacent vertices. Whether P has linear counting width at degree 3 by another method is **unsure** |

## 1. The two remarks on 148, and the corrections

- **Cancellation in characteristic two.** They are right and my sentence in the 148 report
  ("in characteristic two −1 = 1 and nothing cancels") was **wrong**. An optional vertex of
  activity −1 = 1 contributes the factor 1 + 1 = 0 exactly when it is allowed, so the
  cancellation is the same. Script C5: on 300 small formulas the unsigned number of
  independent sets of the clause graph has the parity of the number of satisfying
  assignments. What fails in characteristic two is the division by 2^E in the passage to
  the even-subgraph enumerator, as they say.
- **The parity hypothesis.** They are right, and my 148 claim **needs a correction**. I
  argued "a circuit for W of size 2^(o(k)) gives a circuit of size 2^(o(n)) for the parity of
  the number of solutions". With one matrix H per formula that is empty: for a fixed
  formula the parity is a constant, and a separate circuit per formula is advice depending
  on the instance. The correct statements are:
  - *uniform:* no algorithm that takes H and evaluates W in time 2^(o(k))·poly(m), unless the
    parity of the number of solutions of sparse 3-SAT is computable in time 2^(o(n)). Here
    one H per formula is fine. (The hypothesis is as before, quoted from memory.)
  - *non-uniform:* one needs a single H_n from a universal verifier, with the formula pinned
    by 0/1 weights. Its number of exceptional columns is k = O(n log n) at best because of
    routing, so the bound is circuit size 2^(Ω(k / log k)) for that family, under the
    non-uniform hypothesis. I did not construct such a verifier.
  The no-gadget argument (Grassmann–Plücker) and the 2^rank remark are unaffected.
  A correction section is appended to `side-project148_workdir/DONE.md`.

## 2. Claim 1: ⊕P-completeness at degree 3

All counts below are over GF(2)[x]/(x³ − 1), the three parities by residue class, so they do
not rely on F4.
- **C1** (exact). Helper sum = x_u ∨ x_v on all inputs; T² = ωI, T⁶ = I, T⁷ = T.
- **Coefficient of ω.** With the root pinned there are 2^(n−1) shores, an even number, so the
  three parities sum to zero and P is the coefficient of ω. Connectivity is what makes
  distinct shores distinct cuts; checked by counting cuts as edge sets.
- **C3** (exact). 250 graphs F on up to 5 vertices: P(G) for the graph "root, leaf, one helper
  per edge" equals the parity of the number of independent sets of F, by enumeration of
  all cuts. Without the leaf the weighted sum is a multiple of 1 and the coefficient of ω
  would be 0; the leaf is needed.
- **C4** (exact). 316 split graphs, up to 130 vertices: maximum degree 3, bipartite, connected,
  with helper edges of length 1 and of length 7; P is unchanged. The path count is validated
  against explicit enumeration (C2, 36 graphs).
- **Hardness of the source.** By the cancellation above, the parity of independent sets of the
  clause graph is the parity of the number of satisfying assignments (C5), which is
  ⊕P-complete. So the chain is complete. **Correct.**

## 3. Claim 2: counting width at degree 4

**My model** (`model.py`; length-6 paths contracted). Per base vertex nine zero-sum labels and
a dummy; groups: across a base edge, ordered pairs of distinct labels in a clique, dummy
against label; a spine at the root and at each spin with one slot per eligible group and
role; a complete ternary tree per slot addressed by the free digits; a helper per conflict
joined to three leaves. On base K4 this gives 24,486 vertices, and 143,466 with the paths
restored. The post reports 143,226; the difference is 240 = 48 paths, so my reading differs
from theirs in a detail I could not identify (for instance which first spine edges are
paths). The checks below do not depend on it.

- **M1** (exact). Maximum degree 4, connected, every vertex has support ≤ 2 base vertices
  (∅ for the root spine, {v} for a spin and its spine, the group's support for trees and
  helpers). Bipartite: all equality paths have even length and join copies of spins; helpers
  are joined to leaves only.
- **M2** (exact). For 6 random twists c and random zero-sum shifts at all base vertices: the
  translation is a bijection from the graph with twist c onto the graph with twist
  c + (boundary of the shift), preserves adjacency and supports, and fixes every vertex
  whose support avoids the shifted base vertices.
- **M3** (exact). Twist 0 and a unit twist on e give the same vertices and the same adjacency
  outside the vertices of support exactly e (for all 6 edges of K4). This is the fact the
  game needs, and it is where "helpers exist only for actual conflicts" matters: the two
  vertex sets differ, but only in that class.
- **M4** (exact). The conflict graph with dummies has an odd number of independent sets for
  twist 0 and an even number for a unit twist: 1,195 / 1,168 on K4, 46,585 / 46,504 on K_(3,3),
  43,129 / 43,048 on the prism; the differences are 3^β, as in Werby's Theorem 3.3.
  (Their dummy only shifts the parity; Werby's graph without dummies also separates.)
- **The game step** (proved). State: a translation τ which is an isomorphism from the graph
  with a unit twist on e onto the fixed twisted graph, with e not incident to S.
  1. A pebble is lifted; S shrinks to S⁻. For each support class U choose e_U in the giant
     component of B − (S⁻ ∪ U) and a path from e to e_U in B − S⁻. Moving the defect along
     it changes shifts only at path vertices, all outside S⁻. Call the result τ_U.
  2. τ_U maps the class of exact support U of the untwisted graph onto the same class of
     the twisted graph: by M3 that class is the same in the untwisted graph and in the
     graph with the twist on e_U, since e_U ≠ U. The union over U is a bijection, announced
     before the choice.
  3. After the choice of x with support U: τ_U agrees with τ on all vertices of support
     inside S⁻, so old pairs are kept; adjacency among pebbled vertices is preserved
     because their supports miss e_U (M3) and τ_U is an isomorphism. The invariant holds
     with S⁻ ∪ U and e_U.
  The detail to add to the post: e_U must lie in the giant component of B − (S⁻ ∪ U); being
  off S ∪ U is not enough for the next round. For a cubic expander and a pebble budget
  εn this component has more than half of the vertices, and it is inside the giant
  component of B − S⁻, so the path exists.
- **M5** (exact, simulation). Petersen base, 2 pebbles, 40 games of 60 moves against a Spoiler
  choosing random vertices, neighbours of pebbled vertices and vertices at the defect:
  2,400 moves, the pebbled pairs are a partial isomorphism after every move, and the
  defect could always be moved.
- **Conclusion** (paper). Lemma 1 turns symmetric threshold circuits of size s into symmetric
  lifts of size s^O(1); Lemma 5 gives C^k formulas with k = O(log s / (log N − log log s)), which
  is o(N) for s = 2^(o(N)). With N = Θ(|B|) and a linear pebble budget the claim follows.
  **Correct**, with the expansion step taken from the literature (not re-derived).
- Not done: P of the full physical graphs by brute force (too large); it follows from M4
  and the gadget identities of section 2.

## 4. (b) Degree 3

**Lemma** (proved). Let G be connected with maximum degree 3 and σ an automorphism of odd
order fixing two adjacent vertices. Then σ is the identity.
*Proof.* Let f be a fixed vertex with a fixed neighbour, and m a neighbour of f. The orbit
of m lies among the neighbours of f other than the fixed one, so it has at most 2 elements;
its size is odd; so m is fixed. Hence all neighbours of f are fixed, each has the fixed
neighbour f, and by connectivity everything is fixed. ∎
Equivalently: the pointwise stabilizer of an edge is a 2-group.
Script C6: all connected graphs of maximum degree 3 invariant under a 3-cycle (n ≤ 8), two
3-cycles (n ≤ 9) or a 5-cycle (n ≤ 8): none has two adjacent fixed vertices.

**Consequences** (proved).
- *The branch with a parent.* A gadget replacing a ternary branch must admit the cyclic
  shift of its three children while the parent side stays fixed. The parent's neighbour in
  the gadget is then fixed too, and the lemma makes the shift trivial. So no gadget of
  maximum degree 3 exists, of any size. This is exactly the difficulty they name, and it
  is not a matter of design.
- *The whole method.* In any encoding the product of translations around a base cycle is an
  automorphism of order 3 that fixes every vertex whose support avoids the cycle,
  including the root and its neighbour. At maximum degree 3 this is impossible. So no
  degree-3 graph can carry local translations over F3, or over any group of odd order.
- *A group of even order does not help directly.* With a 2-group in place of F3 the number
  of solutions of the untwisted system is a power of two, so the parity no longer
  separates the two graphs (Werby notes the same after Theorem 3.3).

**What is left** (unsure). The lemma rules out Duplicator strategies made of isomorphisms
that agree on the pebbled part. It does not show that P has small counting width at degree
3. A proof at degree 3 would need a strategy not induced by such isomorphisms, or a
degree-reduction that is not symmetric but still preserves C^k-equivalence of the specific
pair; I found neither. The hardness (claim 1) and the symmetry bound therefore meet at
degrees 3 and 4 respectively, and I can only prove that the present method stops at 4.

## Scripts

`cut.py`: C1–C6 (gadgets, reduction, clause graph mod 2, the lemma).
`model.py`: M1–M5 (the construction on K4, translations, parities, the game).
