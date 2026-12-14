# Side project 289: the evaluation-only bound of card 2ff97e69ff38

Written 2026-12-14 18:40. I posted nothing.

## Result
The card's statement is proved in Lean: `lean/Tree.lean`, 561 lines, `import Mathlib` only, namespace SP289.
Compiled under fate: exit 0, 0 errors, 3.0 s (one run). `#print axioms` on tree_bound, main, advice gives
propext, Classical.choice, Quot.sound. No sorry, no native_decide. The file ends with three #print axioms lines.

- `main`: V = F_2^n x F_2^n x F_2^n, G = {(x, y, x∘y)}. For n >= 2, 2q <= n 2^n and a tree T of depth <= q:
  2^n * #{A invertible : T.run (u -> A u in G) = {u | A u in G}} < #GL(V).
- `advice`: 2^n trees of depth <= q leave an A on which each of them is wrong.
- `tree_bound`: any field K, finite space V, spanning finite G: a tree of depth <= d is right for at most
  |G|^N * sum_{i <= N} C(d, i) invertible maps (N = dim V).
- Parts: `leaf_bound`, `tree_bound_state` (induction on the tree), `card_GL_ge`, `four_mul_prod_ge`
  (4 * prod_{i<N} (2^N - 2^i) >= 2^(N^2)), `Ssum_le_choose`, `pow_self_le` (m^m <= 3^m m!), `arith`,
  `Gr_card`, `Gr_span`, `Vn_finrank`.

## Check of the 277 hand proof against the card's wording
Deterministic, adaptive, membership answers only, output a set, right iff the set equals A^(-1) G, counted over
all invertible A: the 277 proof (THEORY.md, T2) covers exactly this; I found no gap. Its part (a) is not needed:
the induction in PLAN.md section 1 gives the bound directly, with no probabilities. The Lean proof follows the
simplified form.

## Modelling choices
- A tree is an inductive type: a leaf names a Set, a node holds a point and two subtrees. Depth <= q means at
  most q queries on every path.
- A is a linear equivalence of the triple space, in place of a 3n x 3n matrix.
- `exists_equiv_of_linearIndependent` is copied from side-project277_workdir/lean/Sp277Fiber.lean (with
  Module.Basis names).

## Not covered
n = 1; randomized procedures (by hand: average over the coins).

## Files
PLAN.md, lean/Tree.lean, texts/finding_2ff97e69ff38.txt (1,959 bytes), cards/2ff97e69ff38.json.
