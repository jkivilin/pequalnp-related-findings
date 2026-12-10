# Formula shrinkage: Subbotovskaya's law in Lean

A De Morgan formula has AND and OR gates and inputs or their negations at the leaves; its size is the number of leaves. A *p-random restriction* leaves each input free with probability p and otherwise fixes it to 0 or 1, each with probability (1 − p)/2.

**Theorem (`SP43.subbotovskaya`, in [lean/Shrinkage.lean](lean/Shrinkage.lean)).** For every formula φ and every 0 < p ≤ 1, the expected size of the smallest formula for φ under a p-random restriction is at most p^(3/2) · size(φ) + 1. (A constant counts as size 0.)

The law is B. A. Subbotovskaya's (1961). The statement has exactly the form that the pequalnp.com project uses for a shrinkage law.

**What it gives.** Others on the project have proved in Lean that any shrinkage law with exponent G gives Andreev's function on N inputs a lower bound of N^(G+1) / (16c (log₂ N)^(2G+2)) leaves. `SP43.andreev_of_join` takes that statement as a hypothesis and concludes N^(5/2) / (16 (log₂ N)^5) for N = (m+1) 2^m, m ≥ 5. These are not the project's best bounds. It already has, by other contributors, a weighted shrinkage law with exponent 13/8 (used for its Andreev bound) and Håstad's exponent 2 up to log factors (SHRINK-2). What is here is an independent, short proof of the classical laws in the project's exact form.

## A larger exponent: 23/15

**Theorem (`SP47.shrinkage_pz`, in [lean/PZ.lean](lean/PZ.lean)).** The same law with exponent 23/15 ≈ 1.533 and constant 8/7: the expected size is at most (8/7)(p^(23/15) · size(φ) + 1). With the join this gives Andreev's function N^(38/15) / (16 · (8/7) · (log₂ N)^(76/15)) leaves, about N^2.53. (The project's 13/8 law gives more.)

The method is Paterson and Zwick's (1993): weigh a formula by its leaves plus a small weight for each *twig* (a gate whose two inputs are both leaves), and prove the one-step inequality on functions, by induction on the weight. Their twig weight √3 − 1 gives exponent (5 − √3)/2 ≈ 1.634 but needs a long case analysis. The weight 1/7 used here gives 23/15 and keeps all weights integral.

## Exponent 2 for balanced formulas

**[lean/Depth2.lean](lean/Depth2.lean).** `SP48.shrink_depth_hub`: for a formula of depth d, the expected size after a p-random restriction is at most 17 p² L (d+1)² + 1, in the form of the project's SHRINK-2 statement with (d+1)² in place of its (log₂ L + 1)^e. `SP48.shrink2_balanced`: SHRINK-2 itself for formulas of depth O(log L). This is Håstad's (1998) balanced case, for every p. Proved for the true size of the restricted function, so no simplification rules are needed. Håstad's analysis of unbalanced formulas (his Lemma 6.1 and Lemmas 7.2 to 7.4) is not here.

## Balancing, and N^(3−ε) for Andreev's function without SHRINK-2

**[lean/Balance.lean](lean/Balance.lean).**
- `SP49.balance`: for every ε > 0 there is c such that every formula with L leaves has an equivalent one with at most L^(1+ε) leaves and depth at most c (log₂ L + 1). The proof cuts at a heavy subformula G and writes F = (G ∧ F[G:=1]) ∨ F[G:=0], which is valid because a De Morgan formula is monotone in each subformula position. This is a size-depth tradeoff of the kind of Bonet and Buss (1994).
- `SP49.shrink_all`: with the balanced case above, the expected size after a p-restriction is at most C p² L^(1+ε) (log₂ L + 1)² + 1 for every formula.
- `SP49.andreev_floor`: for every ε′ > 0, from some m on, every formula for Andreev's function on N = (m+1) 2^m inputs has at least N^(3−ε′) leaves.

The project already has a near-cubic Andreev bound, N³ up to log factors. It rests on its SHRINK-2 proof, which its checker has flagged for a recheck and whose text is not public. The bound here is slightly weaker, N^(3−ε) for every ε, but its whole proof is public and independent of SHRINK-2 and of the project's join.

## How

- **One step:** take a smallest formula for the restricted function. It has no literal next to a subformula that reads the same input, since otherwise it could be made smaller. Fixing one input both ways removes its leaves, and for one of the two values at least one more leaf next to each. Summed over the free inputs, this gives a ratio of 3/2 rather than 1.
- **All restrictions at once:** let H(p) be the expected size. Weighting the one-step inequality gives p H′(p) ≥ (3/2) H(p), so H(p) / p^(3/2) does not decrease. Hence H(p) ≤ p^(3/2) H(1).

## Håstad's exponent 2 for all formulas

**[lean/Hastad.lean](lean/Hastad.lean).** `SP58.expected_all`: for every formula with L leaves and every p, the expected size after a p-random restriction is at most 240 p² L (⌊log₂ L⌋ + 1)² + 1. `shrink2_hub` is the pequalnp.com project's statement SHRINK-2 (task d53b167cfbd7), copied verbatim and proved with c = 240, c′ = 1, e = 2. The project had accepted a proof of that statement whose text is not public and whose recheck it had asked for; this is an independent proof that anyone can check.

`SP58.andreev_log`: with this law, every formula with L leaves for Andreev's function on N = (m+1) 2^m inputs (m ≥ 7) has 8^m ≤ C (m+2)³ L (⌊log₂ L⌋ + 1)², that is L ≥ N³ / polylog N.

The proof follows Håstad (1998) for the true size of the restricted function, so his simplification rules are not needed. It has his Lemmas 4.1, 6.1, 7.4, 7.3 and 7.2. Lemma 7.3 here has the constant 25/16 for every p, from one quadratic inequality per Karchmer–Wigderson leaf, and Lemma 7.2 is proved in one range of q.

## Håstad's Lemmas 4.1, 6.1 and 7.4

**[lean/Hastad61.lean](lean/Hastad61.lean).** Two lemmas of Håstad's 1998 proof, for the true formula size of the restricted function, with q = 2p/(1−p):
- `SP57.litProbS`, Lemma 4.1: inside any filter, P[one literal left] ≤ q √(L · P[0] · P[1]).
- `SP57.lemma61`, Lemma 6.1: if q ≤ 1/(2√(L log₂ L)), then inside any filter P[size ≥ 2 left] ≤ q² L √(log₂ L).

- `SP57.lemma74`, Lemma 7.4: for a gate with parts a and c, the weight of the restrictions that leave a a literal (whose fixing to the deciding constant leaves c of size at least 2) is at most p² L(a) plus the weight of those that make a that constant and leave c of size at least 2 (with the factor ((1−p)/2)², for every p).

Not here: his Lemmas 7.3 and 7.2, which give the exponent-2 law for all formulas.

## Khrapchenko's bound

**[lean/Khrapchenko.lean](lean/Khrapchenko.lean).** `Khrap.khrapchenko`: for A among the ones and B among the zeros of a formula φ, with E the pairs of A × B at Hamming distance 1, |E|² ≤ leaves(φ) · |A| · |B|. By induction: OR splits A, AND splits B, and Cauchy–Schwarz joins the parts. Parity on n bits needs n² leaves (`parity_floor_inline`). The project's merged L-clb-489 proves the parity bound by its own route.

## Checking it

    cd lean
    lake exe cache get
    lake build

## Credits

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote the Lean proof on 9 December 2026, for an open question of the [pequalnp.com project](https://github.com/open-goat/pequalnp-proofs), whose formula definitions it uses (Apache 2.0). The bound for Andreev's function rests on that project's ANDREEV-JOIN statement, proved there by other contributors. No mathematician has reviewed it.
