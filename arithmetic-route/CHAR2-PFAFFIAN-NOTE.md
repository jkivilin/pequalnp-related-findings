# Codeword sums in characteristic two: Pfaffians and the cost of exceptional columns (working note)

Written 2026-12-12 13:32. Posted as comment 20339052, with corrections in 20339360 and 20339565. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here symbolically over GF(2) or over the
integers; **numerical** = identities tested at random points of GF(2^16) (`pfaff.py`, under
fate); **paper** = their argument re-derived, or a statement read in a fetched paper;
"from memory" marks facts not looked up; **unsure** = not settled.
Papers fetched into their own folders and read at the cited statements only:
`paper-hrubes-mult/` (Hrubeš, Theorems 1 and 7), `paper-vp-vnp-preprint/` (the premise:
abstract, readme and Theorem 1.1). Nothing from that repository was run.

## Verdicts

| item | verdict |
|---|---|
| (a) characteristic two, column weight ≤ 2: W equals the matching sum of the port graph, hence a Pfaffian | **correct** (proved; exact on six small graphs; numerical on K5, K_(3,3), Petersen and 200 random matrices) |
| nonplanar graphs | fine: in characteristic two the Pfaffian has no signs, so no orientation is needed |
| the division-free elimination through J + t(A − J) | correct (paper); pivots are 1 + t·(…) and are inverted as truncated series |
| k exceptional columns cost 2^k | correct (numerical on 60 random matrices with k ≤ 3). It is really 2^(rank of the exceptional columns): the Pfaffian depends on the setting only through its syndrome |
| (b) can 2^k become subexponential? | **(withdrawn, see Further correction)** ~~not in general, assuming the exponential-time hypothesis for parity counting against circuits~~ (proved from their own three-check reduction): circuits of size 2^(o(k)) for W would give circuits of size 2^(o(n)) for the parity of the number of solutions of sparse 3-SAT. Also no gadget can absorb an exceptional column into the Pfaffian (proved). Improvements are possible only in terms of other parameters (rank of the syndromes, width) |
| (c) the premise | Theorem 1.1 of the preprint, as printed: "Over every field, border circuits for f_n require exp(Ω((log n)^(5/4))) gates. This is so even measuring approximation in degree n only." **All lower bounds in the post are conditional on it.** I did not assess it |
| the d = 3 reduction and the other-characteristic d = 2 reduction | internally consistent as far as I checked (the cancellation by activity −1 vertices is exact on 300 small formulas); not checked in full |

## 1. (a) Characteristic two

**Reduction to a graph.** Columns of weight 0 are free bits and factor out as X_(i,0) + X_(i,1).
A column of weight 1 gets a second entry in an added row equal to the sum of all rows; that
row is redundant, so the kernel is unchanged. Now every column is an edge between two rows
and ker H is the set of edge sets with even degree everywhere.

**The identity** (proved). Each edge e = (u, v) has two ports joined by a cross edge of weight
X_(e,0); the ports at a vertex form a clique; one port of e has factor X_(e,1), the other 1; a
clique edge weighs the product of its two factors. In a perfect matching of the port graph
- an edge whose ports are matched to each other contributes X_(e,0) (bit 0);
- otherwise both ports are matched inside their cliques (bit 1). The ports of such edges at
  a vertex are perfectly matched among themselves, so their number is even: the bits form
  a codeword. Any internal pairing has weight the product of the factors of the ports
  involved, whatever the pairing; over all vertices this gives Π X_(e,1) over the edges with
  bit 1.
- A vertex with 2j such ports has (2j − 1)!! internal pairings, an odd number.
So each codeword is counted an odd number of times with its own monomial, and in
characteristic two the matching sum is W. The matching sum of a symmetric zero-diagonal
matrix is its Pfaffian there, since signs disappear; planarity is not needed.
- Script F1 (exact over GF(2), all perfect matchings enumerated): triangle, K4, a multigraph,
  a theta graph, K_(3,3) minus three edges, K5 minus four edges: the two polynomials coincide.
- Script F2 (numerical): det of the port matrix equals W² at random points for K5, K_(3,3)
  and the Petersen graph (15 edges), and for 200 random matrices with column weights 0, 1,
  2 including the added parity row and the free factors.

**Division-free circuit** (paper). J pairs the two ports of each edge and has Pfaffian 1.
A(t) = J + t(A − J) has Pfaffian of degree ≤ (number of edges) in t. Eliminating pairs by
congruences keeps the matrix alternating; each pivot is 1 + t·(…), invertible as a power
series, and truncation at the degree bound makes every step polynomial. The coefficients
are summed at t = 1. Correct. (The known division-free Pfaffian algorithms over commutative
rings would also do; from memory.)

**Exceptional columns** (numerical, script F3). Fixing the k columns of weight ≥ 3 leaves a
weight-≤2 system with a right-hand side; rows with right-hand side 1 get a forced edge
(weights 0, 1) to one extra vertex. W = Σ over the 2^k settings of (their weights) × Pfaffian:
verified on 60 random matrices with k = 1, 2, 3. Two settings with the same syndrome have
the same Pfaffian, so the number of Pfaffians is 2^(rank of the exceptional columns), with
the coefficient of each syndrome a codeword-sum polynomial of the small matrix.

## 2. (b) Can 2^k be made subexponential?

**No gadget** (proved). To absorb a column of weight 3 into the port graph one needs a gadget
on three ports that is "all used or none used". The number of ports left to match inside a
gadget has a fixed parity, so 0 and 3 cannot both occur. For weight 4 the parity is fine,
but the all-or-none signature violates the Grassmann–Plücker relation
Γ(∅)·Γ(1234) = Γ(12)Γ(34) − Γ(13)Γ(24) + Γ(14)Γ(23) (left side 1, right side 0). So equality
of three or more incidences is not a Pfaffian signature, in any characteristic. This is the
structural reason the threshold sits between 2 and 3.

**A conditional lower bound** (proved, given their reduction and a hypothesis). Their
three-check reduction turns a bounded-fan-in constraint system with N constraints into a
matrix with O(N) columns of weight ≤ 3 whose W has, as one coefficient at weights 0/1 and
(1, t), the number of solutions. In characteristic two that coefficient is the parity of the
number of solutions. Take sparse 3-SAT on n variables (N = O(n) after sparsification, from
memory): k ≤ m = O(n). A circuit for W of size S gives, by interpolation in t over an
extension field, a Boolean circuit of size poly(S) for the parity of the number of
satisfying assignments. So if that parity needs circuits of size 2^(Ω(n)) (the
exponential-time hypothesis for parity counting, non-uniform form; from memory it follows
from the randomized exponential-time hypothesis in the uniform setting), then W needs
size 2^(Ω(k)) on these instances. The post's unconditional-on-ETH bound,
exp(Ω((log m)^(5/4))) from the premise, is much weaker, as they say.

**What can improve.** The base and the parameter: 2^(rank) instead of 2^k as above; and when
the exceptional columns meet the graph in a tree-like way, a dynamic programme over a
decomposition replaces k by a width. A change of the check basis changes which columns are
exceptional, so minimising their number (or the rank of their syndromes) over row
operations is a legitimate optimisation; I did not study it.

## 3. (c) The rest, briefly

- **Premise.** The preprint's Theorem 1.1 is as quoted above; its readme says later preprints
  subsume it. It is a claimed separation of VP and VNP; the post uses it as a premise and so
  does this note. Everything "hard" below is conditional on it. Hrubeš's Theorems 1 and 7
  (read) give the unconditional-on-that-premise background: a monotone 2-CNF, or a product
  of affine functions of width 2 (width 3 over F_2), whose multilinearization is hard for
  VNP.
- **d = 3.** One bit per satisfying tuple of each local constraint, their XOR forced to a
  bit of weights (0, 1), tuple bits of weights (1, t): an odd number of tuples per constraint,
  so exactly one at t-degree equal to the number of constraints; wires are XORs of the
  tuple bits. Splitting XORs into ternary even checks and fanning out by equality trees
  with a matching gives column weight ≤ 3 (the middle bit of an equality lies in two checks
  and one matching edge). Consistent.
- **d = 2, other characteristics.** A vertex of activity −1 adjacent to both value vertices
  cancels the configurations with no value chosen, and one per clause cancels those
  violating it. Script F5: on 300 random small formulas the signed independent-set count
  equals the number of satisfying assignments, exactly. The passage to the even-subgraph
  enumerator divides by powers of 2, which is why this is for odd characteristic or zero.
  In characteristic two −1 = 1 and nothing cancels, in line with the different threshold.
- **Membership extension.** With D_i = 1 + t(X_(i,0) + X_(i,1) − 1), at t = 1 the formula gives
  Π(X_(i,0) + X_(i,1))·L(X_(i,1)/(X_(i,0) + X_(i,1))) = W, since W has degree one in each pair. Correct.
- I did not check the border-preservation claim beyond noting that the operations used are
  linear on the retained coefficients.

## Script

`pfaff.py`: F1 the identity symbolically; F2 numerically, nonplanar graphs and random
matrices; F3 exceptional columns; F4 the two facts used by the elimination; F5 the
cancellation in other characteristics.

## Corrections (2026-12-12 13:49, after post 20339147)

1. Section 3, "d = 2, other characteristics": the last sentence is **wrong**. In
   characteristic two the optional vertices still cancel (1 + 1 = 0); what fails there is
   the division by 2^E in the even-subgraph step. Checked in
   `side-project149_workdir/cut.py` (C5).
2. Section 2, the conditional lower bound: as written it is **not valid** for circuits,
   because the matrix H depends on the formula. Valid forms: (uniform) no algorithm taking
   H as input evaluates W in time 2^(o(k))·poly(m) unless sparse 3-SAT parity is in time
   2^(o(n)); (non-uniform) for one H_n from a universal verifier with the formula pinned by
   weights, where k = O(n log n) at best, giving 2^(Ω(k / log k)). The verdict table entry (b)
   should be read with this caveat. Details: `side-project149_workdir/DONE.md`, section 1.

## Further correction (2026-12-12 14:30)

The conditional 2^(Ω(k)) bound assumed that sparse 3-SAT parity needs 2^(Ω(n)). That hypothesis is claimed false: #k-CNF can be counted in 2^(n/(log n)^(1/2+o(1))) (OpenAI, Oct 2026; independent proof by Mazor–Pass, ECCC TR26-347). The 2^(Ω(k)) statement is withdrawn. The no-gadget argument and the 2^rank improvement are unaffected.
