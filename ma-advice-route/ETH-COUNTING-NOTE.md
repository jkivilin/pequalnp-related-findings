# Counting via the ETH-refutation preprint: boundary normalisation and digit truncation (working note)

Written 2026-12-13 00:27. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here with exact fractions on
small instances (`dyadic.py`, under fate); **read** = the two cited TeX files,
fetched into `cited-tex/`; only the cited statements were read (main theorem,
main_full_version.tex lines 78–90; Boolean tensor contraction theorem,
quantitative-reduction.tex lines 15–48). No proof was read and nothing from
that repository was run. "mine" marks my own remarks; section 6 is exploratory
and **unproved**.

## Status of the premise

Everything below is **conditional on two theorems of an unreviewed preprint**
("The Exponential Time Hypothesis is False", OpenAI, dated 25 October 2026).
Our own literature report (`litsearch-REPORT.md`) records it as an existing
preprint whose claim is under examination by an expert working group, with no
verdict and no refutation found at the time of that report. I did not verify
it, and this project does not adopt it as a premise of ours: it checks
pjscruggs's derivation from the cited statements. Neither ETH nor its negation
is otherwise used.

From the same report (not re-checked by me): an independent elementary proof of the
#3SAT statement is listed (Mazor–Pass, ECCC TR26-347), and one reading that found
no error puts the size at which the bound beats 2^n between n ≈ 10^32 and 10^3517.
So "2^(o(n))" here is an asymptotic statement with a very distant crossover.

## Verdicts (all conditional on the cited theorems)

| item | verdict |
|---|---|
| (1) the 3-CNF route for g = o(n·√log n) gates | **correct** |
| (2) **the boundary normalisation**: cluster entries are dyadics in [0, 1] | **correct** (proved; exact on 52,748 entries) |
| (3) cubic core, N ≤ 5e, M ≤ 6e | **correct** |
| (4) **the digit truncation** | **correct** (proved; exact on 93 networks with entries far longer than L) |
| the coordinator's concern: entries longer than L = 40s | **no extra loss**: see section 4 |
| (5) fit to the cited tensor theorem | **correct as read**: ring (Z/2^(P₀))[V]/(V^ℓ) with P₀, ℓ ≤ Cs, edges ≤ Cs, degree ≤ ⌈s^(9/10)⌉, polynomial space |

## 1. The statements (read)

- **Main theorem.** For fixed k ≥ 2: #F for a k-CNF on n ≥ 20 variables with m clauses in
  (n + m)^(O(1))·2^(O(n·log log n/√log n)) bit operations and polynomial space; with m ≤ D·n, time (n + m)^(O(1))·2^(O(n/√log n)).
- **Tensor theorem.** A bipartite Boolean tensor network with ≤ Cs edges, maximum
  degree ≤ ⌈s^(9/10)⌉, polynomially many vertices, entries in (Z/2^(P₀)Z)[V]/(V^ℓ) with 1 ≤ P₀, ℓ ≤ Cs, each entry computable in
  time (s + 𝓛)^b·2^(A·s^(9/10)) and polynomial space: the contraction is computed in (s + 𝓛)^(O(1))·2^(O(s/√log s)) bit operations
  and polynomial space.

## 2. The 3-CNF route

One variable per wire, at most four width-3 clauses per gate and a unit clause
for the output: r + g ≤ 2g + 1 variables, ≤ 4g + 1 clauses, and the satisfying assignments
are in bijection with the accepting coin strings. With g = o(n·√log n) the exponent O(g/√log g) is
o(n). ✓ The count is exact, so this case does not even need the promise.

## 3. Boundary normalisation

A cluster is any set of vertices of the weighted network (weight 1/2 per coin
value, 0/1 gate relations, directed equality nodes, output pinned to 1). Its
entry for a boundary assignment sums over its internal edges. Fix the values
on the incoming boundary edges. Inside, every wire is produced either by an
incoming edge or by an internal vertex, and the internal graph is acyclic (a
subgraph of the circuit), so the internal coins determine all internal and
outgoing wires. The entry is therefore the probability, over the internal
coins, that the outgoing wires take the prescribed values and the internal
pin holds: a dyadic rational in [0, 1]. ✓ Cycles in the quotient graph do not
matter, because the statement is about one cluster at a time. Contracting
degree ≤ 2 vertices, loops and parallel pairs only changes the partition into
clusters.
- Script N1: 248 random circuits; the weighted contraction equals the
  acceptance probability, and all 52,748 entries of random clusters (random
  vertex subsets, every boundary assignment) are dyadic and in [0, 1].
- Core: cycle rank ≤ e, so ≤ 2e vertices and 3e edges; subdividing every edge:
  N ≤ 5e, M ≤ 6e, bipartite, degree 3. ✓

## 4. Digit truncation

Write each entry as Σ_(j≥0) b_j·2^(−j) (b₀ the units bit) and let P(V) = Σ_j b_j·V^j be its full digit
polynomial; Z(V) is the contraction with these polynomials.
- Z(1/2) is the exact probability p (evaluation at 1/2 is a ring homomorphism).
- **Entries longer than L.** The coefficient of V^j in Z depends only on entry digits of
  index ≤ j. So for j ≤ L it is unchanged if every entry is cut at digit L. Hence
  "truncate the entries at L and work modulo V^(L+1)" computes exactly Z mod V^(L+1). The mass of the
  dropped entry digits is not a separate loss: it is part of the degree > L tail
  of Z, which the tail bound covers. ✓ (This is the coordinator's concern; it
  does not arise.)
- Coefficients: all are nonnegative integers, and the coefficient of V^j is at most (assignments) × (ways to split j
  among N polynomials with 0/1 coefficients) = 2^M·C(j + N − 1, N − 1) ≤ 2^(M+j+N). For j ≤ L that is below 2^(51s) < 2^(64s), so
  reduction modulo 2^(64s) loses nothing. ✓
- Tail: Σ_(j>L) c_j·2^(−j) ≤ 2^(−L/2)·Σ_j c_j·2^(−j/2) = 2^(−L/2)·Z(2^(−1/2)) ≤ 2^(−L/2)·2^M·(1 − 2^(−1/2))^(−N), since each digit polynomial is ≤ 1/(1 − t) at t = 2^(−1/2). With N ≤ 5e:
  (1 − 2^(−1/2))^(−5e) = 2^(8.86e) ≤ 2^(10s), so the tail is ≤ 2^(−20s + 6s + 10s) = 2^(−4s). ✓
- The computed value lies in [p − 2^(−4s), p] and p is within 2^(−n) of 0 or 1 with s ≥ n:
  rounding gives the label. ✓
- Script N2: 93 random networks with 24-digit entries and L = 6, 10, 14: the
  truncated contraction equals the low coefficients of the full one exactly;
  the coefficient bound holds; the gap is in [0, bound] (at most 2% of the bound).

## 5. Fit to the tensor theorem

Edges ≤ 6s; degree 3; P₀ = 64s and ℓ = 40s + 1, both ≤ Cs with C = 64; entries are probabilities of
tree-like clusters, computable exactly in polynomial time and then cut at L
digits. Time poly·2^(O(s/√log s)) with s = max(n, e): 2^(o(n)) when e = o(n·√log n). Polynomial space. ✓ The post is
right that reducing the integer count modulo a power of two would need about
r bits of modulus, which the theorem's P₀ ≤ Cs does not allow when r ≫ s; the digit
polynomial is what avoids it.

## 6. The further direction (mine; unproved)

Replacing the excess e = Σ(fanout − 1) by the number h of shared values: a value with
many ports is one variable but many edges, and the cited theorem counts
edges (it allows degree up to s^(9/10), so a single high-degree equality vertex is
permitted, but its ports still count). So the theorem as stated gives e, not
h. Getting h would need either a contraction bound in terms of vertices, or
structure in the pieces between shared values (each is a formula in its
private coins, but a shared value may enter it many times). I have no
argument for either.

## Script

`dyadic.py`: N1 boundary normalisation; N2 digit truncation; N3 arithmetic.
