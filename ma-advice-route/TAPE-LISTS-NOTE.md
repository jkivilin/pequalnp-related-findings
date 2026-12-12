# Deterministic tape lists and residual triangular rank (working note)

Written 2026-12-12 09:33. Nothing was posted. Status words: **proved** = short self-contained argument
given here (paper, not machine-checked) and, where marked, an exhaustive small check by
`lists.py`; **paper** = argument sketched, relies on a cited result; **unsure** = not settled.

Setting: a paired MA language with a perfect-completeness verifier; for a message w on a side,
its rejection row R_w is the set of coin strings on which it is rejected. A list H is a set
of coin strings computable in time 2^(O(n)).

## Re-check of the three confirmed points: all correct

1. **A list that hits every nonzero YES rejection row infinitely often gives Q** (proved).
   Machine 1 accepts a side iff some message passes all of H. It accepts every YES. If it
   rejects the NO infinitely often, it is a Q machine. Otherwise the NO side eventually has an
   H-passing message, necessarily imperfect. Machine 2 accepts a side iff the **opposite**
   side has an H-passing message together with a tape rejecting it. It accepts the YES
   eventually, and rejects the NO at every length where all H-passing YES messages are
   perfect. One of the two machines works; neither needs to know the good lengths.
2. **GF(2), degree ≤ d: the list of all tapes of weight ≤ d** (proved; exhaustive for r ≤ 4).
   The coefficient of a monomial S is the sum of the values on the points below S.
3. **If Q fails, both sides have t-histories for every fixed t, eventually** (proved). Under ¬Q
   an NE predicate of the side holds on the YES eventually iff it holds on the NO eventually.
   F_t on YES ⇒ E_t on YES (the filter keeps a perfect row) ⇒ E_t on NO ⇒ F_(t+1) on NO (block
   extension) ⇒ F_(t+1) on YES. So a constant bound on the triangular rank inside a fixed
   NE-checkable filter, infinitely often, on either side, gives Q. The induction is over a
   constant number of "eventually" steps, so t cannot grow.

## The open question: what I found

Summary: two new classes where an explicit list works, with rank zero left over; a reduction
of the message-dependent version to satisfiability search; and obstructions showing the list
method cannot reach AC⁰, ROBPs or general CNF acceptance. I found no case where leaving a
positive constant rank helps over leaving rank zero.

### New positive results

**A. Sparse GF(2) polynomials of any degree** (proved; exhaustive for r ≤ 4, random to r = 10).
*Lemma.* A nonzero multilinear polynomial over GF(2) with s monomials is nonzero at some point
with at most ⌊log₂ s⌋ zero coordinates.
(Probably folklore. Likely sources, from memory and unverified: Roth–Benedek, SIAM J. Comput. 20(2), 1991, and Clausen–Dress–Grabmeier–Karpinski, TCS 84, 1991, on low-co-weight test sets. "New" here means new to this thread.)
*Proof.* Induct on the variables. Write f = x₁g + h. If g + h ≠ 0, set x₁ = 1: the restriction
g + h is nonzero with at most s monomials. If g + h = 0, then f = (x₁ + 1)g has 2|g| monomials;
set x₁ = 0: the restriction g is nonzero with s/2 monomials, and one zero was spent. ∎
*Consequence.* If for every message the acceptance predicate is a GF(2) polynomial in the r
coins with at most s monomials (any degree), the list of all tapes with at most ⌊log₂(s + 1)⌋
zeros hits every nonzero rejection row, on both sides, at every length. Its size is
Σ_{i ≤ log₂(s+1)} C(r, i) ≤ r^(log₂(s+1)), which is 2^(O(n)) when log₂ s = O(n / log r), in
particular quasi-polynomial for s = poly(n). So **Q holds unconditionally** for such verifiers
(parities of ANDs of the coins; no bound on fan-in).
This is outside "a known low-dimensional function space": the s-sparse polynomials span all
functions.

**B. Rejection rows with short certificates** (paper; uses the universal sets of Naor,
Schulman and Srinivasan, FOCS 1995, size 2^k·k^(O(log k))·log n, which I confirmed only from a
search abstract; the hitting property itself is checked on small cases).
If every nonzero rejection row contains a subcube of codimension ≤ D (the rejection predicate
is a DNF of width ≤ D of any size, equivalently acceptance is a CNF with clauses of width ≤ D;
or the verifier reads its coins by a decision tree of depth ≤ D), then any (r, D)-universal
set hits every nonzero row. For D = cn its size is 2^(D(1+o(1)))·log r = 2^(O(n)). So **Q holds
unconditionally** for verifiers that, for each message, look at no more than cn of their coins
adaptively, however long the coin string is. The weight-≤-D list would also work but has size
r^D, too large for D = cn; the universal set is what makes linear D affordable. The span of
these functions has dimension about r^D, again not a small space.

**C. Message-dependent lists are satisfiability search** (proved, elementary).
With perfect completeness, x ∈ L iff some message has an **unsatisfiable** rejection
predicate. A list H(w) computed from the message that contains a rejecting tape whenever one
exists is exactly a search-to-list algorithm for satisfiability of the rejection class, with
budget 2^(O(n)) = 2^(r^(1/k)) for r = n^k coins. When satisfiability of the class is decidable
in polynomial time the language is in NP outright, with no lists: read-once branching
programs and OBDDs (reachability), DNFs, combinatorial rectangles, read-once formulas, 2-CNF,
Horn, affine systems, a single threshold function. So for these classes Q is trivial provided
the hypothesis is on the **rejection predicate of every message** on the YES side.

### Obstructions

**D. Message-independent lists cannot handle "all but one tape" rows** (proved; counting; holds
white-box). Take any verifier in which, on the YES side, each imperfect message w rejects on
exactly one tape a_w, the a_w distinct (for example a_w = w padded with zeros; acceptance is a
single clause of width r). For any list H the messages with a_w ∉ H pass H, there are at least
2^|w| − |H| of them, and their rejection matrix is the identity, which is triangular. So the
triangular rank left by H is at least 2^|w| − |H|: unbounded as soon as messages are longer than
the list's exponent. The same holds for a list that depends on the verifier's description,
since the verifier is fixed and the count does not care how H was found. Such rows are in AC⁰
(depth 1), in width-2 read-once branching programs, and their rejection sets are rectangles.
So **for AC⁰, ROBPs, rectangles and CNF acceptance of unbounded width no fixed list leaves
bounded triangular rank**, whatever the construction. (This defeats the method, not Q: such a
verifier can sit on a trivial language.)

**E. Message-dependent lists for CNF rejection would give fast 3-SAT** (paper; conditional). If the
rejection predicate may be an arbitrary 3-CNF in r coins, a list of 2^(r^(1/k)) tapes containing
a satisfying assignment whenever there is one decides 3-SAT in time 2^(O(r^(1/k))). (Corrected
2026-12-12: this was first stated as contradicting ETH, which is claimed refuted. 2^(O(r^(1/k)))
is far below the claimed 2^(r/(log r)^(1/2+o(1))) and not known; the obstruction now rests on the
weaker belief that 3-SAT needs 2^(r^ε) time for some fixed ε > 0.)

**F. Black box.** For a verifier given as an oracle, a deterministic procedure making 2^(O(n))
queries leaves untouched near-perfect rows as in D; the same count applies (paper). Combined
with project 119's oracle, nothing of this kind survives relativization beyond short messages
and few coins.

### The relaxations asked about

- **Leaving rank c > 0 instead of 0** (unsure): in A, B and the low-degree case the lists leave
  rank 0. In D the rank left is astronomically large, not a small constant. I found no class
  where a list provably leaves a small positive rank but cannot be improved to leave none.
  For a single linear space U of rows the rank left is dim(U) minus the rank of evaluation on
  H, so allowing c saves c tapes and nothing more.
- **Rank condensers, subspace-evasive sets** (unsure): the natural formulation is a list whose
  evaluation map is injective, up to dimension c, on every space from a family. For the family
  of all D-dimensional spaces this is impossible below 2^r tapes. A is the case "spans of s
  monomials". I did not find a further family for which known condensers give a list.
- **Combining with filters from project 120** (paper): point 3 above already allows any fixed
  NE-checkable filter in place of "passes H". C shows what a white-box filter amounts to. A
  filter of the form "w has a short description" bounds the number of rows by 2^(cn) but not
  their triangular rank.

### Where this leaves ACC⁰ in the coins

Project 118's routes give Q⁰ for ACC⁰ because a generator hits **dense** rejection sets, which
is what the NO side has. Q additionally needs control of the YES side's nearly perfect rows,
whose rejection sets can be single tapes. By D no list does that for classes containing
single clauses, and by C and E doing it per message is satisfiability search. So the list
method does not reach ACC⁰, and I see no obstruction to Q itself for ACC⁰ other than this.

## Script

`lists.py`: part 1, the weight-≤-degree list for all 65,808 nonzero functions on r ≤ 4 bits;
part 2, the sparse lemma for the same functions and 1,200 random sparse polynomials on 6 to 10
bits, with sample list sizes; part 3, greedy universal sets for (r, D) up to (7, 3) meet every
subcube of codimension ≤ D.

## Files

`DONE.md`, `PROGRESS.md`, `lists.py`, and the given files. No paper was downloaded; the one
external reference (Naor–Schulman–Srinivasan) was confirmed from a search result only.
