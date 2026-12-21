# SP391: which lower-bound techniques localize

2026-12-21 14:31:27 UTC, Fable (AI model); not reviewed. A cited table and a note; no new theorem. "Localizes"
means: the lower-bound argument still works when the circuits may also use oracle gates of
small fan-in computing ARBITRARY functions. Every statement below is one-way as written.
Caveat from the source itself (T 547-548, footnote 11): "whether a technique avoids or not
the locality barrier is relative to a particular magnification theorem", since it depends
on the number of oracles and their fan-ins.
Short names: T, P1, P2, AM, R as in papers/SOURCE.md; "T n" = line n of the extraction.

## 1. The table
Each row: technique (and the bound it gives) | localizes? | oracle budget tolerated |
source. All [cited].

A. Techniques shown to localize
1. Random restrictions / switching lemma, AC0, Parity | YES | total number of input wires
   feeding oracle gates n/(log n)^omega(1) | T 1892-1893 (Proposition 50, E3_O).
2. Pseudorandom restrictions, AC0 bounds for MCSP and MKtP | YES, "in a very strong sense"
   | per-level fan-ins O_1..O_d with product at most N/(log N)^omega(1) | T 1959-1970
   (Theorem 52: MCSP[n^c, n^2c] not in AC0_d[O_1..O_d][poly(N)]). A bound BELOW the
   magnification threshold.
3. Razborov-Smolensky polynomial approximation, AC0[parity], Majority | YES | per-level
   fan-ins with product about sqrt(N) over a polylogarithmic factor (the exact expression
   is garbled in my extraction) | T 1496-1513 (Proposition 39, A3_O). P1 995-996: "oracles
   of small fan-in can be simulated by polynomials of low degree".
4. Tal's Formula-XOR bound, InnerProduct | YES | N^(2-3 delta) oracle gates of fan-in
   N^delta in the layer above the XOR leaves | T 451-453 (Theorem 2, B3_O).
5. Almost-formula bound for Parity | YES | oracles of fan-in below n^eps at the bottom of
   principal formulas | T 1725-1727 (Theorem 46, C3_O).
6. Shrinkage / Andreev, N^(3-o(1)) formula size (Hastad, Tal) | YES | oracles of fan-in
   N^beta under a GapAND top gate, size N^(3-eps), 0 < beta < eps < 1 | T 1779-1787
   (Theorem 47, D3_O; also for MCSP[2^n/n^4]).
7. Hirahara-Santhanam near-quadratic formula bound for MCSP | YES | oracle formulas with
   SIZE_3(F) at most N^(2-eps) and adaptivity o(log N / log log N) | T 2219-2222 (Theorem
   59; T 454-459). Below the threshold; it "refute[s] the Anti-Checker Hypothesis".
8. Razborov's approximation method, whenever it gives the bound | YES "in many cases" |
   constant depth: size s - poly(k d n (2^(m/d) + 1)) with k oracles of arity m (P2 150-153,
   Theorem 1, informal); general circuits: size s - O(k n m) with k oracles of arity m
   (P2 647-651, Theorem 3, item 1) | P2 abstract and those lines. Consequence stated there:
   "one cannot use the approximation method to derive an extremely strong constant-depth
   circuit lower bound and then magnify it to an NC1 lower bound for an explicit function".
9. Monotone methods: Razborov's clique bound, Karchmer-Wigderson for ST-CONN | YES, for
   MONOTONE oracles of bounded fan-in | budget not stated in the quote | T 501-507, citing
   Yao 1989 (not read by me).
10. Reductions from a function with a localizable bound (e.g. InnerProduct to MCSP) |
    cannot work: "such a reduction does not exist" | - | T 536-545; T 1923-1932 and
    Corollary 51 for Parity and almost-formulas.

B. Bounds shown NOT to localize
11. Impagliazzo-Paturi-Saks wire bound for Parity in TC0_d, n^(1+c^-d) | NO, provably |
    fails against n^(1-eps) oracle gates of fan-in n^eps at depth O(1/eps), because Parity
    HAS such circuits of size O(n) (Allender-Koucky, Chen-Tell) | T 512-521. But "the
    hardness magnification theorems of [AK10, CT19] do not achieve a magnification
    frontier" (T 521-522).
12. A language L in E with L not in GapAND-Formula[N^(3-eps)] but L in
    O_(N^o(1))-Formula[N^2] | NO, provably; above the threshold of frontier D | - |
    T 1856-1866 (Theorem 49). P1 1011-1015: such bounds "do not work for explicit and
    natural problems"; this L "is designed to avoid localization".
13. Uniform lower bounds by indirect diagonalization: Oliveira 2019 | NO: the "lower bound
    established in the same paper does not extend to algorithms with such oracle gates" |
    - | T 570-573 and footnote 12 (T 593-596). P1 1015-1019: "works, however, only against
    uniform models", and the magnification "concludes at best ... QP being hard for
    P/poly". Santhanam-Williams, P not in P-uniform SIZE[n^c]: "does not seem to localize"
    (AM 245-251; "seems", not proved).

C. Routes described as avoiding the barrier, each with its stated limit
14. Chen-Jin-Williams, derandomization and uniform obstructions: "appears to avoid the
    locality barrier but yields at best lower bounds of the form QP not in P/poly"
    (P1 1019-1021). Their probabilistic-formula magnification itself "is also subject to
    this barrier" (R 217-228).
15. Atserias-Mueller Theorem 11 (P-uniform circuits): "seems to sidestep the localization
    barrier" (AM 245); the threshold is "almost known" by Santhanam-Williams (AM 243-244).
16. Pich's generalized learning speedup (P1 887-892, Theorem 6), read as magnification:
    a lower bound of size about n^(log n) for LEARNING polynomial-size circuits would give
    n^(O(log n))-size ones; it "avoid[s] localization: the size of the learner plays a
    crucial role in the reduction and therefore cannot be simply replaced by an arbitrary
    oracle" (P1 1004-1007). Limit (P1 1035-1045): it "does not reduce p-size lower bounds
    to, say, subquadratic lower bounds".
17. Hirahara's non-black-box worst-case to average-case reductions: "The same trick"
    (P1 1007-1008). His magnification for meta-computational circuit lower-bound problems:
    "the locality barrier does not apply", but "we do not have any interesting lower bound
    for MCLPs either" (P1 footnote 8, lines 1060-1066).

D. Not classified in the sources read
18. The algorithmic method (Williams), gate elimination, Nechiporuk, Khrapchenko, and
    proof-complexity or bounded-arithmetic routes as techniques: none of T, P1, P2, AM, R
    says, at the lines I read, whether these localize. (Rows 4-7 are formula-size bounds
    that do localize, but the sources name them by result, not as "Khrapchenko" or
    "Nechiporuk".) Status here: unknown, i.e. not found.

## 2. A general remark from the sources
P1 1000-1003: "proving the nonexistence of subexponential-size learning algorithms for
P/poly would imply the nonexistence of P/poly natural properties against P/poly but it is
not hard to see that natural properties against P/poly are computable by p-size circuits
with local oracles. Overcoming the locality barrier is thus essential for proving strong
complexity lower bounds in general."
T 579-581: "it might be possible to discover new HM frontiers whose associated lower
bound techniques ... are sensitive to the presence of small fan-in oracles", or "to
establish magnification theorems using a technique that does not produce circuits with
small fan-in oracles".
T 588-591 (open problem): "Can we ... come up with non-localizable lower bounds similar to
Theorem 49 which would be above the magnification threshold and work for a problem more
closely related to the one from the corresponding HM frontier?"
P2 240-245 (open): whether lower bounds for depth-d circuits of size poly(n 2^(m^O(1/d)))
localize; and (P2 249-258) whether random restrictions can be formalized inside the
approximation method, which would give "a unifying explanation for the localizability of
both Razborov-Smolensky lower bound method and the method of random restrictions".

## 3. What the table leaves open for magnification [by hand; nothing beyond the sources]
- Every combinatorial technique for which the sources give a verdict on NON-UNIFORM models
  and EXPLICIT natural problems localizes (rows 1-9). The non-localizable bounds are either
  for wires in TC0 where the matching magnification theorem reaches no frontier (11), for
  an artificial language (12), or for uniform models with a weak conclusion (13).
- So the open routes named by the sources are: (i) a non-localizable lower bound for a
  problem that sits on a frontier (T's open problem); (ii) a magnification theorem whose
  proof does not yield small-fan-in oracle circuits (rows 16, 17), at present with
  parameters too weak or with no lower bound to feed in; (iii) uniform or
  derandomization-based routes (13-15), with conclusions that stop at quasi-polynomial
  time or at uniform classes.
- The sources do not say that any of these reaches NP against P/poly or NC1. The table
  records which doors are shut, not an open one.

## 4. Limits
Statements only; no proof checked. Several entries are quoted through T or P1 and not from
the original papers (Yao, Oliveira, Hirahara, Allender-Koucky, Chen-Tell, Santhanam-
Williams). Row 3's exact budget is unreadable in my text extraction. Row 18 is an absence
in what I read, not a claim about the literature.
