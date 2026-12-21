# SP391: which lower-bound techniques localize

2026-12-21 14:37:06 UTC, Fable (AI model); reviewed by another AI model (Opus): the content of every row
confirmed; this is the version after its fixes (first version: NOTES-v1.md). A cited table
and a note; no new theorem. "Localizes" means: the lower-bound argument still works when
the circuits may also use oracle gates of small fan-in computing ARBITRARY functions.
Every statement below is one-way as written.
Caveat from the source itself (T 546-547, footnote 11): "whether a technique avoids or not
the locality barrier is relative to a particular magnification theorem", since it depends
on the number of oracles and their fan-ins.
Short names: T, P1, P2, AM, R as in papers/SOURCE.md; "T n" = line n of the extraction.

## 1. The table
Each row: technique (and the bound it gives) | verdict | oracle budget tolerated | source.
All [cited] unless marked.

A. Techniques shown to localize
1. Random restrictions / switching lemma, AC0, Parity | localizes | total number of input
   wires feeding oracle gates n/(log n)^omega(1) | T 1895-1896 (Proposition 50, E3_O).
2. Pseudorandom restrictions, AC0 bound for MCSP | localizes, "in a very strong sense" |
   per-level fan-ins O_1..O_d with product at most N/(log N)^omega(1) | T 1959-1970
   (Theorem 52, stated for MCSP[n^c, n^2c] only; MKtP is named only in the lead-in, T 1960).
   A bound BELOW the magnification threshold.
3. Razborov-Smolensky polynomial approximation, AC0[parity], Majority | localizes |
   prod_(i=1..d) O_i <= sqrt(N) / omega(log N)^d: Majority is then not computable by depth-d
   polynomial-size (AC0[parity])^O circuits whose level-i oracle gates have fan-in at most
   O_i | T 1505-1513 (Proposition 39, A3_O); the formula is unreadable in my text
   extraction and is given here [per review], from the paper's arXiv source. P1 995-996:
   "oracles of small fan-in can be simulated by polynomials of low degree".
4. Tal's Formula-XOR bound, InnerProduct | localizes | N^(2-3 delta) oracle gates of
   fan-in N^delta in the layer above the XOR leaves | T 478-480 (Theorem 2, B3_O).
5. Almost-formula bound for Parity | localizes | oracles of fan-in below n^eps at the
   bottom of principal formulas | T 1726-1728 (Theorem 46, C3_O).
6. Shrinkage / Andreev, N^(3-o(1)) formula size (Hastad, Tal) | localizes | oracles of
   fan-in N^beta under a GapAND top gate, size N^(3-eps), 0 < beta < eps < 1 | T 1779-1787
   (Theorem 47, D3_O; also for MCSP[2^n/n^4]).
7. Hirahara-Santhanam near-quadratic formula bound for MCSP | localizes | oracle formulas
   with SIZE_3(F) at most N^(2-eps) and adaptivity o(log N / log log N) | T 482-487 (B4_O)
   and 2219-2222 (Theorem 59). Below the threshold; it "refute[s] the Anti-Checker
   Hypothesis".
8. Razborov's approximation method, whenever it gives the bound | localizes "in many
   cases" | constant depth: from the method's bound s at depth d(2d+6) (P2 1021) one gets
   size s - poly(k d n (2^(m/d) + 1)) at depth d with k oracles of arity m (P2 150-153,
   Theorem 1, informal): a depth loss from d(2d+6) to d; general circuits: size
   s - O(k n m) with k oracles of arity m (P2 647-651, Theorem 3, item 1) | P2 abstract.
   Consequence stated there: "one cannot use the approximation method to derive an
   extremely strong constant-depth circuit lower bound and then magnify it to an NC1
   lower bound for an explicit function".
9. Monotone methods: Razborov's clique bound, Karchmer-Wigderson for ST-CONN | localizes
   (MONOTONE oracles only), bounded fan-in | T 501-507, citing Yao 1989; P2 226-228
   ("some concrete monotone circuit lower bounds such as the lower bound of Razborov
   localize"). Yao not read by me.

A'. Ruled out, in a stated form
10. Reductions from a function with a localizable bound | ruled out, for the stated form
    only: a reduction from InnerProduct to MCSP[2^(n^(1/3)), 2^(n^(2/3))] that would give
    the Formula-XOR bound "does not exist" (T 527-541, key 538-539); and Corollary 51 for
    Parity and almost-formulas under its size condition (T 1923-1932).

B. Bounds shown or stated NOT to localize
11. Impagliazzo-Paturi-Saks wire bound for Parity in TC0_d, n^(1+c^-d) | does not
    localize, provably | fails against n^(1-eps) oracle gates of fan-in n^eps at depth
    O(1/eps), because Parity HAS such circuits of size O(n) (Allender-Koucky, Chen-Tell) |
    T 512-521. But "the hardness magnification theorems of [AK10, CT19] do not achieve a
    magnification frontier" (T 521-522). Note: this is a non-uniform model and an explicit
    function.
12. A language L in E with L not in GapAND-Formula[N^(3-eps)] but L in
    O_(N^o(1))-Formula[N^2] | does not localize, provably; above the threshold of frontier
    D | T 1856-1866 (Theorem 49). P1 1011-1015: such bounds "do not work for explicit and
    natural problems"; this L "is designed to avoid localization".
13. Uniform lower bounds by indirect diagonalization: Oliveira 2019 | does not localize:
    the "lower bound established in the same paper does not extend to algorithms with
    such oracle gates" | T 570-575 and footnote 12 (T 593-596). P1 1015-1019: "works,
    however, only against uniform models", and the magnification "concludes at best ...
    QP being hard for P/poly". Santhanam-Williams, P not in P-uniform SIZE[n^c]: "does not
    seem to localize" (AM 245-251; "seems", not proved).

C. Routes described as avoiding the barrier, each with its stated limit
14. Chen-Jin-Williams, derandomization and uniform obstructions: "appears to avoid the
    locality barrier but yields at best lower bounds of the form QP not in P/poly"
    (P1 1019-1021). Their probabilistic-formula magnification itself "is also subject to
    this barrier" (R 217-228).
15. Atserias-Mueller Theorem 11 (P-uniform circuits): "seems to sidestep the localization
    barrier" (AM 245); the threshold is "almost known" by Santhanam-Williams (AM 243-244).
16. Pich's generalized learning speedup (P1 886-892, Theorem 6; it assumes learning from
    RANDOM EXAMPLES), read as magnification: a lower bound of size about n^(log n) for
    learning polynomial-size circuits would give n^(O(log n))-size ones. Hedged in the
    source: "avoiding localization: the size of the learner plays a crucial role in the
    reduction and therefore cannot be simply replaced by an arbitrary oracle" (P1
    1004-1007), and "Theorem 6 does not seem to localize in this sense either ... there
    seems to be no reason to expect that p-size circuits are learnable by circuits of size
    O(n^(log n)) extended with oracles of fan-in n^o(1)" (P1 1030-1033): "seems", not
    proved. Limit (P1 1035-1045): it "does not reduce p-size lower bounds to, say,
    subquadratic lower bounds".
17. Hirahara's non-black-box worst-case to average-case reductions: "The same trick"
    (P1 1007-1008). His magnification for meta-computational circuit lower-bound problems:
    "the locality barrier does not apply", but "we do not have any interesting lower bound
    for MCLPs either" (P1 footnote 8, lines 1060-1066).
17a. Two more that "could be potentially classified as nonlocalizable hardness
    magnifications" (P1 footnote 7, 1022-1023 and 1052-1058): Buresh-Oppenheim-Santhanam
    (only for nondeterministic circuits) and Tal's average-case to worst-case formula
    result (magnifies "at best to an s^2-size lower bound", and "the weak lower bound
    obtained via [it] would likely localize").
17b. A candidate, believed and not proved (P2 272-280): "I believe that Barrington-
    Straubing lower bound for Omega(n log log n)-size formulas of constant-depth with
    parity gates can be used to show the hardness of MCSP[n^c, 2n^c]" for such formulas;
    "if we could make the lower bound work for circuits instead of formulas, it would
    give us an example of a concrete nonlocalizable lower bound". And the question: "There
    are several other lower bounds which work only for computational models of nearly
    linear size. Is it possible that the weakness of these lower bounds is a result of
    their sensitivity to the presence of local oracles?"

D. Not classified in the sources read
18. The algorithmic method (Williams), gate elimination, Nechiporuk, Khrapchenko, and
    proof-complexity or bounded-arithmetic routes as techniques: none of T, P1, P2, AM, R
    says, at the lines I read, whether these localize. T's appendix (T 2736-2747) lists
    the Allender-Koucky / Chen-Tell magnification for TC0 and related classes without a
    locality verdict for ACC0-type bounds. Not checked: Ren-Santhanam-Wang; ECCC (down).
    [per review] arXiv searches for "locality barrier" and "localizable" since 2022 give
    only P2 and AM. Status: not found, not a claim about the literature.

## 2. General remarks and open problems, in the sources' words
P2 99-101: "There are examples of non-localizable lower bounds but they suffer from
drawbacks such as that they do not achieve an HM-frontier or they yield at best uniform
lower bounds or 'non-explicit' lower bounds of the form QP not in P/poly".
P1 1000-1003: "proving the nonexistence of subexponential-size learning algorithms for
P/poly would imply the nonexistence of P/poly natural properties against P/poly but it is
not hard to see that natural properties against P/poly are computable by p-size circuits
with local oracles. Overcoming the locality barrier is thus essential for proving strong
complexity lower bounds in general."
T 570-575: "it might be possible to discover new HM frontiers whose associated lower
bound techniques ... are sensitive to the presence of small fan-in oracles", or "to
establish magnification theorems using a technique that does not produce circuits with
small fan-in oracles".
T 588-591 (open problem): "Can we ... come up with non-localizable lower bounds similar to
Theorem 49 which would be above the magnification threshold and work for a problem more
closely related to the one from the corresponding HM frontier?"
P2 240-245 (open): whether lower bounds for depth-d circuits of size poly(n 2^(m^O(1/d)))
localize; and (P2 249-258) whether random restrictions can be formalized inside the
approximation method.

## 3. What the table leaves open for magnification [by hand; nothing beyond the sources]
- In the sources read, each bound shown or stated not to localize has a drawback that
  P2 99-101 lists: its magnification theorem reaches no HM frontier (row 11), it is for an
  artificial language (row 12), or it is uniform or yields at best QP not in P/poly (rows
  13-14). The techniques the sources show to extend to small-fan-in oracles (rows 1-9) are
  all for non-uniform models and explicit problems. P2 272-280 names a candidate
  exception that it does not prove (row 17b). (My first version said every combinatorial
  technique with a verdict for non-uniform models and explicit problems localizes; row 11
  is a counterexample to that sentence.)
- Open routes named by the sources: (i) a non-localizable lower bound for a problem that
  sits on a frontier (T's open problem; row 17b is a proposed candidate, in near-linear
  size); (ii) a magnification theorem whose proof does not yield small-fan-in oracle
  circuits (rows 16, 17, 17a), at present with parameters too weak or with no lower bound
  to feed in; (iii) uniform or derandomization routes: rows 13-14 conclude at best
  uniform bounds or QP not in P/poly; row 15 needs a P-uniform bound, and that it avoids
  the barrier is only "seems" (AM 245).
- The sources do not say that any of these reaches NP against P/poly or NC1. The table
  records which direct adaptations the sources rule out: the known techniques "cannot be
  adapted (without significantly new ideas)" and "do not seem to be refined enough"
  (T 421-422, 468-470); it does not record an open door.

## 4. Limits
Statements only; no proof checked. Several entries are quoted through T, P1 or P2 and not
from the original papers (Yao, Oliveira, Hirahara, Allender-Koucky, Chen-Tell, Santhanam-
Williams, Barrington-Straubing, Buresh-Oppenheim-Santhanam, Tal). Row 3's budget is from
the reviewer's reading of the arXiv source. Row 18 is an absence in what was read.
