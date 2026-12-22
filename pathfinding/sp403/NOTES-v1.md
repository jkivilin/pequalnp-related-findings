# SP403: Chen-Tell Section 6 (quantified derandomization of sparse TC0 => NEXP not in TC0):
# is there a concrete first step?

2026-12-22 00:10:35 UTC, Fable (AI model); a reading note with a judgement; not reviewed. No new result.
Source: CT = side-project400_workdir/papers/ct.txt (Chen-Tell, ECCC TR18-199), read today:
lines 300-372 (Theorem 4, Corollary 5 and the discussion), 2061-2130 (Section 6:
Definitions 47-48, Open Problem 49). Read earlier (sp400): abstract, 60-300.
NOT read: the proofs (Sections 2.2, 5); Tell's STOC 2018 paper [Tel18] with the known
algorithm; Chen-Santhanam-Srinivasan [CSS16]; Goldreich-Wigderson [GW14]; Williams'
method papers. Labels as usual.

## 1. The chain [cited]; every arrow one-way
- Quantified derandomization (CT Definition 1): given a circuit that accepts all but
  B(n) inputs or rejects all but B(n) inputs, decide which, deterministically.
- CT 303-311 (Theorem 4): let 1 < c < phi = 1.618... If for every large d there is such an
  algorithm for depth-d TC0 circuits with n^(1 + c^(-d)) wires, B(n) = 2^(n^(1 - c^(-d))),
  running in time 2^(n^o(1)), then standard derandomization of all of TC0 in time
  2^(n^o(1)).
- CT 316-318 (Corollary 5): then NEXP is not in TC0 (Williams' method, [Wil13; SW13; BV14]).
- Known (CT 319-325): an algorithm for c > 30 and a SMALLER B(n) = 2^(n^(1 - delta)),
  delta = (d/30)(30/c)^d, running in time n^(poly log log n) ([Tel18, Thm 5.1]).
- CT 326-329 and 2126-2130: the hypothesis can be relaxed: the algorithm may be built
  under the assumption NEXP in TC0, may be nondeterministic and use n^eps advice bits
  (their Corollary 45).
- Section 6 (CT 2075-2100): it suffices to output, for the given circuit C, a pair
  (Phi, U_S): a set S with |S| >= 6 B(n) given by a sampling circuit, and a function Phi
  on S that agrees with C on 5/6 of S, from a class whose bias can be estimated in time
  2^(n^o(1)). Open Problem 49 (CT 2105-2114) asks for this at c < phi.
- CT 2116-2123: a trivial pair always exists (Phi constant, S = the majority side); the
  problem is to FIND a suitable pair algorithmically.
Conclusion of the chain: NEXP not in TC0. Not a statement about NP, and not TC0 vs NC1.

## 2. What the problem is, in plain terms [by hand]
(a) Existence is trivial, certification is everything. If C rejects all but B inputs, a
    random subcube of size 6B contains about 6 B^2 / 2^n accepted points, far less than
    one: almost every such subcube has C = 0 throughout. So the difficulty is not that
    good sets S are rare; it is to produce one together with a simple Phi whose
    agreement with C is guaranteed by the construction, since C cannot be evaluated on
    all of S.
(b) Why the known method stops, and where. The known algorithm (as CT describe it; Tel18
    unread) works for circuits so sparse that restrictions collapse them. By sp400, a
    syntactic restriction procedure that makes EVERY depth-d circuit with n^(1 + c^(-d))
    wires constant on a subcube with a free variable cannot exist for c < phi (parity has
    such circuits, Paturi-Saks as quoted at CT 293-296), and is proved only for
    c > 1 + sqrt 2 (Impagliazzo-Paturi-Saks). A restriction procedure does not see the
    promise "C is biased", which is semantic. So for c < phi either
    (i) Phi is not constant: the class must contain whatever these circuits compute
        after restriction, at least parities of the surviving variables, and one needs
        bias estimation for that class; or
    (ii) the algorithm uses the promise in a way no restriction argument does.
    This is the same wall as in sp400 (the parity upper bound), met from the
    algorithmic side; here it is not a kill, because parity is a perfectly "simple"
    function for bias estimation. The open problem is designed around exactly that.
(c) The three ranges of c, for restriction-based algorithms:
    c > 30:            known algorithm (with a smaller B);
    2.414 < c <= 30:   the IPS restriction theorem holds, so collapse to a constant is
                       available in principle; whether it can be made algorithmic with
                       the required B is a question about Tel18's proof;
    1.618 <= c <= 2.414: the parity gap: not known whether such circuits collapse;
    c < 1.618:         the hypothesis; collapse to a constant is impossible in general.

## 3. A concrete first step [by hand; a proposal, not executed]
Step: read Tel18 Theorem 5.1 and its proof (and CSS16's pseudorandom restrictions for
sparse threshold circuits) and locate where c > 30 and delta = (d/30)(30/c)^d come from;
then decide whether the IPS restriction lemma with its base 1 + sqrt 2, made
algorithmic, gives quantified derandomization for every c > 2.414 with
B = 2^(n^(1 - c^(-d))).
- Size: one day of reading and bookkeeping; the papers are public (arXiv / ECCC; ECCC
  is still serving a maintenance page, the Wayback Machine worked for CT).
- Success criterion: a derivation, checkable line by line, of the algorithm for all
  c > 2.414 (or for some explicit c_0 < 30) with the B of Theorem 4; that would shrink
  "known" from 30 to the IPS constant and show that the remaining distance to the
  hypothesis is exactly [phi, 1 + sqrt 2] plus the step below phi.
- Kill criterion: Tel18 (or a later paper) already does this, or the loss is forced by
  the derandomization of the restriction (as the n^(K / log log n) loss was in sp379
  stage 5).
- What it would NOT do: reach c < phi. For that, the smallest honest sub-question is:
  after the IPS-type restriction of a depth-d circuit with n^(1 + c^(-d)) wires,
  c < phi, what is the residual circuit, and is there a class containing it (for
  example a threshold of few parities) with bias estimation in time 2^(n^o(1))? I know
  no such structural theorem; the Paturi-Saks parity circuits are the test case.
Barriers: this is the algorithmic method, the one technique in our table not classified
against locality (sp391 row 18), and the one that gave NEXP not in ACC0; relativization
and natural proofs are avoided in the usual way for that method [mem]. Its conclusions
are about NEXP (or NQP with later refinements [mem]), never NP.

## 4. Judgement
- For the pathfinding goal (bounds that reach NP): not a route. The conclusion is
  NEXP not in TC0.
- For a TC0 direction as such: the first step of Section 3 is concrete, bounded and has
  real criteria; I would expect it to end in "known" or in a modest improvement of the
  constant, and it would give an exact map of the gap. The step below phi has no
  handle that I can name.
