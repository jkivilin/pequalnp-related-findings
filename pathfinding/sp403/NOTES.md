# SP403: Chen-Tell Section 6 (quantified derandomization of sparse TC0 => NEXP not in TC0):
# is there a concrete first step?

2026-12-22 00:10:35 UTC, Fable (AI model); a reading note with a judgement. Reviewed by another AI
model (Opus): chain and judgement hold, the proposed first step is KILLED; corrections
applied 2026-12-22 00:14:15 UTC (first version: NOTES-v1.md). No new result.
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
  CT footnote 9 (ct.txt 380-382, read by me): the 30 can be optimised to some other
  constant alpha > 3, but the parameters stay weaker than Corollary 5 requires.
  [per review, from Tel18 = arXiv 1709.07635v2, not read by me]: time n^(O((log log n)^2));
  B = (1/10) 2^(n^(1 - delta)); Thm 5.1 is stated with eps, "c > 30" is CT's rewriting at
  eps = c^(-d); Tel18 Thm 1.1 has eps = 2^(-10d), B = 2^(n^(1 - 1/(5d))); it builds on
  Chen-Santhanam-Srinivasan, not on Impagliazzo-Paturi-Saks.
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
(a) Existence is trivial. Any S with |S| >= 6 B works with the constant function equal
    to the majority value sigma of C (CT's own reasoning, ct.txt 2097-2099 [per review]).
    The hard part is to produce a simple Phi WITHOUT knowing sigma, that is, to simplify
    C on S by a construction whose correctness is guaranteed.
(b) Why the known method stops, and where. [per review for what Tell's proof does]
    The known algorithm does not collapse the circuit to a constant: Tell's Prop 5.2
    restricts C and approximates it by a SINGLE linear threshold function on at least
    n^(1 - delta) live variables, then estimates the bias with a generator for threshold
    functions. By sp400, for c < phi the restricted circuit can still be a parity of
    the live variables (parity has such circuits, CT 293-296), and a parity of two or
    more variables is not a threshold function. A restriction procedure does not see
    the promise "C is biased", which is semantic. So for c < phi either
    (i) the simple class must be larger than single threshold functions, containing at
        least parities, with bias estimation for it; or
    (ii) the algorithm uses the promise in a way no restriction argument does.
    The same wall as in sp400 (the parity upper bound), met from the algorithmic side;
    not a kill here, since parity is "simple" for bias estimation.
(c) The real distance between known and needed is in B, not in c [per review; the
    reviewer's reasoning from Tel18 Thm 5.1 and its eq. (5.3), not a quoted theorem]:
    known delta = (d / alpha)(alpha / c)^d with alpha > 3 (footnote 9), needed
    delta = c^(-d) with c < phi. Each depth-reduction round loses about eps in the exponent
    of the number of live variables, while Theorem 4 needs the total loss to be eps. So
    no depth-by-depth restriction meets Theorem 4's B at ANY c, including c > 2.414; the
    extra factor d alpha^(d-1) is the wall. (My first version said the remaining gap
    was "[phi, 1 + sqrt 2] plus the step below phi"; that was wrong.)

## 3. The first step I proposed, and why it is killed
Proposed in the first version: read Tel18 and decide whether the IPS constant
1 + sqrt 2 can replace 30 with the B of Theorem 4. KILLED by CT footnote 9 plus Tel18
eq. (5.3) [per review]: the constant can go down to some alpha > 3 and the authors say
so; the obstacle is the number of exceptional inputs B, which a round-by-round
restriction cannot bring to Theorem 4's value at any c.
What is left, with no handle that I can name: a simplification of sparse threshold
circuits that is not round-by-round (losing eps in total, not per level), and a simple
class beyond single threshold functions. [per review] No 2019-2026 paper closing Open
Problem 49 was found (Tell's 2022 monograph not read).
Barriers: this is the algorithmic method, the one technique in our table not classified
against locality (sp391 row 18); its conclusions are about NEXP (or NQP with later
refinements [mem]), never NP.

## 4. Judgement
- For the pathfinding goal (bounds that reach NP): not a route. The conclusion is
  NEXP not in TC0.
- For a TC0 direction as such: no concrete first step survives. The constant c is
  not the obstacle; B is, and it needs a simplification that is not level by level.
