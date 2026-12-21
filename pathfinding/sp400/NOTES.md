# SP400: route 2 of the 397 plan: threshold-circuit wires (the frontier whose proven
# technique does not localize)

2026-12-21 22:14:14 UTC, Fable (AI model); a reading check with a by-hand argument; reviewed by another AI model (Opus): sound,
parking justified; its corrections applied 2026-12-21 22:18:39 UTC. No new bound.
Sources (papers/, see SOURCE.md): CT = ct.txt, Chen-Tell, ECCC TR18-199 (STOC 2019), read:
abstract, lines 60-300 (introduction, Theorem 2, Corollary 3), 1077-1090 (Corollary 21);
IPS = ips97.txt, Impagliazzo-Paturi-Saks, SIAM J. Comput. 26 (1997), read: abstract, lines
84-140, 225-246 (Theorem 1, Corollary 2). NOT read: the proofs in either paper; Paturi-
Saks 1994 (the upper bound); Allender-Koucky; Miles-Viola. Size = number of wires.

## Answer in short
The plan's kill criterion is met. The Impagliazzo-Paturi-Saks method reaches the
NC1-complete problems only through their parity sub-problem, parity has threshold
circuits with n^(1 + O(phi^(-d))) wires (phi = 1.618..), and every threshold that matters
in Chen-Tell is below phi. So no CIRCUIT-GENERIC restriction-to-a-constant theorem can
cross the frontier, whatever its constants (a theorem only for circuits computing W_S5
is not excluded, but that is simply the lower bound). A proof must fail for every TC0
function (parity, solvable-group word problems, MAJ); the non-solvability of S5 is the
natural handle, not a proven requirement; neither paper contains such a step. Route 2 is parked with that reason.

## 1. The statements [cited]
- IPS 225-232 (Theorem 1): "Let C be an n-input threshold circuit with depth d and nk
  edges ... Then there exists a partial assignment alpha that leaves at least
  floor(n / (2 (3k)^(3^(d-1) - 1))) variables free such that f(alpha) is a constant
  function." Refined to base theta = 1 + sqrt 2 (IPS 91-96, 118-119). IPS 233-235: "If f is
  the parity function, then f(alpha) is constant only if alpha is a total assignment",
  whence Corollary 2 (n^(1 + 1/(3^(d-1) - 1)) / (3 sqrt 2) edges).
- IPS 94-96: the base obtained is 2.414.. "as compared to the value (1 + sqrt 5)/2 =
  1.618.. in the upper bound given in [18]" (Paturi-Saks). CT 293-296: "parity can be
  computed by TC0 circuits of depth d and size n^(1 + O(phi^(-d)))".
- IPS 106-112: the method is a restriction lemma: for a family of threshold gates on n
  variables with delta n edges "there is a partial assignment that leaves n/(4 delta^2 + 2)
  variables free and makes every gate in the family dependent on at most one
  variable"; applied level by level.
- CT 216-219 with footnote 5 (CT 256-257): the known bound for BFE, W_S5, W5-STCONN is
  the parity bound: "computing parity can be reduced to computing any of these
  functions with a linear overhead".
- CT 224-229 (Theorem 2): for Pi in {BFE, W_S5, W5-STCONN} and any d_0, k there is c > 1
  such that: if for infinitely many d, Pi has no depth-d TC0 circuits with
  n^(1 + c^(-d)) wires, then Pi has no depth-d_0 TC0 circuits with n^k wires. CT 234-237
  (Corollary 3): for every c > 1 => TC0 != NC1. CT 1077-1085 (Corollary 21): the
  threshold is any c' < e^(1/(k d_0)); CT 244-246: c about 1.18 for cubic depth-2.
- CT 136-140: bounds of the form n^(1 + O(1/d)) "may already require proofs that are not
  'natural'", because of a candidate pseudorandom function in depth-d TC0 with
  n^(1 + O(1/d)) wires (Miles-Viola).
- CT abstract: the known c of about 2.41 "is too large to yield new lower bounds via
  our results".

## 2. Where the thresholds sit [by hand, from Corollary 21; corrected per review]
For the frontier as stated (Corollary 3: every c > 1) the cap of Section 3 holds
unconditionally. For single instances of Theorem 2, WITH CT's Corollary 21 parameters
(which are not tight: parity gets base 1.618 from Paturi-Saks but only 1.284 from CT's
transformation), the needed base is below e^(1/(k d_0)). Useful instances need
k d_0 >= 4 (d_0 = 1 is trivial; k = 1 is known from IPS), so the base is below
e^(1/4) = 1.284 < phi = 1.618; CT's own example is 1.18. So every useful instance asks
for more wires than parity needs: parity has depth-d threshold circuits of that size
for all large d (since (phi/c)^d beats any O-constant; Theorem 2 needs only infinitely
many d).

## 3. Why no argument of the IPS kind can cross [by hand]
(i) What the method outputs. A subcube on which the circuit is constant, with m free
    variables. It gives a lower bound for f only if f is non-constant on every such
    subcube. For parity m = 1 suffices. W_S5 ("is the product the identity") is constant
    on most subcubes, so it is reached only through the embedded parity instance
    (CT footnote 5): the method cannot see more of W_S5 than a Z_2 word problem.
(ii) The cap. At n^(1 + c^(-d)) wires with c < phi there are threshold circuits computing
    parity (Paturi-Saks, as quoted). For those circuits no restriction with even one
    free variable makes the output constant. So the statement "every depth-d circuit
    of this size is constant on a subcube with a free variable" is FALSE for c < phi,
    whatever the proof technique. Improving the IPS constant from 2.414 to 1.618 is the
    most such a theorem can do, and by Section 2 that is not enough for any useful
    instance.
(iii) What would be needed instead. An argument that distinguishes W_S5 from the word
    problem of Z_2, or of any solvable group, on circuits of that size. The same
    reduction shows the difficulty: word problems of solvable groups are in ACC0 and
    parity is in TC0 with few wires, so the argument must use Barrington's property of
    S5 (commutators generate everything) in a wire-counting setting. A natural shape:
    a restriction lemma that leaves the circuit SIMPLE rather than constant (for
    instance each gate depending on one variable, IPS's own lemma, gives after one
    level a circuit of depth d - 1), plus a lower bound against the end class that
    FAILS for parity (parity circuits pass the restrictions too). Not excluded here:
    [per review, mem] such base cases exist for other functions (Kane-Williams depth-2
    bounds above parity's O(n^2); to be checked), and CT's Open Problem 49
    (ct.txt 2109-2114 [per review]) poses this shape at c < 1.618.
    I found no step in what I read of either paper that uses anything about the target
    function except non-constancy on subcubes.
(iv) Against the plan: this is its second kill clause (an upper bound showing the
    method's class cannot beat a fixed c on any function); the first clause (the method
    applies equally to solvable-group word problems) holds too: it applies only
    through one.

## 4. Barriers, for the record
- Locality: the IPS bound provably does not localize [repo, sp391 row 11; T 512-521]; that
  was the reason for this route. It stays true and does not help: the cap in 3(ii)
  comes from an upper bound for parity, not from oracle gates.
- Natural proofs [per review; Miles-Viola from the abstract only]: the candidate
  pseudorandom function has n^(1 + eps) wires at depth about 1/eps, i.e. n^(1 + O(1/d)). For
  fixed c, n^(1 + c^(-d)) is fewer wires, so the barrier does not reach the target
  directly.
- CT 280-287: the magnification holds for ACC0 and CC0 as well, where no near-matching
  wire bounds are known ("for c > 2 the two classes are incomparable").

## 5. What remains open here, honestly small
(a) Closing 2.414 against 1.618 for parity: a clean problem about restrictions of
    threshold gates, with no consequence for the frontier by 3(ii).
(b) CT Section 6 poses an open problem about approximating very sparse TC0 circuits on
    a large set by a simple function, whose resolution would give NEXP not in TC0
    through quantified derandomization (CT 2061-2064; base 1.61 in the abstract). That
    is a different route (algorithmic method, conclusion about NEXP, not NP or NC1) and
    was not examined.
