# Selector tables with large outputs (working note)

Written 2026-12-12 10:23. Nothing was posted. Status words as in DONE.md. `large.py` ran under fate.

Statement(m): as in DONE.md but the table has m output bits and each size-n^d circuit with m
outputs must agree with each accepted table at one input at least.

## Verdicts

| question | verdict |
|---|---|
| Statement(m) ⇒ NEXP ⊄ P/poly | yes for every m ≥ 1 (the bit flip; paper) |
| larger m is the stronger statement | **proved** (split the output into blocks) |
| NEXP ⊄ P/poly ⇒ Statement(m) for m = O(log n) | yes, by their construction with K = 2^m (paper) |
| … for m = ⌈log² n⌉ | **not by any black-box reconstruction** (proved: at least 0.69·(2^m − 1) queries per input, for every encoding). Their construction does give it from witness hardness n^(Θ(log n)). Whether it follows from NEXP ⊄ P/poly some other way: **unsure** |
| … for m = n − ⌈log² n⌉ | black-box reconstruction needs witnesses of nearly maximal circuit size, 2^k/k^(O(log k)) on k ≥ n − log² n inputs (proved). Otherwise **unsure** |
| a short list of hard bits from an everywhere-avoiding circuit? | yes, of size (2^m − 1)² field values for the linear form (proved in DONE.md), and that is within a square of the best possible for any encoding (proved). So the 2^(−m) of the naive hybrid is not an artefact |

## 1. Easy facts

- **Flip.** Under containment an accepted table has a small circuit; flipping one output bit
  avoids it. So Statement(m) ⇒ NEXP ⊄ P/poly for every m, and Statement(1) is exactly "all
  accepted tables are hard", the IKW form.
- **Monotone in m** (proved). If G′ has m′ output bits and G(x, j) is the j-th block of m bits
  of G′(x), then a circuit avoiding G everywhere, evaluated at all j, avoids G′ everywhere
  (it differs in every block). So Statement(m′) at length n gives Statement(m) at length
  n + ⌈log₂(m′/m)⌉, with the predicate reassembling the blocks. Large m is the hard end.
- **Counting** allows unavoidable tables whenever 2^(n−m) ≫ n^(d+1): a fixed circuit avoids a
  random table with probability (1 − 2^(−m))^(2^n). This is their remark; it says nothing about
  a checkable family.

## 2. What their construction gives (paper)

Take K = 2^m and π the low m bits. An avoiding circuit has agreement 0 with every
a ↦ π(a·P(x)), so P(x) lies in a list of at most (K − 1)² values at **every** x (the Bessel
bound with θ = 1/K). Every point of every line has a good list (η = 1), there are fewer than
2L candidates once q > 2kL with L = (K − 1)², and a false one passes with probability
≤ k/(q − 1). A field of size q ≈ 100·k·K² suffices; n = (k + 1)·log₂ q.
The reconstruction circuit has size poly(2^m, k)·n^d (lists are computed by running over a and
over y). So:
- m = c·log n: polynomial; **NEXP ⊄ P/poly suffices** for every constant c.
- m = log² n: it needs a verifier with all witnesses of circuit size above n^(c·log n)
  infinitely often, for every c. That is a quasi-polynomial version of the separation
  hypothesis. Whether "NEXP has no quasi-polynomial circuits" gives such witnesses (an easy
  witness lemma at that scale): **unsure**; I did not check the literature.
- m close to n is out of reach of this construction: it has m ≤ log₂ q ≤ n/(k + 1).

## 3. The obstruction (proved; exact on small cases)

**Claim.** Let W range over all N-bit strings and let G_W be any table of m-bit entries built
from W (any encoding, any size). Let R be a procedure that, for every W and every C avoiding
G_W everywhere, computes every bit of W from s bits of advice (depending on W and C) and at
most t oracle queries to C per bit. Then **t ≥ ln 2 · (2^m − 1) · (1 − s/N)**.

*Proof.* Take W uniform and let C answer every entry with a uniform value different from the
true one, independently. Fix an advice string. R then is an adaptive strategy reading Q ≤ N·t
entries and guessing W. Given the answers, the posterior on W is uniform over the strings
consistent with them, so the success probability is
(number of consistent answer patterns)·2^(−N)·(2^m − 1)^(−Q) ≤ 2^(−N)·(1 + 1/(2^m − 1))^Q
≤ 2^(−N)·exp(N·t/(2^m − 1)). R must succeed always for some advice string, so
2^s·2^(−N)·exp(N·t/(2^m − 1)) ≥ 1. ∎
Script, part 1: the success formula and the bound by full enumeration for six small (N, D, m)
with random encodings.

**Consequences.**
- Any reconstruction that uses the avoiding circuit as a black box and works for arbitrary W
  yields a circuit for W of size at least about 0.69·2^m. Hardness-to-unavoidability proofs
  of this kind need witness hardness above 2^m. NEXP ⊄ P/poly supplies only n^d′ for each d′,
  so they stop at m = O(log n), where section 2 matches.
- At m = n − log² n: W has k ≤ n inputs and circuit size at most about 2^k/k, so such a proof
  needs k ≥ n − log² n − O(log n) and witnesses within a quasi-polynomial factor of maximal
  circuit size.
- The linear form loses only a square: list (2^m − 1)², work poly(2^m).
This is an obstruction to a proof method, not to the statement. A proof using the avoiding
circuit's code, or special structure of the witness, is not excluded.

## 4. The direct product, and what is known (pairs proved here; the rest cited)

For G(x_1, …, x_m) = (W(x_1), …, W(x_m)) an avoiding circuit is exactly an "m-membership
comparing" function for W in Ogihara's sense. Known, per a web search summary (I did not open
the papers): sets that are O(log n)-membership comparable in polynomial time are in P/poly
(Ogihara, SIAM J. Comput. 24 (1995); used in Beigel–Fortnow–Pavan), while Ogihara's claim for
polynomially many arguments was later retracted. That matches section 3: the cost is
exponential in m.

**Pairs (m = 2), proved here.** Let f give for each unordered pair a vector different from
(W(x), W(y)). Say x → y if f is right at x and wrong at y. For each pair exactly one of
x → y, y → x, "wrong at both" holds. With a labelled advice point a and an input x: if the
a-coordinate of f(x, a) equals W(a) then W(x) is the complement of the x-coordinate, for
certain; otherwise the complement of the x-coordinate is a guess, wrong exactly when x → a.
The matrix M[a, x] = +1 if a → x, −1 if x → a is skew-symmetric, so some distribution p has
p(In(x)) ≥ p(Out(x)) for every x. Sample O(k) advice points from p: an x with p(In(x)) ≥ 1/4
is hit and decided for certain; any other x has p(Out(x)) < 1/4, so the majority of guesses
is right. So W has a circuit of size O(k)·|f|.
Script, part 2: least advice size by exhaustive search on universes of 6 to 12 points, random
and structured avoiders: at most 3.

## 5. Script

`large.py`: part 1, the guessing bound; part 2, the pair rule.

## Sources

Search result pages only (abstracts and citing remarks; papers not read):
- Ogihara, Polynomial-time membership comparable sets: https://epubs.siam.org/doi/10.1137/S0097539793258131
- Beigel, Fortnow, Pavan: https://lance.fortnow.com/papers/files/app-sel.pdf
- ECCC TR02-004: https://eccc.uni-trier.de/report/2002/004
