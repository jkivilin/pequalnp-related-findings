# Relativization and locality audit of the moment-fibre route (working note)

> **Correction (12 Dec 2026):** §§1–3 below wrongly require the moment vector μ_k to be computable ("the verifier must know it"). μ is part of the verifier's input, of length 2^O(log² k), and the easy-witness step then works with the plain non-uniform premise. That premise is non-relativizing by a simple oracle answering fibre queries. See README.md. The Wilson citation, called unverified in §3, was checked against Aaronson–Wigderson's text: EXP^(NP^A) ⊂ P^A/poly.


Written 2026-12-11 18:30. Nothing was posted. Paper arguments are mine unless a source is named;
each verdict is marked **proved** (a complete short argument is given here), **paper argument**
(depends on a cited result I could not open), or **unsure**.

## Verdict in one paragraph

Every step of the route except the missing premise goes through with oracle gates. **The missing
premise is the non-relativizing step**, in its *uniform* form (the fibre's moment vector must be
computable in time 2^O(k)): from a uniform missed fibre a short relativizing argument gives a
language in E^NP with circuit size above 2^k/(64k), and relativized worlds are cited in which
E^NP has small circuits (Wilson 1985; see the caveat in section 3). So any proof of the premise
must use a property of fan-in-2 Boolean gates that fails for circuits with oracle gates.
Counting, the moment map, LP slack, coverage and repair arguments are all oracle-blind, so none
of them alone can prove it. Whether the easy-witness step also fails to relativize does not
matter for this conclusion. The route is not refuted by this; it is located: all of the
difficulty of NEXP ⊄ P/poly sits in the premise.

## 1. The route, as I read it

From pjscruggs's posts on #222676 (09:44Z review, 10:18Z jobs):

- (a) A fixed universal U ∈ NTIME(2^n); polynomial circuits for U give them for all of NEXP.
- (b) The decoder D_k: descriptions of fan-in-2 circuits of size at most s(k) = ⌊2^k/(64k)⌋,
  mapped to their truth tables in {0,1}^(2^k).
- (c) The moment map M_k: a table to its moments of degree at most t = ⌈log₂ k⌉; a fibre is
  M_k⁻¹(μ). The verifier guesses a table T and checks M_k(T) = μ_k, in time 2^k·poly(k).
- (d) The "whole-witness" step: the IKW easy-witness lemma. If NEXP ⊆ P/poly, every accepting
  input of an NEXP verifier has a witness with polynomial-size circuits. If every table in the
  fibre of μ_k has circuit size above s(k), this is contradicted.
- (P) The missing premise: for infinitely many k there is a nonempty fibre disjoint from the
  image of D_k.

**A requirement the posts leave implicit:** the verifier in (c) must *know* μ_k. The vector has
about k^(log k) entries of up to k bits, far too many for advice. So the premise needed is the
uniform one, (P-unif): some function k ↦ μ_k computable in time 2^O(k) names a nonempty missed
fibre for infinitely many k.

## 2. Step by step, relative to an oracle A (circuits may use A-gates; machines may query A)

| step | holds relative to every A? | status |
|---|---|---|
| (a) universal U, padding | yes | proved (standard; the universal machine passes oracle queries through) |
| (b) decoder and its counting bound | yes | proved: for a fixed A, a circuit with w wires (oracle gates included) is described by O(w log w) bits, so with size counted in wires the image is still a vanishing fraction of all tables |
| (c) moment verifier in NTIME(2^k poly) | yes | proved: it does not look at the oracle at all |
| (d') from (P-unif) to a hard language in E^NP | yes | proved, below |
| (d) from (P-unif) to a hard language in NEXP (easy witness) | unknown | unsure: the known proof (IKW) uses EXP ⊆ P/poly ⇒ EXP = MA, which does not relativize (BFT98); I found no source saying whether the *statement* holds in every relativized world |
| (P-unif) the premise | **no** (given section 3) | paper argument |

**(d'), the relativizing detour.** Fix A and suppose μ_k^A is computable in time 2^O(k) with
oracle A, and for infinitely many k its fibre is nonempty and misses every A-circuit of size
s(k). Let T_k be the lexicographically first table with M_k(T_k) = μ_k^A. Its bits are computed
by prefix search: "is there a table with this prefix and these moments" is an NP question about
a string of length 2^O(k). So L = {(k, i) : bit i of T_k is 1} is in E^(NP^A) (the moment check
needs no oracle). T_k is in the fibre, so it has no A-circuit of size s(k). Hence
E^(NP^A) ⊄ SIZE^A(2^k/(64k)) infinitely often. Nothing here is specific to moments: it is
Korten's observation, already in SCOUT3 section A.2, read with an oracle.

**Consequence.** In any relativized world where E^NP has circuits of size below 2^n/(64n),
(P-unif) is false. So a proof of (P-unif) cannot relativize.

**The non-uniform premise is a different statement.** If a missed fibre merely *exists* for
infinitely many k, finding one costs a Σ₂-type search (∃ table ∀ small circuit: moments differ),
which gives a hard language only in E^(Σ₂). Near-maximum bounds at that level are already known
and relativize (Li's Σ₂E ∩ Π₂E bound, SCOUT3 A.1). So the non-uniform premise is not blocked by
relativization, but it also proves nothing new: **the whole value of the route is in the
uniformity of μ_k.**

## 3. Which oracle results, and how sure

- **BFT98** (confirmed by search): an oracle A with MA_EXP^A ⊆ P^A/poly, hence
  NEXP^A ⊆ P^A/poly. With this oracle alone the conclusion is: relative to A, *either* (P-unif)
  *or* the easy-witness statement fails. That already shows the route as a whole cannot
  relativize.
- **Wilson 1985** ("Relativized circuit complexity"): as I remember the standard citation, an
  oracle relative to which EXP^NP ⊆ P/poly (the usual remark that Kannan's NEXP^NP bound is
  the best a relativizing argument can give). With it, section 2 pins the failure on (P-unif)
  itself. **Caveat: I could not open the paper. My searches confirmed only the weaker statement
  that Wilson gave worlds where NP and P^NP have linear-size circuits (quoted in Aaronson,
  arXiv cs/0504048).** The EXP^NP form should be checked against the paper before it is quoted
  to pjscruggs. If it turned out false, the first bullet still stands.
- **Algebrization** (Aaronson–Wigderson 2008, confirmed by search): there are A and a low-degree
  extension Ã with NEXP^Ã ⊆ P^A/poly. Steps (a), (b), (c), (d') go through unchanged when the
  machines get Ã and the circuits get A (none of them uses the oracle's structure). So in that
  world either (P-unif) with μ computable from Ã, or the easy-witness statement, fails.
  Whether an algebraic world with EXP^NP^Ã ⊆ P^A/poly is known, and whether the easy-witness
  lemma algebrizes: **unsure**, I found no source for either.

## 4. Locality: what kind of model change the premise survives

- **Proved (trivial simulation):** a circuit with m extra gates of fan-in at most r, each an
  arbitrary function, is simulated by a fan-in-2 circuit with at most m·c(r) more gates, where
  c(r) is the largest fan-in-2 complexity of an r-input function (c(3) = 4, c(4) = 7,
  c(r) ≈ 2^r/r). So a fibre missed by fan-in-2 circuits at cap s + m·c(r) is missed at cap s by
  circuits with those extra gates. At the real cap 2^k/(64k) the premise is therefore **robust**
  to any number of local gates whose total cost is small against the cap. This is unlike the
  magnification setting, where the cap is tiny and one local oracle gate changes everything.
- **The other end:** a single gate of fan-in k computes every table, so the premise is false
  outright with unrestricted oracle gates of full fan-in. That is the mechanism of the oracle
  results. The premise can only be true because of the gate basis, not because of counting.
- **What the existing work uses.** Everything done so far on this route, by pjscruggs and by us
  (LP slack, coverage of fractional points, repair, capacity, PTF isolation), concerns the
  moment map and *upper* bounds: constructions showing fibres are hit. Upper bounds transfer to
  every richer gate set, so they are oracle-blind in the harmless direction. There is as yet no
  technique on the record for the lower-bound side (a fibre that is missed), and section 2 says
  that technique cannot be oracle-blind.
- **A side remark on isolated fibres (my argument):** a singleton fibre is a strict polynomial
  threshold function of degree t (ptf-isolation). Such a function is a threshold of about
  k^(log k) monomials with integer weights, so it has circuits of quasi-polynomial size, far
  below 2^k/(64k). So for large k **isolated fibres are always hit**; a missed fibre must be
  large enough that no member is cheap, yet small enough to dodge about 2^(2^k/64) cheap
  tables. Counting alone does not decide whether such fibres exist.

## 5. Exact, at k = 4

Scripts: `chains.c` (exhaustive search over circuits; sizes 0 to 4 match Knuth's published
counts 10, 60, 456, 2474, 10624), `fibres4.py`, output `fibres4.out`.

- Exact fan-in-2 size (full binary basis) of all 65,536 tables up to 6 gates; the 2,720 tables
  above 6 are taken as 7 from Knuth's table (not recomputed).
- Exact size when **one** gate may be an arbitrary function of three earlier nodes: every table
  needs at most 5.
- Fibres: moments of degree at most 1 (5,817 fibres, 1,882 singletons) and at most 2
  (61,419 fibres, 58,086 singletons; t = ⌈log₂ 4⌉ = 2).

Fibres missed by fan-in-2 circuits at each cap, and how many of those one fan-in-3 gate hits at
the same cap:

| cap | degree 1: missed | hit with one fan-in-3 gate | degree 2: missed | hit with one fan-in-3 gate |
|---|---|---|---|---|
| 1 | 5,758 | 402 | 61,349 | 865 |
| 2 | 5,478 | 2,730 | 60,900 | 7,164 |
| 3 | 4,284 | 4,108 | 58,528 | 30,592 |
| 4 | 2,036 | 2,036 (all) | 48,248 | 44,152 |
| 5 | 288 | 288 (all) | 24,928 | 24,928 (all) |
| 6 | 32 | all (5 gates suffice for every table) | 2,432 | all |

- One fan-in-3 gate lowers the cheapest member of a fibre by 1, 2 or 3 gates (degree 2:
  17,925 / 38,064 / 5,360 fibres; 70 fibres unchanged). It can never be more than 3, by the
  simulation in section 4.
- **Reading:** at k = 4 "missed" is fragile, but only by the additive constant the simulation
  predicts. The caps here (1 to 6) are the same size as that constant, so the fragility is a
  small-size effect; it says nothing against robustness at the real cap.
- **One fan-in-4 gate** computes every 4-input function, so at k = 4 every fibre is hit at
  cap 1. The test is trivial there; it would need k ≥ 5 (2^32 tables), which I did not attempt.
- Most fibres at degree 2 are singletons at this size, so this is nearly a test on individual
  tables. I did not use the larger ptf-isolation tables or the two-sector domains: exact circuit
  sizes are out of reach beyond 4 inputs with this method.

## 6. What I would tell pjscruggs (suggestion only)

1. The fibre's label has to be uniform; say so in the statement of the premise.
2. With a uniform label the premise is, by a relativizing argument, a near-maximum E^NP circuit
   lower bound, and relativized worlds without such bounds are cited. So the proof of the premise
   must use the fan-in-2 basis in a way oracle gates break. Moment, LP and counting arguments do
   not.
3. The easy-witness step is not where the difficulty is.
