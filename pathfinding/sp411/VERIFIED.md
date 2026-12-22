# SP411: statements now read at the source (papers supplied by the user, 2026-12-22)

2026-12-22 10:03:15 UTC, Fable (AI model); a reading note; not reviewed. Each item was until now known to us
only through a citing paper, an abstract page or a reviewer; the file names are in
papers/user-supplied/ (see papers/SOURCE.md). Lines are of the extracted .txt files.

| Earlier statement in our notes | Where | Now read | Verdict |
|---|---|---|---|
| Parity has depth-d threshold circuits with n^(1 + O(phi^(-d))) edges, phi = 1.618.. | sp400, sp403, sp405 (via Chen-Tell and IPS) | Paturi-Saks 1994, abstract (page image): "we give a construction of a depth d threshold circuit that computes parity with n^(1 + 1/Theta(phi^d)) edges where phi = (1 + sqrt 5)/2 is the golden ratio"; p. 258: for each depth d between 2 and O(log log n), O(n^(1 + c^(-d))) edges for some constant c > 1 | CONFIRMED (abstract and introduction; the construction in Section 3 not read) |
| "If there is a set A in PH such that MCSP^A is hard for P under AC0 reductions, then P != NP" | sp399 (via Murray-Williams 71-74) | Allender-Holden-Kabanets, oracleMCSP-stacs.txt 380-381, Theorem 12: "If there is any set A in the polynomial hierarchy such that MCSP^A (or MKTP^A) is hard for P under AC0 reductions, then P != NP." | CONFIRMED verbatim; the paper has three authors (our notes said Allender-Holden, following the 2014 citation) |
| NP-hard sets are exponentially dense unless coNP is in NP/poly, also for Turing reductions with n^(1 - eps) queries | sp399 [web, abstract; per review] | Buhrman-Hitchcock, subexpd.txt abstract: "hard sets S for NP must have exponential density, i.e. |S_(=n)| >= 2^(n^eps) for some eps > 0 and infinitely many n, unless coNP is in NP/poly and the polynomial-time hierarchy collapses. This result holds for Turing reductions that make n^(1 - eps) queries." | CONFIRMED (abstract; Theorem 3.1 for many-one reductions read at 96-97) |
| A self-reducible problem has polynomial-size TC0 circuits iff it has TC0 circuits of size n^(1 + eps) for every eps (wires) | sp405 [per review] | Allender-Koucky, gap.txt 16-19 (abstract) and 327-333: "If a function f is computable by polynomial size circuits of type C then for any eps > 0, f is computable by circuits of type C using O(n^(1 + eps)) gates and wires", for AC0, ACC0, CC0, TC0, NC1 | CONFIRMED (abstract and the statement of the general claim) |
| Krajicek's "Problem 4.4" about a candidate pseudo-solution for the negation of PHP | sp398, sp407 (via the 2026 paper) | Krajicek, "Extended Nullstellensatz proof systems", 2301.10617v3.txt 556-559: "Problem 4.4 Do families not-PHP_n and sets Omega_(n,eps) for some fixed eps > 0 solve Problem 3.5? Are Omega_(n,eps), in fact, (n^Omega(1), n^Omega(1), 2^(-n^Omega(1))) pseudo-solutions of not-PHP_n?" | CONFIRMED as the source of the problem; this is the arXiv version (Sep 2023) of the paper the 407 review called "Kra24" |
| Buss et al. 1997 as the origin of the approach | sp407 [per review] | token.txt, title and abstract only | on file; not read beyond the abstract |

## One new paper in the batch: Chen-Tal-Wang, ECCC TR26-039 (14 Mar 2026) [abstract read]
"there is a function f in E^NP that requires n^(2.5 - eps)-size THR of THR circuits for any
eps > 0", by "a new 2^(n - n^Omega(eps))-time algorithm for estimating the acceptance probability
of an XOR of two n^(2.5 - eps)-size THR of THR circuits" and Williams' algorithmic method; the
previous bounds "only hold for sub-quadratic number of gates" (Tamaki; Alman-Chan-Williams).
Against our reopen conditions:
| Item | Reopen condition | Status | Refereed | AI-assisted | Read |
|---|---|---|---|---|---|
| Chen-Tal-Wang, ECCC TR26-039 | a depth-2 base case that fails for parity and uses non-solvability (sp400, sp404, sp407 route 5); parity cap | no: the hard function is in E^NP and comes from the algorithmic method; it is not a bound for a word problem and says nothing about solvable versus non-solvable. It does update one sentence of sp404: for general depth-2 threshold circuits the record is no longer Kane-Williams's n^(3/2) gates for Andreev's function but n^(2.5 - eps) for an E^NP function | an AI search summary the user pasted calls it "Chen-Tal-Wang (STOC 2026)"; not verified by me (the file is the ECCC report) | not stated | A |
The conclusion concerns E^NP, as with every algorithmic-method result in our notes (sp384,
sp403); it does not reach NP.

## Still not on file
Amano-Maruoka 2005; Koucky 2009 (slides only); Pudlak 1994 (statement via Gal et al. only);
ECCC TR26-167 (Nag). None is blocking.

## Addendum (2026-12-22 10:04:50 UTC): Nag's paper (ECCC TR26-167), version 3, supplied by the user
[cited, paper_v3.txt abstract] "For every fixed c > 0, there is one language F_c [in E^NP] ... such
that, at every sufficiently large input length n, no SYM of THR circuit with at most
b n^3 / log^10 n wires and no THR of THR circuit with at most b' n^3 / log^12 n wires has agreement at
least 1/2 + n^(-c) with (F_c)_n"; gates with arbitrary real weights; by the restriction-and-analysis
framework of Chen-Tal-Wang with wires charged instead of gates, an acceptance-probability
algorithm, and a transfer to lower bounds (algorithmic method). Version note: version 3 "corrects
one step of the lower-bound transfer; no result changes" (a short PCP statement used in versions 1-2
"promises more than its proof gives").
Status of the text: single author; unrefereed as far as the file shows; AI Disclosure: models of
three providers "were used substantively for exploratory proof search, source navigation,
drafting and revision, and adversarial proof review"; a Lean 4 formalization of its Theorem 2.5
is described, assuming nine published statements (footnote 1). Not a premise for us.
| Item | Reopen condition | Status | Refereed | AI-assisted | Read |
|---|---|---|---|---|---|
| Nag, ECCC TR26-167 v3 | depth-2 base case / parity cap (sp400, sp404, sp407 route 5) | no: a language in E^NP by the algorithmic method, depth 2 only; nothing about word problems or about NP. Already listed in PATHFINDING 5d ("Not NP"); this reading agrees | no | yes, substantively, by its own disclosure | abstract and parts |
One detail worth keeping for sp400/sp404 [cited, Section 9.1]: the paper's per-gate survival estimate
is "the Kane-Williams bound applied to each gate's own support"; the gain over Chen-Tal-Wang comes
from charging wires, i.e. only the bottom gates that touch the Theta(log n) live variables. This
is a restriction argument of the kind sp391 classifies as localizing; not checked against oracle
gates.
