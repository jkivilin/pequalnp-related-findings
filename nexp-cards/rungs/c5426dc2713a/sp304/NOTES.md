# 304: the self-certifying census. Restatement, special case, barrier

Written 2026-12-14. Everything here is analysis by hand; nothing is formalised, no numerics. Facts quoted from
the literature without a reference at hand are marked "from memory". The proposal 33e6c0770afe is pending and not readable with `ogx show`; its text was read from the coordinator's
copy, and the formalisation in section 1 matches it (confirmed by the coordinator).

## 0. Anchors, quoted

Ren-Williams, ECCC TR26-118 (copy in ../side-project296_workdir/papers/tr26-118/; "??" is a lost cross-reference).

Model (Section 3): an algorithm runs in TIME[t(n)]^NP with #rounds = r(n), length = s(n) "if it is a
deterministic algorithm running in t(n) time with access to an NP oracle, such that: Round complexity: The
algorithm makes at most r(n) rounds of NP queries. Each round can issue an unbounded number of queries in
parallel, and the queries can depend on the answers of NP queries in previous rounds. Witness length: Every NP
query can be solved by a nondeterministic Turing machine guessing at most s(n) nondeterministic bits."

"Lemma 3.2. Let M be a TIME[t(n)]^NP [#rounds = r(n), length = s(n)] machine that outputs l(n) bits. For every
input x, there is a circuit C_x computable in deterministic poly(t(n)) time given x, such that the following
holds. Let alpha in {0,1}^poly(t(n)) denote the lexicographically largest satisfying assignment of C_x. Then
alpha can be computed in TIME[poly(t(n))]^NP [#rounds = s(n) r(n), length = s(n)]. Moreover, letting
r'(n) := r(n) ceil(log(t(n) + 1)), for every alpha' in {0,1}^poly(t(n)) such that C_x(alpha') = 1 and the first
r'(n) bits of alpha and alpha' are equal, the substring of alpha from the (r'(n) + 1)-th bit to the
(r'(n) + l(n))-th bit is equal to the output of M(x)."
So the census is the first r'(n) = r(n) ceil(log(t(n)+1)) bits: one number below t(n)+1 per round.

"Theorem 5.1. Assuming there is an FP^NP_tt algorithm for searchSAT. Recall E^prMA[2^(eps n)] is the class of
languages computable in exponential time with 2^(eps n) many adaptive queries to a prMA oracle. Then, for every
constant eps > 0, smart-E^prMA[2^(eps n)]/1 not in SIZE[2^n/(2n)] and (MA_E and coMA_E)/2^(eps n) not in
SIZE[2^n/(2n)]." From its proof sketch: "we will always have r_i <= n_i^(eps/2) and log T_i <= n_i^(eps/2)";
"only the last prMA query depends on i. Hence, we can simply hardwire the answers of all other queries as an
advice string of length 2^(eps n) and run the last query."

Our front equivalence (pequalnp-related-findings/nexp-front/front_iff_ewtop.lean, `SP272.front_iff_ewtop`), its
conclusion verbatim:
"(∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly) ↔ ∃ R' : Set (List
Bool × List Bool), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧ ∀ j N : ℕ, ∃ m : ℕ,
N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧ (∃ T : List Bool, (x, T) ∈ R') ∧ ∀ T : List Bool, (x, T) ∈ R' →
T.length = 2 ^ m ∧ ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j)"
Here the advice x (at most m bits) is the census of ONE round (the number of accepted inputs of an NEXP
language at one length).

## 1. The question, formalised

A round machine is a deterministic machine M running in time 2^(n^d) on inputs of length n, with at most r(n)
rounds of NP queries in the sense quoted above (queries and witnesses of length at most 2^(n^d)). For a length n,
run M on all 2^n inputs. For round j let y_j(n) be the number of pairs (x, query) with |x| = n, the query asked
by M(x) in round j given the true answers of rounds 1..j-1, and the query a YES instance. The census of M at
length n is cen_M(n) = (y_1(n), ..., y_r(n)); each y_j is below 2^(n + n^d) + 1, so it has r(n)(n + n^d + 1) bits.
(Per input instead of per length: the same with one more parameter; nothing below changes.)

A census procedure for M is a nondeterministic machine N with time 2^(n^k) and advice a_n of length n^c such
that on input 1^n with advice a_n some branch outputs cen_M(n), and every branch that does not reject outputs
cen_M(n).

Remark (what "smaller" means). If a branch must also exhibit, for each round, y_j distinct YES queries with
witnesses, then no branch can output a census that is lexicographically larger than the true one, and a
branch is wrong exactly when its census is lexicographically smaller (some YES query was missed; from then on
the simulated rounds differ from the true ones). Demanding the witnesses costs nothing (it is checked in
deterministic exponential time). So "every branch that outputs a smaller census rejects" is the same as
single-valuedness, and it is the only hard part.

Statement S: every round machine has a census procedure.

## 2. S is the containment EXP^NP in NEXP/poly

Proposition 1. S holds iff EXP^NP is contained in NEXP/poly. The same is true if S is asked only for machines
that ignore their input (one computation per length n, "unary").

Proof. (=>) Let L in EXP^NP be decided by a machine with one query per round (r = 2^(n^d) rounds). Given
cen_M(n), which now is the list of all answers, membership of x is computed deterministically in exponential
time. So with the procedure's advice: guess a branch of N, take its output, simulate. This is an NEXP/poly
algorithm (and one for the complement).
(<=) NEXP/poly is closed under complement: for L in NEXP the number of accepted inputs of length n is n+1 bits
of advice, and with it "x not in L" is certified by guessing that many accepted inputs other than x. (This
relativizes.) Now let M be a round machine. The language B_M = {(1^n, i, b) : bit i of cen_M(n) is b} is in
EXP^NP: simulate the rounds, counting the YES queries of each round by binary search with exponentially long NP
queries ("at least v of the round-j queries are YES"). By assumption B_M is in NEXP/poly. The procedure: for
every one of the r(n)(n + n^d + 1) positions i guess b_i and an accepting computation for (1^n, i, b_i); output
the b_i. Exactly one b_i can be certified for each i, so all non-rejecting branches output cen_M(n). Time
2^poly(n), advice poly(n).
Unary case: given L in EXP^NP with machine M, let M' on 1^n run M on all x of length n. cen_{M'} determines all
of L at length n, so the (=>) argument applies. QED

Consequences of the form of S.
- S is about EXP^NP with exponentially LONG queries. For polynomially long queries to an NEXP oracle the
  containment is the classical census argument (P^NE in NE/poly; Hemachandra's collapse of the strong
  exponential hierarchy, from memory).
- NEXP in coNEXP/poly being true, S does not conflict with anything of the Karp-Lipton type that I can see: the
  polynomial analogue "P^NP in NP/polylog" would collapse PH, but S only concerns succinctly given instances
  and does not scale down.

## 3. (b) A special case that works: polynomially many rounds

Proposition 2. If r(n) <= n^e, then M has a census procedure whose advice is cen_M(n) itself,
n^e (n + n^d + 1) bits.

Proof. With advice (y_1..y_r): for j = 1..r, the answers of rounds < j being known exactly for every x, compute
the round-j queries of all x (deterministically, exponential time), guess y_j distinct ones with witnesses and
check them. They are YES queries, there are exactly y_j YES queries, so the guessed set is the set of all YES
queries of round j; all others are NO. Reject if any check fails. Output the advice. QED

This is the standard census argument round by round, and it is what the hardwiring in the proof sketch of
Theorem 5.1 does. It relativizes. In the terms of Proposition 1: EXP^NP with polynomially many rounds of
parallel queries is inside NEXP/poly.
It does not reach the Ren-Williams machine: there the census has r_i log T_i <= n_i^eps bits (quoted above)
for a truth table of length about n_i, i.e. 2^(eps m) bits at input length m = log n_i, and that is after
assuming searchSAT in FP^NP_tt. Poly(m) advice would need polylog(n_i) rounds in total.
It is also the reason the front equivalence has no such problem: its census is one round, m bits.

## 4. (a) Is S the goal in disguise? No: "S implies the goal" is itself the open bound for EXP^NP

Write G for "NEXP is not contained in P/poly" (the goal), H for "EXP^NP is not contained in P/poly",
and S for the census statement (by Proposition 1: EXP^NP is contained in NEXP/poly).

Proposition 3. Each line is an implication with its contrapositive.
(1) G implies H.                    Contrapositive: EXP^NP in P/poly implies NEXP in P/poly.
(2) not H implies S.                Contrapositive: if S fails then EXP^NP is not in P/poly.
(3) S and H together imply G.       Contrapositive: S and NEXP in P/poly imply EXP^NP in P/poly.
(4) If NEXP is in P/poly: S holds iff EXP^NP is in P/poly. (That is: not G implies (S iff not H).)
(5) The implication "S implies G" holds iff H holds.

Proof. (1) NEXP is inside EXP^NP. (2) P/poly is inside NEXP/poly, so EXP^NP in P/poly gives EXP^NP in
NEXP/poly, which is S by Proposition 1. (3) If NEXP is in P/poly then NEXP/poly is in P/poly: for L in NEXP/poly
with machine N and advice a_n, the language {(x, a) : N accepts x with advice a} is in NEXP, so it has small
circuits, and a_n is hardwired. With S this gives EXP^NP in NEXP/poly in P/poly, contradicting H. (4) "=>" is
the contrapositive of (3); "<=" is (2). (5) If H holds and S holds then G by (3). If H fails then S holds by (2)
and G fails by (1), so "S implies G" is false. QED

The three possible worlds:
| world | H | G | S |
|---|---|---|---|
| EXP^NP has small circuits | no | no | yes, by (2) |
| NEXP has small circuits, EXP^NP does not | yes | no | no, by (3) |
| NEXP has no small circuits | yes | yes | not determined by these arguments |

Reading.
- S does not restate the goal. By (5), a reduction "the census procedure implies NEXP outside P/poly outright"
  exists exactly if EXP^NP is not in P/poly, which is open as far as I know (see "Literature" below). So
  that exit of the proposal is closed unless that bound is proved first.
- Settling S either way is a new theorem: a proof of S proves "EXP^NP not in P/poly implies NEXP not in P/poly"
  (line 3); a refutation of S proves "EXP^NP is not in P/poly" (line 2). I know neither.
- S is true in the first world for a trivial reason (everything is in P/poly). A construction of the procedure
  that does not go through small circuits would have to work in the third world, where nothing above helps.

Literature for H (two web searches on 2026-12-14, search summaries and abstracts only, papers not read).
- Gasarch's survey (cs.umd.edu/users/gasarch/TOPICS/ryan/survey.pdf), as summarised by the search: the smallest
  uniform class known not to be in P/poly is MA_EXP [BFT98]. A 2023 paper (arXiv 2309.12912) lists ZPEXP^NP and
  MA_EXP as classes with superpolynomial bounds. Neither is known to lie inside EXP^NP (MA inside P^NP is not
  known; from memory), so these do not give H. That H is open is from memory; I found no statement either way.
- Buhrman and Homer, "Superpolynomial Circuits, Almost Sparse Oracles and the Exponential Hierarchy" (FSTTCS
  1992), abstract as summarised: if EXP^NP is in EXP/poly then EXP^NP = EXP. So "not H" is the same as
  "EXP^NP = EXP and EXP in P/poly".
- Remark on that theorem (my reconstruction of the idea, not read): a deterministic exponential-time machine can
  run through all advice strings, keep the consistent histories and take the lexicographically largest. With
  NEXP/poly in place of EXP/poly this fails at the same point as everything else here: a nondeterministic
  machine can guess an advice string and a consistent history, but cannot certify that it is the largest.

Proposition 4 (no uniform exponents). For all k, c: EXP^NP is not contained in NTIME(2^(n^k))/n^c.
Proof sketch. At length n consider the pairs (e, a) with e <= log n a machine index (clocked at 2^(n^k)) and a
an advice string of length n^c; there are P = 2^(n^c) log n pairs. For the first n^c + log log n + 1 inputs
x_1, x_2, ... of length n in turn: among the pairs still alive, count those that accept x_i (each test is one
NP query of length about 2^(n^k)); put x_i in D iff fewer than half accept; keep the pairs that agree with D on
x_i. At least half die each time, so none survives. D is in EXP^NP (time 2^O(n^max(k,c))). QED
So a census procedure cannot have time and advice exponents independent of M; this is the usual hierarchy
slack and does not refute S.

## 5. (c) Relativization barrier

Theorem 5. There is an oracle A with E^(NP^A) not contained in NEXP^A/poly. Hence relative to A statement S
fails (the proof of Proposition 1 relativizes), while Proposition 2 and "coNEXP in NEXP/poly" hold relative to
every oracle. A construction of a census procedure for exponentially many rounds cannot relativize.

The language. For n let A_n be the set of strings of length 2^n in A. L_A contains x of length n iff A_n is
nonempty and bit number x (x read as a number below 2^n) of the lexicographically largest element of A_n is 1.
L_A is in E^(NP^A): find the largest element by prefix search, 2^n adaptive queries "is there an element of A_n
with prefix p", each an NP^A question on an input of length about 2^n.

Lemma. Let N be a nondeterministic oracle machine with time 2^(n^k) and let c be given. For all large n and
every oracle B without strings of length 2^n there is a set S of strings of length 2^n such that for every
advice string a of length n^c, N with advice a and oracle B+S does not accept exactly L_{B+S} at length n.

Proof. Put l = 2^n, Q = 2^(n^k), T = 2^(n^c) + 1, d = ceil(log2 T) + 1. For i = 1..T let w_i be the d-bit
binary numeral of i followed by a uniformly random string u_i of length l - d, independently. Let
S_i = {w_1, ..., w_i}. Its largest element is w_i, so the truth table of L at length n under B+S_i is w_i.
Fix a and i < i'. Suppose N_a is correct at S_i and at S_i'.
- Let G be the event that some position p >= d has (w_i)_p = 1 and (w_i')_p = 0. Pr[not G] = (3/4)^(l-d).
- For every position p with (w_i)_p = 1 let pi_p be the first accepting computation of N_a on input p under
  B+S_i (it exists if N_a is correct at S_i). It depends on u_1..u_i only and asks at most Q questions. If none
  of w_(i+1), ..., w_i' is among its questions, pi_p is also an accepting computation under B+S_i' (only those
  strings were added). For j > i the string u_j is independent of pi_p, so w_j is among the questions with
  probability at most Q 2^-(l-d). Over all p and j: at most l T Q 2^-(l-d).
If G holds and no pi_p is disturbed, then at the position p of G the machine accepts under S_i' although
(w_i')_p = 0, so it is not correct at S_i'. Hence
Pr[N_a correct at S_i and S_i'] <= (3/4)^(l-d) + l T Q 2^-(l-d).
Summing over the 2^(n^c) strings a and fewer than T^2 pairs: at most
2^(3 n^c + 3) (3/4)^(2^n - n^c - 2) + 2^(5 n^c + n^k + n + 6 - 2^n), which is below 1 for large n. Fix u_1..u_T
for which no advice string is correct at two of the S_i. There are T > 2^(n^c) sets and each advice string is
correct on at most one, so some S_i has no correct advice string. QED

Construction of A. List all triples (N, c, k). At stage s take the s-th triple and n_s so large that the Lemma
applies and 2^(n_s) is larger than every string length the earlier stages' machines can ask about
(2^(n_(s-1)^k')); let B be the union of the earlier sets and add the set S of the Lemma. Later stages only add
longer strings than N can ask about at length n_s, so N with any advice of length n_s^c fails at length n_s
relative to the final A. QED

Remarks.
- Quantitative form (sketch, checked less carefully): order strings of length 2^n by their first r(n) n bits
  only (the "key"). A machine with r(n) rounds of 2^n parallel queries finds the largest key. The chain
  argument with random tails of length 2^n - r n then needs about 2^(r n / 10) advice strings to be defeated,
  so relative to an oracle the advice must be at least about r(n) n / 10 bits: the census of Proposition 2,
  r(n) O(n) bits for linear-exponential machines, cannot be compressed by more than a constant factor by any
  relativizing argument.
- Why the true inclusions escape the argument: for one round the machine is told the NUMBER of elements and
  guesses them; the chain S_1 < S_2 < ... defeats this only because which element is largest is not determined
  by a count.
- Algebrization: not examined. The argument needs, for an accepting computation that asked Q questions, a
  larger element to be added to the oracle without changing the answers; with a low-degree extension oracle
  one would have to add a set of new elements whose extension vanishes on the Q queried points, as in the
  Aaronson-Wigderson lower bounds for nondeterministic query algorithms (from memory). I expect it to go
  through but have not written it.
- Ren and Williams say of their own proof: "non-relativizing techniques such as the PCP theorem are crucial to
  our proofs". Their census is found by prMA queries about succinct PCP proofs; nothing there certifies a
  census to a nondeterministic machine without an oracle answering NO.

## 6. What a census procedure would give on the Ren-Williams route

Take S for the machines BF_i of their construction (scaled to input length m = log n_i). The prefix pfx that
Recon finds with r' adaptive prMA queries is the first r' bits of the largest history, the census (Lemma 3.2).
With a census procedure Merlin can supply it with its certificates and Arthur checks them deterministically;
then "only the last prMA query depends on i", and with the bit b as in the proof sketch of Theorem 5.1 the
function would lie in (MA_E and coMA_E)/poly, with no assumption on searchSAT and polynomial instead of
2^(eps n) advice. (This follows their sketch as printed; I did not verify it.)
That is a class for which superpolynomial bounds are known anyway (MA_EXP, from memory); the gain would be the
near-maximum size and the intersection with coMA_E.
It does not give NEXP. For NEXP the last paired MA query must also be answered nondeterministically, which is
the paired predictor of c5426dc2713a (by f2ea1032880c, not checked by me, itself equivalent to NEXP not in
P/poly). So the last sentence of the 296 finding ("the missing piece is a short self-certifying census, not MA
prediction") was too strong: the census is the piece that the paper's oracle supplies and the cards do not,
but both are needed, and by Proposition 3 the census alone moves the question to EXP^NP, not to a proof.
For the same reason one sentence of proposal 33e6c0770afe (text read from the coordinator's copy) does not
hold as written: "A yes, combined with Theorem 5.1 of the paper ..., would put the paper's construction inside
NEXP with polynomial advice". A yes puts it inside (MA_E and coMA_E)/poly; the last query stays an MA query.

## 7. Summary

| item | status |
|---|---|
| S iff EXP^NP in NEXP/poly (also for unary machines) | proved here by hand |
| polynomially many rounds: census procedure with the census as advice | proved here; classical; relativizes |
| S and (EXP^NP not in P/poly) imply NEXP not in P/poly | proved here |
| S fails implies EXP^NP not in P/poly | proved here |
| if NEXP in P/poly: S iff EXP^NP in P/poly | proved here |
| "S implies NEXP not in P/poly" iff EXP^NP not in P/poly | proved here |
| EXP^NP not in NTIME(2^(n^k))/n^c for fixed k, c | proof sketch here |
| oracle with E^NP not in NEXP/poly | proved here by hand |
| advice at least about r n / 10 relative to an oracle | sketch |
| algebrizing version of the barrier | not examined |

Not done: a search of the literature for the oracle result or for "EXP^NP in NEXP/poly" (they may be known);
any formalisation.
