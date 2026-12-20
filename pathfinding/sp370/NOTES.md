# Project 370 notes: the uniform magnification theorem of Atserias and Mueller, read in full

Source: arXiv 2503.24061 v2 (21 Jun 2025; the PDF is dated September 18, 2025), copy in
side-project346_workdir/papers/arxiv_2503.24061.txt; line numbers "AM n" are lines of that
file. Santhanam-Williams, ECCC TR12-059, fetched today: papers/sw.txt, "SW n".
Labels: [cited] = read today at the lines given; [by hand] = my argument, not checked by anyone
else; [mem] = from memory, not read today. pdftotext displaces exponents; where it matters I
write the formula as I read it and say so.

## Q1. The objects [cited]
- Circuits: AM 27-29, "by a circuit (resp. formula) we mean one with inner gates labeled
  not, and, or of fan-in at most 2 (and, resp., of fan-out at most 1); its size is the number
  of gates." Promise problems; SIZE[s] asks for circuits of size <= s(n) "for all sufficiently
  large n" (AM 29-31).
- Uniformity: AM 32-33, "The class P-uniform-SIZE[s] additionally requires the map n -> C_n to
  be computable in time polynomial in n." The polynomial is not fixed.
- MCSP[sigma]: AM 58-62, input x of length n = 2^l, "is x computable by a circuit of size
  <= sigma(l)?", x being the truth table.
- eps-MCSP[sigma]: AM 90-95, YES as before, "NO: d_H(x, y) >= eps(n) n for all y computable by
  a circuit of size <= sigma(l)". AM 96-97: "the smaller eps, the more NO instances, the harder
  the problem, and eps-MCSP[sigma] is the same as MCSP[sigma] if eps(n) <= 1/n".
- Sparsity: MCSP[2^o(l)] is 2^(n^o(1))-sparse (AM 68-69, exponent displaced in the text).
- Theorem 11, AM 239-241: "P != NP^(parity P) if there exist a real eps > 0 and a function
  sigma(l) <= 2^o(l) such that n^(-eps)-MCSP[sigma] is not in P-uniform-SIZE[n^(1+eps+o(1))]."
  Exact form, Theorem 27, AM 794-795: "For all reals delta, eps > 0 there is a real gamma > 0
  such that for all sigma with sigma(l) <= 2^(gamma l), if n^(-eps)-MCSP[sigma] is not in
  P-uniform-SIZE[n^(1+eps+delta)], then P != NP^(parity P)." So the o(1) of Theorem 11 means:
  some fixed delta > 0. The problem itself depends on eps.

## Q2. Proof map of Theorem 27 [cited; the reading of why parity P is needed is by hand]
Ingredients.
(i) Distinguisher (Definition 7, AM 184-188): a binary n x m matrix D with
    d_H(x, y) >= eps n ==> d_H(xD, yD) >= delta m; weight = maximum column weight.
    Theorem 17 (AM 489-491): strongly explicit (n, m, 1/16, eps)-distinguishers with m <= n^11
    and weight <= 8 log(2n)/eps; each entry computable in polynomial time from (n, eps, i, j).
(ii) Kernel (Definition 18, AM 585-592): k(x, u) = <n, u, b_1..b_r> with b_j = (xD)_{u_j}, for
    u in [m]^r; K = all k(x, u) with x in Q. Lemma 19 (AM 597-600): YES instances always land
    in K; a NO instance of eps-Q lands in K with probability <= 2^q (1 - delta)^r.
(iii) Lemma 21 (AM 637-650): eps-Q is decided by a probabilistic formula "K-oracle gate of
    fan-in 10 r log m over XOR gates of fan-in w", and by an AND of b such formulas
    deterministically (some choice of the random u's rejects all NO instances).
(iv) Theorem 25, Claim (AM 746-765), for Q = MCSP[sigma]: the kernel is redefined once and for
    all as the set of good strings <n, s, u, b_1..b_r>, s <= r, such that some x with a circuit
    of size <= s has b_j = (xD)_{u_j}. "We first describe a nondeterministic polynomial time
    algorithm with a parity-P oracle ... We guess a circuit C of size s with l inputs: this
    takes polynomial time since s <= r. For each j we have to check b_j = (xD)_{u_j} where x is
    the truth table of C ... We thus have to check whether there is an odd number of i in [n]
    such that C(i) D_{i u_j} = 1. But, since D is strongly explicit, this is a parity-P property
    of i in {0,1}^l, so checked by the oracle. Thus, K in NP^(parity P)."
(v) Theorem 27 (AM 797-815): "Assume P = NP^(parity P) and proceed as in the proof of Theorem
    25. The proof of the claim now gives K in P. Choose c such that K in P-uniform-SIZE[n^c]
    and set gamma = delta/(4c) ... F_u-bar := AND_{i in [n]} F_{u_i} accepts all YES instances
    and rejects NO instances with probability <= 4^(-n) < 2^(-n). Hence there is a realization
    ... It is not hard to see that such u-bar can be computed from n in time polynomial in n
    with the help of a PH oracle. But our assumption implies PH = P ... The resulting circuit
    is computable in time polynomial in n and has size O(n (n^(2 gamma) log n)^c n^eps log n)
    <= n^(1+delta+eps)."
Where uniformity enters: (a) the kernel must be in P, not just in P/poly; (b) the good tuple
u-bar must be found in polynomial time, which uses PH = P.
Why parity P and not NP [by hand, from (iv) and (v)]. The kernel K has to be ONE language
whose complexity exponent c is fixed before gamma is chosen (gamma = delta/(4c)). Its inputs
have length about r log m, which may be far smaller than n, so the truth table of the guessed
circuit (n = 2^l bits) cannot be written down in time polynomial in the input length; the
inner products (xD)_{u_j} are parities over n positions, hence a parity-P oracle. If one
restricts to r >= n^(2 gamma), K is in NP, but its polynomial exponent grows like 1/gamma,
and gamma = delta/(4c) cannot be met. In the non-uniform Theorem 24 the same dependence is
harmless because the conclusion is only "NP not in FML[n^c] for every c" (AM 694-695), a
different kernel for each c.
The authors on this, AM 819-823: "For P-uniformity the distinguishers are not required to be
strongly explicit. But the P-uniform version of Theorem 24 is void: its conclusion
NP not in P-uniform-FML[n^c] is known [30] ... strengthening the conclusion of Theorem 24
could yield general uniform magnification as asked for in the introduction."
Direction: lower bound for approximate MCSP against P-uniform circuits ==> P != NP^(parity P).
Contrapositive, which is what the proof shows: P = NP^(parity P) ==> for all delta, eps,
n^(-eps)-MCSP[sigma] has P-uniform circuits of size n^(1+eps+delta) for sigma <= 2^(gamma l).
The converse is not known. P != NP implies P != NP^(parity P); P != NP^(parity P) is not known to imply P != NP.

## Q3. What the hypothesis H needs [by hand]
H(eps, delta, sigma): n^(-eps)-MCSP[sigma] is not in P-uniform-SIZE[n^(1+eps+delta)].
(a) "the problem is not in P"  ==>  H. Contrapositive: a P-uniform family of any polynomial
    size gives a polynomial-time algorithm (generate C_n, evaluate). For sigma <= 2^(gamma l)
    = n^gamma a YES instance has a witness (the circuit) of size about n^gamma log n, and any
    language that contains the YES instances and no NO instance may be taken as MCSP[sigma]
    itself, which is in NP; so "no polynomial-time algorithm solves the promise problem" would
    give P != NP, more than the theorem's conclusion. H is of interest only as something
    weaker than that.
(b) H  ==>  no deterministic multitape Turing machine decides the promise problem in time
    n^(1+eps+delta') for delta' < delta. Contrapositive: DTIME(t) is inside
    P-uniform-SIZE[O(t log t)] by the oblivious simulation [mem: Pippenger-Fischer 1979; the
    circuits are generated in polynomial time]. Not conversely: SW Proposition 2 (SW 265-270)
    [cited] "For each k >= 1 and d > 0, P-uniformSIZE(n^k) is not in DTIME(n^d)", by unary
    languages. So no fixed-polynomial time lower bound implies H; only (a) does.
So H sits strictly between a superlinear deterministic time bound n^(1+eps) for one specific
problem in NP (necessary) and "not in P" (sufficient). Size of the step: the trivial circuit
bound for this problem is linear, and H asks for n^(1+eps): a factor n^eps.
Sanity check that H is not false for cheap reasons [by hand]: the obvious algorithm (try all
circuits of size sigma) takes time 2^(O(sigma log sigma)) n, superpolynomial for sigma above
log n; the proof's own algorithm needs the kernel in P. I see no unconditional upper bound
below n^(1+eps) for sigma = n^gamma.

## Q4. Does any known technique come close?
- Santhanam-Williams [cited]. SW 17-18: "For every k, P is not in P-uniformSIZE(n^k). Namely,
  for any k, there is some language L in P such that if size O(n^k) circuits for L exist,
  they take super-polynomial time to generate." The proof (SW 223-259) assumes the inclusion
  for ALL of P and uses it twice: for an arbitrary L in P and (SW 239) "crucially, we use the
  assumption ... a second time" for the succinct version L_succ of L's circuit description;
  the conclusion is P inside DTIME(n^(2k+2))/O(n^(1/2)), against the time hierarchy with
  advice. SW 72-74: "it is not possible to directly diagonalize, as the notion of uniformity
  has more power than the diagonalizing language". The hard language is produced by the
  contradiction; none is exhibited. AM 252-254 asks exactly for that: "a more constructive
  proof of the lower bound in [30], one that actually exhibits an explicit hard problem in P".
  Can it be aimed at approximate MCSP? No, as far as I can see [by hand]: the argument needs
  small uniform circuits for L_succ and for a hierarchy language, i.e. for other languages in
  P; an upper bound for one problem gives nothing for them unless that problem is hard for P
  under reductions that preserve near-linear uniform size, and no hardness of any kind is
  known for MCSP-type problems [mem; AM 68-70 quotes Buhrman-Hitchcock: sparse problems are
  not NP-hard unless PH collapses]. The flag asked for by the coordinator: NOT found.
- The time hierarchy theorem gives explicit problems outside DTIME(n^k) [mem], but by SW
  Proposition 2 that does not give P-uniform circuit bounds.
- Deterministic time lower bounds for one specific NP problem on multitape machines: nothing
  above linear is known for natural problems; Paul-Pippenger-Szemeredi-Trotter separate
  DTIME(n) from NTIME(n) [mem]. H implies such a bound at n^(1+eps) (Q3 b). Time-space
  trade-offs for SAT (Fortnow, van Melkebeek, Williams) need small space [mem]; crossing
  sequences are for one tape [mem]. Uniform ACC0/TC0 bounds for the permanent (Allender-Gore,
  Allender) are for much weaker circuit classes and a #P-hard function [mem].
- Non-uniform bounds for the same problem [cited]: AM 148-149, "No explicit problem is known
  outside SIZE[5n] or FML[n^3], and no explicit 2^(n^o(1))-sparse problem is known outside
  FML[n^2]"; Theorem 10 (AM 234), n^(-eps)-MCSP[2^(sqrt l)] not in PFML[n^(2 eps - delta)],
  sharp for probabilistic formulas. For circuits: nothing superlinear.
Distance: for the specific problem the best known bound in the model of H is linear; H asks
for n^(1+eps). "Almost known" (AM 243-244) is true of the class statement (P against
P-uniform-SIZE[n^c]), not of the problem.

## Q5. Locality in the uniform setting
[cited] AM 245-251: Theorem 11 "seems to sidestep the localization barrier: [9] shows that many
lower bound techniques localize in the sense that they still work when the circuits under
consideration are enhanced with oracle gates of small fan-in. Such techniques cannot verify
the magnification thresholds in Theorem 9 because every 2^(n^o(1))-sparse problem can be
decided by size <= n^(2+o(1)) probabilistic formulas with certain oracle gates of fan-in
n^o(1) (Corollary 23). But Santhanam and Williams' proof does not seem to localize."
[by hand] A uniform analogue of Corollary 23 is inside the proof of Theorem 27, with no
assumption: for sigma <= 2^(gamma l), n^(-eps)-MCSP[sigma] is decided by circuits of size
O(n^(1+eps) log n) plus n oracle gates for the fixed kernel K, each of fan-in
O(n^(2 gamma) log n); the family is computable in polynomial time with a PH oracle (for the
choice of u-bar). So H fails for PH-uniform circuits with small fan-in K-gates, and a
technique that proves near-linear lower bounds and survives such gates and that much
uniformity cannot prove H. That is the localization barrier restated; it is not removed.
What "does not seem to localize" amounts to: the SW argument relativizes as a statement about
classes (SW 307: "first relativize Theorem 1.1 to allow parallel access to an NP oracle both
in the upper bound and in the uniformity bound"), so with K-gates it yields
"P^K is not in P^K-uniform-SIZE^K[n^c]", again for no specific problem. Whether it localizes
is beside the point: it does not address a given problem at all. Not determined: whether some
other uniform technique both targets a specific problem and fails with small oracle gates; I
know none.

## Q6. The authors' open questions and later work
[cited] AM 252-255: "This motivates two questions: the first is for a more constructive proof
of the lower bound in [30], one that actually exhibits an explicit hard problem in P; this is
also relevant for applications in proof complexity ... Second, can we find a general uniform
magnification threshold? Say, plug any 2^(n^o(1))-sparse problem in place of MCSP[sigma] above?"
Later work [two web searches today, result pages only]: no paper found that extends or cites
the uniform theorem; the same authors' arXiv 2604.25251 (consistency of circuit lower bounds
with bounded arithmetic) is on a different question (347 has its abstract). Krajicek-Oliveira,
arXiv 1605.00263 (abstract read, papers/ko.txt line 19): their adaptation of the SW argument
"is non-constructive and does not provide an explicit description of this language".

## Verdict
Hypothesis H (approximate MCSP for circuits of size 2^(gamma l) is outside P-uniform circuits
of size n^(1+eps+delta)) lies between "a deterministic multitape time bound n^(1+eps) for this
problem" (necessary) and "the problem is not in P" (sufficient, and then P != NP outright).
The closest known result, Santhanam-Williams, has the right model and any polynomial, but for
a language that the proof does not exhibit and by an argument that uses the collapse of all
of P; I see no way to aim it at a given problem. For the problem itself nothing above linear
is known. A uniform form of the locality barrier holds inside the proof (PH-uniform circuits
with small-fan-in kernel gates decide the problem in size n^(1+eps+o(1))). The conclusion is
P != NP^(parity P), weaker than P != NP, and the parity P is forced by the proof's need for
one kernel language of fixed complexity. All three expectations of PLAN.md held; nothing
surprising was found.

## Paragraph for PATHFINDING section 1 (for the coordinator)
- Atserias-Mueller, arXiv 2503.24061 v2, Theorem 11 = Theorem 27 (370, read in full):
  if for some eps, delta > 0 and sigma(l) <= 2^(gamma l) the promise problem
  n^(-eps)-MCSP[sigma] has no P-uniform circuits of size n^(1+eps+delta) (uniformity: n -> C_n in
  polynomial time, polynomial not fixed), then P != NP^(parity P). One-way; the conclusion is
  weaker than P != NP, and parity P comes from the kernel language having inputs much shorter
  than the truth table. The hypothesis implies a deterministic multitape time bound n^(1+eps)
  for a specific NP problem and is implied by "not in P"; the best known bound for the problem
  in this model is linear. Santhanam-Williams (P not in P-uniform-SIZE[n^k]) is an indirect
  diagonalization over all of P that exhibits no language; it cannot be aimed at the problem
  as far as we can see. A uniform locality statement holds inside the proof. Reopens with: an
  explicit language in P outside P-uniform-SIZE[n^k] by a method that also applies to sparse
  problems (the authors' first open question).

## Addendum (379 stage 3, 2026-12-20)
The Claim used in Q2 (iv) (AM 746-765) is the Claim of Atserias-Mueller Theorem 25, the non-uniform theorem. Its own statement: if n^-eps-MCSP[sigma] is not in PFML[n^(2 eps + delta)], then parity P is not in NC1 (AM 739-740). It was not recorded here; see sp379/STAGE3.md.
