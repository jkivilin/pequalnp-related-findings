# Project 375 notes: the compress-then-diagonalize device, read at source

Reading only; texts in hand; no fetch, no build, no compute. Written by an AI model (Fable);
nothing here is checked by anyone else. The manuscripts read are unrefereed and AI-written
by their own statements; their theorems are claims, never premises here.
Files and how lines are cited (pdftotext output; "C 2958" = line 2958 of file C):
  C  = side-project372_workdir/papers/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-
       permanent-November-24-2026.txt (OpenAI)
  E  = side-project372_workdir/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-
       tensors-November-24-2026.txt (OpenAI)
  O1 = side-project374_workdir/papers/VP-and-VNP-are-different-November-23-2026.txt (OpenAI)
  O2 = side-project374_workdir/papers/Paths-trees-and-grids-separate-Valiants-hierarchy-
       November-24-2026.txt (OpenAI)
  A  = side-project373_workdir/paper_vpvnp.txt (Anthropic vp-vnp paper, commit 6bb031d7)
Labels: [cited] = the text says it at the line given; [by hand] = my own inference today, not
verified; [not determined from the text] = the texts do not settle it.
Read: C Sections 12 (2889-3002), 13 (3003-3138), 14 statement (3139-3200), 15 (3376-3437),
start of 16 (3440-3500), definitions of ports (C 117-128, 344-354); A Sections 2.1, 2.4, 2.5
(198-338, 482-570), Appendix K.1 and K.4 (3168-3200, 3355-3400); O1 overview (125-170);
O2 overview and Theorem 3.1 (100-140, 258-275). After the review also E: overview (140-242), Definition 11.1
(2819-2830), Section 12 through the proof idea of Theorem 12.1 (3039-3135), Theorem 13.1
(3243-3320), Lemma 13.3 statement (3592-3606), Section 16 opening and 16.1 (4057-4135); see
Section 8. C's reference [44] for the compressor is E (C 3008, C 4273). NOT read: the proof
of C Theorem 14.1, the proofs of E Theorem 13.1 and of E Sections 14-15 and the rest of 16,
C Sections 16-19 beyond the first page, A Appendices G-J, and O1 after its overview.

## 0. The device has two forms (this is the main finding of the reading)
Both labs' arguments take a small device for a universal counting function, let a program
evaluate that device on the program's own description faster than the program's clock, and
add one. They differ in what makes the evaluation fast enough, and there are two forms.
Form G (gate by gate; C Theorem 12.1 only).
- Statement [cited C 2958-2961]: "Theorem 12.1 (Exact batches). Fix a finite field F of
  characteristic chi. There are constants sigma, delta > 0 such that, for all sufficiently
  large n and every 1 <= k <= 2^(n^sigma), every trivalent bit network over F realizing the
  batch (U*_n)^(tensor k) has volume greater than k n^(1+delta)." Section 12 fixes "a
  characteristic chi admitting ports" (C 2890).
- The evaluator walks the hypothetical network once [cited C 3405-3406]: "Guess each summed
  wire bit once and multiply the selected tensor entries in F", at a cost of
  "O(R n^(1+delta) poly(w)) ticks in all" (C 3419-3420). So the device itself is not
  evaluated faster than its size. What is compressed is the evaluator's own run: two clocks
  T- = floor(R n^(1-b)), T+ = ceil(R n^(1+b)) (C 3159), and Theorem 14.1(2) simulates a
  computation at cap T+ within o(T-) public ticks plus private jobs (C 3185-3190). The gain
  is the factor n^(2b), and that is why the bound is n^(1+delta) with delta < b/2.
Form P (parse trees; C Theorem 12.2, O1, and A's contracting case).
- Correction after review: Form P compresses the evaluator's run as well (C 3485 "within
  the larger clock" and Theorem 14.1; A's cutting theorem, A 499-510 and 3178-3181; O1
  148-150). The difference between the forms is only HOW THE DEVICE IS EVALUATED: gate by
  gate in G, through parse trees in P. Run compression is common to both.
- Here the device is an arithmetic circuit and it IS evaluated faster than gate by gate,
  through the formal polynomial it computes. [cited A 332-337] "an evaluation lemma
  (lem_lowdeg) evaluates the part of degree at most d of the output, at the points with
  coordinates 0 and 1 that encode finite words ... in about d (log L)^O(1) steps, which in
  our application is far fewer than L. It can do so because the evaluator is a
  nondeterministic program whose value is a sum over its runs, one run for each parse tree
  ... and because a run does not compute with the constants of the circuit but only records
  their names". [cited O1 145-147] "the same circuit services all the queries: it is
  possible to batch, charging essentially only degree per query since we compute by
  counting and may follow just one parse tree." [cited C 3487] "Lemma 16.1 (Parse tables)".
- This form gives the superpolynomial bounds (A Theorem 1.1 in the contracting case; C
  Theorem 12.2: 2^(n^sigma) in characteristics admitting ports).
So the sentence of my stocktake, "every one uses the same device", needs this refinement:
the diagonal step is common; the step that makes room for it is different in G and in P.

## 1. What exactly is diagonalized against
C, Form G. [cited] The function: "Let U*_n(x) be the sum of these outputs in Z. This is a
clocked universal GapP function" (C 2908-2909): x begins with a program code, each branch
has n^100 steps and returns +1, -1 or 0. The device: a trivalent bit network (a tensor
network over a finite field; "The volume counts tensors and wires", "trivalent if each
tensor has at most three incident indices", C 2943-2945) realizing a batch of k copies,
which "may connect indices from different copies internally" (C 2955-2956). The resource:
volume per copy. The contradiction [cited C 3437]: "Z(D) = 1 + #E(D) = 1 + Z(D) in F_p";
"One description D stores the batch network and a program that runs the compressed
evaluator on D and adds one" (C 3451-3452). The hypothetical network is non-uniform advice:
it is written into the description D, "All active fields ... fit in floor(R/10) words"
(C 3397).
A, contracting case. [cited] The function: Phi = sum_w U_t(w) y^w, "a polynomial whose
values are the sums over the weighted runs of all short nondeterministic programs"
(A 307-312). The device: an "accelerator at scale v" (Definition K.1, A 3187-3196): a
program with named constants whose value on every short plain instance z is sum(z) and
whose accepting runs take at most v^(H-16) steps where the instance's own runs take v^H.
A circuit with v^a gates for the permanent gives one (A 511-526). The advice problem is
stated outright [cited A 527]: "At the scale v this advice is longer than the running
times, so we cannot diagonalize there"; it is solved by re-using the same constants at a
larger scale (A 3177-3181). The contradiction [cited A 542-544, 3374-3393]: the program P
"guesses a bit and either accepts with weight 1 or applies the accelerator ... to 'x
applied to x'. Applied to itself, P has a value V with V = 1 + V, which is impossible in a
nonzero ring". The authors' own classification [cited A 3396]: "This is an indirect
diagonalization in the sense of [FLMV05, vM07, SW14, MW17]."
Answer 1 [cited]: in both, a non-uniform device for a universal COUNTING function (signed
or ring-weighted sum over the runs of clocked nondeterministic programs); the diagonal
program adds one accepting run to the count of its own evaluation. This is the same kind of
argument as the Santhanam-Williams one read in 370 (A cites SW14 for it), with the
difference that the device is non-uniform and enters as data in the description.

## 2. What allows the compression
C [cited]. "A characteristic admits ports when there are regular graphs of bounded degree
and arbitrarily large order with the following expansion property. Place the vertices in
any of its wire metric spaces. The mean squared distance between two independent uniform
vertices must be at most a fixed multiple of the mean squared distance along a uniform
edge" (C 121-125): a nonlinear Poincare inequality in all price metrics of the
characteristic. "In this case the port identities compress a tensor network while
preserving its contraction" (C 2892-2893). The compressor is "a fixed sequence of local
tensor identities. Each identity is a sum" (C 3021-3022) whose maps "use a fixed finite
list of scalars satisfying fixed integer polynomial equations" (C 3049); the simulation
result holds "Over any commutative unital ring satisfying the compressor identities"
(C 3188-3189). "Either outcome gives a circuit lower bound ... The proof requires no
classification of the characteristics" (C 126-127).
A [cited]. The contracting hypothesis (Definition 2.1, A 219-223): on the parties
Mat_mu(F_2), for every spectral point, mean squared distance over full-rank steps is at most
s^2 < mu times that over rank-one steps. From it: a Poincare inequality on unitriangular
groups, then "a form of Strassen's duality ... turns an inequality between lengths of
products of wires that holds in every price into an identity that makes a high tensor
power of one product from few restrictions of the others", then "the rerouting laws ...
whose coefficients generate a finitely generated ring A and which hold over every
commutative A-algebra" (A 487-496), then the cutting theorem for computations (A 499-510).
Answer 2 [cited]: in both, a Poincare-type inequality that holds in EVERY price metric of
the field is turned (A: "a form of Strassen's duality"; C does not use the word; E Lemma 2.2,
"strict spectral comparison", is the step in C's source) into exact tensor identities with scalar coefficients in a
commutative ring; these identities rewrite a network (and, through a universal machine, a
computation) as a sum of networks with less shared information. The property is one of the
field or characteristic, not of the function. Neither text says for which fields it holds
(A 291-292: "We do not know which of the two hypotheses holds, even over R").
In Form P there is a second, independent ingredient: the parse-tree evaluation of a
low-degree part of an arithmetic circuit (Section 0), which is a property of arithmetic
circuits as formal expressions.

## 3. Where counting is used, and whether an NP-type acceptance could take its place
Counting is used at four places [cited]:
 (a) the target: a "clocked universal GapP function" (C 2909); sums of weighted runs (A 307);
 (b) the compressor: identities that are sums with ring scalars (C 3021-3022, 3049,
     3188-3189; A 495-496). C separates the two halves: realizing the count by wiring "uses
     only Boolean predicates and does not require port admission" (C 3196), the compressed
     simulation needs the ring identities;
 (c) the diagonal step: "adds one"; V = 1 + V "impossible in a nonzero ring" (A 544), in F_p
     (C 3437);
 (d) in Form P, the parse-tree evaluator: "we compute by counting and may follow just one
     parse tree" (O1 146-147); "a sum over its runs, one run for each parse tree" (A 335).
Could existential acceptance (accept iff some run accepts) take the place of the sum?
[not determined from the text]: none of the texts discusses it. My reading [by hand]:
 - (b) is the obstacle. The identities come from spectral points on tensors over a field and
   are equalities of sums with cancellation and with scalars other than 0 and 1; "exists a
   run" is a sum in the Boolean semiring, which is not a commutative ring, so "every
   commutative A-algebra" (A 496) and "any commutative unital ring" (C 3188) do not include
   it. Nothing in the texts produces such identities without subtraction.
 - (c) is not the obstacle by itself: with existential acceptance "add one run" changes
   nothing when the evaluation already accepts, so one would need a complement, but delayed
   diagonalization does that for nondeterministic time in general. I did not work this out.
 - (d) fails for a different reason, the paper's own (A 551-558, 562-563): a Boolean circuit
   is correct only on inputs 0 and 1, its low-degree part has "nothing to do" with the
   target's, and "we know no way to run it faster than gate by gate".
Answer 3: counting is used throughout [cited]; whether NP-type acceptance can replace it
is [not determined from the text]; [by hand] existential acceptance is not covered by these arguments,
because the compressor is a set of ring identities. What the device bounds is therefore a universal
GapP-type (or, modulo p, Mod_p P-type) function. Consequence for the map (one-way): IF
characteristic 2 admits ports AND C Theorem 12.1 holds THEN a parity-P function needs
circuits of size n^(1+delta) (372; a Boolean circuit of size s gives a trivalent bit network
of volume O(s), [by hand]). Nothing follows for a function in NP; Zhou's Problem 8.7 for NP
is untouched. The converse directions are not claimed by anyone.

## 4. Does the argument survive oracle gates of small fan-in?
[not determined from the text]: the words oracle and relativize do not occur in C or O1/O2
(grep), and A says only "We have not analysed how it relates to relativization and
algebrization" (A 157-158).
My reading [by hand], separately for the two forms; this is an inference from the proof
outline of C Section 15, not a verified statement.
 Form G. The proof of Theorem 12.1 uses only two properties of the hypothetical network B:
 its description with all local entries fits in the description D (at most floor(R/10)
 words, C 3394-3397), and the evaluator can enumerate its contraction within the larger
 clock (C 3405-3420). A tensor with f legs and an arbitrary table (an oracle gate of fan-in
 f - 1) has 2^f entries. If its table is stored once in D and looked up by address, then a
 network with many such tensors sharing few tables still has a short description and the
 same enumeration cost per tensor up to poly(w). With R = k 2^(ceil(n^rho)) (C 3388) a table
 of 2^(n^eps) entries fits for eps < rho. So the argument appears to go through for networks
 with oracle tensors of fan-in up to about n^eps, as long as the distinct tables together fit in D.
 Caveat (review): volume counts wires too (C 2943-2944), so a tensor with f legs costs at
 least f, not O(1); the inference therefore reads: oracle tensors of fan-in f are charged
 about f instead of about 2^f, which leaves the n^(1+delta) bound intact for f = n^o(1) and
 weakens it by a factor n^eps for f = n^eps. The theorem as stated does not say this: it is for
 trivalent networks, where a table on f legs costs up to about 2^f volume.
 If that inference is right, Form G is a technique that extends to devices with small
 fan-in oracle gates. By 346/370 the reopen condition for magnification is the opposite: a
 technique that provably FAILS in the presence of such gates (the magnification targets have
 small circuits with such gates, so a technique that extends cannot prove the threshold
 bounds). So Form G does not meet the reopen condition, [by hand]. It also proves a bound
 for the wrong kind of function (Section 3).
 Form P. [not determined from the text], and I have no confident inference. An oracle gate
 in an arithmetic circuit is an arbitrary polynomial in f inputs; the parse-table
 parametrization (C Lemma 16.1) and A's naming of constants would have to carry its up to
 2^f coefficients and its degree. I did not find a reason either way in the parts I read.
Answer 4: [not determined from the text]; [by hand] Form G appears to tolerate oracle
tensors of fan-in n^eps, hence does not meet the reopen condition; Form P not determined.
No clear answer either way, so nothing was flagged in advance.

## 5. "Paths, trees and grids" (O2): does it use the device?
No [cited]. O2's three bounds come from one inequality: "A small computation expresses the
coefficient tensor as a sum of terms with simpler dependencies. Suppose a term has matrix
rank R across a cut ... A single Euclidean price bounds the sum, including when the
low-rank cut differs from term to term" (O2 112-120); grids: "decomposing at gates of
intermediate degree gives one low-rank cut per summand" (O2 135). A grep of O2 for
diagonaliz-, universal, clock, compress, ports finds only "diagonal tensor". It is a
rank-across-cuts argument priced in Euclidean space, with no case split, resting on
"the Euclidean price theorem [23, Theorem 1.1 ...]" (O2 261), which is E Theorem 1.1
(E 51-53): "Let k be any field and K any real Hilbert space. There is a compatible
assignment H(T; x) to every tensor over k and every placement ...".
Correction after review: O2 has no diagonal step OF ITS OWN, but the price theorem it rests
on is proved in E by compress-then-diagonalize (Section 8). So O2's bound depends on the
device through E.
Relation to A's two cases [cited for E; "price" definitions of A and E NOT compared]. E
proves "Theorem 1.2 (Existence of spectral flats). Over every field there is a spectral
flat of every positive finite dimension" (E 140-141) by contradiction: "Suppose that k is
the largest dimension of a spectral flat over a finite field F" (E 4058); then "Under cube
exclusion, bounded-degree graphs control the mean squared distance between all pairs of
vertices by the mean squared distance along their edges" (E 196-198), i.e. ports, which
compress networks, and a diagonal argument refutes that (E 234-242). This is the same split
as A's: A's flat case is E's conclusion, and A's contracting case is the case E claims to
refute. A stops at the dichotomy ("We do not know which of the two hypotheses holds, even
over R", A 291) and gets a bound in each case; E claims the non-flat case never occurs.
Whether the notions coincide exactly I did not check.
O1 uses the device in Form P [cited O1 140-142, 166-167]: "Against a description of a
circuit, compute this very coefficient, plus one"; "if geometry fails to prove hardness
directly, its failure powers a hierarchy theorem".

## 6. What this says for the map (directions one-way)
 - The 2026 diagonal device bounds universal counting functions for devices that are either
   arithmetic circuits (Form P, superpolynomial) or near-linear tensor networks (Form G,
   n^(1+delta), only where the characteristic admits ports). [cited]
 - Reason it stops short of NP [by hand, from cited parts]: the compressor is a family of
   ring identities, so the functions it can make "evaluate themselves plus one" are sums
   over runs in a ring; an NP predicate is a sum in the Boolean semiring.
 - Reason Form P stops short of Boolean circuits [cited A 551-564]: correctness on 0/1
   inputs only; no faster-than-gate-by-gate evaluation of a Boolean circuit is known.
 - Magnification: no. Form G appears to extend to small fan-in oracle gates [by hand], which
   is the property the locality barrier forbids for a threshold-meeting technique; and the
   function is not a magnification target. One-way: a technique that fails with such gates
   is necessary for the magnification route, and this reading found none.
 - Nothing here uses "ETH is false" or "VP != VNP" as a premise.

## 7. Paragraph for PATHFINDING (for the coordinator; section 1 or 5a)
 - 375 (reading of OpenAI [C] Sec 12-15 and the Anthropic vp-vnp contracting case): the
   2026 "compress, then diagonalize" arguments bound a universal GapP-type function. Two
   forms: gate-by-gate evaluation of a near-linear tensor network, giving n^(1+delta) and
   reaching Boolean circuits only for parity-P-type functions and only if characteristic 2
   admits ports ([C] Thm 12.1, unrefereed); parse-tree evaluation of arithmetic circuits,
   giving the superpolynomial algebraic bounds and not applying to Boolean circuits (the
   Anthropic paper's Section 2.5). By our reading the compressor is a set of ring
   identities, so existential (NP) acceptance is not covered, and the gate-by-gate form
   appears to tolerate small fan-in oracle tables, so it is not the technique the
   magnification route needs. Both points are our inference, not statements of the texts.

## 8. After the review: E (C's reference [44]) read for the compressor and its diagonal
What was read is listed at the top. Statements are quoted; their proofs were not followed.
 - Where the identities come from [cited]. E Theorem 12.1 (E 3074-3084): if a weighted
   inequality between squared wire distances, sum_D p_e d_e^2 <= H sum_S q_e d_e^2, holds
   for every spectral point, then "there is an ordinary sum identity" writing the product
   of demand wires as a sum of local images of supply wires with smaller width energy;
   "The identities use finitely many scalar parameters kappa subject to fixed integer
   polynomial equations with a solution in F. They hold over every commutative unital ring
   with any assignment satisfying these equations" (E 3088-3090). The proof idea (E
   3121-3135): "By strict spectral comparison (Lemma 2.2), some fixed K_z copies of
   Y^(tensor h) restrict to W_D(hBz) ... Expand these direct sums into an ordinary sum of
   images of supply tensors under local maps." Lemma 2.2 (E 428-434) "separates an element
   from the cone of restrictions by a spectral point": the duality step, in substance.
 - E Theorem 13.1 (E 3296-3311): "Suppose there are ports over F ... It has an exact
   expansion by T blocks of local identities ... sum of final widths <= 2^(-T) (L_0 + O(P_0))".
   Lemma 13.3 (E 3592-3597): a nondeterministic RAM procedure whose "successful paths are in
   bijection with the sequences of admissible term indices".
 - E's own diagonal (E 234-242, 4057-4070): "Run many steps of a universal weighted
   computation on a grid. Let Z be its exact tensor and Z^ the tensor obtained by
   substituting the smaller simulations ... We can consequently program the exact
   contraction to return Z^ + I. Its error is then I, contradicting the strict price bound.
   Section 16 carries out this diagonal argument". The weighted programs count: "Its value
   is the sum in F of its accepting terminal weights" (E 4087-4088).
 Effect on answer 3 [cited + by hand]: sharper. The identities are restrictions of tensor
 powers over a field, expanded into sums with scalar parameters, valid over commutative
 unital rings (cited). Restriction and the spectral points are notions of multilinear
 algebra over a field; an existential acceptance has no such structure in these texts (by
 hand). Still [not determined from the text] in the strict sense: E does not discuss it.
 Effect on answer 4: none. In E Section 16 the small device X is not an arbitrary
 hypothetical one: it is built inside the proof (Theorem 15.1) and "a list of its gates,
 weights and wiring fits in B w^2 bits" (E 4114-4115). So E says nothing about devices with
 oracle tables. Answer 4 stays [not determined from the text]; no flag.
 A third form of the diagonal appears here: against a price gap (an approximate smaller
 network whose error tensor is cheap), not against a size bound for a function.
