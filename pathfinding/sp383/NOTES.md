# SP383 notes: catalytic computing -> tree evaluation -> time in square-root space

2026-12-20 15:22:23 UTC, Fable (AI model); reviewed by another AI model (Opus), which also fetched the two missing
primary sources; its corrections are applied (2026-12-20 15:28:15 UTC). A reading project.
Sources and what was read:
 W = papers/2502.17779.txt: Williams, "Simulating Time With Square-Root Space", arXiv
     2502.17779v1 (25 Feb 2025). Read: introduction (W 40-100), Theorem 2.2 and related
     work (W 176-192), Section 5 (W 796-880), theorem statements by grep. Proofs NOT read.
 H = papers/2602.14320.txt: Henzinger, Pyne, Ragavan, "Catalytic Tree Evaluation from
     Matching Vectors", arXiv 2602.14320v3. Abstract only (H 1-40).
 C = papers/cm25/cm.txt: Cook, Mertz, "Tree Evaluation is in Space O(log n log log n)",
     SICOMP version (fetched by the reviewer). Read: Theorems 1.1-1.4, Definitions 2.3-2.4,
     Proposition 3.3, Corollary 3.4, Lemmas 4.3-4.4 (statements).
 B = papers/bckls14/bc.txt: Buhrman, Cleve, Koucky, Loff, Speelman, "Computing with a full
     memory: catalytic space", ECCC TR14-053 rev. 1 (fetched by the reviewer). Read:
     theorem statements (Theorems 17, 19, 23, Corollaries 20, 22).
 O = papers/ope26/o.txt: OpenAI, "Simulating One-Tape Time in Two-Fifths-Power Space",
     25 Sept 2026, read as data from github.com/openai/math at commit 25d68c07 (user's
     standing permission; nothing built). Read: abstract, Theorem 1, the remark on
     multitape machines, Corollary 12. AI-produced and unrefereed: a CLAIM, never a premise.
 H also read further: Theorems 1.1-1.2, Corollary 1.3, the related-work paragraph (H 146-
     184, 306-320).
 arXiv 2604.02606 is a WITHDRAWN entry [per review]; it is not follow-up work.
Labels: [cited] at the line; [by hand]; [mem] not read.

## 1. The chain
1. Catalytic space [mem]: a machine with a small work tape and a large extra tape that is
   full of arbitrary data and must be restored at the end; surprisingly it can use the
   full tape to compute more than its work space allows (Buhrman et al. 2014).
2. Tree evaluation: [cited, W 176-183] a tree of height at most h and fan-in at most d,
   inner nodes labelled with functions from k b bits to b bits, leaves with b-bit strings;
   compute the root's value. "Theorem 2.2 ([CM24], Theorem 7). TREE EVALUATION on trees of
   bit-length b, maximum height h, and fan-in at most d, can be computed in
   O(d b + h log(d b)) space." [cited, H abstract] "J. Cook and Mertz (STOC 2024) give an
   algorithm for TreeEval running in super-logarithmic space O(log n log log n) and
   super-polynomial time n^O(log log n)"; an earlier algorithm of theirs (STOC 2020) on a
   catalytic tape uses logarithmic free space, polynomial time and polynomial catalytic
   space.
3. Williams [cited, W 43]: "Theorem 1.1. For every function t(n) >= n, TIME[t(n)] is
   contained in SPACE[sqrt(t(n) log t(n))]", for multitape Turing machines (W 40-41).
   Method (W 101): reduce the simulation to tree evaluation instances.
   Before: TIME[t] in SPACE[t/log t] (Hopcroft-Paul-Valiant 1975, W 187-188).
4. Follow-up [cited, H abstract]: tree evaluation in the catalytic model with logarithmic
   free space, polynomial time and catalytic space 2^(O(log^eps n)); "also implies an
   improved simulation of time by catalytic space, via the reduction of Williams". The
   framework reduces tree evaluation to matching-vector families and "decoders", and
   "explains ... why the Cook-Mertz algorithm needs super-logarithmic space but no
   catalytic tape".

## 2. Separations they give, and in which model [cited]
- [cited, W 34-36] the paper's own summary: "problems solvable in O(n) space that cannot be
  solved in n^2/log^c n time for some constant c > 0".
- Corollary 1.2 (W 53): "For space constructible s(n) >= n, and all eps > 0, SPACE[s(n)]
  is not contained in TIME[s(n)^(2-eps)]." By diagonalization (space hierarchy), for
  multitape Turing machines.
- Corollary 1.3 (W 58-59): a linear-space-complete language "requires n^(2-eps) time to
  solve on a multitape Turing machine, for every eps > 0".
- Corollary 1.4 (W ~80): "every bounded fan-in circuit of size s and n inputs has a
  branching program of size at most 2^(k sqrt(s) log^k s)".
- Theorem 1.5 (W 86-87): d-dimensional multitape machines in space
  O((t log t)^(1 - 1/(d+1))).
- Model limits: Remark 1.6 (W 89-97): "we do not know how to extend Theorem 1.1 to
  arbitrary random-access models"; it works for oblivious access patterns.
Direction and strength [by hand]: these separate SPACE[s] from TIME[s^(2-eps)]: a
polynomial gap between time and space at the same scale, for one machine model. They do
not separate P from PSPACE (that needs a gap for every polynomial) and say nothing about
nondeterministic time.

## 3. What pushing the method to P != PSPACE, or to NP, would need
- [cited, W 54-56] "if Theorem 1.1 could be extended to show for all eps > 0 that every
  time-t(n) Turing machine can be simulated in O(t(n)^eps) space, then P != PSPACE would
  follow". One-way; the converse is not claimed.
- [cited, W 839-851] "Can the simulation be applied recursively ...? ... we cannot
  directly apply recursion to time blocks, because in the Cook-Mertz procedure, the task
  at each function evaluation is not just to simulate for b steps, but to compute a
  low-degree extension of the function ... If low-degree extensions of time-t
  computations can be computed in small space, then there is a possibility of recursion.
  However, ... there is reason to think this will be difficult." The reason given
  (W 829-838): evaluating the multilinear extension of a CNF fast would refute SETH,
  though "this observation does not apparently rule out ... non-multilinear extensions".
  (SETH's status is disputed in 2026; the remark is the author's, not a premise here.)
- Other named routes (W 802-828): TIME[t] in SPACE[sqrt(t)] (would follow from tree
  evaluation in logspace, Corollary 3.6, W 602); TIME[t] in ATIME[t^(1-eps)] (would give
  a superlinear time lower bound for QBF); random-access machines in space t^(1-eps).
- NP and formula classes: the line does connect to formula-depth questions, though not
  to P versus NP. [cited] Cook-Mertz Theorem 1.4 (C 141): "If the KRW conjecture holds,
  then L is not contained in NC1" (tree evaluation was introduced as a candidate for
  separating L from P; with their result the KRW conjecture and L in NC1 become
  incompatible, C 138-140). Catalytic space [cited]: TC1 is in catalytic logspace
  (B Theorem 17, B 739), hence NL is; catalytic space S is in ZTIME(2^O(S)) (Theorem 19,
  B 768); an oracle with CSPACE(log n) = PSPACE (Theorem 23, B 829-832); and their
  Corollary 22 (B 821): "The exponential-time hypothesis implies that SAT is not in
  CSPACE(o(n))" (their statement; ETH's status is disputed in 2026 and it is not a
  premise here). Williams's footnote (W 69-70, in the context of the Nisan-Wigderson
  derandomization): TIME[t] not in Sigma_2 TIME[t^(1-eps)] "remains open and almost
  certainly cannot be refuted using the ideas of this paper". None of this reaches
  P versus NP.

## 4. Barriers
- Relativization [cited, W 855-866; corrected per review]: Williams writes that Theorems
  1.1 and 3.1 "are non-relativizing (see for example [HCC+93])" and that "the simulations
  do permit a restricted form of relativization, as do all prior simulations of time in
  smaller space" (Theorem 5.1, for oracle queries of length at most sqrt(t log t)). This
  is the usual oracle-tape artifact of comparing time classes with space classes (long
  queries cannot be written in small space), shared by ALL earlier simulations; it is
  not evidence of a new non-relativizing technique. My first version overstated this,
  and the rank-1 placement of this line in the 382 scan rested partly on that
  overstatement. BCKLS also warn that oracle results for space-bounded computation need
  care (B 833-836), and give an oracle with CSPACE(log n) = PSPACE.
- A candidate barrier named by the author (W 852-854): lower bounds in the NNJAG model;
  he believes Cook-Mertz is not captured by it since it "definitely breaks space lower
  bounds for pebbling".
- Natural proofs / algebrization / locality: not discussed in the parts read; these are
  simulations (upper bounds) plus diagonalization, so the natural-proofs barrier does
  not apply in its usual form [by hand].

## 5. Where follow-up work stands (rewritten after review)
- Henzinger-Pyne-Ragavan (arXiv 2602.14320v3, 2026) [cited]: Theorem 1.1 (H 148-149): tree
  evaluation in O(log n) free space, 2^(O(log^eps n)) catalytic space, polynomial time;
  Theorem 1.2 (H 160-162): a trade-off point with free space
  O(log n sqrt(log log n) log log log n)-type and smaller catalytic space; Corollary 1.3
  (H 165-167): multitape time T in O(sqrt(T)) free space, 2^(O(T^eps)) catalytic space and
  2^(O(sqrt(T))) time. Within their matching-vector framework "O(log n log log n) is the
  best" for no catalytic tape, with a constant modulus (H 291, 341).
- Shalunov (ECCC, "Improved bounds on the space complexity of circuit evaluation"; cited at
  H 1878, 2199): a direct reduction from circuit evaluation to tree evaluation; the bound
  O(sqrt(s) log s) is [per review], not read by me.
- BELOW exponent 1/2, as a CLAIM: OpenAI, Sept 2026 (O): "a fixed deterministic Turing
  machine with one writable tape and head can be simulated in O(T^(2/5) polylog(T + 2))
  work-space bits when a binary time cap T >= 2 is supplied ... answering Williams's
  question for this model" (O abstract; Theorem 1 at O 57-63, with read-only input heads
  and an "accessor" condition). Its Corollary 12 (O 913-915): DSPACE(s) is not contained
  in one-writable-tape time s^(5/2 - eps). On multitape machines the manuscript itself
  says the standard conversion "would give O~(T^(4/5)) space ... Thus neither the
  conversion nor the factorization argument establishes a new general-multitape
  exponent" (O 893-899). Henzinger-Pyne-Ragavan describe it as "concurrently, a manuscript
  released by OpenAI reports ..." and add that it "implies that RAM-time-T computation
  can be simulated in space O(T^(4/5) polylog(T)), giving the first space-bounded
  simulation of RAM computation with space polynomially sublinear in T" (H 312-316); the
  RAM statement is theirs, I did not find it in the parts of O that I read. Status:
  AI-produced, unrefereed, proof not read by us; a claim only.
- Not found: any improvement of the multitape exponent 1/2; anything for nondeterministic
  classes. arXiv 2604.02606 is withdrawn. The search remains shallow.

## 6. The concrete step (replaced after review)
My first proposal (measure the cost of the low-degree extension on tiny instances) was
ill-posed: Williams's 2^Theta(b) is a TIME cost (W 831-832), while recursion needs the
extension in o(b) SPACE, and brute force is trivially 2^O(b) time and small space; tiny
instances measure nothing. The balancing that gives sqrt(t log t) is already in the
paper (W 574-581).
(a) Reading done for this revision: C Sections 1-4 statements, H Section 1 and related
    work, B's theorem statements, O's abstract and main theorem. H Section 5.2 not yet.
(b) Lean module (to do next): one self-contained file with
    - C Proposition 3.3 (C 348-352): for a primitive root of unity omega of order m in a
      finite field and 0 < b < m, the sum over j = 1..m of omega^(j b) is 0;
    - C Corollary 3.4 (C 377-382): with m = |K| - 1, the sum is -[b = 0];
    - C Lemma 4.3 (C 437-442): for d < m, the sum over j of the product over i of
      (omega^j tau_i + x_i) equals minus the product of the x_i;
    - C Lemma 4.4 (C 592-597): for a polynomial q of degree d < m,
      minus the sum over j of q(omega^j tau + x) equals q(x);
    - the clean-computation invariant of C Definitions 2.3-2.4 (a program that adds f to
      one register and restores the others, and its inverse).
    Expected: all provable from Mathlib (the first, as done, by geom_sum_mul; it needs no
    finiteness of the field);
    no new mathematics; value: a checked core of the algorithm.
(c) Research target, stated precisely [cited, W 610-619]: "Hypothesis 3.7. For
    'reasonable' b(n) and t(n), time-t(n) multitape computations can be space-efficiently
    reduced to TREE EVALUATION instances with constant degree d, height
    O(t(n)/b(n))/log(t(n)/b(n)), and functions from O(b)-bits to b-bits at each inner
    node." Known for b = Theta(1) (Paterson-Valiant, Dymond-Tompa). For b = sqrt(t):
    height h = O(sqrt(t)/log t), so Theorem 2.2 gives space O(d b + h log(d b)) =
    O(sqrt(t) + (sqrt(t)/log t) log t) = O(sqrt(t)); the paper: "If the hypothesis is also
    true for b = sqrt(t), then we could conclude TIME[t] in SPACE[sqrt(t)]". What proving
    it would give [by hand]: the removal of the sqrt(log t) factor, hence
    SPACE[s] not in TIME[s^2/polylog]-type statements with a smaller loss; it would NOT
    lower the exponent 1/2 and gives nothing toward P versus PSPACE by itself. What it
    needs: merging the block decomposition of Theorem 1.1 with the depth-saving
    recursive cut of Paterson-Valiant / Dymond-Tompa, which the author reports he has
    "been unable to" do (W 610-611).

## Limits
Proofs in W, C and B not read; H Section 5.2 not read; the follow-up search was shallow.
(The papers C and B were fetched after the first draft; see papers/SOURCES.md.) Sections marked [by hand] are my reading.

## 7. Step (b) done: Lean module (2026-12-20 15:31:20 UTC)
lean/CookMertzCore.lean (226 lines, sha256 2b238a58380a0951... after the review fixes), compiled from
pequalnp-proofs/lean with lake env lean under fate: exit 0, no sorry, no native_decide;
axiom prints in lean/CookMertzCore.out (propext, Classical.choice, Quot.sound only).
[Lean] theorems, namespace SP383:
- sum_pow_mul_eq_zero: Proposition 3.3 (sum over range m of omega^(j b) = 0 for 0 < b < m).
- sum_pow_mul, sum_pow_mul_finite: Corollary 3.4 (the value m, resp. -1 in a finite field
  with m = |K| - 1, at b = 0).
- sum_eval_pow, neg_sum_eval_pow_finite: the univariate form (a polynomial of degree below
  m sums to m times its constant term over the powers of omega).
- lemma_4_4: Lemma 4.4 for MvPolynomial (Fin n) K of total degree below |K| - 1.
- lemma_4_3: Lemma 4.3 (the product form, d < |K| - 1).
- sum_shift: the sum over j = 1..m equals the sum over j = 0..m-1 (added after review, so
  the index shift is now proved, not just asserted).
- CleanlyComputes, cleanlyComputes_inverse, clean_then_inverse, inverse_then_clean:
  Definitions 2.3-2.4 in a small model, PER FIXED INPUT and bookkeeping only: v is the
  value at one input and the condition determines the program as a map; no quantifier
  over inputs, no program text, no space bound. Both orders of program and inverse
  restore every register.
Differences from the paper's text: sums run over j = 0..m-1 instead of 1..m (bridged by
sum_shift); Proposition 3.3 is proved over any field (finiteness is not needed), via
geom_sum_mul; the register model is a function model, not the
paper's syntactic register programs, so space and uniformity are not represented.
Nothing here is new mathematics.

Lean module reviewed by another AI model (Opus): statements match the paper, hypotheses
satisfiable (instantiated at ZMod 7, omega = 3 by the reviewer); fixes applied 2026-12-20 15:33:31 UTC.
