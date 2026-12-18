# 363: Fable review as planner (2026-12-18 16:55Z)

Read by me in lean/Prop32.lean: Fm (formulas), size, depth, bot, and2, iff, recAx, Eqv, eval, litFm,
clauseFm, Step (all fifteen constructors), Valid, Refutation, Refutation.size, Refutation.depth, Sat, and
the statements of no_refutation_of_sat and prop32; in lean/ChainTseitin.lean the statements of chain and
chain_q3. Compared with the paper's Section 2.2 and the sentence on fresh variables in Section 3.3
(side-project349_workdir/papers/arxiv_2612.22450.txt).
Checked by me: the three sha256 files match the files; no sorry / native_decide / axiom / opaque
declarations by grep. Compilation: I did not compile and did not find logs under the file names I
looked for; I rely on the coordinator's independent recompile (exit 0, standard axioms).
NOT read: any proof; NOTES.md; stages S2-S6 beyond the coordinator's summary; the q = 2 chain file.
An adversarial reviewer is checking the proof system separately; this review does not replace it.

## The proof system against Section 2.2, rule by rule
Paper: "A formula is a tree with variable leaves, negations, disjunctions and modular tests MOD_{p,j}
... Disjunctions take sets of children and modular gates take multisets ... A singleton disjunction may
be identified with its child. We write bottom = OR(empty) and use the De Morgan definition of
conjunction."
- Fm: var, neg, disj of a list, mod j of a list. Eqv identifies disjunctions with the same set of
  children and MOD gates with the same multiset, as a congruence, plus OR{A} = A. It does not identify
  reassociations, as the paper requires ("Reassociation inside an arbitrary context is not a syntactic
  identification"). bot, and2, iff are the paper's.
- Every rule matches its scheme up to Eqv. Being generous with Eqv can only make the system stronger,
  i.e. the lower bound harder to prove, so this errs on the safe side.
- Rules present: initial clauses; excluded middle; the two weakenings; cut; merging and unmerging as two
  whole-line rules; MOD_{p,0}() and not MOD_{p,j}() for j != 0; the recurrence (2.1); the four clauses
  (2.2) with j - 1 in Z/p. That is the complete list of Section 2.2 as printed.
- "A refutation is a list of lines ending in bottom ... a line may be cited repeatedly": Valid lets each
  step use any earlier lines; the last line is Eqv to bot.
- Depth "counts disjunctions and modular tests on a root-to-leaf path ... Negations add no depth"; size
  "is the sum of the tree node counts of all written lines, including leaves": as defined.
A proof in the paper's system can be written as a Lean Refutation with the same node counts (lists
without repetition, singleton disjunctions replaced by their child), so the Lean theorem covers it.

## The fresh-variable reading: it is the paper's own
The paper says only "Fresh Boolean variables are allowed." The executor reads this as extra atoms with
no defining axioms. The paper's proof settles the reading: in Section 3.3 the polynomial of a variable
is defined "for an input variable and 0 for a fresh variable". A fresh variable is evaluated as the
constant 0 and no extension axiom is ever discharged, so the paper's theorem is about free extra atoms,
not extension variables with defining axioms. A system with extension axioms would be an extended Frege
system and is not what the proposition bounds. So the reading matches what Xiao's theorem is about; the
restriction is the paper's, not ours. It should be stated in any text: "fresh variables are free atoms
without defining axioms".

## What remains a reading
- The paper says it uses "the unbounded-disjunction calculus of Pang [11, Definition 8.1], following
  [2, 5]". We formalized the rules Xiao prints, without consulting Pang. If Pang's calculus has rules
  that Xiao does not list, they are not covered. Xiao's own proof (Lemma 3.5, Appendix A) can only have
  treated the rules he lists, so the proposition as he proves it is about this list; but "AC0[p]-Frege"
  in the title is then a claim about equivalence of calculi that nobody here has checked.
- Sanity: soundness (no_refutation_of_sat) and two explicit refutations (refX, refMod with MOD gates)
  exist, so the system is neither inconsistent nor empty. That does not show it is as strong as the
  usual AC0[p]-Frege systems; the adversarial review's simulation tests address that.

## Stages against the plan
All eight stages are reported compiled, none stalled, so prop32 has no named stage hypothesis. The
statement of prop32 is the paper's Proposition 3.2 with its constants: width at most 3, a LocalEval
through degree D with 0 < dim V <= 2 dim U over a field of characteristic p, any refutation of depth at
most d >= 1; conclusion D < 100 (p+1) ((p-1) ceil(4 log(4 size + 4)))^d with the natural logarithm.
It quantifies over all Refutation objects and all types of fresh variables.
chain: the spectral hypotheses of 361 on at least (1 - deltaS) q^m labelings with
deltaS + deltaF <= 1/2, G connected with n >= 2, p not dividing q, any charge, maximum degree Delta:
L < max(100 (p+1) a, a + max q Delta) with a = ((p-1) ceil(4 log(4 size + 4)))^d. chain_q3: for q = 3 and
maximum degree 3 the paper's form L < 100 (p+1) a.
The executor's findings (Lemma 3.4 needs only h + (p+1) a <= D; smaller degree budgets; width used only
for initial clauses) are improvements of the paper's bookkeeping; I did not check them.

## What the chain is and is not
It is: a Lean theorem that IF enough labelings of a connected graph satisfy the spectral hypotheses,
THEN every refutation of the Tseitin mod q formula in this proof system is large.
It is not: a lower bound. The spectral hypotheses are not shown for any graph; for a charge of total
zero the formula is satisfiable and the statement is empty; nothing below 20 vertices can satisfy the
hypotheses (362); and the proof system is our formalization of the rules printed in an unrefereed paper.

## Verdict
Confirmed as planner: the proof-system definitions I read match Section 2.2 rule by rule, the
fresh-variable reading is the one the paper's own proof uses, and prop32 and chain state what the plan
asked for. Open until the adversarial review reports: whether the system as defined is as strong as
intended.

## Adversarial second reader (Claude Opus 5.5, xhigh)

Verdict: the Lean Refutation is at least as strong as the system of Section 2.2; no place where it is weaker. Every printed rule and axiom has a matching constructor; Eqv as a congruence and "last line Eqv to bottom" are more generous. Any paper refutation becomes a Lean refutation of the same size and depth.

Strength tests (lean/Prop32StrengthTests.lean, compiled, standard axioms): res_sim simulates resolution with weakening line by line (size <= sum(1 + 2|C|), depth <= 1); ref8 refutes all 8 clauses on 3 variables; modus ponens, and/or introduction and elimination, double negation, and mod_congr derived on arbitrary formulas; prop32 applied to ref8 typechecks.

Issues (none critical): empty gates count as depth 1, as the text says; under a reading that counts them 0 the transferred bound would use d+1. Pang's Definition 8.1 was not consulted; a non-standard deep-inference rule there would not be covered.

## Coordinator check

Recompiled all files before and after watermarking: exit 0, standard axioms only, no sorry, native_decide, axiom or opaque.
