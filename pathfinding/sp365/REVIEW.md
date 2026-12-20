# Review of project 365 (Fable, 2026-12-19 09:03-09:20 UTC), parts A-F of REVIEW-PLAN-365

Verdict: ACCEPT the Lean result as a proof of the statement written in B below. I read definitions
and statements, not proofs. The statement is weaker in reach than its headline suggests: it says
something new only at depth >= 2 and only from b about 10^241 (C1).

Labels: [Lean] = compiled statement read by me; [checked] = mechanical check run by me;
[by hand] = my own argument; [computed] = floating point, python3 -I; [cited] = from the paper text
in side-project349_workdir/papers/arxiv_2612.22450.txt; [mem] = from memory, not looked up.

## A. Integrity [checked]
- sha256 of lean/Final.lean, Gap.lean, Haar.lean match the .sha256 files
  (Final.lean e9976957b0f4...).
- First 701,937 bytes of Final.lean are byte-identical to 364's lean/GUEChain.lean (cmp).
  So Gb, lexOrient, tseitin, Refutation, HypGap, HypHaar, gb_chain_F2 are 364's, unchanged.
- logs/Final.log: 251 "depends on axioms" lines; 250 are [propext, Classical.choice, Quot.sound],
  one is [propext, Quot.sound]; no "error". I did not recompile; the coordinator did (exit 0).
- grep for sorry, native_decide, axiom, opaque, unsafe, implemented_by, extern, admit,
  skipKernelTC: only the word "axiom" inside three doc comments on the recurrence axiom.
- set_option: linter switches and one "maxRecDepth 10000 in" on tseitin_Gb_lower. None weakens
  checking.
- After the prefix: no notation, macro, attribute or local instance; four instances, all on new
  types (UG, haarU, gaussC). No SP365 definition shares a name with Gb, lexOrient, tseitin,
  Refutation, HypGap or HypHaar; the final statement uses SP363./SP362./SP362B. qualified names.
- No URL or repository reference in the workdir (grep).

## B. The final statement, unfolded [Lean], against the paper [cited]
SP365.tseitin_Gb_lower, in words. Let q be 2 or 3, b >= 10^160, p a prime not dividing q,
chg any function from Fin b x Fin b to Z/q, Fr any type, d >= 1. Let R be any refutation, of depth
at most d, of the CNF below. Then
    floor(b^(7/80) / (2*10^11)) < 100 (p+1) ((p-1) ceil(4 ln(4 size(R) + 4)))^d.
After hypGap and hypHaar are proved, the statement contains no measure, matrix or probability:
it is purely about a graph, a CNF and a proof system. The random-matrix definitions (gueLaw,
GapEv, HypGap, HypHaar) therefore cannot affect what is claimed; a mistake in them could only have
made the proof impossible.

1. Graph. Vertices Fin b x Fin b; (i,k)-(i,k+1) path edges; (i,j)-(j,i) for i != j. Matches
   Section 2.1 (indices from 0 instead of 1). The paper asks b >= 4.
2. Orientation. lexOrient: path edges forward; cross edge from (i,j) to (j,i) when i < j. Matches.
   Bv = coboundary of the indicator of v: +1 where v is the tail, -1 where it is the head. Matches
   "+1 at the tail, -1 at the head".
3. CNF. Variables (edge, a in Z/q). Clauses: OR_a x_{e,a}; not x_{e,a} or not x_{e,a'} for
   a != a'; for each vertex v and labeling y with sum_{e at v} B_{v,e} y_e != chg v, the clause
   OR_{e at v} not x_{e,y_e}. Matches items 1 and 2 of Section 2.1. (The Lean quantifies y over
   whole labelings; the clause depends only on y at v, so the clause set is the same.)
4. Charge. Paper: total sum one, unit charge at (1,1) "for definiteness"; its own formalization
   covers the unit charge only. Lean: every chg. For total sum 0 the CNF is satisfiable and has no
   refutation, so the statement is empty there (true, harmless). For non-zero sum
   tseitin_Gb_unsat proves unsatisfiability [Lean].
5. Proof system (definitions at Final.lean 6802-7025, re-read against Section 2.2 line by line).
   Formulas: var, neg, disj (list), mod j (list). Eqv: disjunctions as sets, mod gates as
   multisets, singleton disjunction = child, as a congruence; no reassociation. Rules: initial
   clause, A or not A, A / A or B, OR Gamma / OR (Gamma u Delta), cut, merge and unmerge on whole
   lines, MOD_{p,0}(), not MOD_{p,j}() for j != 0, the recurrence axiom (2.1) with the printed
   abbreviations for <-> and the De Morgan conjunction, the four clauses (2.2). Last line Eqv to
   the empty disjunction. Size = sum of tree node counts (negations and leaves counted).
   Depth = disj and mod nodes on a path, negations free, maximum over lines. All as printed.
   Where the Lean is more generous than the text (Eqv applied at any depth inside a formula;
   premises matched up to Eqv), it admits more refutations, which makes a lower bound stronger.
   I found no place where it admits fewer.
   Readings carried from 363: fresh variables are free atoms (Fr), never in initial clauses;
   an empty gate has depth 1; Pang's Definition 8.1 was not consulted.
6. Bound against the paper.
   - Paper's proof line (p. 9): floor(b^(1/100)) < same right side, "for all sufficiently large b".
     Ours has left side floor(b^(7/80)/(2*10^11)), which is >= floor(b^(1/100)) for
     b >= 10^146 [by hand: b^(31/400) >= 2*10^11]. So for every b >= 10^160 ours implies the
     paper's line, with an explicit b0 where the paper has none.
   - Theorem 1.1 as printed, (C_p log(S+2))^d >= b^(1/100): follows from that line by the paper's
     own absorption remark [by hand, not in Lean; C_p not computed].
   - Section 6 (the authors' own formal theorem, which we have not seen):
     b < (48(p-1)(floor(log2 S)+2))^(100d) for b >= 10^6000, unit charge. Different shape. For
     b >= 10^6000 ours is stronger unless p is astronomically large (roughly p > 10^450)
     [by hand, rough]; for 10^160 <= b < 10^6000 only ours applies.
   - Not in 365: the counting claims of Theorem 1.1 (N = 3qb(b-1)/2 variables, O(N) clauses,
     width <= 3) and existence of refutations.
7. Quantifiers and hypotheses. R, Fr, chg, d are universally quantified with no side condition
   beyond depth <= d. Hypotheses: 2 <= q <= 3, 10^160 <= b, p prime, p not dividing q, 1 <= d.
   No named hypothesis remains. The result is unconditional in Lean's sense.

## C. Vacuity and trivial truth
1. Where it says something [computed]. Against the baseline S >= b^2 (363/364 readers; not Lean),
   the smallest b at which the inequality excludes S = b^2:
     d = 2: 10^240.8 (q=3, p=2); 10^249.5 (q=2, p=3); 10^258.8 (p=5); 10^264.4 (p=7)
     d = 3: 10^285.0 (p=2); 10^297.4 (p=3).   d = 4: 10^330.5 (p=2); 10^346.6 (p=3)
     d = 1: 10^198.2 (p=2); 10^203.2 (p=3), for the record only (see 2).
   At b0 = 10^160 the left side is 500 and the statement follows from S >= b^2 at every depth.
2. Depth 1 is resolution [by hand, sketch]. A line of depth <= 1 is a clause of literals, a bare
   MOD gate of literals or its negation, or a negated clause. Every rule that yields a non-empty
   gate writes it under a disjunction (depth 2); the only bare gates are MOD_{p,0}() and
   not MOD_{p,j}(), and cutting against them needs their false negations. Negated clauses of two
   or more literals have no source. What remains is resolution with weakening. G_b contains a
   subdivision of every graph of maximum degree 3 on b vertices [by hand], and restriction
   (route the outside charges into the subdivision, identify variables along subdivided edges)
   keeps size [by hand, sketch]. So the classical 2^Omega(b) resolution bound for Tseitin on
   expanders applies [mem: Urquhart 1987, Ben-Sasson-Wigderson 2001 for q = 2; for q = 3 in this
   encoding I would go through Buss-Grigoriev-Impagliazzo-Pitassi plus size-width, not looked
   up]. Our depth-1 bound is far weaker. New information starts at depth 2.
3. Non-emptiness. Unsatisfiable for non-zero total charge [Lean]. Completeness of the system is
   not formalized; 363 has explicit small refutations in the same system. Known upper bounds are
   consistent with the statement: G_b has a refutation of size 2^O(b) in resolution [mem], and
   the bound asks only ln S > about b^(0.0875/d).
4. No hypothesis can be contradictory: the only ones are the numeric ranges in B7, which are
   jointly satisfiable (q = 3, p = 2, b = 10^160, d = 1).
5. Gap and budget [Lean]. hypGap holds for every b >= 2, gap > 0, eta > 0 with the explicit bound
   gapDelta; no "sufficiently large b" and no appeal to RRV. The final theorem uses
   gap = b^(-63/80), eta = b^(-38/80). gapDelta_le and budget_gen prove the failure sum <= 1/2 for
   all b >= 10^160 as theorems with standard axioms, used directly in the final proof.

## D. New mathematics, statements only [Lean]
- hypHaar (b) (hb : 2 <= b) : HypHaar b hb. hypGap as in C5. Both conclude 364's propositions
  themselves (the definitions sit in the byte-identical prefix).
- The parameter family y = b^(1/80) and delocNum_gen, gbNum_gen, budget_gen discharge every
  numeric hypothesis of gb_chain_F2; the last line of tseitin_Gb_lower is exactly
  gb_chain_F2 applied to them.
- Executor's note of a misprint in Appendix B (B11, p. 15: "<= 2b E lambda_1" should be
  (b/2) E lambda_1): plausible, since E lambda_1 is about 2 in this normalisation; I did not
  re-derive B11. The Lean proof does not depend on the printed line.

## E. What this review does not certify
- That the system of Section 2.2 is the AC0[p]-Frege system of the literature (Pang's calculus
  was not consulted). The statement is about the rules as printed.
- That the authors intend our readings (fresh variables as free atoms, depth of an empty gate).
- Anything about the authors' own formalization, which stays closed to us.
- The proofs inside the Lean file (the kernel's job), and Lean and Mathlib themselves.
- The baseline S >= b^2 and the q = 3 resolution citation in C2.

## F. Wording I accept for a hub text
"Scope: Lean 4 / Mathlib proof of a size-depth bound for Tseitin mod q on Xiao's graph G_b in the
proof system printed in Section 2.2 of arXiv 2612.22450 (unrefereed), q in {2,3}. [Lean] For
b >= 10^160, p prime not dividing q, every charge and every refutation of depth <= d and size S:
floor(b^(7/80)/(2*10^11)) < 100(p+1)((p-1)ceil(4 ln(4S+4)))^d. No hypothesis remains; the two
random-matrix statements left open in the previous step are proved, the eigenvalue gap at
b^(-63/80) with an explicit failure bound. [by hand] At depth 1 the system is resolution, where
the classical bound is stronger; new information starts at depth 2, from b about 10^241 (q=3,
p=2) or 10^250 (q=2, p=3) [computed]. For b >= 10^160 the inequality implies the paper's
floor(b^(1/100)) line. Readings: rules as printed; fresh variables are free atoms. Made without
access to the authors' formalization. Written by AI models, read by AI reviewers, not refereed."
Not acceptable without the caveats of E: "AC0[p]-Frege lower bound verified", "Theorem 1.1
verified" without the depth and size-of-b qualifications, or any statement about the authors'
Lean development.

## Erratum (nightly review 2026-12-20)
The remark that Xiao p. 15 (B11) misprints "2b E lambda_1" for (b/2) E lambda_1 is withdrawn. The PDF prints (b/2) E lambda_1 as a small stacked fraction; "2b" came from text extraction (pdftotext). Nothing else changes.
