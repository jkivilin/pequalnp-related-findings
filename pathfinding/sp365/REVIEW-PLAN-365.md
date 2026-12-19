# Review plan for project 365 (Fable, 2026-12-18 20:53), prepared before the executor reports

Purpose: if 365 proves HypHaar and HypGap, the result is claimed to be a formal verification of Xiao's
Theorem 1.1 for q in {2, 3}. A compiled Lean file proves its STATEMENT. So the review is about the
statement: every definition between the final theorem and plain mathematics, read against the paper.
The proofs are the kernel's business.

## A. Integrity (mechanical; coordinator recompiles)
1. Exit 0; every #print axioms line is [propext, Classical.choice, Quot.sound] or a subset.
2. No sorry, native_decide, axiom, opaque, unsafe, implemented_by, extern; no "set_option" that weakens
   checking (e.g. debug.skipKernelTC); no local instance or notation that redefines =, <, the measure,
   or Refutation.
3. The verbatim prefixes (360-364) are byte-identical to the archived files (diff), and the elaborated
   statements of HypHaar, HypGap, GapEv, topMod, gueLaw, SpecEv, gb_chain are unchanged.
4. No repository reference anywhere in the workdir; no new paper fetched.

## B. The final theorem's statement, term by term (this is my part)
Unfold every name in the statement of the final theorem down to Mathlib, and write the unfolded
statement in words. Check each against the paper:
1. The graph: Gb b against Section 2.1 (paths, cross edges, n = b^2, degree <= 3).
2. The formula: tseitin (Gb b) q (orientation) chg against Section 2.1 (edge clauses, vertex clauses,
   which charges). Which charges does the final theorem cover, and is unsatisfiability proved for them?
3. The proof system: Refutation, Step, Eqv, size, depth against Section 2.2 (done in 363's review and
   by 363's adversarial reader: re-read their open points: empty-gate depth, Pang not consulted, fresh
   variables as free atoms). The final statement must carry these as stated readings.
4. The bound: the exact inequality, the constants, natural logarithm, the range of b, q, p, d. Compare
   with Xiao's Theorem 1.1 as printed (his Section 1 and Section 6): which is stronger where; is ours
   an instance of his, weaker, or incomparable? Say precisely what "verification of Theorem 1.1" may
   and may not mean.
5. Quantifiers: for ALL refutations, all fresh-variable types, all charges in the stated class, all
   b >= b0. No hidden existential over the refutation, no restriction to a class of proofs.
6. Hypotheses left: list every hypothesis of the final theorem. Each must be a plain numeric condition
   or one of the named, quoted hypotheses. If any named hypothesis remains, the result is conditional
   and must be called that.

## C. Vacuity and trivial truth
1. Is the conclusion non-trivial for some b in the covered range? (363/364: S >= b^2 for every
   refutation; the bound must exceed what that gives.) Get the smallest b for which the statement says
   something, at depth 1 and 2, from the second readers' numbers, and state it.
2. Does the formula have refutations at all in this system (so that the theorem is not about an empty
   set)? Unsatisfiable + the system's completeness is not proved; say what is known (363 has explicit
   small refutations and a resolution simulation by the second reader).
3. Could the hypotheses be contradictory (numeric conditions jointly unsatisfiable for the stated
   family)? The final theorem should have NO such hypotheses if Part N succeeded; check.
4. Is the measure a probability measure and are the proved probability bounds explicit and < 1/2 in
   the covered range?

5. (added 2026-12-19 02:50, from the nightly review; checked by me the same night)
   Depth 1 is resolution [by hand, sketch]. Fm.depth counts a line's outer disjunction, so a line of
   depth <= 1 is a clause of literals (literals may carry several negations; fresh atoms allowed), a
   bare MOD gate of literals or its negation, or a negated clause. Every rule that introduces a
   non-empty MOD gate (recur, cl1-cl4, em, weak1) writes it under a disjunction, which is depth 2;
   the only bare gates available are MOD_{p,0}() and not MOD_{p,j}(), and a cut against them needs
   their (false, so underivable) negations. Negated clauses with two or more literals have no source
   either. What is left is resolution with weakening on F, of no larger size.
   G_b contains a subdivision of every graph H on b vertices of maximum degree 3 [by hand]: one
   cross edge (i,j)-(j,i) per pair of paths; on path i keep the segment between the outermost of
   its at most three used cross edges. Restriction [by hand, sketch]: give the unused edges values
   that satisfy all vertices outside the subdivision (possible, G_b is connected), then identify the
   variables along each subdivided edge; a resolution refutation of size S maps to one of size <= S
   for Tseitin mod q on H with the same total charge. For expanders H this is 2^Omega(b)
   [cited from memory: Urquhart 1987, Ben-Sasson-Wigderson 2001 for q = 2; for q = 3 in the one-hot
   encoding via the degree bound of Buss-Grigoriev-Impagliazzo-Pitassi 2001 and size-width; the
   q = 3 route was not looked up]. Our depth-1 bound is exp(b^(7/80)/const), far below. So depth 1
   carries no new information; hub text leads with depth >= 2.
   Smallest b where tseitin_Gb_lower excludes S = b^2 [computed, floating point, python3 -I]:
     d = 2: b ~ 10^240.8 (q = 3, p = 2), 10^249.5 (q = 2, p = 3), 10^258.8 (p = 5), 10^264.4 (p = 7)
     d = 3: 10^285.0 (p = 2), 10^297.4 (p = 3);   d = 4: 10^330.5 (p = 2), 10^346.6 (p = 3)
     (d = 1, for the record only: 10^198.2 (p = 2), 10^203.2 (p = 3).)
   At b0 = 10^160 the left side is L = 500 and the statement is implied by S >= b^2 at every depth.
6. (added, same source) HypGap is explicit [Lean]: SP365.hypGap holds for EVERY b >= 2, gap > 0,
   eta > 0 with failure bound gapDelta b gap eta (no "sufficiently large b", no RRV). The final
   theorem uses gap = b^(-63/80), eta = b^(-38/80). gapDelta_le proves gapDelta <= 3/(2y^21) + 4/y^2
   + 2/y^25 + 10/y for y = b^(1/80) >= 100, and budget_gen proves the whole failure sum <= 1/2 for
   all b >= 10^160; both are theorems with standard axioms in logs/Final.log, used directly in the
   proof of tseitin_Gb_lower. Not a numerical check. (The gap b^(-63/80) is smaller than both
   b^(-3/4) and Appendix B's b^(-0.77).)

## D. The new mathematics of 365 (statements only)
1. HypHaar as proved: the theorem proves the 364 proposition itself, not a variant.
2. The gap theorem: its explicit gap(b), failure bound and b0; that it implies HypGap b hb gap deltaG
   with those numbers; whether any claim of Appendix B became a named hypothesis.
3. Part N: the parameter family as functions of b; that GbNum and DelocNum are proved for it.

## E. What I will NOT be able to certify, to be said in the verdict
- That the proof system of Section 2.2 is the AC0[p]-Frege system of the literature (Pang's calculus
  was not consulted).
- That Xiao's paper intends exactly our readings (fresh variables, depth of empty gates).
- Anything about his own formalization, which we have not seen.
- Soundness of Lean and Mathlib themselves.

## F. Wording I would accept for a hub text, if everything above holds
"A Lean 4 / Mathlib proof, made without access to the paper's own formalization, of the statement:
[the unfolded final theorem]. It follows the proof of Xiao, arXiv 2612.22450 (unrefereed), Theorem 1.1
for q in {2, 3}, with these differences: [constants, range of b]. Readings: the proof system is the
list of rules printed in his Section 2.2; fresh variables are free atoms. The statement is non-trivial
from b = [number]. Written by AI models, reviewed by AI readers, not refereed."
(added 2026-12-19) The text leads with depth >= 2: "new information starts at depth 2, from
b ~ 10^241 (q = 3, p = 2) or 10^250 (q = 2, p = 3); at depth 1 the system is resolution, where the
classical bound is stronger". The gap is stated as b^(-63/80) with an explicit failure bound proved
for all b >= 10^160, not as b^(-3/4).
No stronger claim (for example "AC0[p]-Frege lower bound verified") without the caveats in E.

## G. Second readers (two, independent of each other and of me)
Reader 1, statement auditor: redo part B from the Lean file alone, without my notes, and produce the
unfolded statement in words; then we compare.
Reader 2, adversary: try to break it: find a trivial refutation family the theorem would contradict
(e.g. write a short refutation in the formal system for small b and compare with the bound's range),
look for a definitional trick (a measure that is zero, an event that is everything, a degenerate
orientation or charge, Fin 0 cases), and check the numeric family by independent floating-point
evaluation.
