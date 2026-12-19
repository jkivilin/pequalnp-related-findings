# SP367 done: Proposition 3.2 with a small good subspace

Start 2026-12-19 09:53:10 UTC, end 2026-12-19 09:59:14 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
The claim of PLAN.md holds, with a constant one a better than planned.

## Result [Lean]
lean/Prop32Rho.lean: 3,801 lines; lines 1-3338 are side-project363_workdir/lean/Prop32.lean
verbatim (cmp identical, sha256 39fbc05e... in the marker line); the SP367 part is lines
3339-3801. Compiled with fate run --mem 10G --name sp367 -- nice lake env lean, exit 0,
logs/Prop32Rho.log: 50 axiom prints, all standard (one, free_range, is [propext, Quot.sound]). No sorry, no
native_decide, no axiom (grep on the new part). sha256 in lean/Prop32Rho.lean.sha256.

    theorem SP363.prop32_rho (p) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
        (hF : forall C in F, C.card <= 3) {D} (E : LocalEval K V F D) (hU0 : E.U != bot) (k)
        (hk : 1 <= k) (hU : finrank K V <= 2 ^ k * finrank K E.U) {Fr}
        (R : Refutation p F Fr) (d) (hd : 1 <= d) (hdepth : R.depth <= d) :
        D < (100 * (p + 1) + (k - 1)) * ((p - 1) * ceil(4 * Real.log (4 * R.size + 4))) ^ d

- prop32_rho_width: width <= w, D < max((100(p+1) + (k-1)) a, k a + w).
- prop32_again: 363's prop32, same statement, derived from prop32_rho at k = 1 (the test asked
  for; by simpa, since the new bound reads 100(p+1) + (1 - 1)).
- prop32_core_gen: 363's prop32_core with two changes: U != bot and the growth bound
  "dim M U <= 2 dim U" are hypotheses (in place of 0 < dim V and dim V <= 2 dim U), and
  finrank_Z_le_of_growth replaces finrank_Z_le. The rest of the body is 363's.
- prop32_rho_tight (added after the review): the tight budget,
  D < max((max(p+2, 12) + (k-1)) a, k a + w).
- prop32_rho_free (added after the review): for width <= 3 and
  k + max(p+1, 11) <= 100(p+1), the paper's bound D < 100(p+1) a holds unchanged under
  dim V <= 2^k dim U. free_range: every k <= 89(p+1) is in that range. (The reviewer's range
  k <= 99(p+1) is right for p >= 10; for small p the 12 a requirement gives k <= 100(p+1) - 11,
  e.g. k <= 289 at p = 2.)
- Supporting: totalDegree_fC_le, setDep_wspan, kill_wspan, itSpan, setDep_itSpan, kill_itSpan,
  exists_small_growth (pigeonhole), iterLE.
- padLE, prop32_pad: a padded instance. It has NO new content and does not show that the
  hypothesis class is strictly larger in any useful sense: the hypothesis of prop32_pad
  already implies that of prop32_rho for E itself (dim V <= dim V + dim V' <= 2^k dim U), so
  the padding adds nothing. Kept in the file as a compiled example of the definitions only.

## By hand (NOTES.md)
- Section 4: porting to the G_b chain needs edits in 362's count and a re-assembly of 364/365;
  not a few lines, and it would gain nothing in the exponent with present proofs (the gap
  bound is an upper bound on failure and is empty where a larger gap would help). I do not
  propose it as 368.
- Section 5: what a candidate formula must supply now. The only unsatisfiable family known to
  have a local evaluation is Tseitin mod q on G_b for q = 2, 3 (364/365); not linear systems
  mod q in general, for which none has been constructed. Any linear system mod q would stay
  under the 366 ceiling in any case (polynomial Frege proofs [mem]).

## Files
PLAN.md, PROGRESS.md, NOTES.md (PATHFINDING paragraph in section 6), DONE.md,
texts/note.txt (1,814 bytes, ASCII), lean/Prop32Rho.lean (+ .sha256), logs/Prop32Rho.log.
No web access, no repository, no third-party code.

## Limits
- I read 363's proof body only as far as needed to see where the half-dimension hypothesis is
  used; the kernel checks the rest.
- "Not in the paper" means not in the text of arXiv 2612.22450 v1 as we have it; the authors'
  formalization is closed to us. The new step is a dyadic pigeonhole on iterated growth; the minimum-growth choice (Petridis) is already in the paper.
- The by-hand statements of NOTES sections 4 and 5 are unreviewed; the heuristic exponent 1/4
  in 4(b) is a rough estimate and should not be quoted as a result.
- No formula with a genuinely small good fraction is known; the padded instance says nothing about that.

## After the review (2026-12-19)
Added prop32_rho_tight, prop32_rho_free, free_range and recompiled (exit 0); DONE.md corrected on
four points raised by the reviewer (prop32_pad has no content; two changes in prop32_core_gen;
"dyadic pigeonhole", not "Petridis/Plunnecke-type"; candidates). NOTES.md sections 2, 3 and 5 and
texts/note.txt carry the earlier wording for these points and are superseded by this file there.
