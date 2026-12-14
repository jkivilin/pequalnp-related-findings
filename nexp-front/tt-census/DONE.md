# Side project 307: NEXP in PPoly implies EXP^NP with parallel queries in PPoly, on the hub's Defs

Written 2026-12-14 22:38 (local). Stages 1 and 2 are done and compiled; stage 3 (the literal "query generator +
NP oracle" form) is not done. I posted nothing.

## What is proved (Lean, standard axioms: propext, Classical.choice, Quot.sound)
New definitions, in one marked section of lean/SP307/Main.lean:
- `IsTable B N T`: T has length 2^N and `tableFun N T y = true` iff `List.ofFn y ∈ B`.
- `EXPttNP`: the languages L with B in NEXP, a polynomial p and a polynomial-time decidable pair set E such that
  for all x and all T with `IsTable B (p.eval x.length) T`: x ∈ L iff (x, T) ∈ E.
Theorems:
- `SP307.main : NEXP ⊆ PPoly → EXPttNP ⊆ PPoly`.
- `SP307.NEXP_sub_EXPttNP : NEXP ⊆ EXPttNP`.
- `SP307.lower_bound_iff : (∃ L ∈ NEXP, L ∉ PPoly) ↔ (∃ L ∈ EXPttNP, L ∉ PPoly)`.
- The same two with every definition written out (hub Defs and Mathlib only): `SP307.nexp_ppoly_imp`
  (stmt_imp.txt) and `SP307.nexp_iff_tt` (stmt_iff.txt).

## Files and measurements
- New Lean: Subst.lean 118, Main.lean 305, Equiv.lean 102, Final.lean 32 lines (557 in all). Census.lean is
  the unchanged census file of ec9782f7518a (5,773 lines).
- handin/nexp_tt_single.lean: 6,317 lines, 283,845 bytes; imports Mathlib, PEqualNP.Defs.Classes,
  PEqualNP.Defs.MetaComplexity; no #print, sorry or native_decide. One run, /usr/bin/time -v under fate:
  3.76 s, peak RSS 6,290,288 kB. handin/check_axioms.lean (same + two #print lines): 3.87 s, 6,297,120 kB.
  bundle.py asserts that the bundle contains both written-out statements verbatim.

## Route
Buhrman's census argument. `census_card` is applied to B padded by two symbols (so that the length is at
least 2; the padded verifier also checks the original witness bound with a binary counter). Every witness
accepted with the true census starts with the table of B. The new NEXP language consists of the coded pairs
`pr x c` accepted by "census verifier accepts (c, w), and E accepts (x, first 2^N bits of w)"; it is shown
polynomial-time with the PT combinators of the census file, so no machine was built. Circuits for it, with
the census c hardwired by `SP307.subst` (one selector gate per input of the old circuit), give circuits for L
of size (2n + 4 + p(n)) + P2(2n + 4 + p(n)).

## Honest limits
- The class is the truth-table form with the query generator folded into the oracle: the evaluator sees the
  answers to all questions of length p(|x|) to an NEXP language. That this equals "exponential-time generator
  with an NP oracle in verifier form" is by hand (see PLAN.md), not in Lean. Proving the literal form needs
  running an exponential-time machine inside a polynomial-time verifier (a padding lemma at machine level).
- Rounds: only one round of parallel queries is formalised, not polynomially many.
- My first estimate (3,000 to 5,000 lines, in the earlier version of this file) was wrong by a factor of
  about 7; it ignored the combinator layer of the census file.
