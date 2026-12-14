# Side project 307: NEXP in PPoly implies EXP^NP with parallel queries in PPoly, on the hub's Defs

Written 2026-12-14 22:48 (local). All three stages are done and compiled. I posted nothing.

## What is proved (Lean, standard axioms: propext, Classical.choice, Quot.sound)
New definitions (two marked sections: "NEW DEFINITIONS" in lean/SP307/Main.lean, "NEW DEFINITION" in Gen2.lean):
- `IsTable B N T`: T has length 2^N and `tableFun N T y = true` iff `List.ofFn y ∈ B`.
- `EXPttNP` (truth-table form): L with B in NEXP, a polynomial p and a polynomial-time decidable pair set E such
  that for all x and all T with `IsTable B (p.eval x.length) T`: x ∈ L iff (x, T) ∈ E.
- `EXPNPpar` (query-generator form): L with A in NP, a k, a generator `q : List Bool × List Bool → List Bool`
  computable within 2^(m^k)+k steps (m the length of the encoded pair), and a polynomial-time decidable
  evaluator D, such that for all x and all T of length 2^(|x|^k) whose entry at `tableIndex j` says whether
  `q (x, List.ofFn j) ∈ A`: x ∈ L iff (x, T) ∈ D.
Theorems:
- `SP307.main : NEXP ⊆ PPoly → EXPttNP ⊆ PPoly`
- `SP307.NEXP_sub_EXPttNP : NEXP ⊆ EXPttNP`
- `SP307.lower_bound_iff : (∃ L ∈ NEXP, L ∉ PPoly) ↔ (∃ L ∈ EXPttNP, L ∉ PPoly)`
- `SP307.EXPNPpar_sub_EXPttNP : EXPNPpar ⊆ EXPttNP`
- `SP307.main_gen : NEXP ⊆ PPoly → EXPNPpar ⊆ PPoly`
- With every definition written out (hub Defs and Mathlib names only): `SP307.nexp_ppoly_imp` (stmt_imp.txt),
  `SP307.nexp_iff_tt` (stmt_iff.txt), `SP307.nexp_ppoly_gen` (stmt_gen.txt).

## Files and measurements
- New Lean, 1,262 lines: Subst 118, Main 305, Equiv 102, Guard 73, Gen1 181, Gen2 134, Gen3 142, Gen4 168,
  Final 39. Census.lean is the census file of ec9782f7518a, unchanged (5,773 lines).
- handin/nexp_tt_single.lean: 6,958 lines, 313,148 bytes; imports Mathlib, PEqualNP.Defs.Classes,
  PEqualNP.Defs.MetaComplexity; no #print, sorry, native_decide; no watermark lines (bundle.py drops every line
  containing "wm__gh_" and asserts none is left). One run, /usr/bin/time -v under fate: 4.25 s, peak RSS
  6,348,708 kB. handin/check_axioms.lean (same + three #print lines): 4.40 s, 6,349,696 kB.
  bundle.py asserts that the bundle contains the three written-out statements verbatim. There is no
  `theorem X` yet; any of the three statements can be the card statement.

## Route
- Stage 1: Buhrman's census argument through `census_card`, applied to B padded by two symbols; the new NEXP
  language is the set of coded pairs `pr x c` accepted by "census verifier accepts (c, w) and E accepts
  (x, first 2^N bits of w)", polynomial-time by the PT combinators; the census is hardwired by `SP307.subst`.
- Stage 2: NEXP inside EXPttNP by table lookup with a decrementing counter.
- Stage 3: the questions form the NEXP language Bq = {j ++ x : |j| = |x|^k, q (x, j) ∈ A}. Its verifier takes a
  witness pr u (pr v pad): |u| = |x| in unary, pad at least as long as the generator's time bound, v the NP
  witness with its length checked against the polynomial. The generator runs inside the verifier by
  `comp_guard` (a polynomial-time guard followed by a time-bounded machine; the only machine-level lemma, 73
  lines, copied from the census file's composition proof). The evaluator extracts x's block of the table.

## Honest limits
- One round of parallel queries, not polynomially many.
- The equivalence of lower bounds is proved for EXPttNP only: NEXP ⊆ EXPNPpar is not proved (it needs an
  exponential-time padding machine as query generator).
- In EXPNPpar one k serves both as time exponent and as index length, and the generator's time is measured in
  the length of the encoded pair (x, j). This loses no generality on paper; it is not proved in Lean.
- Estimates: my first (3,000 to 5,000 lines) was wrong by a factor of about 4 for the whole; my stage 3
  estimate (900 lines, 2 to 3 hours) was 698 lines and took about ten minutes.
