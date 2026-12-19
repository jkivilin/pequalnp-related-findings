# SP374 done: check of the vp-vnp claim in anthropics/formal-math

Start 2026-12-19 16:20:28 UTC, end 2026-12-19 16:23:03 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
Reading only: nothing built, no Lean server, nothing executed from any repository. No
statement-level mismatch or vacuity was found, so nothing was flagged.

## Answers (NOTES.md; quotes with line numbers)
Q1 Stated: HC_m over every field and PERM_m outside characteristic 2 need more than
   m^(c (log2 m)^(1/3)) gates for all m >= m0(p), also for approximating circuits; VP is a
   proper subset of VNP; VNP is not inside the closure of VP. Circuits: lists of polynomials,
   no division, variables and constants counted as gates.
Q2 The Lean statement file (98 lines, Mathlib only) matches the paper's Theorems 1.1, 1.4 and
   Corollary 1.2 and is not vacuous [by hand]: checked the list-as-function in Computes, the
   index conventions, IsCycleOn at small m, that VNP membership forces polynomial variables
   and degree, both halves of the strict inclusion, the border definition, universes.
   Remark: division-free circuits; the usual transfer to circuits with division is not part
   of the statement. Not checked: that the listing printed in the paper equals Statement.lean
   token for token. Static scan [computed]: 324 files, 72,932 lines, sorry only in
   Challenge.lean (5), no axiom, native_decide, unsafe, implemented_by, extern, opaque; one
   local tactic macro, 9 attribute lines, 16 maxHeartbeats options. Kernel acceptance NOT
   reproduced by us.
Q3 Proof: read in outline only (Sections 1-3). None of the appendices' proofs was followed;
   there is no short elementary core here that I could verify by hand, unlike the eth paper.
   Sanity: consistent with the 2^O(m) upper bound; characteristic 2 excluded for the
   permanent; the paper names the one step where the argument fails for the determinant.
Q4 (a) OpenAI, from the texts only: same two polynomials and fields, border versions;
   bounds exp(Omega((log n)^(5/4))) (23 Nov, superseded), exp(c (log N)^2/(log log N)^2)
   (24 Nov), and a grid state sum with n^(Omega((log n)^(1/12))) (24 Nov); Anthropic
   exp(c (log m)^(4/3)). Both sides use prices on tensors and a two-case argument with a
   diagonalization in one case. The Anthropic paper has no date in its text and does not cite
   the OpenAI VP != VNP manuscripts; those do not cite it. No priority or dependence stated.
   (b) NP not in P/poly ==> VP != VNP (Buergisser); VP != VNP =/=> any Boolean statement.
   Quoted from the paper, with its explanation of where the proof breaks for Boolean
   circuits. PATHFINDING paragraph at the end of NOTES.md.

## Files
PLAN.md, PROGRESS.md, NOTES.md, DONE.md, texts/note.txt (1,951 bytes, ASCII), tools/scan.out,
papers/*.txt (pdftotext of the two OpenAI PDFs; PDFs and SOURCE-openai.md are the
coordinator's). The Anthropic sources are in side-project373_workdir (src/vp-vnp,
paper_vpvnp.txt).

## Limits
- One AI reading of statements and outline. The proof itself is NOT checked by us in any
  sense; the only evidence beyond the authors' is a keyword scan.
- No build; kernel acceptance, the axiom print and the comparator run are the authors' claims.
- The comparison with OpenAI is at the level of abstracts, main theorems and outlines; the
  two border notions were not compared in detail.
- pdftotext only; the paper's italics are transliterated; some line numbers in an early
  draft of NOTES were wrong and were corrected against grep.

## After the 373 review (carried over)
Extended scan rerun (tools/scan2.out): no new hits. NOTES has an addendum: AI authorship and
"kernel check not reproduced by us" stated; the repository pins Lean v4.33.1 and Mathlib
0df444a360ea, which I did not read (the Mathlib names in the statement file were interpreted
from memory; the hub copy on this machine is a later revision and was not consulted for 374);
"checked" in Q2 names the points re-derived by hand; no script check of mathematics exists
in 374.
