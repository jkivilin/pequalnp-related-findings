# Project 374 plan (Fable, 2026-12-19 18:18 EET): check of the vp-vnp claim in anthropics/formal-math

Planner and executor: Fable. Review: one Opus reader after, run by the coordinator.
Permission: the user's direct yes in my session (2026-12-19) for anthropics/formal-math and
fermats-last-theorem, and earlier for openai/math. Reading only: no build, no Lean server,
nothing executed from any repository. Source: side-project373_workdir/src/vp-vnp at commit
6bb031d7 (coordinator's SOURCE.md; blob-verified). The paper's text is extracted to
side-project373_workdir/paper_vpvnp.txt (4030 lines).

## First look (read today as text)
- README: "For every field, circuits for the Hamiltonian cycle polynomial, and for the
  permanent outside characteristic 2, need more than m^(c (log m)^(1/3)) gates for all large
  m. The same holds for approximating circuits. So VP is a proper subset of VNP, and VNP is
  not contained in the closure of VP. This does not settle P vs NP." "Both were written by AI
  models, and no human mathematician has checked the proof."
- Statement.lean (98 lines, Mathlib only): `Computes f s` (a list of s polynomials, each a
  variable, a constant, or the sum or product of two earlier ones; no division; variables and
  constants count as gates), `perm`, `hc`, `Beyond c m s` (m^(c (log2 m)^(1/3)) < s),
  `MainTheorem`, `Approximates` (a circuit over Laurent series computing f + eps g),
  `MainTheoremApprox`, `Family`, `VP`, `VPBar`, `VNP` (Boolean sums of a VP family),
  `Separation` (VP is a proper subset of VNP over every field), `SeparationClosure`.
- Challenge.lean: five theorems with sorry (the four above and `permanent_over_real`);
  comparator.json names them, with the three standard axioms and nanoda. Solution.lean (55
  lines) derives them from Paper.thm_allfields, Paper.cor_allclasses, Paper.thm_approx,
  Paper.thm_main, with a conversion between the statement's `Family` and the proof's
  `Nc.Family`. 324 Lean files, 72,932 lines.
- Paper: Theorems 1.1, 1.4, Corollary 1.2; proof outline in Section 2 with "prices", "ranks
  as distances", "prices have nonpositive curvature", and Theorem 2.2 "the two cases" (flat or
  contracting; "We do not know which of the two hypotheses holds, even over R"). "The full
  proofs are in the associated Lean release and in the appendix."
- A point for the comparison below: the OpenAI manuscripts read in 372 ([E] "Euclidean
  geometry in the asymptotic spectrum of tensors", [C] "Circuit lower bounds for Hamiltonian
  cycle and the permanent", 24 Nov 2026) use the same words (prices on tensors, distances,
  Hadamard / CAT(0) spaces) and also a dichotomy ("ports"). The Anthropic paper cites OpenAI
  only for a determinantal-complexity manuscript, in what I have read so far.

## Questions
Q1. What exactly is stated, paper and Lean: the five statements unfolded in words; the
    circuit model (gates, constants, no division; compare with the usual VP definition);
    the bound's form and quantifiers (one c; an m0 per characteristic; all fields of that
    characteristic; non-prime p handled vacuously); border complexity as defined.
Q2. Fidelity and vacuity [by hand]:
    - `Computes`: can a short "circuit" exist for a trivial reason (the list is a function on
      all of N; only indices below s are constrained; the output index below s)?
    - `perm` against `hc`: the index conventions (X (sigma i, i) and X (i, sigma i)), the
      single-cycle condition `IsCycleOn Set.univ` at small m.
    - `VP`: bounds n^a + a on variables, degree and size; is the degree condition the usual
      one. `VNP`: sums over Boolean vectors of a VP family: is it Valiant's class
      (p-definability), and does membership force polynomially many variables and
      polynomial degree, so that "not in VP" can only mean large circuits. `Separation` as
      strict inclusion: both halves. `VPBar` and `SeparationClosure`.
    - Is `hc`/`perm` in the statement's VNP (the paper says so; the Lean route is
      cor_allclasses): where is that proved and does it enter the trusted statement at all.
    - Universes and type-class arguments (CharP, Field, the universe of F against Type for
      the variable sets).
    - The trust chain as in 373: trusted files, comparator, axioms, nanoda; what we can
      confirm without building: the terms of Solution.lean and a static scan of all 324
      files with the scanner of 373 (counts and locations). Kernel acceptance not reproduced.
Q3. The proof, as far as feasible: the key idea in a page from Section 2; a step table for
    the numbered statements of the main text and the appendices' top-level statements with a
    status each ([followed] / [checked by script] / [read] / [not read]); own scripts for any
    finite identity. I expect to follow the outer reductions (which polynomial the permanent
    and the Hamiltonian cycle polynomial "can express", how a circuit becomes a tensor
    statement, how the two cases combine into the bound) and NOT the core geometric theory.
    Sanity checks: consistency with known upper bounds (Ryser/Glynn 2^O(m)), with the
    determinant in characteristic 2, with known barriers the paper discusses (rank methods,
    occurrence obstructions), and what else would follow (border determinantal complexity).
Q4. Relations and directions.
    (a) To the OpenAI claims. In hand: [C] (bound exp(c (log N)^2 / (log log N)^2) for
        Hamiltonian cycle over every field and the permanent outside characteristic 2, also
        for border circuits) and [E]. To compare: statements (polynomials, fields, bound,
        border), dates, what each cites of the other, and the methods at the level of the
        outlines (prices, curvature, the dichotomy in each). Needed and not in hand:
        "Paths, trees and grids separate Valiant's hierarchy" and the superseded "VP and VNP
        are different" from openai/math at commit d8a83e95. Request to the coordinator:
        fetch those two PDFs with sha256 against the scout's list; I need their abstracts,
        main theorems and introductions only.
    (b) To P vs NP, direction explicit. Buergisser: VP = VNP over a finite field (or in
        characteristic 0 under GRH) would give NC/poly = PH/poly; so NP not in P/poly
        ==> VP != VNP over finite fields, and VP != VNP =/=> anything Boolean. A proof of
        VP != VNP confirms a necessary condition and gives no statement about NP, P/poly or
        Boolean circuits. Quote the paper's own sentences on this and PATHFINDING section 3;
        name every place in our notes that should mention 374.

## Deliverables
NOTES.md (Q1-Q4 with file-line quotes), tools/ (the scan output for vp-vnp; any identity
check), DONE.md with measured times, hub text <= 2000 bytes (wc -c), a paragraph for
PATHFINDING section 3. No Lean of ours.

## Expectation, written before the detailed reading
Statements faithful and non-vacuous, with possibly one or two definitional remarks (the
circuit model counts inputs as gates and has no division; VNP by Boolean sums). The proof's
core will be read, not verified: this is a 60-page argument with a geometric theory behind
it, and unlike the eth main text I do not expect to follow it line by line. The comparison
with the OpenAI manuscripts will show closely related methods and different bounds; who
depends on whom I will only state from what the texts cite. A mismatch between statement and
paper, or a vacuity, comes first and is flagged at once.

## Risks
- Scale: 72,932 lines of Lean, 4030 lines of paper text. Reading at the level of statements
  and outline; said plainly in the verdict.
- pdftotext renders the paper's mathematical italics as special Unicode letters; quotes will
  be transliterated to ASCII with the line number given.
- A text scan is not a build.

## Not in scope
Building anything; the other folders of formal-math; fermats-last-theorem; a judgement on
priority between the two labs beyond what the texts say; ETH, SETH or k-Clique as premises.
