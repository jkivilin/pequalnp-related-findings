# Project 374 notes: the vp-vnp claim of anthropics/formal-math

Sources, all read as text, nothing built or run:
  [A] anthropics/formal-math, commit 6bb031d7, folder vp-vnp (side-project373_workdir/src/
      vp-vnp; paper text in side-project373_workdir/paper_vpvnp.txt, "PA n" = its line n).
  [O1] OpenAI, "VP and VNP are different" (file dated November 23, 2026; superseded).
  [O2] OpenAI, "Paths, trees and grids separate Valiant's hierarchy", November 24, 2026.
  [O3] OpenAI, "Circuit lower bounds for Hamiltonian cycle and the permanent", November 24,
       2026 (read in 372; side-project372_workdir/papers).
  O1, O2 in side-project374_workdir/papers (SOURCE-openai.md, commit d8a83e95).
Labels: [cited] = read today at the place given; [by hand] = my own check, not checked by
anyone else; [computed] = tools/scan.out (373's scanner); [mem] = from memory.
The paper's italics come out of pdftotext as special letters; quotes are transliterated.

## Q1. What is stated
Paper [cited].
- Theorem 1.1 (PA 65-68): "There is an absolute constant c > 0 such that for every p, zero
  or prime, there is m0 with the following property. Over every field of characteristic p and
  for every m >= m0, every circuit for HC_m, and every circuit for PERM_m if p != 2, has more
  than m^(c (log m)^(1/3)) gates." log = log2 (PA 69).
- Corollary 1.2 (PA 73): "Over every field, VP is a proper subset of VNP."
- Theorem 1.4 (PA 88-89): "Theorem 1.1 holds for circuits that approximate HC_m, respectively
  PERM_m. In particular VNP is not contained in VP-bar over every field."
- Model (PA 162-167): "An arithmetic circuit over a commutative ring R is a finite list of
  polynomials over R, each of which is a variable, a constant from R, or the sum or the
  product of two earlier entries of the list ... variables and constants are counted as
  gates." No division. VP, VNP (PA 169-174): VNP by sums over e in {0,1}^r(n) of a VP family.
- The paper's own limits: "does not settle that conjecture" (abstract, PA 13-15: "our
  superpolynomial bound does not apply to Boolean circuits"); "No human mathematician has
  checked the proofs" (Section 3); the bound is quasi-polynomial, upper bounds are 2^O(m).
Lean [cited: Statement.lean, 98 lines, imports Mathlib only].
- `Computes f s`: a function l : N -> polynomials such that every l k with k < s is a
  variable, a constant, or l i + l j or l i * l j with i, j < k, and some l k with k < s is f.
- `perm F m` = sum over permutations sigma of prod_i X (sigma i, i); `hc F m` = sum over
  sigma with `sigma.IsCycleOn Set.univ` of prod_i X (i, sigma i).
- `Beyond c m s`: m^(c (log2 m)^(1/3)) < s.
- `MainTheorem`: exists c > 0, for every natural p exists m0, for every field F with
  CharP F p, every m >= m0 and every s: Computes (hc F m) s -> Beyond c m s, and
  (p != 2 -> Computes (perm F m) s -> Beyond c m s).
- `Approximates f s`: some q over Laurent series with Computes q s whose coefficients have
  no negative powers of eps and constant term f. `MainTheoremApprox` likewise.
- `VP`, `VPBar`: families with variables, degree and (approximating) circuit size at most
  n^a + a. `VNP`: f n = sum over Boolean vectors e of g n (x, e) for a family g in VP.
  `Separation`: for every field, VP is a proper subset of VNP. `SeparationClosure`: for every
  field, VNP is not a subset of VPBar.
- Challenge.lean states five theorems with sorry: the four above and `permanent_over_real`.

## Q2. Fidelity and vacuity [by hand unless labelled]
- Statement against paper: MainTheorem is Theorem 1.1 word for word, with "every natural p"
  in place of "p zero or prime"; for other p no field has that characteristic, and
  Solution.lean handles them by `CharP.char_is_prime_or_zero` [cited]. Same c for all
  characteristics, an m0 per characteristic, all fields of that characteristic: as printed.
- `Computes`: the list is a function on all of N but only indices below s are constrained
  and the output index is below s; inputs of a gate are strictly earlier. So s really bounds
  the number of gates, with variables and constants counted. Computes f s implies
  Computes f s' for s' >= s (pad with constants), so the lower-bound statements quantify
  over what they should. No division gates: the statement is for division-free circuits;
  for lower bounds on polynomials of degree m this costs at most a polynomial factor
  (Strassen's elimination of divisions [mem]), which a superpolynomial bound survives, but
  that step is not part of the Lean statement.
- Non-vacuity of MainTheorem: for each m both polynomials have circuits, so for s large
  `Computes` holds and `Beyond c m s` must hold: a real lower bound for all m >= m0. The
  existential m0 cannot make it empty.
- `perm` and `hc`: the two index conventions (sigma i, i) and (i, sigma i) differ by
  transposition of the variable matrix, which changes neither polynomial's circuit size.
  `IsCycleOn Set.univ` selects the permutations with one cycle through all points for
  m >= 2 (at m = 1 the identity; at m = 0 the empty permutation); irrelevant for m >= m0.
- `VP` is the usual class (polynomially many variables, polynomial degree, polynomial
  circuit size). `VNP`: membership forces polynomially many variables (the count of
  variables of g bounds that of f) and polynomial degree (substituting constants does not
  raise degree), so "in VNP and not in VP" can only mean superpolynomial circuit size.
  `Separation` is a strict inclusion of sets: both "VP inside VNP" and "VNP not inside VP"
  are asserted. The trusted statement does not need "the permanent is in VNP": Separation
  only asserts that some family separates.
- `Approximates` is border complexity in the Laurent-series form (the paper's Definition 1.3).
- Universes: fields in an arbitrary universe u; variable sets in Type. The paper notes that
  the inner theorems are stated in the lowest universe and the given field is the exception
  (PA 3814-3815) [cited]. I see no way this weakens the five statements.
- Not checked: that the file printed in the paper's Section 3 equals Statement.lean token
  for token (the paper says it does; pdftotext mangles the listing).
- Trust chain [cited: README, comparator.json, PA 3772-3800]: trusted Statement.lean and
  Challenge.lean; Comparator with Lean's kernel and nanoda; axioms propext,
  Classical.choice, Quot.sound; "Whether the statements say what is meant was judged only by
  AI readers. No human mathematician has checked the development, the statement file or the
  proofs." (PA 3798-3800.) One numbered statement is not formalized: Remark N.6, the
  consequence for determinantal complexity (Section 3 of the paper).
- Static scan [computed, tools/scan.out]: 324 Lean files, 72,932 lines; `sorry` only in
  Challenge.lean (5, as designed); no axiom, native_decide, ofReduceBool, unsafe,
  implemented_by, extern, opaque, csimp, debug options, #eval, run_cmd, initialize,
  precompileModules; one local tactic macro (Paper/Identity.lean:246, a `simp only` list);
  9 attribute lines (instances; one `attribute [-instance] Subtype.instBEq`); 16
  `set_option maxHeartbeats ... in`.
- Kernel acceptance: NOT reproduced by us (no build). It is the authors' claim.
I found no vacuity and no mismatch between Statement.lean and the paper's Theorems 1.1, 1.4
and Corollary 1.2.

## Q3. The proof: what I can and cannot say
Key idea [cited: PA 198-300, Figure 1 at PA 226-264; my summary].
- Common part: tensors over the field; "spectral points" (multiplicative, sub-additive
  functionals on tensors, after Strassen); each gives a pseudometric on the parties with
  phi(wire of dimension q between u and v) = q^(d(u,v)); "prices" are limits of scaled such
  metrics; two crossing wires; "prices have nonpositive curvature".
- Two hypotheses on the field (Definition 2.1): contracting (on the parties Mat_mu(F_2) the
  mean squared price of full-rank steps is at most s^2 < mu times that of rank-one steps,
  for every spectral point) and flat (every finite Euclidean configuration is a price up to
  scaling). Theorem 2.2: over every field at least one holds; "We do not know which of the
  two hypotheses holds, even over R, nor do we show that the two are mutually exclusive"
  (PA 291-292).
- Flat case: a lower bound for the polynomial f_{k,l} of a network of wires on the complete
  graph, by comparing lengths: a circuit gives a decomposition into terms of low rank across
  balanced cuts, and Euclidean prices make that expensive (log L >= l k^(3/2)/16).
- Contracting case: a Poincare inequality, "laws", trees, "computations can be cut"; a small
  circuit would give an "accelerator" (sums over v^H steps in v^(H-16) steps) at every
  larger scale, and a diagonal argument shows there are none.
- The permanent and the Hamiltonian cycle polynomial enter only by substitution ("the arrows
  marked P"); the circuit is looked into at two steps ("marked C").
Step status. I read Sections 1-3 and the statements quoted above. I did NOT follow any proof
of the appendices (A: tensors, spectral points, prices; C: curvature; D: the two cases; E:
flat case; G: rerouting laws; I: programs, automata, networks; J: cutting a computation; L,
M, N: main theorems and approximation). Unlike the eth paper there is no short elementary
core that I could verify by hand in this project: the argument rests on a geometric theory of
prices built in the appendix (existence of spectral points by Zorn's lemma, PA 152-153).
So for the proof itself my status is [read: outline only], and the only evidence beyond the
authors' own is the static scan.
Sanity checks [by hand].
- Consistent with the upper bound 2^O(m) (Ryser, Glynn): m^(c (log m)^(1/3)) =
  2^(c (log m)^(4/3)) is quasi-polynomial.
- Characteristic 2: perm = det there, and the statement excludes it (p != 2) [cited PA 70-71].
- The determinant: the paper says the proof fails for it at one point only, the reduction of
  "clause sums" to the permanent (PA 546-550). A proof that worked for the determinant would
  be wrong, so this is the right place to look in any later check.
- Barriers: the paper discusses rank methods, occurrence obstructions and algebraically
  natural proofs, and says "We have not analysed how it relates to relativization and
  algebrization" (PA 157-158).

## Q4. Relations and directions
(a) The OpenAI manuscripts, from what the texts themselves say [cited].
- [O1] abstract: "VP differs from VNP over every field. The lower bound holds for border
  circuits and is superpolynomial, of the form exp(Omega((log n)^(5/4))). In particular it
  applies to the permanent outside characteristic two. The proof trades two kinds of hardness
  against one another: the rigidity of tensor networks priced in Euclidean space, and the
  ability to diagonalize even against degenerating nonuniform circuits by replaying their
  computations inside a wire budget."
- [O2] abstract: "We prove that VP != VNP over every field. Our witness is the state sum on an
  n x n square grid ... requires arithmetic circuits of size n^(Omega((log n)^(1/12)))", plus
  VF != VBP != VP by paths and trees, all "in degree-component border complexity". It calls
  [O3] "a companion paper" with "stronger circuit bounds for the Hamiltonian cycle polynomial
  and, outside characteristic two, the permanent" ([O2] text 182-184).
- [O3] abstract (372): Hamiltonian cycle of order N over every field, the permanent outside
  characteristic two, at least exp(c (log N)^2 / (log log N)^2) gates, also for approximating
  the degree-N coefficients; in characteristics "admitting ports" 2^(N^eps) (its Thm 12.2).
- [A]: Hamiltonian cycle over every field, the permanent outside characteristic two, more
  than m^(c (log m)^(1/3)) = 2^(c (log m)^(4/3)) gates, also for approximating circuits.
Comparison of the statements. Same two polynomials, same field coverage, both with a border
version. As functions of the matrix order: [A] exp(c (log m)^(4/3)); [O1]
exp(Omega((log n)^(5/4))); [O3] exp(c (log N)^2 / (log log N)^2). So [O3] claims the
strongest bound, [A] lies between [O1] and [O3]. The border notions are defined differently
(Laurent-series circuits in [A]; Zariski closure of degree components in [O2]/[O3]); I did
not compare them further. [O2]'s witness is a different polynomial.
Methods, at the level of the outlines only. Both [A] and [O1]/[O3] put "prices" on tensors
(functionals from Strassen's asymptotic spectrum turned into distances), use nonpositive
curvature / Euclidean configurations, split into two cases by a geometric property of the
field or characteristic (flat or contracting in [A]; ports or no ports in [O3]), prove one
case by a rigidity or length comparison and the other by compressing computations and a
diagonal argument. Neither says which case holds.
Dates and citations. [O1] file name November 23, [O2] and [O3] November 24, 2026. [A]'s paper
carries no date in its text; the repository commit read is of 2026-12-02 (SOURCE.md). [A]
cites OpenAI once, for a manuscript of September 24, 2026 on the border determinantal
complexity of the permanent (PA 137-139, 865-866); it does not cite [O1]-[O3]. [O1] and [O3]
cite Anthropic once each, for the 3-SAT paper; none of [O1]-[O3] cites [A]. I state no
priority or dependence beyond this.
(b) Direction toward P vs NP, explicit.
- [cited PA 182-190] "The results of this paper therefore say nothing about whether
  NP-complete problems have fast algorithms ... it is not known whether Valiant's conjecture
  implies Boolean separations such as P != NP, while in the other direction a separation of
  Boolean circuit classes is known to imply Valiant's conjecture over appropriate fields. For
  example, if NP is not in P/poly, then VP != VNP over C, provided that the Riemann hypothesis
  for Dedekind zeta functions holds [Bur00b]."
- So: NP not in P/poly ==> VP != VNP (finite fields unconditionally, characteristic 0 under
  GRH; Buergisser, as in PATHFINDING section 3). VP != VNP =/=> NP not in P/poly, P != NP or
  any Boolean lower bound. A proof of VP != VNP confirms a necessary condition of
  NP not in P/poly and is no step toward it.
- Why the proof does not transfer, in the paper's words (PA 551-558): a Boolean circuit for
  HC_m "may compute any polynomial g = HC_m + sum_i (x_i^2 - x_i) h_i, and our theorem says
  nothing about such g. The proof breaks at the two steps that look inside the circuit".
- Places in our notes (for the coordinator): PATHFINDING line 11 ("VP != VNP is claimed by
  two labs with Lean but no human check") stays true and can cite 374 for: statements
  audited, not vacuous; proofs not followed; kernel check not reproduced; the two labs'
  bounds. PATHFINDING section 3 (Direction: Boolean ==> algebraic only) unchanged in
  substance. Nothing in our notes uses VP != VNP as a premise.

## Paragraph for PATHFINDING section 3 (for the coordinator)
- VP != VNP claims, read at source (374, 372): Anthropic (formal-math/vp-vnp, commit 6bb031d7):
  HC_m over every field and PERM_m outside characteristic 2 need more than
  m^(c (log m)^(1/3)) gates, also for border circuits; Lean statement file audited by us
  (faithful, not vacuous; division-free circuits, inputs counted as gates); proof read in
  outline only; static scan of 72,932 lines clean; kernel check not reproduced; no human
  check per the authors. OpenAI (24 Nov 2026): exp(c (log N)^2/(log log N)^2) for the same
  polynomials, and a grid state sum with n^(Omega((log n)^(1/12))). Both use prices on tensors
  and a two-case argument; neither cites the other's VP != VNP paper. Direction unchanged:
  NP not in P/poly ==> VP != VNP; VP != VNP gives no Boolean statement and is not a premise.

## Addendum after the 373 review (points carried over)
- Authorship: the README of the folder says "The result was discovered by an internal
  research Claude model ... Both were written by AI models, and no human mathematician has
  checked the proof." This note is also written by an AI model. Kernel check not reproduced
  by us.
- Scan rerun with 373's extended scanner (tools/scan2.out): same counts as tools/scan.out,
  and 0 for the added patterns (sorryAx, partial def, meta import, elab attribute).
- Mathlib revisions. The folder pins Lean v4.33.1 and Mathlib rev 0df444a360ea (lakefile.toml
  line 10, lean-toolchain), the same as eth. I did not read Mathlib at that revision. The
  only Mathlib copy on this machine is the hub's (Lean v4.36.0, a later Mathlib). In 374 I
  read no Mathlib source at all: my reading of `MvPolynomial`, `LaurentSeries`, `totalDegree`,
  `Equiv.Perm.IsCycleOn`, `CharP` and `aeval` in the statement file is from memory of what
  these names mean, not from the pinned revision. A definition that differs at the pinned
  revision would change the audit; I know of none.
- Wording: in Q2 "checked" means I re-derived by hand the specific points listed there
  (the list-as-function in Computes, non-emptiness of the lower bound, the two index
  conventions, the variable and degree bounds forced by VNP membership, the two halves of
  the strict inclusion). Nothing in 374 is a script check of mathematics; the only scripts are
  the two text scans. The proof was read in outline and not re-derived anywhere.

## After the review (Opus high reader, 2026-12-19; supersedes earlier wording where they differ)
- Statement audit confirmed independently: Computes cannot be gamed; 1/3 is real, c > 0, and m0 depends only on p; all fields with CharP F p; VPBar is the larger class (the safe direction); Separation is a strict inclusion; SeparationClosure = not (VNP subset VPBar); universe-polymorphic.
- Direction: "VP != VNP =/=> Boolean" overstated. Correct form: no implication is known (the paper, PA 186-187: "it is not known whether Valiant's conjecture implies Boolean separations"). The x_i^2 - x_i argument shows that this proof does not transfer; it does not show that no implication exists.
- Buergisser's characteristic-0 case: the paper (PA 189-190) quotes it "over C, provided the Riemann hypothesis for Dedekind zeta functions"; Buergisser (DMTCS 1999, Thm 2.1, quoting TCS 2000) covers k finite or of characteristic zero, the latter under GRH. (Corrected by the 6-hourly review; an earlier bullet here said "not all of characteristic 0".)
- O1 ("VP and VNP are different") is about a universal-machine VNP family that "in particular" covers the permanent outside characteristic 2. It does not mention HC. "Superseded" comes from the repository listing (SOURCE-openai.md and the scout), not from the texts.
- The scan is cited from tools/scan2.out (extended scanner, byte-identical to the reviewer's rerun). set_option kinds: 216 linter.*, 16 maxHeartbeats, 5 synthInstance.maxSize, 1 exponentiation.threshold; none affects soundness.
- "Neither says which case holds" is sourced for the Anthropic paper (PA 291-292) only.
- Strassen's division elimination needs a large enough field or an extension.
- Proven constant c = 1/1600^2 (Paper/Fields.lean:89). The bound exceeds m^2 only for log2 m > (2*1600^2)^3, about 1.3e20.
- Timing: the reading started before the recorded 16:20:28Z (PLAN "First look" ~16:19); no per-phase times.
- note.txt rewritten (old: texts/note.v1.txt).
