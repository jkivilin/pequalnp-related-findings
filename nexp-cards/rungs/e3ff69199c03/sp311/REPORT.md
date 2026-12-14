# 311: can we formalise the preprint behind the classifier's superlinear reach? Scoping study

Written 2026-12-14. Reading only; nothing was run from any repository; I posted nothing.
Sources read: the two cited TeX files of the OpenAI preprint (copies fetched in project 221:
side-project221_workdir/cited-tex/), only statements and the section outline, not the proofs; the two thread
posts 20350932 and 20351593 (copies in projects 221 and 227); our literature report
(dl/litsearch-pvsnp-crypto/REPORT.md); Anthropic's formal-math README and Appendix E of its paper (local copies);
the first pages of Mazor-Pass, ECCC TR26-347 (local copy); OpenAI's lean/docs/378.md and its comparator file
(through the fetch agent today). Not read: quantitative-contraction.tex, any Lean proof, any proof in the papers.

## 1. What the classifier needs, as printed, and how the thread uses it

(a) Main theorem (main_full_version.tex, lines 73-85): "For each fixed $k\ge2$, there exists a deterministic
algorithm that, given a $k$-CNF $F$ on $n\ge20$ declared variables with $m$ clauses, computes $\#F$ ... in
$(n+m)^{O_k(1)}2^{O_k(n\log\log n/\sqrt{\log n})}$ bit operations and $(n+m)^{O_k(1)}$ bits of space. For each
fixed $D>0$, its running time on inputs with $m\le Dn$ is $(n+m)^{O_{k,D}(1)}2^{O_{k,D}(n/\sqrt{\log n})}$."
Use (post 20350932): "A gate-by-gate 3-CNF with pins and equivalences preserves the accepting count by unique
extension. Thus already $g=o(n\sqrt{\log n})$ binary gates have a deterministic $2^{o(n)}$ classifier". One
variable per wire: at most 2g+1 variables and 4g+1 clauses, so m <= D n holds and the exponent is
O(g/sqrt(log g)) = o(n).

(b) Boolean tensor contraction (quantitative-reduction.tex, lines 25-48): "Fix positive constants $C,A,b$.
Let $s\ge2$ ... a bipartite tensor network with at most $Cs$ edges and maximum degree at most
$\lceil s^{9/10}\rceil$ ... the entries belong to $(\mathbb Z/2^{P_0}\mathbb Z)[V]/(V^\ell)$,
$1\le P_0,\ell\le Cs$ ... Then the contraction can be computed deterministically in
$(s+\mathcal L)^{O(1)}2^{O(s/\sqrt{\log s})}$ bit operations and $(s+\mathcal L)^{O(1)}$ bits of space."
Use (post 20350932): for a trimmed circuit with r used inputs the excess e = g+1-r replaces g: "it suffices
that e = g+1-r = o(n sqrt(log n))", by contracting the tree parts exactly (dyadic entries), a cubic core with
at most 5e vertices and 6e wires, and digit truncation in the ring above with s = max(n, e).

Correction to our own wording: both routes reach o(n sqrt(log n)) (gates, respectively excess), not
o(n log n). "o(n log n)" appears in the first note of e3ff69199c03; the posts that derive the bound say
sqrt(log n). Project 221 checked the derivation from the two statements (ETH-COUNTING-NOTE.md) and found it
correct as read.

## 2. The preprint's proof: size and nature

- main_full_version.tex: 4,829 lines of TeX; 2 theorems, 18 lemmas, 3 propositions, 5 corollaries; sections:
  counting via "shared linear summaries", construction of low-degree replacement forms, counting common zeros
  of sparse polynomial equations, reduction of #k-SAT to that, appendices on sparsification, exact arithmetic
  and space, consequences. The tensor theorem is in the appendix files quantitative-reduction.tex (369 lines,
  statement read) and quantitative-contraction.tex (not read).
- Nature: an algorithm with a running-time claim in bit operations and a space claim. It is algebraic and
  combinatorial inside (polynomial identities, interpolation, counting), but the theorem itself is a statement
  about a machine's resources, so a formal version needs a cost model.
- Existing formalisations (I did not read their proofs):
  * OpenAI, lean/docs/378.md, as printed: "Lean proves that a deterministic machine exactly counts satisfying
    assignments of a canonically encoded k-CNF on n variables in time
    (L+1)^{O_k(1)} 2^{O_k(n(log log n)^2/sqrt(log n))}, where L is the encoding's bit length." This is the
    weaker exponent; the sharper bounds of the theorem quoted in 1(a) are described there as given by the
    manuscript, not by Lean. Model: its own multi-tape machine type (per the comparator file
    SubexponentialSAT.lean, read through the fetch agent). The tensor theorem 1(b) is not mentioned in the doc
    or in the comparator file.
  * Anthropic, formal-math/eth (a different proof of the same kind of result), paper Appendix E, as printed:
    "MainTheorem: there exist one such machine and one constant C ... such that for every k >= 1, every n >= 4
    and every k-CNF on variables x_0..x_{n-1}, each of which occurs, with m >= 2 clauses, the machine computes
    the number of satisfying assignments within 2^{C min{km/sqrt(log m), k^2 n log log n/sqrt(log n)}} steps";
    "time measured in steps of Mathlib's deterministic multi-stack Turing machine"; Lean 4.33.1; "All 1,050
    Lean modules of the development have been built together"; "at the time of writing no person is known to
    have checked it". The statement file MainResults.lean imports only Mathlib.
  * Mazor-Pass, ECCC TR26-347 (25 November 2026) exists: an "elementary and self-contained" human proof;
    "Theorem 1 (#3SAT, [Ope26, Cla26]). For every constant eps > 0, #3SAT with 3-bounded occurrences can be
    computed in time 2^{eps N} poly(N)", plus sparsification for general 3-SAT. It covers the qualitative
    statement 2^{o(n)} for #3SAT. As printed it gives 2^{eps N} for every eps, not the rate
    2^{O(n/sqrt(log n))}, and it is not the tensor theorem. Our classifier's direct route needs a rate: with
    "for every eps" alone one gets every linear size g <= c n, but no explicit superlinear bound. (This last
    remark is mine.)

## 3. Which form the classifier's use needs, and a Lean plan

Form. The game charges every step against 2^n on a literal universal interpreter, so its use is a statement
about machine time. An operation count in a cost model of our own would not connect to the game without a
simulation theorem. The Anthropic statement is in steps of Mathlib's multi-stack machine, the model the hub's
Defs are built on (PEqualNP.Defs.Base uses Mathlib's TM2ComputableInTime), and its km/sqrt(log m) bound is in
the number of clauses, which is exactly what the gate-by-gate CNF controls (m <= 4g+1, k = 3). So for the direct
route the needed premise already exists as a Lean theorem with a Mathlib-only statement; what does not exist
is the bridge from it to circuits.

Plan, in three pieces, with estimates (mine; my estimates were off by large factors today in both directions):
P1. Count identity (combinatorial, Mathlib + hub Defs, no machine): for a gate list on r inputs with g binary
    gates, an explicit 3-CNF on at most r+g variables with at most 4g+1 distinct clauses, every variable
    occurring, whose satisfying assignments are in bijection with the accepting inputs. 300 to 600 lines.
    This is the part of the direct route that is ours and has no formal version.
P2. Conditional classifier on the hub's machine model: hypothesis = the statement of MainResults.lean
    (copied verbatim as a hypothesis, as we did for EW-TOP), conclusion = one TM2 machine that, given the
    encoding of a circuit with g gates, outputs its accepting count within 2^{C' g/sqrt(log g)} steps. Needs
    a polynomial-time machine producing the CNF word in that file's encoding (our PT combinators) and
    comp_guard from project 307 to run the counting machine after it. 1,500 to 3,000 lines; the encoding
    (bit fields of width log 2n per literal) is the cost.
P3. The tensor theorem 1(b) and with it the excess route: no formalisation found anywhere; it is the
    algorithmic core of the preprint's quantitative appendix. Formalising it means formalising the algorithm:
    comparable to the existing developments (one of them 1,050 modules). Not a project for this quota.

## 4. Recommendation

- Formalising the preprint itself: NO within the remaining quota, and not sensible in any case for the main
  theorem: two independent Lean developments of that theorem already exist (one for a weaker exponent, one for
  the clause-count bound we need). The right action is to cite them precisely and to audit the Mathlib-only
  statement file against our use (n >= 4, m >= 2, every variable occurs, no repeated clause, k = 3): an
  hour's reading, no Lean.
- PARTIAL, go: P1. It is small, purely combinatorial, and turns "o(n sqrt(log n)) gates, conditional on an
  unreviewed preprint" into "conditional on a published Lean theorem plus an encoding step (P2)".
- P2: only if the hub wants the machine-level statement; it fits the quota only if the encoding goes as
  smoothly as project 307 did, which I would not promise.
- The excess route stays conditional on the unformalised tensor theorem. Mazor-Pass does not replace it.

Caveats: I did not verify any proof; "exists as a Lean theorem" means the repositories say so and print the
statement, and our own report notes that no person is known to have checked the faithfulness of the Anthropic
statement and that the OpenAI result is under examination by a working group with no verdict. The crossover
sizes quoted in our report (n above 10^32, or 10^10000 at m = 5n) mean the bound is asymptotic only; the
game's "infinitely many n" tolerates that.
