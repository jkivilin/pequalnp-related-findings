# SP429 PLAN: a deterministic analysis algorithm and an E^NP lower bound for three-layer
# symmetric / threshold circuits with bounded top and middle fan-in, on refereed tools

2026-12-22 18:38 UTC, Fable (AI model). Plan for an executor (I plan and review; then an adversarial review).
Origin: sp427 (candidate; review verdict "plausibly new, modest value, not broken"). This plan
follows the reviewer's recommendation to use REFEREED tools only. Nothing is claimed yet.

## Target statements (to be proved or refuted; exact polylog exponents are part of the work)
Class C[M, F]: circuits on n inputs with a symmetric top gate of fan-in at most M, middle gates
that are symmetric functions of at most F bottom gates, and bottom gates that are arbitrary
linear threshold gates of the inputs (any fan-in, any weights). L = log2 n.
 T1 (algorithm). There is c such that whenever (sqrt(F) + L)(sqrt(M) + L) <= n / L^c, the acceptance
    probability of the XOR of two C[M, F]-circuits can be estimated deterministically within
    additive error o(1) in time 2^n / n^omega(1).
 T2 (lower bound). For such M(n), F(n), E^NP does not have C[M, F]-circuits (infinitely often,
    worst case).
 Sanity checks the statements must pass: (a) M = 1 is depth two (SYM of THR with F bottom gates),
    F up to n^2/polylog: this must agree with Tamaki / Alman-Chan-Williams Corollary 1.1, not exceed
    them; (b) C[M, F] must contain parity for T2's transfer (M = 1, F = n does); (c) the bound must
    not contradict any known upper bound for a function in E^NP (none is expected).

## Step 0: two gates before any proof is written (stop and report if either closes)
 G1. Literature: Kabanets-Lu 2018 (satisfiability and derandomization for small polynomial
     threshold circuits) and anything else the executor can find: is T2, or a stronger
     deterministic three-layer result, already there? The sp427 review found none but could
     not open Kabanets-Lu.
 G2. The transfer: read Bathie-Williams 2024, Theorem 3.7 and Section 3.3, at source, and
     Chen-Tal-Wang's Lemma 3.8 (side-project411_workdir/papers/user-supplied/TR26-039.txt, lines
     526-537, quoted below). Lemma 3.8 is STATED for size-bounded THR-of-THR and SYM-of-THR only: "If the
     CAPP with error o(1) for O(n^alpha)-size XOR_2 o THR o THR circuit can be solved in 2^n / n^omega(1) time,
     then E^NP does not have n^alpha-size THR o THR circuits", with a proof sketch saying the underlying
     theorem needs "(i) n^alpha-size THR o THR can compute parity ... and (ii) a CAPP algorithm". Decide
     exactly which properties of the class the underlying theorem uses and whether a class
     given by a fan-in profile (M(n), F(n)) has them (closure under restrictions and
     projections, behaviour when the input length changes inside the proof, evaluation in
     polynomial time, parity). If it does not transfer, T2 is NOT claimed and the deliverable
     is T1 plus the precise missing property.

## Step 1: the algorithm T1, from refereed statements only
Outline (each line needs a quoted source statement with its location):
 - Keep K = C L^2 live variables; enumerate the 2^(n-K) settings of the others implicitly by a
   batch evaluation (Williams 2014, sums of products of threshold gates on all inputs).
 - Middle gates: probabilistic polynomials over F_2 (or Z) for symmetric functions of F inputs
   with error 1/(M omega(1)) each, of degree O(sqrt(F log(M)) ) up to logs, with a SMALL sample space
   (Alman-Chan-Williams Theorem 1.1: degree O(sqrt(n log s)), O(log n log(n s)) random bits), so
   that all seeds can be enumerated: n^O(log n) seeds against a saving of 2^K = n^(C log n).
 - Top gate: the same for a symmetric function of M inputs; compose; the XOR of two circuits
   adds two polynomials. Degree d about (sqrt(F) + L)(sqrt(M) + L) polylog.
 - Evaluation of a degree-d F_2-polynomial in threshold gates on all columns: the pipeline of
   Alman-Chan-Williams's deterministic Theorem 1.8 / Williams 2014 (depth reduction of
   MOD_2 o AND o THR to a symmetric gate of ANDs of thresholds, then the rectangular product).
   The executor states exactly which published theorem gives "exact column counts for
   polynomials with at most 2^(delta n) monomials in threshold gates" and with which delta.
 - Error accounting: per-seed failure, union bound over the M middle gates, average over
   seeds; conclude additive error o(1).
 - Optional refinement (sp427 Section 2): the top list only needs the middle gates with a
   touched child; state it only if it comes for free.
What must NOT be used in the main line: Nag's ECCC TR26-167 (unrefereed). It may appear in a
clearly separated remark about an almost-everywhere / correlation version.

## Step 2: T2 from T1 and the transfer, if gate G2 passed

## Deliverable and rules
side-project429_workdir/PROOF.md: statements; every imported result quoted verbatim with
paper, theorem number and place, labelled [cited]; own steps [proved here]; a list of what was
not checked at source. No Lean. Check the M = 1 and F = 1 cases against the literature before
writing the general proof. Report measured time. Texts already downloaded by the sp427
reviewer are under /var/tmp/claude-1000/s/013314777500/scratchpad/rev427/dl_*/ (Alman-Chan-
Williams, Chen-Tal-Wang, Chen-Williams 2019, Kabanets-Lu, Kane-Williams, Tell); anything else is
fetched as a paper (text only), never code.

## Success, kill
Success: T1 with a complete proof and T2 either proved or reduced to one named missing
property. Kill: G1 finds the result in the literature (then report the reference and stop),
or the evaluation step needs a statement that no refereed source provides.
