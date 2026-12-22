# SP437 PLAN (long project Y, milestone 1): n^3 / polylog wires for SYM of THR against E^NP,
# self-contained on sp429's pipeline

2026-12-22 19:45 UTC, Fable (AI model). Plan for an executor; I review; then an independent adversarial review.
EXECUTION WAITS for sp429's independent review (same pipeline). Nothing is claimed yet.
What this is not: not NP, not almost everywhere, not average case, not threshold top.

## Target
W(C) = number of wires of a depth-two circuit: a symmetric top gate over linear threshold gates
(input-to-bottom incidences plus top incidences). L = ceil(log2 n).
 T1w (algorithm). For some constant c: given k <= 3, h: {0,1}^k -> {0,1} and SYM-of-THR circuits C_1..C_k on n
     inputs with W(C_j) <= n^3 / L^c, estimate Pr_x[h(C_1(x), ..., C_k(x)) = 1] within o(1) deterministically
     in time 2^n / n^omega(1).
 T2w (lower bound). E^NP has no SYM-of-THR circuits with m^3 / log^(c+1) m wires for infinitely many m.
Sanity checks demanded before writing proofs: (a) parity has such circuits with O(n) wires
(identity bottom gates), as the transfer needs; (b) the bound must not exceed what is
consistent with known upper bounds: every function has depth-two threshold circuits of size
2^n, nothing near n^3 is known for E^NP; (c) at wire counts below n^2.5 the result must be
consistent with Kane-Williams's bound for a function in P.

## G1 (literature; stop and report if any item makes T2w known or false)
 1. Tamaki, ECCC TR16-100: the EXACT statement (gates or wires? which top gate? which
    hardness class?). ECCC may be down: try the author's page, arXiv, citing papers that quote
    it (Alman-Chan-Williams and Chen-Tal-Wang do). If unobtainable, record exactly what the
    quoting papers say and mark it unread.
 2. Chen-Tal-Wang, ECCC TR26-039 (unrefereed; text in side-project411_workdir/papers/user-supplied):
    what it claims for WIRES, if anything (its headline is n^(2.5 - eps) gates).
 3. Any refereed E^NP (or better) lower bound above n^2.5 wires at depth two; Kane-Williams 2016
    (n^2.5 wires, a function in P) and Kabanets-Kane-Lu are the known markers.
 4. Nag, ECCC TR26-167 (unrefereed): claims n^3 / polylog wires, almost everywhere, correlation
    form. T2w is weaker; say so in every statement of the result.

## The two elementary ingredients, RE-PROVED IN FULL here (nothing imported from Nag)
 E1 (touching selection). For a uniformly random set I of kappa variables, a bottom gate with
    support S_i meets I with probability at most kappa |S_i| / n; so the expected number of touched
    gates is at most kappa W / n, and a set I with at most that many is found by conditional
    expectations (exact conditional probability 1 - C(|U minus S|, r) / C(|U|, r)). Untouched gates
    are constant on every assignment of the other variables ("column").
 E2 (exact residualization). X_i(v, w) = [A_i(v) + B_i(w) >= theta_i], v the live variables. With
    mu_i = min over v of A_i(v), C_i(w) := [B_i(w) >= theta_i - mu_i] is 1 iff X_i(., w) is constant one,
    and Z_i := X_i xor C_i is 0 whenever X_i(., w) is constant. So on every column at most
    R := kappa W / n of the Z_i are non-zero, and the top count is F(w) + sum_i Z_i(v, w) with
    F(w) = sum_i C_i(w) one integer per column.
Both are one-paragraph proofs; the write-up gives them completely.

## The new lemma (sparse-input version of sp429's Lemma 4.2); to be PROVED, with a toy check
 Statement to aim for. For p prime, k >= 2 even, R >= 1 and an integer t there is a family
 (P_rho), rho in F_p^k, of multilinear F_2 polynomials in p variables with
   (i)  degree at most c1 (sqrt(k R) + k);
   (ii) for every x with |x| <= R: Pr_rho[P_rho(x) != [|x| >= t]] <= (1 + log_16 p) 2^(1-k);
   (iii) monomial lists computable in time poly(p) times the square of the number of monomials.
 Route: the same nested-prefix recursion, with the level thresholds set from R (not from the
 unknown weight): at level j the sample of n_j positions has expected weight at most R n_j / p,
 and the deviation of a k-wise independent sum of m Bernoulli(w) variables is at most
 c (sqrt(k m w) + k) except with probability 2^(-k). The recursion stops when R n_J / p <= k, where an
 exact polynomial on the weights 0 .. c k suffices. Degree recursion D_j <= 2 D_(j+1) + (window at
 level j), windows of size O(sqrt(k R n_j / p) + k): the square-root terms shrink by 4 per level
 and dominate; the additive k terms double per level over log_16(R/k) levels, giving k (R/k)^(1/4).
 What must be proved: the variance-sensitive tail bound (a k-th moment computation; the
 refereed reference is Schmidt-Siegel-Srinivasan 1995, to be quoted or re-proved); that
 fixing thresholds from R keeps the induction valid for EVERY x of weight at most R; the
 degree bound with explicit constants.
 Toy check (mandatory, tiny Python, no solver): for p in {17, 31, 61}, k in {2, 4}, small R, compare
 the recursion's output with [|x| >= t] on all x of weight <= R under the good event, as sp429's
 lem42check did; and tabulate the tail bound against exact k-wise independent samples for a
 small prime.
 Kill: the additive term comes out as k times more than (R/k)^(1/2) in a way that breaks the cap
 (then report the cap that does follow), or the induction needs the weight to be known.

## Assembly (what changes against sp429's Section 4.5)
 - Live set I from E1 with kappa = L^2 (in sp429 the live variables were just the first kappa).
 - Coordinates: both X_i(v, w) and C_i(w) are comparisons alpha(a) >= beta(b) after splitting w = (a, b), so
   both are bucketed by sp429's Lemma 4.5; Z_i = X_i + C_i over F_2 doubles the coordinates and
   multiplies the monomial count by at most 2^degree.
 - One polynomial per offset value f in {0, ..., S}: the symmetric function c -> s(f + c) of the
   residual count c <= R, as an XOR of thresholds [c >= t] (sp429 Lemma 4.1), each by the new
   lemma. One batch evaluation per offset; then, for every column w, compute F(w) directly and
   read the table of offset F(w). Cost factor S + 1 = poly(n).
 - Error: polynomial failures (union bound over at most R thresholds per offset), dirty
   bucketed pairs for X and for C, average over seeds.
 - Expected cap [by hand, to be verified]: degree d about sqrt(k R) with k = O(L), R = L^2 W / n;
   amplifier degree factor 2K with K = O(L^2); log of monomial and bucket counts O(L);
   requirement about L^2 * sqrt(L * L^2 W / n) * L <= n / const, i.e. W <= n^3 / L^9 up to the constant.
 - k <= 3 circuits and h: as in sp429 (the transfer feeds an OR of three literals over parity
   circuits and projections of one guessed circuit; a parity circuit has at most n wires).
## Transfer
sp429 Section 6 with the class "SYM-of-THR with at most W(m) wires": closed under fixing inputs
(wires do not increase), polynomial descriptions (weight bound as there), contains parity. The
syntactic test in the nondeterministic algorithm is the wire count of the guessed circuit.

## Deliverable, rules
PROOF.md as in sp429: every import quoted with its place; own steps [proved here]; the toy
checks' outputs; a list of what was not checked at source. No Lean. Measured time reported.
## Success, kill
Success: T1w and T2w with complete proofs, or T1w plus a named missing piece. Kill: G1 finds
T2w in the refereed literature; the sparse-input lemma fails; sp429's independent review fails.

## Addendum 2026-12-22 19:48 UTC: precondition met; points carried over from sp429's independent review
sp429's independent review found it sound given the imports [per coordinator]; its fixes (v3)
apply here too, so the executor works from sp429's PROOF.md v3 and keeps:
 - the normalisation of degenerate guesses in the nondeterministic algorithm (here: a guessed
   circuit with no top wires is the constant function; treat it explicitly);
 - a concrete time class for the hard unary language (NTIME[2^n / n^10], as in v3), instead of o(2^n);
 - L_1 defined to output 0 for indices beyond the proof length;
 - no symbol clashes: in this project k is the number of circuits fed to T1w (at most 3) and the
   independence parameter of the sample is written kk; s is the symmetric function, not an
   error parameter;
 - prior work stated explicitly: Kane-Williams (n^2.5 wires, a function in P), Tamaki and
   Alman-Chan-Williams Corollary 1.1 (about n^2 gates, E^NP), and the unrefereed stronger claims;
 - PRECHECK.md (parameters of the sparse-input lemma; kill condition not triggered) is input
   to the executor, who must still prove the lemma in full and run the toy check.
Go-ahead: the plan is ready for an executor.
