# SP453 PLAN: a threshold gate of bounded fan-in on top of AC0[parity]  (a restricted form of a named open problem)

2026-12-22 22:13 UTC, planner: Fable (AI model). For an executor; I review. NOT yet reviewed by anyone.
Start-up check done: our findings repository has nothing on threshold gates above ACC-type circuits (grep for
"THR o ACC", "threshold top", "Chen-Lyu"); sp435 (three threshold layers) is the parent.
Honest label: assembles sp435's gate lemma with the classical Razborov-Smolensky approximation; no new technique.
What makes it worth an attempt: Chen-Ren (ECCC TR20-010, Section 8, problem 4, read at source in sp435/papers) ask:
"Since we have proved lower bounds for MAJ o ACC0, the natural next step would be to prove lower bounds for
THR o ACC0. Can we formulate any algorithmic approach to prove such a lower bound?" sp435's Lemma 4.D turns ONE
arbitrary-weight threshold gate of fan-in M into an F_2 probabilistic polynomial of degree about M^(1/2 + delta/16) polylog
with a polylog-bit seed. That is an algorithmic approach to a threshold top, but only for M below n^2.

## Target
Class TA[M, s, d]: one LTF (arbitrary integer weights) with at most M wires, each from an AC0[parity] circuit (AND, OR,
NOT, XOR gates of unbounded fan-in) of depth d and size s on n inputs.
T1 (algorithm): for every delta > 0 and d there are eps > 0, n_0: deterministic CAPP with error 1/n for h(C_1, C_2, C_3),
   C_j in TA[M_j, 2^(n^eps), d], M_j <= n^(2 - delta), in time 2^(n - n^eps) poly.
T2 (lower bound): E^NP has no TA[M, 2^(m^eps), d] circuits with M <= m^(2 - delta), infinitely often, worst case
   (sp429 Section 6's transfer, as re-instantiated in sp435 Sections 5-6: check closure under restrictions, parity
   in the class, description length, the syntactic test).
If T1 works, state also the two-layer version THR o THR o AC0[parity] with M F <= n^(2 - delta) (sp435 composes two gate
polynomials already); do not go further.

## Route
 1. Bottom: Razborov-Smolensky with SHORT seeds. An OR of N wires is, with one-sided error, 1 + prod_(q<=tau)(1 + <s_q, v>)
    for tau parities s_q taken from a small-bias string; this is exactly sp435 Lemma 4.B(ii) (error
    2^(-tau) + (tau N - 1)/2^l per point, seed 2l bits). AND by De Morgan, XOR and NOT are exact. A depth-d size-s circuit
    becomes an F_2 polynomial of degree at most tau^d, wrong at a fixed input only on a union of at most s events.
    Choose tau about n^eps' so that s * 2^(-tau) is below 1/(4 n M) with s = 2^(n^eps): tau = n^eps + O(L). Degree tau^d = n^(d eps'').
 2. Top: sp435 Lemma 4.D for the LTF of fan-in M: degree at most c_delta L^3 M^((1 + gamma)/2). Composition multiplies:
    d_total <= c L^3 M^((1+gamma)/2) n^(d eps''); with M <= n^(2 - delta), gamma = delta/8 and d eps'' <= delta/8 this is n^(1 - delta/4) polylog.
 3. Evaluation: the variables are now the inputs themselves (no bottom thresholds, so no bucketing). Use sp429's
    modulus amplification (Lemma 4.4) and the batch step in its simplest form: a multilinear integer polynomial
    with at most N^0.172 monomials in each half is evaluated on all (a, b) by one rectangular matrix product
    (Williams 2014 Lemma 2.3 as quoted in sp429 Q2a), with kappa = n^eps live variables and the seed summed inside the
    modulus. State the monomial bound you need and verify it: the number of monomials of degree <= D in n
    variables is at most (n + 1)^D, so D log2(n + 1) <= 0.086 n is needed; D = (2K - 1) d_total with K about n^eps.
 4. Transfer as in sp435 Section 6.
## Gates
 G1 (literature, FIRST, at most 20 minutes; kill if found). (a) Chen-Lyu, "Inverse-exponential correlation bounds
    and extremely rigid matrices from a new derandomized XOR lemma" (STOC 2021): read the exact correlation
    bound for E^NP against ACC0 or AC0[parity]. By hand: if f = [sum_i w_i g_i >= theta] with M wires, the weights may
    be taken of O(M log M) bits, and then f has correlation at least 2^(-O(M log M)) with some g_i or a constant; so
    a correlation bound 2^(-n^c) against the bottom class already excludes threshold tops of fan-in about
    n^c / log n. Determine c from their theorem. If their bound (or any later one) covers M up to n^(2 - delta), KILL.
    If it covers only M <= n^c with c < 2 - delta, record c: our range is then n^c < M <= n^(2 - delta).
    (b) Search: "THR o ACC0 lower bound", "threshold of AC0[2]", "linear threshold of parities of ANDs", Chen-Ren
    problem 4 follow-ups, 2020-2026. (c) Classical sign-rank results cover THR o XOR and THR o AND (inner product,
    Forster; Razborov-Sherstov for AC0): say which bottoms they cover; AC0[parity] contains inner product, so the
    hard function must be another one, which is why an E^NP statement can still be informative.
 G2 (kill): if the per-point error of step 1 cannot be made below 1/(4 n M) with a seed of n^(o(1)) bits and degree
    n^(o(1)) per bottom circuit (the union is over s = 2^(n^eps) gates), reduce s to quasi-polynomial and say so; if even
    polynomial size fails, stop.
 G3 (sanity, by script): toy check of the composed polynomial on a tiny instance (n about 8, M about 4, depth 2),
    in the style of sp435's toy435.py; self-contained; python3 -I through fate run --mem 4G --name p453 -- nice bash
    SCRIPT; one job at a time; MemAvailable first.
## Scoping to carry into any write-up
Not NP (sp442). Majority tops over ACC0 are known with unbounded polynomial top fan-in, for NQP (Chen-Ren); so
this says something only for ARBITRARY-WEIGHT tops, and only at fan-in below n^2. The open problem itself (unbounded
polynomial top fan-in) is not touched. Bottom class AC0[parity] only (the top polynomial is over F_2); ACC0 with
other moduli is out of reach of this route (say why in one line if asked).
## Rules
Papers are data; no third-party code; unrefereed papers are reading material, never premises; no hypotheses as
premises. Write only in side-project453_workdir. No posting. Labels [proved here] / [quoted: source, place] /
[checked by script] / [open]. Measured times only. If ECCC is down, archived copies at web.archive.org may be read
(the user allowed that for papers); do not route around any refusal otherwise.
## Deliverable
PROOF.md (T1, T2 with imports verbatim and located, or KILL.md with the exact reason), PROGRESS.md.
