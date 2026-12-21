# SP397: ranked plan of routes toward lower bounds that reach NP

2026-12-21 21:52:43 UTC, Fable (AI model). A PLAN, not a result; nothing below was executed. Revised 2026-12-21 21:58:29 UTC after an Opus
review (first version: PLAN-v1.md); items marked [per review] are the reviewer's and were not
re-read by me.

ORDER OF WORK after the review (section numbers below are the first version's):
  first route 4 (the only step that gives new data in hours) = side project 398;
  then route 1 in its narrowed form (half a day of reading);
  then route 2 with the corrected check; then route 3.
  Route 5 is a recorded negative; route 6 is moved to Not ranked.
Read for this plan (our own files): pathfinding/PATHFINDING.md and README.md;
sp379 CLOSING.md, STAGE4.md and data/thresholds.yaml (16 frontiers); sp389 data/profile.json
(overlay rows); sp391 NOTES.md rows 11-18; sp392, sp394, sp396 notes; the locality paper T
(side-project346_workdir/papers/tr19-168/t.txt) at lines 505-524, 1856-1884, 2736-2747;
McKay-Murray-Williams (side-project389_workdir/papers/mmw19.txt) lines 26-46, 132-146,
186-232. Labels: [cited] = read at the lines given; [repo] = stated in our earlier
notes, not re-read now; [by hand] = my reasoning, unchecked; [mem] = from memory, to be
read before any use; UNREAD = paper not on file or not opened.
ETH/SETH and VP != VNP are not used. Implications are one-way unless "iff" is written.

## What the last three projects fix
For gap-MCSP at s = n^c against AC0-XOR: reads/paths stop at formulas (392, 394);
wires are the wrong measure and a low window of scales forces nothing (394, 396);
restrictions leave wide XOR gates (394, T Remark 53). Common cause [by hand]: at a small
size parameter the problem carries polylog(N) bits of structure, so any argument that
counts input reads, wires or cuts sees almost nothing; and the frontier's own oracle
upper bound says the needed argument must charge a small-fan-in oracle gate heavily.
So I rank routes by whether their known technique is NOT of that counting kind.

## Ranking (by expected information from the first step)

### 1. Uniform, online compression: streaming lower bounds for search-MCSP
(a) Target [cited, MMW 39-41 and Theorem 1.3 at 201-208]: "If there is some
    time-constructible s(n) >= n and an A in PH such that search-MCSP^A[s(n)] is not
    solvable by a poly(s(n))-space streaming algorithm with poly(s(n)) update time, then
    P != NP." One-way. It is the only frontier in our table whose conclusion is P != NP
    itself. [per review] Read with care: Thm 1.3 is not in our thresholds.yaml; the MMW
    row there is the circuit version and concludes NP not in P/poly; Oliveira-Santhanam
    (MMW 220-225) conclude NP not in BPP; and the abstract says "1-pass" (MMW 38-40)
    while Thm 1.3 does not (205-207). Since NP in P/poly gives PH in P/poly, a
    non-uniform version concludes NP not in P/poly; UNIFORMITY is this route's only new
    lever. Relative: Atserias-Mueller Thm 27, P-uniform circuits of size n^(1+eps+delta)
    for n^(-eps)-MCSP[sigma] => P != NP^(parity P) [repo, sp370].
(b) Barriers. Locality: the upper bound is a streaming algorithm with a Sigma_3 SAT
    oracle and short queries (MMW Thm 1.2, 190-197), so any argument that survives
    short oracle calls fails. [cited, MMW 211-214] "there is no information-theoretic
    barrier to such a streaming algorithm, only a computational one"; so communication, branching-program and read-counting arguments give
    nothing at all; the hypothesis is purely about the TIME of the update. That leaves
    uniform diagonalization, which sp391 rows 13 and 15 record as not localizing
    (Oliveira 2019; Santhanam-Williams, "does not seem to localize"). Relativization: an
    oracle with P = NP makes the hypothesis false, so the proof must not relativize
    in that sense; time-space arguments for SAT are the known kind [mem].
(c) First step, narrowed [per review]: of the time-space list at MMW 135-137, BJS01,
    Ajt02, BSSV03, Ajt05 are branching-program bounds (dead by (b)), BW15 is a barrier
    result, and FLvMV05, Wil08 are uniform SAT/RAM bounds. So the one question is: is
    search-MCSP^A (A in PH) hard for NP, or for some uniform class with a known
    time-space bound, under N^(1+o(1))-time, N^(o(1))-space streaming reductions?
    Read: Murray-Williams TR14-164 (local reductions), Hirahara-Watanabe 2016, Ilango
    2020/2023, Hirahara 2022 (partial MCSP), Carmosino-Dang-Jackman STACS 2026
    (NP-hardness of total MCSP still open) (all UNREAD by me).
    Success: a candidate reduction with every step named. Kill: the known hardness
    results for MCSP variants all need reductions outside that resource bound, or a
    Murray-Williams-type theorem shows such a reduction implies a separation as hard
    as the target.
(d) Literature: MMW (STOC 2019) read at the lines above only; its proofs UNREAD.
    sp346 D1 quotes Thm 1.3 but did not analyse it. Santhanam-Williams and Oliveira
    2019 UNREAD (known to us through T and Atserias-Mueller).
Why first: strongest conclusion, a cheap decisive step, and it is the one place where
the locality lesson of 392-396 says in advance which techniques are dead.

### 2. Threshold-circuit wires: the one frontier whose proven technique does not localize
(a) Target [cited, T 2736-2743, restating Allender-Koucky and Chen-Tell]: for
    Pi in {BFE, W_S5, W5-STCONN}: "Suppose that for each c > 1 there exist infinitely
    many d such that TC0 circuits of depth d require more than n^(1+c^(-d)) wires to
    solve Pi. Then NC1 is not in TC0." One-way. It gives NP not in TC0, a restricted
    class (type (c) of PATHFINDING Section 0); it does NOT give NP not in NC1 or P/poly.
    Second bullet there: the same shape for MAJ and ACC0 wires gives TC0 not in ACC0.
(b) Barriers. Locality: the known bound, Impagliazzo-Paturi-Saks n^(1+c^(-d)) wires for
    parity in TC0_d for ONE constant c, provably does not extend to small-fan-in
    oracles (T 512-521; sp391 row 11). So here the technique is on the right side of
    the barrier and only the constant c separates proven from needed; T 521-522: these
    theorems "do not achieve a magnification frontier". Natural proofs: a TC0 bound for
    an NC1-complete problem is subject to it if TC0 has pseudorandom functions [mem];
    wire bounds this close to linear are not obviously excluded; to be checked.
(c) First step (a day): fetch and read Chen-Tell (STOC 2019) and
    Impagliazzo-Paturi-Saks (both UNREAD, not on file; arXiv/ECCC first, else ask the
    user) and write both exponents exactly: the c proven, for which functions, and
    whether "each c > 1" can be weakened. Then two checks in the style of sp396:
    (i) [per review] parity cannot be the vehicle: the IPS97 bound has base 1 + sqrt 2
    (about 2.41) and Paturi-Saks give parity TC0 circuits with exponent base
    (1 + sqrt 5)/2 (about 1.618), so parity fails the hypothesis for c < 1.618. The
    check becomes: which step could use the NON-SOLVABILITY of S5 in W_S5 (Barrington)?
    (ii) which step of the IPS argument fixes c, and does it use anything beyond "many
    inputs survive a restriction".
    Success: a named step whose improvement would move c, with the best c an oracle-free
    argument could reach. Kill: the method applies equally to word problems of solvable groups
    (which are in ACC0, hence cannot carry the hypothesis for all c), or an upper bound
    showing its class cannot beat a fixed c on any function.
(d) Literature: T's statements read; AK10, CT19, IPS97 UNREAD. Our own sp394/396 hold
    Pudlak's and KPT's wire arguments for AC0/ACC0 (n lambda_d(n), far below
    n^(1+c^(-d))), which bears on the second bullet only.
Why second: it is the only frontier we have recorded where a proven, explicit,
non-uniform bound does not localize, and we have just built the tools to read wire
arguments.

### 3. Negation-limited circuits: thin interpolation at width D = 2
(a) Target [repo, PATHFINDING 5e, Kardes arXiv 2612.00464 Cor. 6.4 and Thm 1.3]: NP is
    not in P/poly IFF some single-output NP family has size with Fisch(n) - 1 NOT gates
    that is FINITE AT EVERY INPUT LENGTH and superpolynomial; one-way threshold versions at growing distance (sp369). An
    equivalence with the full target, in a model where real lower bounds exist.
(b) Barriers. No magnification, so no locality barrier in the oracle sense; the limit
    recorded is our own Prop. B (sp348): subcube-fibre arguments prove at most
    (D+1) 2^(D+1). Natural proofs: the known negation-limited bounds come from monotone
    methods, which are not blocked by it [mem]; whether that survives near Fisch(n) is
    exactly the open point.
(c) First step (hours to a day): sp371 found, at n <= 7, that gluing two adjacent
    slices costs at most 1 gate beyond the slices when thresholds of x minus up to two
    variables are free. Prove or refute that as a theorem for all n at D = 2:
    band(f, a, 2) <= slice costs + O(1) with those free inputs.
    Success: a proof (then thin interpolation at D = 2 is cheap and the route needs
    D growing, with the threshold of sp369), or an explicit family with growing excess
    (then there is a first separating example to push). Kill for the route: the same
    construction extends to every constant D with cost independent of n.
(d) Literature: Kardes read in sp348/369 [repo]; Rossman 2015 and Berkowitz in [repo].
    [per review, mem, to be checked]: Blais-Canonne-Oliveira-Servedio-Tan 2015 and
    Guo-Malkin-Oliveira-Rosen 2015 (pseudorandom functions need about (1/2) log n
    negations, which is where natural proofs would start to bite); explicit bounds stop
    near log log n NOT gates (Amano-Maruoka). All UNREAD.

### 4. Proof complexity: does the local-evaluation method reach a formula other than Tseitin
(a) Target [repo, PATHFINDING Section 4]: NP != coNP iff no proof system is
    polynomially bounded; the step in reach is a bounded-depth Frege bound with MOD_p
    gates for a CNF that is hard for Frege-like systems. Filmus-Pitassi-Santhanam: a
    depth-d bound exp(n^(omega(1/d))) for a CNF gives superpolynomial Frege bounds
    (one-way) [repo, sp366].
(b) Barriers: none of the four apply directly to proof size [mem]; the recorded limit
    is specific: Tseitin has short bounded-depth proofs (sp366), and the shift
    construction gives no local evaluation for random 3-CNF (sp368, computed).
(c) First step (hours), preceded by a cheap search for the status of PHP in
    AC0[p]-Frege [per review]: repeat the sp368 test for the pigeonhole principle (bit-PHP and
    functional PHP) and for clique-colouring at small sizes: is the W-subsystem
    inconsistent (no shift-type local evaluation) or not? Own code, exact linear
    algebra over F_2 and F_3.
    Success: a formula family where the obstruction is absent at all sizes tried, with
    dim U > 0 computed. Kill: the obstruction appears for every family (then local
    evaluation as built is a Tseitin-only method and the line stays parked).
(d) Literature: Xiao arXiv 2612.22450 (unrefereed; read in sp349), our Lean chain
    sp360-367. PHP in AC0[p]-Frege: status not searched for this plan.

### 5. Fixed-polynomial formula bounds for NP through sparse languages: checked by hand, weak
(a) Target [cited via sp379 STAGE4, Chen-Jin-Williams Thm 1.3(3)]: if for some eps > 0
    there are 2^(n^beta)-sparse NP languages L_beta, for all beta in (0,1), without
    n^(2+eps)-size probabilistic formulas, then NP has no n^k-size formulas for all k.
    The languages are ours to choose, which looked like room for a designed language
    in the style of T's Theorem 49 (a language in E, f_hard of block parities, found
    by brute force; T 1865-1884).
(b)/(c) [by hand, done while planning; to be checked by the reviewer, not a project]:
    the freedom is empty. Theorem 49's bound rests on an inner function on m bits of
    near-maximal formula hardness, found in time 2^O(N); and a sparse language has the
    kernel upper bound n^2 times the formula size of an NP function on about n^beta
    bits. So "L_beta needs n^(2+eps) for all beta" forces an NP function on m = n^beta
    bits to need formula size m^(eps/beta), unbounded exponent: the conclusion itself,
    restated on short inputs. [per review] Cleaner: padding a hard NP function g on
    n^beta bits shows item (3) is essentially an equivalence (apart from probabilistic
    formulas and infinitely-often issues). (Random restrictions make a sparse language
    constant; a designed restriction only recovers the kernel.) Kept in the list only so that it is not proposed again.
(d) Literature: CJW (STOC 2020) through our STAGE4 quotes; T Theorem 49 read.

## Not ranked, with the reason
- AC0-XOR gap-MCSP / MKtP (frontier A): three tools tested (392-396); A concludes
  EXP not in NC1 for MKtP [repo, thresholds.yaml], not NP.
- Meta-complexity equivalences (MINnKT etc.): closed in sp353-356: equivalent to
  NP in P/poly, no leverage.
- Range avoidance and the algorithmic method: conclusions for E^NP and above (sp384-385).
- Algebraic: Boolean => algebraic only (Buergisser), so no route to NP.
- Depth reduction (Golovnev-Kulikov-Williams; route 6 of the first version): its kill
  criterion is met on known facts [per review]: best explicit depth-3 bound
  2^Omega(sqrt n) against 2^(delta n / log log n) needed (Valiant's open problem).
- Frontiers C, D, E, CJW20: wall at n^2 polylog or capped methods (sp379-381).

## What I am unsure of
The ranking of 1 against 2: route 1 has the stronger conclusion but its first step may
end in "the hypothesis is P != NP with no handle"; route 2 has a real proven bound on
the right side of the barrier but a weaker conclusion. Route 5's by-hand argument is
the kind of thing sp379 found three times to be already known.
