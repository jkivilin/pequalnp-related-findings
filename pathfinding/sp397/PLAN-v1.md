# SP397: ranked plan of routes toward lower bounds that reach NP

2026-12-21 21:52:43 UTC, Fable (AI model). A PLAN, not a result; nothing below was executed. Not reviewed.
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
    itself. Relative: Atserias-Mueller Thm 27, P-uniform circuits of size n^(1+eps+delta)
    for n^(-eps)-MCSP[sigma] => P != NP^(parity P) [repo, sp370].
(b) Barriers. Locality: the upper bound is a streaming algorithm with a Sigma_3 SAT
    oracle and short queries (MMW Thm 1.2, 190-197), so any argument that survives
    short oracle calls fails. [by hand] Stronger: space O~(s) suffices information-
    theoretically, so communication, branching-program and read-counting arguments give
    nothing at all; the hypothesis is purely about the TIME of the update. That leaves
    uniform diagonalization, which sp391 rows 13 and 15 record as not localizing
    (Oliveira 2019; Santhanam-Williams, "does not seem to localize"). Relativization: an
    oracle with P = NP makes the hypothesis false, so the proof must not relativize
    in that sense; time-space arguments for SAT are the known kind [mem].
(c) First step (a few hours): read MMW Sections 4-5 and write the non-uniform shape of
    the hypothesis exactly (what "update time" allows; one pass or several); then answer
    one question: is there ANY problem with a known time-space lower bound (the list at
    MMW 135-137: [BJS01, Ajt02, BSSV03, Ajt05, FLvMV05, Wil08, BW15], all UNREAD) that
    reduces to search-MCSP^A, for some A in PH of our choice, by a reduction a
    poly(s)-space streaming algorithm can carry out? Also read Murray-Williams TR14-164
    Thms 1.1-1.3 (in [repo] as a barrier) for what such a reduction would itself imply.
    Success: a candidate reduction with every step named, or a proof that the freedom
    in A gives a problem whose streaming hardness follows from a known uniform bound.
    Kill: (i) Murray-Williams-type theorem: such a reduction already implies a
    separation as hard as the target; or (ii) the known time-space bounds are all for
    models where the update computation is free (then they are read-counting bounds
    and die by the remark in (b)).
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
    (i) does parity itself have TC0 circuits with n^(1+c'^(-d)) wires for some c' (then
    parity cannot be the vehicle and the argument must use W_S5); (ii) which step of
    the IPS argument fixes c, and does it use anything beyond "many inputs survive a
    restriction".
    Success: a named step whose improvement would move c, with the best c an oracle-free
    argument could reach. Kill: an upper bound showing the IPS method class (random
    restrictions on wires) cannot beat a fixed c on any function, as sp396 did for
    windows.
(d) Literature: T's statements read; AK10, CT19, IPS97 UNREAD. Our own sp394/396 hold
    Pudlak's and KPT's wire arguments for AC0/ACC0 (n lambda_d(n), far below
    n^(1+c^(-d))), which bears on the second bullet only.
Why second: it is the only frontier we have recorded where a proven, explicit,
non-uniform bound does not localize, and we have just built the tools to read wire
arguments.

### 3. Negation-limited circuits: thin interpolation at width D = 2
(a) Target [repo, PATHFINDING 5e, Kardes arXiv 2612.00464 Cor. 6.4 and Thm 1.3]: NP is
    not in P/poly IFF some single-output NP family has superpolynomial size with
    Fisch(n) - 1 NOT gates; one-way threshold versions at growing distance (sp369). An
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
(d) Literature: Kardes read in sp348/369 [repo]; Rossman 2015 and Berkowitz in [repo];
    nothing new searched for this plan.

### 4. Proof complexity: does the local-evaluation method reach a formula other than Tseitin
(a) Target [repo, PATHFINDING Section 4]: NP != coNP iff no proof system is
    polynomially bounded; the step in reach is a bounded-depth Frege bound with MOD_p
    gates for a CNF that is hard for Frege-like systems. Filmus-Pitassi-Santhanam: a
    depth-d bound exp(n^(omega(1/d))) for a CNF gives superpolynomial Frege bounds
    (one-way) [repo, sp366].
(b) Barriers: none of the four apply directly to proof size [mem]; the recorded limit
    is specific: Tseitin has short bounded-depth proofs (sp366), and the shift
    construction gives no local evaluation for random 3-CNF (sp368, computed).
(c) First step (hours): repeat the sp368 test for the pigeonhole principle (bit-PHP and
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
    restated on short inputs. Restrictions do not help: a sparse language restricts to
    the constant 0. Kept in the list only so that it is not proposed again.
(d) Literature: CJW (STOC 2020) through our STAGE4 quotes; T Theorem 49 read.

### 6. Depth reduction for general circuits (Golovnev-Kulikov-Williams), held in reserve
(a) Target [repo, sp387 item "valiant", GKW Theorem 2.1 item 1]: a function with no
    depth-3 circuit OR of 2^(delta n / log log n) ANDs of ORs of fan-in n^eps has no
    circuit of size cn and depth c log n. For an NP function this is a statement about
    NP in a general model (type (d)), not a class separation.
(b) Barriers: natural proofs does not obviously apply to depth-3 bounds of this size
    [mem]; best explicit depth-3 bound is 2^Omega(sqrt n) (GKW 108-110).
(c) First step (hours): read GKW's own list of weaker sufficient depth-3 statements
    (paper on file, side-project387_workdir/papers/1811.04828.txt; read only at the
    lines sp387 cites) and pick the one with the smallest gap to a proven bound;
    success = a gap that is a constant factor in an exponent; kill = every item needs
    exponent above sqrt n by a polynomial factor.
(d) Literature: GKW on file, partly read.

## Not ranked, with the reason
- AC0-XOR gap-MCSP / MKtP (frontier A): three tools tested (392-396); A concludes
  EXP not in NC1 for MKtP [repo, thresholds.yaml], not NP.
- Meta-complexity equivalences (MINnKT etc.): closed in sp353-356: equivalent to
  NP in P/poly, no leverage.
- Range avoidance and the algorithmic method: conclusions for E^NP and above (sp384-385).
- Algebraic: Boolean => algebraic only (Buergisser), so no route to NP.
- Frontiers C, D, E, CJW20: wall at n^2 polylog or capped methods (sp379-381).

## What I am unsure of
The ranking of 1 against 2: route 1 has the stronger conclusion but its first step may
end in "the hypothesis is P != NP with no handle"; route 2 has a real proven bound on
the right side of the barrier but a weaker conclusion. Route 5's by-hand argument is
the kind of thing sp379 found three times to be already known.
