# SP421 (queue item E'): MOD_3 on 6 inputs, r != 0: is 13 optimal?  Also THR^4_6 at 12.
# OUTCOME: pipeline sound and calibrated through n = 5; n = 6 NOT reached (measured below).

2026-12-22 12:26 UTC, Fable (AI model); reviewed (Opus 5.5).
Model: two-input gates over the full binary basis, size = number of gates.
Question [cited, Kulikov-Pechenev-Slezkin lines 122-141]: Knuth found size(MOD_3^(n,r)) for
3 <= n <= 5 and all r, and for n = 6, r = 0 (12 gates); the conjecture is 3n - 5 - [(n + r) = 0 mod 3];
the case n = 6, r != 0 (conjectured 13) "is still open". Still open as far as I found (the
Cirbo paper is silent; one web search).

## Tool
tools/b2sat.py: exact synthesis by SAT (selection variables per gate and operand pair, three
function bits per gate, one value per gate and row), for NORMAL targets (0 on the all-zero
input; MOD_3 with r = 1, 2 and thresholds are normal). Symmetry breaking, each sound for a
minimum-size circuit of a normal function [by hand; standard, after Knuth]:
(1) the last gate is the output and every other gate feeds a later one; (2) gates are
normal and are neither constant nor a projection (5 operations); (3) co-lexicographic
order of the operand pairs of consecutive gates when the later does not read the earlier;
(4) with --sym, for totally symmetric targets: input v+1 is not read before input v.
A SAT answer is decoded and re-evaluated on all rows.
Joint soundness of (3) and (4) [by hand; checked by an Opus review, with the two repairs it
asked for]: among all representations of a fixed circuit (topological orders of its gates,
and for a symmetric target all relabellings of the inputs) take one whose sequence of operand
pairs, each written (larger, smaller), is lexicographically least.
(3) holds: if gate i+1 does not read gate i and has a smaller pair, exchanging the two gates
is again a topological order with a smaller sequence.
(4) holds: suppose it fails for some v, and let i be the FIRST gate that reads input v+1 while
input v is read neither at gate i nor earlier. Exchange the labels v and v+1: gates before i
read neither label and are unchanged, and the pair of gate i becomes smaller.
Both moves renumber nodes, which can reverse the order of the two operands inside a later
gate's pair; that gate's operation is then transposed. The set of five operations is closed
under transposition (2 and 4 exchange; 6, 8, 14 are symmetric), so the result is again a
circuit of the encoded kind. (1) and (2) do not touch the wiring. (2) relies on "a circuit
for a normal function can be made normal gate by gate" (complement a gate's operation and
adjust its readers; the size does not change).
[per review] Also checked empirically by the reviewer: all 15 normal symmetric 4-input
functions have the same minimum size with and without the rules; cubes.py agrees with a
brute-force enumeration (n = 6: 5 / 175 / 9625 cases at depth 1 / 2 / 3; n = 5: 5 / 175 / 9500).
Time limits: the PySAT CaDiCaL binding does not honour interrupt(), found when a 600 s cap
did not fire; limits are now imposed with timeout(1). The earlier runs all finished on
their own, so no earlier result depends on a cap. (sp419's xdepth.py has the same unused
mechanism; its runs also finished on their own.)

## Controls [computed, under fate, CaDiCaL 1.9.5 via PySAT, one thread]
All agree with Knuth's values as quoted (formula 3n - 5 - [(n + r) = 0 mod 3]):
  n = 3: r = 1: 3 gates UNSAT, 4 SAT;   r = 2: 2, 3 UNSAT (4 not run).
  n = 4: r = 1: 6 UNSAT (0.2 s), 7 SAT; r = 2: 5 UNSAT, 6 SAT; r = 2 at 5 without --sym: UNSAT.
  n = 5: r = 1: 8 UNSAT (18.6 s), 9 SAT (6.4 s); r = 2: 9 UNSAT (634.3 s), 10 SAT (27.5 s).
(The paper reports 1178.8 s and 1756.5 s for the two n = 4 UNSAT cases with its encoding.)

## Single runs at n = 6 do not finish [computed]
One job, 50 minutes, single-threaded runs side by side: only THR^4_5 at 10 gates finished (SAT,
1.2 s). Still running when I stopped the job: THR^4_5 at 9 (known UNSAT), THR^4_6 at 13 with and
without rule (4) (known SAT), THR^4_6 at 12, MOD_3 n = 6 at 12 for r = 1 and r = 2. So no n = 6 answer,
and the positive control "13 is SAT under the rules" is NOT obtained by the solver (the
rules' soundness rests on the proof above and on the n <= 5 controls).

## Case split [computed, under fate, 14 cases in parallel]
tools/cubes.py lists every assignment (operand pair, operation) of the first DEPTH gates that
the symmetry rules allow: 5 cases at depth 1, 175 at depth 2, 9625 at depth 3 for n = 6 (175 at
depth 2 for n = 5). Exhaustive by construction [by hand; for the reviewer]. b2sat.py --fix
takes one case; tools/run_cubes.sh runs them with a time limit each.
Calibration on known answers:
  MOD_3 r = 2, n = 5, 9 gates: 175/175 cases UNSAT, 189 s wall (2217 solver-seconds; one run: 634 s).
  THR^4_5, 9 gates: 175/175 cases UNSAT, 585 s wall (7699 solver-seconds, hardest case 306 s; the
    single run had not finished in 50 minutes). So size(THR^4_5) = 10 is reproduced.
  MOD_3 r = 2, n = 5, 10 gates (must have a satisfiable case): stopped by me after 14 minutes with
    37 UNSAT, 1 SAT (first gates XOR and AND of x1, x2; 3.6 s), 23 over the 300 s limit, the
    rest not run. The control "some case is SAT" is met.

## n = 6 at 12 gates: measured, not reached [computed, under fate, 14 in parallel]
Sample: the same 28 pseudo-randomly chosen depth-3 cases (of 9625, fixed seed) per target,
600 s per case. No case was SAT in any run.
  target              | plain rules (1)-(4)            | with --strong (5)-(7)
  THR^4_6, 12 gates   | 4 UNSAT (85-320 s), 24 timeouts | 7 UNSAT (all at 0 s), 21 timeouts
  MOD_3 r=1, 12 gates | 10 UNSAT (26-580 s), 18 timeouts| 12 UNSAT (7 at 0 s; 106-463 s), 16 timeouts
Case by case [computed from the result files]: every case the plain encoding closed is
also closed by the strengthened one (THR: all 4; MOD_3: all 10), and the strengthened one
closes 3 more (THR) and 2 more (MOD_3). Cases closed at 0 s are those rule (7) forbids
outright (7 per target); some of them had taken the plain encoding minutes. So the
strengthened encoding helps a little (7 against 4, 12 against 10 of 28) but leaves 21 and 16
of 28 over the 600 s limit. On n = 5 it also helped (MOD_3 r=2 at 9 gates: 1390
solver-seconds against 2217, same 175/175 UNSAT).
Deeper split, one data point (plain rules): the timed-out MOD_3 case 0:0:1:4,1:2:6:4,2:3:7:6
split to depth 4 gives 50 sub-cases: 47 UNSAT in 27-263 s (about 4200 solver-seconds in all),
3 over 300 s.
Coverage certificates (out/coverage/): the depth-2 list for n = 5 (175 cases) and the depth-3
list for n = 6 (9625 cases) are certified complete (UNSAT, DRUP written); with one case
removed the certificate fails (SAT), as it should.
Reading: neither question is decided. Most depth-3 cases need more than 600 s under both
encodings; one hard case cost about 4200 solver-seconds at depth 4 with three sub-cases
still open. I do not extrapolate a total; the measured facts are those above. What was NOT
tried: a full adaptive split, lookahead-based cube and conquer, other solvers, more hardware.

## Hardening after review (what a final UNSAT at n = 6 would consist of)
1. Every one of the 9625 depth-3 cases UNSAT, compared as SETS against the case list; any case
   that is missing, timed out or failed means "not proved" (run_cubes.sh prints a VERDICT).
2. Coverage certified separately: b2sat.py --coverage writes a small CNF (the instance's
   clauses on the first three gates plus one clause forbidding each case) that must be UNSAT,
   with a DRUP proof.
3. A proof per case that drat-trim accepts (run by the coordinator). b2sat.py --cnf writes each
   instance before solving and records its sha256. For hard cases the in-memory proof of
   PySAT may not fit; the reviewer suggests the native cadical binary, which was not used here;
   the CNF files allow proofs to be produced and checked separately.
run_cubes.sh refuses non-symmetric targets.

## Strengthened encoding (--strong), added at the coordinator's request; NOT yet reviewed
All three are properties one may assume of a MINIMUM circuit, so they are sound only for
refuting a size below the minimum (or finding a circuit at the minimum).
(5) No gate is identically 0 and no gate equals an input [by hand]: otherwise replace the
    gate by the constant or the input in its readers. A reader with a constant-0 operand
    computes 0 or the other operand (operations 2, 4, 6, 8, 14 at a = 0 or b = 0), so it can be
    removed in turn; in all cases a smaller circuit results. (Complements of inputs and
    constant 1 are excluded already: gates are normal.)
(6) Gate functions are pairwise distinct [by hand]: if two gates agree, redirect the readers
    of the later one to the earlier one (or take the earlier one as output) and delete the
    later: a smaller circuit.
(7) No gate i reads a node j together with a gate k that itself reads j [by hand]: if
    k = op(j, m), then gate i is a function of (j, m); it is normal, and by (5), (6) it is not
    constant, not j and not m (it would equal an earlier node), so it is one of the five
    operations on (j, m). Rewiring i to read (j, m) gives a circuit of the same size computing
    the same function. To combine with rules (3), (4): take the lexicographically least pair
    sequence over ALL minimum circuits and all their representations; the rewiring keeps
    gates before i unchanged and makes gate i's pair smaller (both j and m are below k), so
    the least sequence has no such gate. Rules (3), (4) hold for it as before.
    For the reviewer: (7) changes the circuit, not only its representation; the least
    element must therefore be taken over all minimum circuits, as said. If the rewiring
    leaves gate k unused, the circuit was not minimum.
Encoding cost: (6) adds one variable per pair of gates and row.

## Measured adaptive split (queue item I), 2026-12-22 17:45:31 UTC [computed, under fate, 14 in parallel]
tools/run_adaptive.sh, out/adaptive/: 6 of the 16 depth-3 cases of MOD_3 r=1 (n = 6, 12 gates) that
timed out at 600 s under --strong (chosen pseudo-randomly, fixed seed), each split to depth 4
(440 sub-cases in all), 300 s per sub-case, --strong. 41 minutes wall.
  parent                      | sub-cases | UNSAT | over 300 s | solver-s of the closed ones
  0:0:1:4,1:2:6:4,2:3:7:6     | 50        | 45    | 5          | 2514
  0:0:1:4,1:2:3:8,2:4:6:2     | 85        | 85    | 0          | 6028
  0:0:1:4,1:2:6:6,2:1:7:4     | 50        | 50    | 0          | 1157
  0:0:1:4,1:0:1:8,2:1:2:6     | 100       | 78    | 22         | 2008
  0:0:1:2,1:2:6:6,2:3:7:6     | 50        | 44    | 6          | 3101
  0:0:1:2,1:0:2:2,2:0:2:6     | 105       | 87    | 18         | 3347
Totals: 389 UNSAT (157 of them in under 1 s), 0 SAT, 51 over the limit; 18,155 solver-seconds
on the closed sub-cases plus 51 x 300 = 15,300 s spent on the open ones. Two of the six hard
parents closed completely (1157 s and 6028 s); four keep between 5 and 22 open sub-cases.
What this measures: a hard depth-3 case costs thousands of solver-seconds at depth 4 and is
then, in four cases of six, still not closed. What it does not measure: the cost of the 51
open sub-cases (unknown, above 300 s each).
Arithmetic on these measurements, labelled as such and not as a forecast: the sample of 28
had 16 hard cases (57%); if the 9625 cases behave like the sample, about 5500 are hard; at
the measured 33,455 s per 6 hard cases (closed plus limit time) that is at least
5500 x 5576 s = 3.1e7 solver-seconds, about 355 CPU-days, before the open sub-cases. On the
14 threads available this is several weeks, for one of the two MOD_3 residues, with no
measured end. My recommendation: keep parked; it becomes worth planning only with a much stronger
method (lookahead cube and conquer, or a different encoding) or more hardware.

## Files in this folder
Paths such as out/... above refer to the working directory where the runs were made; this folder holds the notes, the tools and cert/ (CNFs, SHA256SUMS including the proofs, drat-trim logs) where present. Large proof files and logs are not included.
