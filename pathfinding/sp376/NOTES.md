# Project 376 notes: the 4-input AND/OR/NOT library by SAT over AND-inverter graphs

Written by an AI model (Fable). Results section is from tools/merge_check.out.

## 1. Model and the equivalence lemma [by hand]
Circuits: inputs x0..x3; gates AND, OR of fan-in 2 and NOT of fan-in 1; every gate counts 1;
the last gate is the output (for the four projections the size is 0; constants are left
out, as in lib4.py).
Graph model: N nodes; node g has two earlier wires a < b and two complement bits, and its
value is v_g = (v_a xor p_a) and (v_b xor p_b). Each node gets a mode: AND (the circuit
holds the wire v_g) or OR (the circuit holds the wire not v_g, built as
(v_a xor not p_a) or (v_b xor not p_b)). A wire u is "needed positive" or "needed negative"
by each node that reads it (according to that node's complement bit and mode) and by the
output (the table is v_out or its complement). Inputs are held positive. A wire needed in
the polarity that is not held costs one NOT. Cost = N + number of such wires.
Lemma. For every non-constant, non-projection table f on 4 inputs, the least size of an
AND/OR/NOT circuit for f equals the least cost of a graph for f.
Proof.
(<=) From a graph of cost c build a circuit: for each node in order emit its AND or OR
gate on the held or negated wires of its two inputs, emitting a NOT gate the first time a
wire is needed in the polarity not held. This is what `decode` does. Gates: N plus one NOT
per wire needed in the other polarity, that is c. The output is the last gate: if the
output needs a NOT it is emitted last; otherwise the last node's own gate is last.
(>=) From a circuit with s gates in which every gate is used (remove unused gates first)
build a graph of cost at most s. Define for every wire w of the circuit a pair
(node or input u(w), sign e(w)) with value(w) = v_u xor e: inputs map to themselves with
sign 0; a NOT gate on w maps to (u(w), not e(w)); an AND gate on w1, w2 becomes a new node
reading u(w1), u(w2) with complement bits e(w1), e(w2), mode AND, sign 0; an OR gate
becomes a new node with complement bits not e(w1), not e(w2), mode OR, and sign 1 (its
node value is the negated OR). So N = number of AND/OR gates. A wire of the graph is
needed in the non-held polarity only if some gate of the circuit reads, or the output is,
a circuit wire w with u(w) = u and e(w) different from the held sign. Such a w exists in
the circuit only if the circuit contains a NOT gate in the chain from the gate that created
u (or from the input) to w; choose for each such u the first NOT gate applied to the held
wire of u or to a wire equal to it in sign after an even number of NOTs. Distinct graph
wires get distinct NOT gates, so the number of charged wires is at most the number of NOT
gates. Two details: a node may read the same graph wire twice (the circuit computed
AND(w, NOT w) or AND(w, w)); then the gate is a constant or a copy and a smallest circuit
has none, and the encoding's a < b excludes it, which is harmless for minimum size because
such a gate can be removed without increasing the size (a copy: reroute readers; a
constant: the table is not constant, so the constant feeds a gate that then becomes a copy
or a constant itself, and removing it shrinks the circuit). And the output: if the table
is v_out xor e with e not the held sign, the circuit had a NOT at the end, which is the
charged NOT of that wire.
So min circuit size = min cost. QED.
Symmetry rules used in the SAT instance and why they keep the minimum [by hand]:
 - "every node except the last is read by a later node": an unread node can be deleted.
 - "if node g+1 does not read node g, then (b, a) of g is not larger than (b, a) of g+1":
   two adjacent nodes where the later does not read the earlier can be swapped, which
   leaves a valid graph of the same cost; repeated swaps sort any graph into this form
   (Knuth's colex rule for straight-line chains, [mem] TAOCP 4A 7.1.2).
 - Termination of the sorting [by hand, per review]: among all topological orders of the
   graph take one whose sequence of (b, a) keys is lexicographically smallest. If it had an
   adjacent pair violating the rule (the later node does not read the earlier and has a
   smaller key), swapping the two would give a topological order with a smaller key at that
   position, a contradiction. So that order satisfies the rule.
 - the output is the last node: every node is an ancestor of the output (all nodes are
   used), so the output is last in every topological order.

## 2. Search and what "exact" means here
For a table, totals S = 1, 2, ... ; for each S every split (N, S - N), N = 1..S, is one SAT
call (N nodes, at most S - N charged wires); a refuted (N, M) also covers smaller M. The
first satisfiable call gives S; its model is decoded and the circuit re-evaluated on all 16
rows. So S is exact given the lemma and the solver's UNSAT answers (CaDiCaL 1.9.5 through
PySAT, no proof logging). One representative per input-permutation class (3,984 classes);
the other members get the representative's circuit with inputs renamed, re-evaluated.

## 3. What went differently from the plan
 - Time: the plan's "about 21 core-hours" came from an 8-class sample with mean 19 s; the
   real mean is several times higher because sizes 11 and 12 dominate (see Results). A
   second run in reverse order was added after 59 minutes.
 - The 2-hour cap per call does not fire in runs A and B: PySAT raises NotImplementedError
   on interrupt for CaDiCaL (seen in probe/solvers.out), so every call runs to completion
   there. In run C (MapleChrono) it does fire: 7 classes were recorded unknown at total 12;
   those records are used only as lower bounds.
 - The 300-table probe cross-check lost its result line (output piped through tail); the
   comparison with all old classes below replaces it.
 - Tried and dropped: forbidding nodes that repeat an earlier wire (slower); one
   incremental solver per node count (slower on three size-11 tables: 120, 63, 124 s
   against 80, 54, 89 s, under heavier load); other solvers on the hardest parity call:
   MapleChrono 191 s, CaDiCaL 1.9.5 589 s, CaDiCaL 1.5.3 1007 s, Glucose 4 and MiniSat not
   done in 400 s; on three size-11 calls MapleChrono 29/43/25 s against 51/44/29 s.

## 4. Results (tools/merge_check.out, interim delivery: the tail is still running)
[computed] 3,965 classes exact plus the two constants; 17 classes (112 tables) open with
proven ranges. Exact classes per size:
  0: 1 (the four projections), 1: 3, 2: 8, 3: 24, 4: 57, 5: 92, 6: 257, 7: 376, 8: 669, 9: 929, 10: 860, 11: 582,
  12: 101, 13: 6.
Exact tables per size: 0: 4, 1: 16, 2: 68, 3: 228, 4: 568, 5: 1,488, 6: 3,736, 7: 6,218,
  8: 11,108, 9: 16,226, 10: 14,766, 11: 9,420, 12: 1,535, 13: 41.
Largest exact size so far: 13 (classes 5737, 5739, 5761, 6310, 10646, 48598). Parity of four inputs (27030): 12. The maximum over all tables is NOT yet
known: it is at least 13, and the open classes have upper bounds up to 17.
Open classes (representative, lower, upper): 10647 (12,13), 10654 (12,14), 26774 (11,15),
26782 (11,13), 27031 (10,17), 27038 (12,15), 27581 (12,13), 33046 (12,13), 33128 (12,13),
34409 (12,14), 34411 (12,14), 34537 (12,13), 38504 (10,16), 38507 (11,16), 38633 (12,14),
39655 (12,13), 59798 (12,14). Lower bounds come from recorded refutations (only run C
records them, when its cap fires) and from neighbours; upper bounds only from neighbours
(a NOT on the output or on one input of a neighbour's circuit), iterated. They are valid
but loose; no SAT call was spent on tightening them.
Checks, all passed (ALL OK): every exact circuit re-evaluated on 16 rows with gate count
equal to the size; all 24 renamings re-evaluated; every range circuit re-evaluated; the
old library (satopt's gate-list encoding): 13,563 tables agree, 0 differ (1 not compared:
the constant 0); |C(f) - C(not f)| <= 1 and the input-negation law: 0 violations on exact
pairs; 613 classes were solved by two runs and no pair disagrees.
Time: 142.0 core-hours for the kept exact records (more was spent: duplicates, in-flight
work, run C). Mean and maximum seconds per class by size: 9: 5.6 / 34.6; 10: 35.1 / 272.6;
11: 194.1 / 1,572.6; 12: 1,458.6 / 6,640.9; 13: 35,756.9 / 42,475.4 (11.8 hours).
All kept records are CaDiCaL 1.9.5 (every class run C finished was also finished by A or
B, and the merge keeps the first).

## 4b. Scope of the cross-checks (review)
 - The old library is an independent ENCODING (satopt's gate list) but the same solver
   (CaDiCaL 1.9.5), and it covers only its first 800 classes, largest size 11.
 - A second SOLVER: run C (MapleChrono, same encoding) finished 551 classes exactly, sizes up
   to 12 (30 of size 12); all 551 were also solved by A or B and all match [computed].
 - The reviewer's own gate-list SAT reproduced all 1,483 classes of size 2-8 and 56 sampled
   classes of size 9-10 with 0 differences (reported to me; not my computation).
 - So every size-13 value, most size-12 values and every range lower bound rest on the
   AND-inverter encoding with one solver and no proof logging.
 - Constants: not in the library. In out/lib4.json the tables 0 and 65535 have size null
   and "constant": true; without constant inputs a constant costs 2 gates (x AND NOT x).
 - Plan check 3 ("monotone tables need no NOT") was dropped: it is not a valid law (a
   smallest circuit for a monotone function may use NOT gates). Plan check 5 (gate-list
   rerun at S - 1 for the slowest classes) is moved to the addendum.

## 5. Limits
 - Solver trust without proofs; the lemma and the symmetry rules are by hand.
 - Sizes count NOT gates; they are not comparable with full-basis or NOT-free counts.
 - Constants left out; projections have size 0.
