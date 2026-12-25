# SP465: ledger of toy conjectures (summary; rows in out/ledger.jsonl)

Framing: small-case truth says nothing asymptotic. The point is falsification and calibration. Model unless stated: De Morgan
formulas (fan-in-2 AND / OR, negations on variables); D = least depth, L = least number of leaves. Status words: holds (on the
stated finite family), FAILS (a counterexample in the family), undecided, known (already in the literature).
Batch 1, 2026-12-23 14:37 UTC: all on the exact tables of ALL 65,536 functions of 4 inputs (engine E-DP4: depth and monotone depth by closure,
tools/dp4.py, out/depth4.npy, out/mdepth4.npy; sizes from the reviewed table of sp382). No solver. Literature checks: NOT yet done for
this batch; nothing here is claimed as new.
Table check: the depth histogram on 4 inputs is 10 / 48 / 684 / 17064 / 47634 / 96 functions at depths 0..5; maximum 5, as in Knuth's exercise (per the
earlier literature check); 168 monotone functions with monotone depths 0..4 (6 / 12 / 52 / 94 / 4).

| id | origin | statement (finite form) | status | detail |
|---|---|---|---|---|
| T12 | ours (sanity) | depth is invariant under complement, negating an input, permuting inputs (4 inputs) | holds | 0 failures of 65,536; an engine check |
| T04 | ours | D(f) <= ceil(log2 L(f)) + 1 for every non-constant 4-input f | holds | D - ceil(log2 L) is 0 for 53,742 functions and 1 for 11,792; never 2 |
| T07 | ours ("negations never help the depth of a monotone function", small-n form) | monotone depth = De Morgan depth for all 168 monotone functions of 4 inputs | holds | 0 exceptions |
| T01 | literature (KRW, exact small-case form) | D(f o g) = D(f) + D(g) for all 100 block compositions 2 o 2 | holds | 0 failures (forced in advance for these by size arguments) |
| T02 | ours | D(f(g1(x1, x2), g2(x3, x4))) = D(f) + max(D(g1), D(g2)) for all 1000 triples of 2-input functions depending on both inputs | holds | 0 failures |
| T05 | ours, XOR-KRW-shaped | D(f XOR y) = D(f) + 2 for every 3-input f depending on all inputs, y fresh | FAILS | the difference is 2 for 88 functions, 1 for 128 and 0 for 2 (the two parities: XOR_4 has depth 4 = D(XOR_3)) |
| T06 | ours | D(f AND y) = D(f) + 1 and D(f OR y) = D(f) + 1, same family | FAILS | the difference is 1 for only 56 of 218 functions and 0 for 162: a shallow branch usually has room for y |
| T11 | ours (pattern guess from the symmetric tables) | the depth of a symmetric 4-input function is determined by its number of value changes along the weights | FAILS | changes 1: depths 2 and 3; changes 2: 3 and 4; changes 3: 4 and 5; only 0 and 4 changes determine the depth |

## Why we believed the dead ones, and what replaces them
 T05: the trivial upper bound D(f XOR y) <= D(f) + 2 is tight for XOR itself in the sense of Khrapchenko, so "always + 2" was the naive guess. It dies
   because a formula for f need not be balanced: the two copies f and NOT f can share depth with y's literals. Replacement
   (T05b, OURS, to test): D(f XOR y) >= D(f) + 1 unless f is a parity of some of its variables or a constant; and D(f XOR y) = D(f) + 2 iff every
   least-depth formula of f and of NOT f is "full" (to be made precise from the 88 cases).
 T06: dies for the same reason. Replacement (T06b, OURS): D(f AND y) = D(f) + 1 exactly when L(f) > 2^D(f) - 1 fails to leave a free leaf slot,
   i.e. when f is "depth-saturated": the least number of literal leaves (constants not counted) of a formula of depth at most D(f) for f is exactly 2^D(f).
   Testable on the tables once the per-depth minimum sizes are available (sp432's "size at least depth").
 T11: dies at once. Replacement (T11b, OURS): for symmetric functions depth is determined by the multiset of lengths of the
   constant runs of the value vector, up to reversal (4 and 5 inputs; the 5-input data of sp428 can test it).

## Batch 2, 2026-12-23 14:39 UTC (same tables; rows appended to out/ledger.jsonl)
| id | origin | statement (finite form) | status | detail |
|---|---|---|---|---|
| CTL | engine control | depth table of 4 inputs: sum 65,536; depth 0: 10; depth 1: 48; depth 5: 96; 168 monotone functions | holds | matches the known counts |
| T11b | ours | symmetric 4-input functions: depth determined by the MULTISET of run lengths of the value vector | FAILS | run lengths (1,1,3): depths 3 and 4; (1,1,1,2): depths 4 and 5 |
| T11c | ours | symmetric 4-input functions: depth determined by the SEQUENCE of run lengths up to reversal | holds | no ambiguous sequence. Weak as stated: it only says depth is invariant under complement and input negation and that no two further classes coincide; the test that matters is n = 5 |
| T13 | ours | 4-input f depending on all inputs: D(f) >= 1 + min over variables x of max(D(f with x = 0), D(f with x = 1)) | FAILS | the difference D(f) - min_x max(...) is 0 for 2,826 functions, 1 for 45,920, 2 for 15,848. The code computes exactly the stated quantity; the statement is false: for 2,826 functions some restriction is as deep as f itself. The Shannon upper bound "+ 2" is attained by 15,848 functions |
| T05b | ours | 3-input f depending on all inputs and not a parity: D(f XOR y) >= D(f) + 1 for a fresh y | holds | no exception |
| T06b | ours | 3-input f: D(f AND y) = D(f) + 1 exactly when f is depth-saturated (S_D(f)(f) = 2^D(f), constants not counted) | FAILS | saturated and +1: 24; saturated and not +1: 0; not saturated and +1: 32; neither: 162 |
| T06c | ours (survivor of T06b) | 3-input f: if f is depth-saturated then D(f AND y) = D(f) + 1 | holds | 24 of 24; the converse fails for 32 functions |

## Running score after two batches
 16 statements: 10 hold on their finite family (2 of them engine controls, 1 a KRW small case forced in advance), 6 fail (all ours).
 Survivors worth extending to the next n: T04 (D <= ceil(log2 L) + 1), T07 (monotone depth = general depth), T05b, T06c, T11c.
 T06c looks provable by hand: if every depth-D formula of f is full, a depth-D formula of f AND y would restrict (y = 1) to a
 depth-D formula of f in which the leaves labelled y became constants, so it was not full: contradiction. [by hand, sketch: this proves
 "saturated implies +1" for every n, PROVIDED "saturated" is defined as "every formula of depth D(f) for f has no constant leaf and no
 removable leaf"; to be written out and checked against the definition used in the code (least literal-leaf count at depth D equals 2^D)].

## T06c is a lemma for every n (2026-12-23 14:40 UTC) [by hand; elementary; unreviewed]
 Definitions. For a function f and d >= D(f) let S_d(f) be the least number of literal leaves (leaves labelled x_i or NOT x_i; constants
 not counted) of a formula of depth at most d for f. Call f depth-saturated if S_D(f)(f) = 2^D(f). The slack of f is 2^D(f) - S_D(f)(f).
 Lemma. If f is depth-saturated and y is a variable f does not depend on, then D(f AND y) = D(f) + 1 (and the same for f OR y, f AND NOT y, f OR NOT y).
 Proof. Upper bound: one more gate. Lower bound: let Phi be a formula of depth at most D = D(f) for f AND y. A binary tree of depth D
 has at most 2^D leaves. f AND y depends on y (f is not constant 0, being saturated with D >= 0 and S = 2^D >= 1), so Phi has at least one leaf labelled y or NOT y.
 Substitute y = 1 (a leaf y becomes the constant 1 and a leaf NOT y the constant 0; both are constants, not literal leaves): the result computes f, has depth at most D, and its literal leaves are those of Phi other than the y-leaves, so
 at most 2^D - 1. Hence S_D(f) <= 2^D - 1, contradicting saturation. For OR substitute y = 0; for the negated forms the other value. QED
 The same argument gives more: let f be not identically 0, let g be a function whose variables are DISJOINT from those of f, and let h(f, g) be such that some
 assignment to g's variables makes h equal f. Then any formula of depth D(f) for h has at most slack(f) leaves on g's variables. So
 D(f AND g) >= D(f) + 1 whenever L(g) > slack(f) and g is not constant (every formula of g needs at least L(g) literal leaves on g's variables). [by hand]
 This is the exact small-case mechanism behind "composition adds depth": depth is forced up when the outer function has no free
 leaf positions. The converse fails (32 of the 3-input functions have slack but still pay the level).
 Ledger: T06c status changes from "holds (24 of 24)" to "proved by hand for all n (elementary), NOT yet reviewed". A literature check is not needed for a
 lemma of this kind; it is recorded as ours without any claim of novelty.

## Batch 3, 2026-12-23 14:40 UTC: hazard-free depth on all 3-input functions (engine E-HF, tools/hfdepth4.py = the reviewed hfdepth3.py plus a truth-table target;
## out/T09.log, out/T09.jsonl)
 One representative of each of the 14 classes of 3-input functions under permuting inputs, negating inputs and complementing the
 output (orbit sizes sum to 256: control).
| id | origin | statement | status | detail |
|---|---|---|---|---|
| T09 | ours | hazard-free depth <= plain depth + 1 for every 3-input function | holds | the gap is 0 for 13 classes and 1 for one |
| T10 | ours | on 3 inputs the only class with a gap is the multiplexer's | holds | the class with the gap has representative 0x1b (orbit 24): plain depth 2, hazard-free depth 3. 0x1b is x1 ? NOT x3 : NOT x2 (checked by hand from its truth table: with x1 = 0 it is NOT x2, with x1 = 1 it is NOT x3), a multiplexer with negated data inputs, so the multiplexer's class. Agrees with the published hazard-free depth 3 of the multiplexer (Ikenmeyer-Komarath-Saurabh, Proposition 5.5): an external control |
 Remark: parity (0x69 class) and "exactly one"-type classes show no gap. With the 4-input symmetric table of sp463 this makes T09 hold on
 every instance tested so far (all 3-input functions; all symmetric functions on 4 inputs; MOD3 and MAJ on 5 inputs).
 Cross-check of two engines [by hand from the two outputs]: the plain depths of the 14 classes, weighted by orbit size, give 8 / 24 / 94 / 112 / 18
 functions at depths 0..4 (2 + 6; 24; 16 + 48 + 24 + 6; 24 + 8 + 8 + 48 + 24; 16 + 2), exactly the histogram of the closure table for 3 inputs. So the SAT
 engine in plain mode and the closure engine agree on all 256 functions of 3 inputs.

## Literature check for T04, T07, T05b (2026-12-23 14:46 UTC) [an independent check, made by another AI model; sources not read by me]
 T04 (D <= ceil(log2 L) + 1 on 4 inputs): NOT FOUND. Wegener 1987 has D >= log(L + 1) and D <= k log(L + 1) in general. Knuth 7.1.2's depth and length tables could
   not be checked and are the most likely prior source: no novelty wording. For larger n the statement is open as far as the check goes.
 T07 (monotone depth = De Morgan depth at small n): NOT FOUND for small n. FALSE asymptotically (perfect matching: monotone depth linear
   against O(log^2 n), Raz-Wigderson). So T07 must fail at some n; the smallest such n is a well-posed question.
 T05b (D(f XOR y) >= D(f) + 1 unless f is a parity): FALSE in general. Status changes from "holds (3-input f)" to FAILS, with an explicit
   counterexample checked by hand:
     f = x1 XOR x2 XOR x3 XOR x4 XOR (x5 AND x6) on 6 inputs. D(f) >= 6 because x6 = 1 gives parity of 5 inputs, of depth 6 (sp419). D(f) <= 6 because
     f = XOR_4 (depth 4) XOR (x5 AND x6) (depth 1), and an XOR of two formulas costs the larger depth plus 2. With a fresh y:
     f XOR y = XOR_4 XOR ((x5 AND x6) XOR y), where (x5 AND x6) XOR y has depth at most 3, so D(f XOR y) <= max(4, 3) + 2 = 6; and D(f XOR y) >= D(f) = 6
     by setting y = 0. So D(f XOR y) = D(f) = 6 and f is not a parity. [my own check of the 6-input case; the check's 7-input example is of the same shape]
   Mechanism: the deep part (the parity) hides the shallow part, and y joins the shallow part for free. The statement survives only
   where f has no shallow XOR-summand: a new conjecture T05c (OURS): D(f XOR y) = D(f) exactly when f = g XOR h on disjoint variables with
   D(h) + 2 <= D(g) + ... (to be made precise after the n = 5 instance below).
   Smallest n: holds for all 3-input f (table). For 5 inputs the candidate f = x1 XOR x2 XOR x3 XOR (x4 AND x5) is a counterexample iff f XOR y has depth 5
   (D(f) = 5 claimed): prepared as tools/run_T05b.sh (four instances: D(f) at 4 and 5; f XOR y at 5 and 6).

## Prepared (2026-12-23 14:47 UTC): T05d, the 4-input case of T05b by solver
 A 5-input depth table (2^32 functions) is out of reach for the closure engine, so the question "for which 4-input f is D(f XOR y) = D(f)?" goes to the
 SAT engine: one instance per class of 4-input functions depending on all inputs and not a parity (about 200 classes), 32 rows, depth D(f) <= 5,
 15 minutes cap each (tools/run_T05d.sh). A satisfiable instance is a counterexample to T05b with only 4 + 1 variables.

## T05d result and what explains it (2026-12-23 14:55 UTC) [T05d computed by SAT; witnesses re-evaluated independently; T05c by table, out of tools/T05c.py]
 T05d: 207 classes of 4-input functions (depending on all inputs, not a parity). For 5 classes f XOR y has a formula of depth D(f) (witness formulas
 in out/T05d.jsonl); for 202 it has none (solver answers). So T05b already FAILS at 4 inputs; with the 3-input table (holds) the smallest
 failing size is exactly 4. The 6- and 7-input counterexamples are not minimal. The 5-input candidate x1 XOR x2 XOR x3 XOR (x4 AND x5) is, by a solver answer without a proof
 file, not a counterexample (the instance "f XOR y at depth 5" is unsatisfiable).
 | class | orbit | D(f) = D(f XOR y) | what f is | mechanism |
 |---|---|---|---|---|
 | 0x01fe | 64 | 4 | x4 XOR OR(x1, x2, x3) | f = g XOR h with h a literal: f XOR y = g XOR (h XOR y), and D(h XOR y) = 2 <= D(g) = 2 |
 | 0x07f8 | 192 | 4 | (table: decomposition with h = NOT x4, D(f XOR h) = 2) | same |
 | 0x1be4 | 96 | 4 | (table: decomposition with h = NOT x4, D(f XOR h) = 2) | same |
 | 0x069f | 48 | 4 | MUX(x1 XOR x2; NOT x3, NOT x4) [read off the truth table and the witness] | y moves into the data inputs of a multiplexer: f XOR y = MUX(u; NOT x3 XOR y, NOT x4 XOR y); the selector u = x1 XOR x2 already has depth 2, so the data inputs may grow to depth 2 for free |
 | 0x16e9 | 64 | 5 | not decoded | no XOR-decomposition with a 3-variable h; witness in out/T05d.jsonl |
 Together 464 of the 65,536 functions (0.7 per cent).
 T05c (OURS; tested): "D(f XOR y) = D(f) iff f = g XOR h with h free of some variable and max(D(g), D(h XOR y)) + 2 <= D(f)". FAILS as an equivalence: it explains 3 of
 the 5 classes and produces no false positive among the 202 (so the "if" direction, which is a theorem by construction, has no
 counterexample, and the "only if" direction fails for 0x069f and 0x16e9).
 Reading [mine]: the common mechanism is not XOR-decomposition but EQUIVARIANCE: f = Phi(g_1, ..., g_k) where Phi(z_1 XOR y, ..., z_k XOR y) = Phi(z) XOR y in some of its
 arguments (XOR in one argument; a multiplexer in its two data arguments; any self-dual function such as MAJ in all arguments) and the g_i
 are shallow enough to absorb y. Replacement conjecture T05e (OURS, not yet tested): D(f XOR y) = D(f) iff f has a least-depth formula
 that is such a composition with D(Phi(g_1 XOR y, ...)) <= D(f). To test: decode 0x16e9 and see whether it fits; then a search
 over equivariant outer functions on 4 inputs.
 Why this matters at all (and it matters only a little): it is the small-case shape of the question "when does XOR-ing in one more bit
 cost depth", which is the smallest instance of the XOR-composition question behind the XOR-KRW conjecture; the answer "it costs
 nothing exactly when the function has an equivariant shallow part" is the kind of exception any exact form of such a conjecture
 must exclude.

## 0x16e9 decoded (2026-12-23 14:55 UTC) [by hand from the truth table, tools output above]
 Its restrictions x4 = 0 and x4 = 1 are complementary, and the restriction x4 = 0 is the symmetric function "weight of (x1, x2, x3) is not 1". So
 0x16e9 = x4 XOR NOT EX1(x1, x2, x3), where EX1 = "exactly one input is 1" (depth 4). The depths along the chain are
   D(NOT EX1) = 4,   D(NOT EX1 XOR x4) = 5,   D(NOT EX1 XOR x4 XOR y) = 5:
 the first fresh variable costs ONE level (not two), the second costs NOTHING. T05c missed it because its test asked for D(g) + 2 <= D(f), and here
 D(f) = D(g) + 1 already. It fits T05e: f = Phi(z, x1, x2, x3) = NOT EX1(x1, x2, x3) XOR z is equivariant in z, and some depth-5 formula of f has all its z-leaves at
 depth at most 3, so z may be replaced by x4 XOR y (depth 2).
 So all five classes fit the equivariance reading: three as g XOR literal with D(g) + 2 = D(f) and D(g) >= 2; one as a multiplexer with a selector of depth 2
 and literal data inputs; one as g XOR literal with D(g) + 1 = D(f). T05e stands as the replacement, still untested as an "only if".
 A sharper, testable form (T05f, OURS): for a function g and fresh variables y_1, y_2, ..., the sequence D(g XOR y_1 XOR ... XOR y_k) - D(g) is non-decreasing in k,
 takes each step in {0, 1, 2}, and never has two steps of 2 in a row... (the last clause is a guess from D(XOR_k) = ceil(2 log2 k)-type growth; the first two
 are trivial). The data so far: for g = NOT EX1 the steps are 1, 0; for g = OR_3 they are 2, 0; for parity itself 0 until a power of two is crossed.

## T05f data and three dead size-based guesses (2026-12-23 14:56 UTC) [tables and the T05d log; tools/T05f.py, tools/T05g.py]
 Chain for g XOR x4 XOR y over the classes of 3-input g (depending on all inputs):
 | g (class) | D(g) | D(g XOR x) | first fresh variable costs | second fresh variable |
 |---|---|---|---|---|
 | 01, 07, 1b | 2 | 4 | 2 | free |
 | 06, 17, 18, 19, 1e | 3 | 4 | 1 | costs at least 1 (so D = 5, since the trivial bound is 5) |
 | 16 (the EX1 class) | 4 | 5 | 1 | free |
 | 69 (parity) | 4 | 4 | 0 | (parity of 5 inputs: 6, so it costs 2) |
 Pattern on 3 inputs: D(g XOR x) = max(D(g) + 1, 4) for every non-parity g, and the second variable is free exactly when D(g) is even (2 or 4).
 T05g-A (OURS): D(g XOR y) = max(D(g) + 1, ceil(log2(2 L(g) + 2))): FAILS (holds for 152 of 218).
 T05g-B (OURS): D(g XOR y) = ceil(log2 L(g XOR y)): FAILS (138 of 218; for AND_3 XOR y the size is 8 but the depth is 4: eight leaves cannot be balanced).
 T05g-C (OURS): D(g XOR y) = max(D(g), ceil(log2 L(g XOR y))): FAILS (138 of 218).
 Survivor (T05h, OURS): for 3-input non-parity g, D(g XOR y) = max(D(g) + 1, 4). True on all 216 such functions by the table above; the "4" is D(XOR_2) + 2, so the
 general guess is D(g XOR y) = max(D(g) + 1, 4) for every non-parity g with D(g) >= 2 on any number of inputs. It is FALSE in general by T05d (five 4-input classes with
 D(f XOR y) = D(f)), so the correct scope is open: it is a 3-input fact with a known list of 4-input exceptions.
 Score: 25 statements; 12 hold on their finite family; 12 fail (all ours); 1 (T05h) holds on 3 inputs and is known to fail at 4.

## Closing row for the XOR-with-fresh-variables family (2026-12-23 14:57 UTC)
 On 3 inputs: D(g XOR y) = max(D(g) + 1, 4) for every non-parity g; parity pays nothing until a power of two is crossed. A second fresh variable is free exactly for
 the classes with D(g) = 2 or 4 and costs a level for the five classes with D(g) = 3, although all have the same "g XOR literal" shape. "XOR with a fresh variable
 costs at least a level unless f is a parity" holds on 3 inputs and first fails at 4 inputs (five classes, 464 functions, all decoded). Three size-based
 predictors of D(g XOR y) fail. The family is closed at these sizes.
## T03 (2026-12-23 14:57 UTC) [table; tools/T03.py]
 | T03 | literature-shaped (size multiplicativity), mixed inner functions | L(f(g1(x1, x2), g2(x3, x4))) = L(g1) + L(g2) for f of AND / OR type and 2 (L(g1) + L(g2)) for f of XOR type, all 1000 triples | holds | 0 exceptions; expected, since every 2-input function is adversary-tight; recorded as a control, no information |
## T01 on 6 inputs: prepared (2026-12-23 14:57 UTC)
 tools/T01_jobs.py lists every composition f o g with f on 3 inputs and g in {AND, OR, XOR}, f up to permuting inputs and complementing the output, and every
 composition with f in {AND, XOR} on 2 inputs and g on 3 inputs up to permuting and negating inputs; one instance each at depth D(f) + D(g) - 1 (a formula there is a
 depth deficit). tools/run_T01.sh runs them cheapest first with a 15-minute cap each.

## Proof-complexity batches 1 and 2 (2026-12-23 15:07 UTC) [engine E-PC1, tools/pdt.py and pdt2.py; out/pdt1.jsonl, out/pdt2.jsonl; 88 records]
 Measure: least number of leaves / least depth of a decision tree for the falsified-clause search problem, with ordinary queries (tree-like resolution) and with
 parity queries (tree-like resolution over parities; correspondence cited). TREE-LIKE measures only: nothing here is about DAG-like refutations.
 Literature check (relayed): exact small-case data exist for ordinary DAG resolution length (Peitl-Szeider; Sidorov et al.); none was found for any measure of
 resolution over parities or for Tseitin sizes on small graphs. So the tables below are calibration that was not found elsewhere; no claim beyond that.
 Controls: the complete formula on k variables, alone or lifted by any gadget, needs 2^n leaves and depth n in both modes (10 of 10).
 | formula | variables | clauses | ordinary leaves / depth | parity leaves / depth |
 |---|---|---|---|---|
 | pigeonhole 3 into 2 | 6 | 9 | 11 / 4 | 11 / 4 |
 | Tseitin on cycles C4, C5, C6, C7 | 4..7 | 8, 10, 12, 14 | = clauses / 3, 4, 4, 4 | same |
 | Tseitin on K4 minus an edge | 5 | 12 | 14 / 4 | 12 / 4 |
 | Tseitin on K4 | 6 | 16 | 28 / 5 | 16 / 4 |
 | Tseitin on the theta graph; on K_{2,3} | 6 | 14 | 18 / 5 | 14 / 4 |
 | Tseitin on the 7-edge wheel-like graph | 7 | 18 | 30 / 6 | 18 / 5 |
 | 2-variable bases lifted by XOR / XOR3 | 4 / 6 | 8 / 24 | 10 / 4; 36 / 6 | 8 / 4; 24 / 6 |
 | chain of 3 lifted by XOR | 6 | 12 | 16 / 4 | 12 / 4 |
 | Tseitin on K3 lifted by XOR | 6 | 24 | 40 / 6 | 24 / 5 |
 | 2-variable bases lifted by indexing | 6 | 24 | 28 / 6 | 28 / 6 |
 | 2-variable bases lifted by majority | 6 | 24 | 30 / 6 | 28 / 6 |
 | bases lifted by AND or OR (10 instances) | 4, 6 | 7..22 | 7, 10, 12, 25 / 4, 6 | identical to ordinary |
 Ledger rows (all OURS; each is a pattern in this table and dies at the first counterexample):
 | PC1 | Tseitin formulas (unlifted, or lifted by an XOR-type gadget): the least parity tree has exactly one leaf per clause | holds | 13 of 13 instances |
 | PC2 | lifting by the indexing gadget: least parity-tree size = least ordinary-tree size | holds | 2 of 2 (tiny: 2-variable bases only) |
 | PC3 | lifting by AND or OR: least parity-tree size and depth = ordinary ones | holds | 10 of 10 |
 | PC4 | pigeonhole formulas: least parity-tree size = least ordinary-tree size | holds | 2 of 2 (2 into 1; 3 into 2) |
 | PC5 | parity queries never reduce DEPTH by more than 1 | holds | all 44 formulas; the reduction is 1 exactly for Tseitin on K4, theta, K_{2,3}, the wheel and K3 lifted by XOR (see table) |
 Honest weight: the bases are tiny (2 or 3 variables), so PC2 to PC4 rest on a handful of instances. They become interesting only at the next size, which
 needs 8 or 9 variables: 7.9 million states at 8, beyond pure Python at a sensible speed. Next engineering step: a faster inner loop (numpy over
 point-set bitmasks or a small C program of our own), sized and capped, before any of PC2 to PC4 is tested further.

## Fast engine (2026-12-23 15:09 UTC): tools/pdt.c [own code; one binary per number of variables, N fixed at compile time; built with nice gcc -O2 -DN=n]
 Same recursion as the reference tools/pdt.py; the formula is passed as a dump written by "pdt2.py FORMULA dump". Hash table sized up front, clean abort at 90 per cent
 fill, never grows. ACCEPTANCE TEST: all 88 records of the reference implementation reproduced exactly (leaves, depth and even the number of states), both modes:
 out/accept_pdt.log, "88 records, 88 agree, 0 mismatches". Rows produced by this engine are marked engine = pdt.c.
 Out of reach for both engines: pigeonhole 4 into 3 (12 variables). PC4 can be extended only to pigeonhole 4 into 2 (8 variables).

## State counts, corrected (2026-12-23 15:10 UTC) [exact, by the formula sum over k of 2^(n-k) times the Gaussian binomial (n choose k)_2]
 Affine subspaces of F_2^n: n = 6: 26,387; n = 7: 387,987; n = 8: 7,866,259; n = 9: 221,472,147; n = 10: 8,703,733,139. My earlier figures "about 31 thousand" and "about 0.47 million" for
 n = 6 and 7 were wrong estimates; the n = 8 figure was right. The engine's state count for Tseitin on C7 in parity mode is 387,987: EVERY affine subspace was visited, so
 "only reachable states" saves nothing on such instances.
 n = 9 with the present table (bitmask key of 64 bytes) would need about 20 to 30 GB: OUT OF REACH under our memory rules. It would become feasible only with a
 compact indexing of affine subspaces (a dense array indexed by reduced basis and offset: 221 million entries of 5 bytes, about 1.1 GB) and would then take on the order of
 10^11 elementary steps. That is a separate engineering item, not started.

## Proof-complexity batch 3, 8 variables (2026-12-23 15:17 UTC) [engine pdt.c, out/pdt3.jsonl]
 Controls: inner product on complete:2 and xor on complete:4 give 256 leaves and depth 8 in both modes, with 7,866,259 states in parity mode (the full count).
 | formula | clauses | ordinary leaves / depth | parity leaves / depth |
 |---|---|---|---|
 | pigeonhole 4 into 2 | 16 | 11 / 4 | 11 / 4 |
 | inner product on pigeonhole 2 into 1; on chain of 2 | 56; 76 | 76 / 8; 92 / 8 | 74 / 8; 88 / 8 |
 | xor on chain of 4; on Tseitin C4 | 16; 32 | 28 / 6; 64 / 6 | 16 / 5; 32 / 5 |
 | and / or on chain of 4; on Tseitin C4 | 13; 28 | 13 / 6; 34 / 6 | same |
 | Tseitin on C8 | 16 | 16 / 4 | 16 / 4 |
 | Tseitin on K_{2,4} | 24 | 38 / 6 | 24 / 5 |
 | Tseitin on the wheel with 4 rim vertices; on K5 minus two disjoint edges | 24 | 60 / 7 | 24 / 5 |
 Ledger changes:
 | PC5 | parity queries never reduce depth by more than 1 | FAILS | wheel and K5 minus two edges: depth 7 with ordinary queries, 5 with parity queries |
 | PC4 | pigeonhole: parity size = ordinary size | holds, but the new instance carries no information | pigeonhole 4 into 2 contains 3 into 2 and has the same value 11 |
 | PC3 | and / or gadgets: parity = ordinary | holds | now 14 of 14 |
 | PC2b (new, OURS) | the inner-product gadget gives parity queries only a small gain in size and none in depth | holds | 76 to 74 and 92 to 88, depth 8 both; two instances |
 | PC6 (new) | for Tseitin formulas the least parity tree has exactly #clauses leaves AND depth exactly ceil(log2 #clauses) | holds, 16 of 16; see the proof below | includes the two xor-lifted ones |
## PC1 and PC6: a lemma for 2-CONNECTED graphs (the first version below claimed all connected graphs and was WRONG; see the correction after it) (2026-12-23 15:17 UTC) [by hand; elementary; unreviewed; very likely folklore: no novelty claim]
 Setting: G connected, charges with odd total, the Tseitin formula has one clause for every vertex v and every assignment of the edges at v that violates v's parity:
 C = sum over v of 2^(deg(v) - 1) clauses. Claim: the least parity decision tree for its falsified-clause search problem has exactly C leaves and depth exactly ceil(log2 C).
 Upper bound. Summing all vertex constraints, every edge variable cancels, so the number of violated vertices is odd for every assignment. Take ANY binary tree whose
 leaves are the vertices. Keep the invariant "the current set S of vertices contains an odd number of violated ones" (true at the root). At a node that splits S into
 S1 and S2, query the parity of the number of violated vertices in S1: it is the XOR over v in S1 of (the parity of the edges at v, XOR the charge of v), a linear form.
 Continue in the part with an odd count. At a leaf the single vertex v is violated; query deg(v) - 1 of its edge variables (the last is determined) to find which of
 its 2^(deg(v) - 1) clauses is falsified. Leaves: sum over v of 2^(deg(v) - 1) = C. Depth: the vertex tree can be chosen with leaf depths D - (deg(v) - 1), D = ceil(log2 C), because
 these satisfy Kraft's inequality (sum of 2^(deg(v) - 1 - D) = C / 2^D <= 1); then every branch has depth at most D.
 Lower bound. For every vertex v and every violating assignment of its edges there is a total assignment that violates only v (G is connected: fix the edges at v
 and solve the remaining system, whose total charge is then even on the rest). On it exactly one clause is falsified, so that clause labels some leaf. Hence at
 least C leaves, and a binary tree with C leaves has depth at least ceil(log2 C). QED
 A formula lifted by an XOR gadget is the Tseitin formula of the graph with every edge doubled (or tripled), so the same statement covers the lifted rows.
 Status: PC1 and PC6 change to "proved by hand for all connected graphs (elementary, unreviewed)". The table rows are then checks of the ENGINE against a lemma
 (16 of 16), which is worth having: it is an independent control of pdt.c on instances up to 8 variables.
 Score: 34 statements; 19 hold on their finite family (3 of them now with hand proofs for all sizes); 13 of ours fail; 1 holds on 3 inputs with known exceptions at 4; 1 holds without information.

## T01 on 6 inputs (2026-12-23 15:58 UTC) [SAT engine, out/T01.log, out/T01.jsonl]
 132 compositions (every class of 3-input outer function with inner AND, OR, XOR; outer AND, XOR with every class of 3-input inner function): 0 depth deficits; 130
 refuted at depth D(f) + D(g) - 1, hence exactly additive; 2 undecided at the 15-minute cap (outer 0x68 and 0x6b with inner XOR, deficit depth 5), being rerun with a 50-minute cap.
 With sp464's 34 named cases: composition depth is exactly additive on every decided instance with 3 + 2 or 2 + 3 inputs. Status of T01: holds (130 of 132 decided).
## T07 on 5 inputs (2026-12-23 15:58 UTC) [closure engine for monotone depth (tools/mono5.py) plus SAT engine (tools/run_T07.sh); out/T07.log]
 Monotone depth of all 7,581 monotone functions of 5 inputs by closure (count = Dedekind number M(5): control): depths 0..5 occur 7, 20, 180, 3132, 4241, 1 times; the single
 function of monotone depth 5 is in a class of orbit size 1 (MAJ_5, by sp425 / sp432). 180 classes (under permuting inputs) depend on all five inputs. For each, one SAT
 instance asks for a De Morgan formula, negations allowed, one level below the monotone depth: all 180 UNSAT, none undecided.
 | T07 | ours ("negations never help the depth of a monotone function", small-n form) | monotone depth = De Morgan depth for every monotone function of at most 5 inputs | holds | 168 functions at 4 inputs by table; all 5-input classes by exhaustive closure without a solver (sp466 result 1; the 180 solver answers agree) |
 Known to be false asymptotically (literature check). So the smallest counterexample has at least 6 inputs. Six inputs: 7,828,354 monotone functions (Dedekind M(6)) in 16,353
 classes; a closure over them is beyond a simple bounded run, and I have not designed one. Recorded as an open, well-posed question: the least n at which some
 monotone function has De Morgan depth below its monotone depth.

## T01 on 6 inputs, complete (2026-12-23 16:39 UTC) [the two leftovers rerun with a 50-minute cap; out/T01_rest.log]
 Outer 0x68 and 0x6b with inner XOR: both refuted at depth 5. So all 132 compositions are decided: 0 depth deficits, 132 exactly additive.
 | T01 | literature (KRW, exact small-case form) | D(f o g) = D(f) + D(g) for every class of 3-input f with inner AND, OR, XOR, and for outer AND, XOR with every class of 3-input g | holds | 132 of 132 (solver answers); with the 100 compositions 2 o 2 by table |

## T07 FAILS at 6 inputs (2026-12-23 17:27 UTC): a monotone function whose De Morgan depth is below its monotone depth
 [first counterexample from the running round 0 of tools/run_T07_6_full.sh; checked independently by tools/t07_verify.py, no solver]
 f = 0xe8a8e800e8888000 (truth table, bit t = value on the input with x_(i+1) = bit i of t); monotone; depends on all 6 inputs.
 De Morgan formula of depth 4 with ONE negated literal (found by the solver, re-evaluated on all 64 inputs by an independent parser):
   f = ((x5 OR x4) AND (x3 OR x1)) AND ((x3 OR x2) AND (x2 OR x1))  AND  ( ((x6 OR x5) AND (x4 OR NOT x3))  OR  ((x3 AND x1) AND (x6 OR x2)) )
 Monotone depth at least 5, by two independent methods: (i) the monotone instance at depth 4 is unsatisfiable (solver answer); (ii) closure without a solver:
 there are 38, 498 and 38,212 monotone functions of 6 inputs with monotone depth at most 1, 2, 3; f is not among them, and f is neither the OR of two of the 284
 that lie below it nor the AND of two of the 9,593 that lie above it. So M(f) >= 5 > 4 >= D(f).
 Consequence: with T07 on at most 5 inputs (all monotone functions), the LEAST number of inputs at which negations reduce the formula depth of a monotone
 function is exactly 6. Status: computed, with an independent solver-free check of both halves for this f; NOT reviewed; literature not checked (this must be
 checked before any wording: small monotone-versus-general depth tables may exist).
 The run continues; the full list of counterexample classes follows when round 0 ends.

## The counterexample, exact values (2026-12-23 17:28 UTC)
 M(f) = 5 exactly: a monotone formula of depth 5 (found by the solver in monotone mode, re-evaluated inside the tool, no negated literal; out/T07_6_f1.jsonl), with constants removed:
   f = [ x6 x4 OR x5 x2 OR (x5 OR x4) x3 x1 ]  AND  [ (x6 OR x5) x4 x3 (x2 OR x1)  OR  x6 x5 x3 x1  OR  x2 x1 ]
 D(f) = 4 exactly: at most 4 by the formula with one negation; at least 4 WITHOUT A SOLVER: f is not among the 6,724 functions of 6 variables of De Morgan depth at most 2 and is not the AND or OR of two
 of them (sp466's tools/dm_lower.py; the review ran the same check). [My first version derived this from the 5-input values, which at that time rested on solver answers.]
 Negations needed at depth 4: exactly one (the witness has one; zero is impossible since M(f) = 5).
 A second, independently written script confirmed the formula, the monotonicity and the closure counts independently (second implementation, no solver on either side).

## CORRECTION of the Tseitin lemma (PC1 / PC6), 2026-12-23 19:05 UTC [found by an independent review by another AI model; my proof above was wrong, and so is its title "all connected graphs"]
 The error: the lower-bound step says "there is a total assignment that violates only v: fix the edges at v and solve the remaining system". That needs the remaining
 system to be solvable, i.e. an even total charge on EVERY connected component of G - v after the edges at v are fixed, which fails when v is a cut vertex.
 Counterexamples to the statement as I wrote it (from the review's brute force): the path on 3 vertices with charges (0, 1, 0) has C = 4 clauses but a tree with 3 leaves;
 the path on 4 vertices with charges (0, 1, 0, 0) has C = 6 but 4 leaves and depth 2 < ceil(log2 6).
 Correct statement: let G be a 2-CONNECTED multigraph (G - v is connected for every vertex v), with charges of odd total. Then the least parity decision tree for the
 falsified-clause search problem of its Tseitin formula has exactly C = sum over v of 2^(deg(v) - 1) leaves and depth exactly ceil(log2 C).
 The upper bound holds for every connected graph, as proved. The lower bound: for a vertex v and a violating assignment of its edges, the remaining system lives on
 the connected graph G - v with the charges of the neighbours adjusted; its total charge is even (the total was odd and v is violated), and a system of vertex-parity
 equations on a connected graph with even total charge is solvable; so some total assignment violates only v, exactly one clause is falsified on it, and that
 clause needs its own leaf. All 16 instances in the tables are 2-connected (cycles, K4, K4 minus an edge, the theta graph, K_{2,3}, K_{2,4}, the two wheels, K5 minus two edges,
 and the edge-doubled or tripled triangle and 4-cycle), so the table rows stand; what was wrong was the generality claimed.
 Ledger: PC1 / PC6 status: "holds, 16 of 16; proved by hand for 2-connected multigraphs (elementary, reviewed once after this correction is checked); FALSE for general connected graphs".
 The first version had also passed one informal reading; the error was the author's.

## Where the rows are
 out/ledger.jsonl has one row per statement (33 rows): id, template, origin (ours / literature), the statement, status, evidence files, engine, and a certification level
 (closure / exhaustive recursion / solver answer / hand proof / reviewed). The rows of the two table batches are written by the table scripts; the later rows are entered
 by tools/ledger_rows.py from this file. This file remains the authoritative text; the jsonl is its index.

## T07 at 6 inputs, complete (2026-12-23 20:56 UTC) [tools/run_T07_6_full.sh, out/T07_6_summary.log; certification tools/verify26.py, out/verify26.out]
 Round 0: 16,143 classes; 11,589 settled by a monotone formula at the restriction bound; 4,554 candidates; of these 26 have a De Morgan formula at that depth (counterexamples) and 4,528 do not.
 Round 1: for the 4,528 a monotone formula one level deeper exists for 4,527; round 2 settles the last class the same way. So EXACTLY 26 classes (13,260 functions) have D(f) < M(f).
 All 26 have D(f) = 4 and M(f) = 5, and each depth-4 formula found has exactly one negated literal. For all 26, both "D >= 4" and "M >= 5" are certified by closure without a solver,
 and the formulas are re-evaluated by an independent parser ("ALL OK"). Completeness of the list rests on 4,528 De Morgan instances reported unsatisfiable (solver answers).
 Later evidence (sp466 result 4): all 4,529 refutations were proof-checked, and an independent exhaustive closure with no solver and no encoder gives the same 26 classes.
 | T07 | ours | monotone depth = De Morgan depth for monotone functions | holds for at most 5 inputs (closure); FAILS at 6 inputs for exactly 26 classes | sp466 |

## T07s: do negations ever reduce the formula SIZE of a monotone function? (2026-12-24 01:07 UTC) [computed; origin: ours, the size form of T07; the small-case statement was not found in the literature by a gate; NOT expected to hold for large n (unverified pointer from a review: Cavalar and Oliveira, arXiv 2305.06821, a monotone function in AC0 with large monotone depth; not read by me, and the step from depth to size was not checked)]
 Model: formulas over AND / OR of fan-in 2; size = number of leaves; leaves are variables (monotone size) or variables and negated variables (De Morgan size); no constant leaves (the constant functions
 appear at size 2 in the De Morgan closure, as x AND NOT x, and are not monotone-comparable; they are not among the functions compared). Statement tested: monotone size = De Morgan size for every monotone function.
 - 3 and 4 inputs: holds for all 18 and all 166 non-constant monotone functions (exact De Morgan size tables of all functions against a monotone closure by size; tools/T07s.py).
 - 5 inputs: HOLDS for all 7,579 non-constant monotone functions (the Dedekind number 7,581 minus the constants: control).
   Monotone sizes by closure (tools/msize5.py): sizes 1..12 occur 5, 20, 80, 260, 542, 820, 1800, 1724, 1615, 530, 100, 82 times, size 13 never, size 14 once (majority of five).
   De Morgan sizes by closure over ALL 2^32 truth tables up to size 13 (tools/dmsize5.c, a byte per truth table; out/dmsize5_k13.out): the number of 5-input functions of exact size 1..13 is
   10, 82, 640, 4420, 24544, 117440, 515040, 1999608, 6598400, 19577332, 50822560, 114619264, 221301008. No monotone function is reached at a size below its monotone size; majority of five is not
   reached at size 13 or less, and it has a 14-leaf formula, so its De Morgan size is exactly 14, agreeing with the Cox-Healy Boolean Oracle; reproved here by closure [see the two corrections below about the attribution].
   Control: the functions that do not depend on the fifth input were compared with the exact 4-input table: 63,852 values agree, 1,682 are above 13 in the table and unreached here, 0 disagree.
 - 6 inputs: NOT tested. The same closure would need a table over 2^64 truth tables; a different method is needed (for example, sizes of the 16,353 monotone classes by closure, and a search for smaller
   De Morgan formulas only for the 26 classes where negations help DEPTH). The depth result does not transfer: a shallower formula with a negation need not be smaller.
 Not reviewed. The values are exact in this model; with constants allowed as leaves nothing changes for non-constant functions [by hand: constants can be simplified away without adding leaves].
 | T07s | ours | monotone formula size = De Morgan formula size for monotone functions | holds for at most 5 inputs (exhaustive closure) | this section |

### T07s additions and one correction (2026-12-24 01:21 UTC), after an independent AI review of the computation (sound; an independent program reproduced all level counts)
 CORRECTION. I wrote that 14 for majority of five is "the known value: Cox and Healy 2010". That attribution is not supported by the source: the post (R. Cox, "Minimal Boolean Formulas",
 research.swtch.com/boolean, 2011) gives only the number of 5-input functions of each least size and never mentions majority or monotone functions [checked today through a fetch of the whole post].
 The post links a lookup site built from the computation's tables, which presumably can answer the question for one function; I have not consulted it. So: the value 14 for the unrestricted De Morgan
 formula size of majority of five is PROVED HERE by exhaustive closure (not reached at 13 leaves or fewer; a 14-leaf formula exists), and whether it is stated anywhere in print is not known to me.
 Control against that post [counts relayed from the fetch]: its table of functions by number of operators, rows 1 to 12, equals our counts for sizes 2 to 13 (82, 640, 4420, ..., 221301008), with one
 exception that is a misprint there: row 4 prints 25276 where its own cumulative column implies 24544, our value. Its row 0 (10 functions) is our size 1.
 6 inputs, monotone side only (tools/msize6.c, out/msize6.out) [computed, not reviewed]: monotone formula sizes of all 7,828,352 non-constant monotone functions by closure by size; the numbers of functions
 of size 1..19 are 6, 30, 160, 780, 3032, 9764, 31020, 92834, 240358, 512030, 966976, 1442336, 1692568, 1488056, 930918, 353024, 58352, 6062, 46; the total is the Dedekind number minus 2 (control).
 The largest monotone formula size on 6 inputs is 19 (46 functions). The 26 classes where negations help depth (T07) have monotone sizes 11 to 15; the function 0xe8a8e800e8888000 has monotone size 13,
 so its 20-leaf monotone formula of depth 5 in sp466 is not size-optimal, and its depth-4 formula with one negation (16 leaves) is larger than its least monotone formula. Whether any of the 26 has a
 De Morgan formula smaller than its monotone size is NOT decided: that needs De Morgan sizes of 6-input functions up to 14 leaves, out of reach for the closure used at 5 inputs.
 Literature, from the review's gate [relayed, not read by me]: "monotone size = De Morgan size for at most 5 inputs" and "the least n where negations reduce formula size" were not found. Nearby, for
 circuits and other bases: Knuth's table of optimal chains for 5-input symmetric functions, minimal majority-gate networks on 7 inputs, and Krichevskii's result that negations do not help threshold-2.
 | T07s-6 | ours | (record) monotone formula sizes of all monotone 6-input functions; maximum 19 | computed | this section |

### T07s: second correction (2026-12-24 01:25 UTC): the value 14 for majority of five IS known
 My correction above went too far. The value is given by the Boolean Oracle of Cox and Healy, the lookup site linked from the post (a web tool over the exhaustive tables of the 2010 computation; not
 peer-reviewed): for the truth table 0xfee8e880 it answers that a minimal formula over AND and OR (NOT free) requires 13 operators, that is 14 leaves [I read the saved answer page; the query was made
 by the coordinator's literature gate]. Its witness, (v | ((x|w)&(y|z))) & ((x&w)|(y&z)|(v&(x|w)&(y|z))), is monotone with 14 leaves and computes majority of five [re-evaluated by me on all 32 inputs].
 So: the earlier gate was right in substance and cited the post where it should have cited the oracle; the POST does not state the value, the ORACLE does.
 Correct wording for majority of five: De Morgan formula size 14, agreeing with the Cox-Healy Boolean Oracle; reproved here by exhaustive closure. Not new as a value.
 The statement of T07s for all monotone 5-input functions is unaffected; it is in principle derivable from the same tables, and a literature gate did not find it stated.

## T14: does every monotone function have ONE monotone formula of least depth and least size? (2026-12-24 01:53 UTC) [computed; origin: ours for the least n and the counts only; reviewed by an independent closure; PRIOR WORK, relayed and not read by me: Commentz-Walter, "Size-depth tradeoff in monotone Boolean formulae", Acta Informatica 12 (1979) 227-243: almost all members of an infinite family have no monotone formula optimal in both size and depth]
 Model as in T07s: AND / OR of fan-in 2, variable leaves, size = leaves. For every monotone function and every size bound k the least depth of a monotone formula with at most k leaves was computed
 by closure (tools/mpareto.c; sizes complete up to 24). This is exact: every monotone function of 5 inputs has monotone depth at most 5 (only majority reaches 5), a formula of depth at
 most 4 has at most 16 leaves, and a depth-5 formula for majority exists with 14 leaves; so nothing can change above 24 leaves. (out/mpareto5.out lists all 1,200 functions only when the
 program is built with -DSHOW=100000; see tools/BUILD.md.)
 - 3 and 4 inputs: HOLDS for all 18 and 166 non-constant monotone functions (out/mpareto3.out, out/mpareto4.out).
 - 5 inputs: FAILS for 1,200 of 7,579 functions, in 22 classes under permuting inputs (out/mpareto5.out). Smallest example [checked by hand]: f = x1 AND (x2 OR x3 x4 x5), truth table a8888888: its
   only formulas with 5 leaves have depth 4, and depth 3 needs 6 leaves: (x1 x2) OR ((x1 x3)(x4 x5)).
   By parameters (least size, depth at that size, least depth, size needed for it): (5,4,3,6) 160 functions; (6,4,3,7) 120; (7,4,3,8) 240; (7,5,3,8) 120; (8,5,4,9) 240; (9,5,4,10) 280; (10,5,4,11) 40.
   In every case ONE extra leaf buys the least depth; for 120 functions (classes eae8eac0, eee0e8e0) that one leaf saves two levels.
 So the least n with a size-depth tradeoff for monotone formulas is 5, and at 5 inputs the price of least depth is never more than one leaf.
 Not tested: 6 inputs (the pair counts grow past what this single-thread program does); the same question for De Morgan formulas.
 | T14 | ours | a monotone formula of least depth and least size at once exists for every monotone function | holds for at most 4 inputs; FAILS at 5 inputs for 1,200 functions (22 classes); one extra leaf always suffices there | this section |

### T07s at 6 inputs, partial (2026-12-24 02:03 UTC) [computed; not reviewed]
 De Morgan sizes of 6-input functions by closure in a hash table (tools/dmsize6.c, out/dmsize6_k8.out; its input out/msize6_all.txt, the monotone size of every function, is 156 MB and is
 not kept in published copies: tools/run_dmsize6.sh regenerates it): complete up to size 8 (the numbers of functions of exact size 1..8 are 12, 121, 1280, 12990,
 118144, 978816, 7552800, 55909768; the constant 0, reached at size 2, is not counted), then ONE more level computed for the monotone targets only (nothing stored).
 Result: every monotone 6-input function of monotone size at most 10 (890,014 of the 7,828,352) has De Morgan size equal to its monotone size: none is reached below its monotone size, and
 0 inconsistencies (every function of monotone size at most 9 is reached at exactly that size, which is also a check of the two programs against each other).
 Undecided: the 6,938,338 functions of monotone size 11 to 19, among them all 26 depth-gap classes (sizes 11 to 15). The levels grow by a factor of about 7.4, so size 9 in full would need about
 4 x 10^8 stored tables and size 10 about 3 x 10^9: one more level is possible with more memory, not five.
 So at 6 inputs: negations help DEPTH for exactly 26 classes (T07), and do not help SIZE for any function of monotone size at most 10; whether they help size for a larger function is open here.

## T14b: the same question for formulas WITH negations (De Morgan formulas) (2026-12-24 02:52 UTC) [computed; origin: ours for the least n and the counts only; reviewed: fresh rebuild and rerun, plus a separate program with a different method giving the same counts; PRIOR WORK, relayed and not read by me: Commentz-Walter and Sattler, Acta Informatica 1980, the analogue of Commentz-Walter 1979 for formulas with negations (known to us from a catalogue entry only)]
 For every function of 3 and 4 inputs and every size bound, the least depth of a formula (AND / OR of fan-in 2; leaves x_i, NOT x_i) with at most that many leaves (tools/dpareto.c; only the points
 where the least depth drops are combined, which is complete because both subformulas of a formula are dominated by such points; sizes up to 40, the last drop is at 16 leaves).
 Control: the least size and the least depth of all 65,534 non-constant 4-input functions agree with our two exact tables (out/fsize4.npy, out/depth4.npy): 65,534 of 65,534 for both.
 - 3 inputs: HOLDS for all 256 functions: a formula of least size and least depth at once always exists.
 - 4 inputs: FAILS for 3,264 of the 65,536 functions. The depth gain is always one level; the price is one extra leaf for 3,072 functions and two extra leaves for 192. First in table order:
   truth table 001e, least size 7 at depth 4, depth 3 at 8 leaves (out/dpareto4.out).
 Compare T14 (monotone formulas): there the first failure is at 5 inputs and one extra leaf always suffices; with negations the first failure is at 4 inputs and two extra leaves can be needed.
 | T14b | ours | a De Morgan formula of least depth and least size at once exists for every function | holds for 3 inputs; FAILS at 4 inputs for 3,264 functions (one or two extra leaves buy one level) | this section |
