# 301 plan: prove task 224a65da24ba (gate count for the paired-shift test), building ahead

Written 2026-12-14. Read: the full statement (stmt.txt), the note and the thread. Nothing is proved yet;
the counts below are by hand.

## Feasibility
Feasible, and long. The mathematics is done (300L gives the test for k >= 11); what is left is an explicit
circuit and its verification through the statement's list semantics R. My estimate is 3,000 lines of new
Lean (range 2,500 to 4,000) on top of the 4,700 of 300L.

## Q2. How the vote test fits the statement
- 300L gives lam != 0 with the vote test for h = 1, d = lam.
- L(x, y, z) = (x mod {0,1}, (y + z) mod {0, lam}), each quotient as k - 1 coordinates: 2k - 2 bits, additive,
  surjective, the same for every shift.
- In phi-coordinates a quotient by {0, e} is: pick an index i0 with phi(e)_i0 = 1 and send v to
  (v_j + phi(e)_j v_i0) for j != i0. That is at most k - 1 XOR gates. With k gates for y + z the circuit for
  L has at most 3k - 2 gates, within 3k. Output bits that need no gate are read from input wires.
- For shift s the decision is f(u1, u2) = test(rep(u1), rep(u2) + s). On the line (x, a x, a^2 x + s) this is
  test(x, (a^2 + a) x); over all triples the count is q times the number of accepted pairs. So the two
  requirements are exactly the last two claims of SP300.vote_test.
- The statement gives no CharP and no DecidableEq: characteristic 2 and |K| = 2^k come from phi.

## Q1. Gate count below 5k^3 from k = 11: yes, about (11 + 10 log2 k) k^2
Generic multiplication in arbitrary coordinates costs about k^3 gates (k^2 products, k outputs each a sum of
up to k^2 of them), and an inversion needs at least 4 multiplications, so arbitrary coordinates do not fit.
Fix: a power basis 1, th, ..., th^(k-1) (th a generator of K). There
- a multiplication is k^2 AND gates, k^2 XOR gates for the 2k - 1 convolution sums, and one linear map from
  2k - 1 bits to k bits (at most 2k^2 gates): 4k^2;
- every F_2-linear map on k bits costs at most k^2 gates (coordinate changes, Frobenius powers, x^2 + x).
Circuit: x in th-coordinates (k^2); p = x^2 + x, linear in x (k^2); 1/p by the binary chain for
x^(2^n - 1) (b_2m = b_m^(2^m) b_m, b_(2m+1) = b_2m^2 x): at most 2 log2(k-1) steps of one linear map and one
multiplication (5k^2 each), then one squaring (k^2); y2 = x/p = 1/(x+1) (4k^2), y1 = y2 + 1/p = 1/x (k);
the two bilinear forms tr(v y1), tr(v y2) (2k^2 each, v stays in phi-coordinates); tr(lam y1), tr(lam y2)
(k each); the shift (k NOT gates); p != 0 (k gates); the vote decision (8 gates).
Total at most (11 + 10 log2(k-1)) k^2 + 5k + 9. At k = 11: 41 * 121 + 64 = 5,025 against 6,655. For all
k >= 11 the bound follows from 2^t >= 2t + 2 for t >= 3. No exact addition-chain analysis is needed.
An inversion-free vote (multiplying through by x(x+1)) does not help: the trace of a quotient is not a
polynomial identity in v and x of low degree.

## Q3. Lean plan and sizes (guesses)
1. Circuit framework over R: wires addressed from the end of the list (stable under new gates); a predicate
   "F : n bits -> m bits is computed with at most N gates from any wire positions"; composition, pairing,
   one gate, XOR of a subset with cost its size, sparse linear maps, bilinear forms. 500 lines.
2. Field side: characteristic 2 and the cardinality from phi; a power basis of length k; multiplication as
   convolution plus one linear map; Frobenius powers and x^2 + x as linear maps; trace forms in
   coordinates. 600 lines. Risk: the power-basis plumbing in Mathlib.
3. Inversion: the binary chain, as circuits, with the step count 2 log2. 400 lines.
4. The decision circuit for one shift and its count. 400 lines.
5. The map L: quotient maps in coordinates, surjectivity, its circuit with the statement's absolute wire
   positions. 500 lines.
6. Transfer: the two counts over triples from SP300.vote_test. 300 lines.
7. Arithmetic and the final statement with its `let`s. 200 lines.
Order: 1, then 5 and 6 (this already reduces the statement to "a circuit of at most 5k^3 gates computes
the test"), then 2, 3, 4, 7. I report after each stage.
The Weil bound stays an imported theorem, as in 300L.
