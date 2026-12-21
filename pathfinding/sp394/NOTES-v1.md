# SP394: from formulas to circuits for the 392 bound

2026-12-21 15:50:21 UTC, Fable (AI model); not reviewed. FIRST PASS under a hard budget cap: analysis by hand,
no paper read for this project, one web search. Outcome: a precise obstacle and one small
partial statement; nothing toward NP. Labels: [by hand] mine, unchecked; [392] = from
side-project392_workdir/PROOF.md; [search] = from a search result's summary, paper not
read. All statements one-way.
Target model: AC0-XOR circuits of size O(N): constant depth, AND/OR gates of unbounded
fan-in with sharing, a bottom layer of XOR gates of unbounded fan-in, size = number of
GATES. Target problem: MCSP[n^c, 2n^c], N = 2^n.

## 1. Where the 392 proof fails
What the proof uses [392, Steps 1-2]: the device is a program of length at most N k with
k = O(log log N), so that at least N/2 input positions are READ at most 2k times each;
then Cai-Lipton's lemma, whose set I has size about N^(1/3^(2k)), needs that bound on reads.
A circuit becomes a program only through its unfolding into a formula; the program reads
an input once per path from that input to the output.
(a) Wide bottom XOR gates, no sharing at all [by hand]. Shape: N XOR gates, each over all
    N inputs (or over N/2 of them), and one AND on top. It is a tree with N + 1 gates, so
    "size O(N)" in the gate measure; every input has N paths to the output. Reads per
    position: N, against the 2k = O(log log N) the proof can afford. Step 1 finds no
    position with few reads; Cai-Lipton with K = N gives a set of size N^(1/3^N) < 2.
    So the failure does not need sharing: the gate measure alone hides N^2 input reads.
(b) Sharing above the bottom [by hand]. Shape: one gate g reading all N inputs; N gates
    h_i = g AND x_i (or g OR x_i); one output gate over the h_i. N + 2 gates, depth 3, N
    wires from inputs into g; unfolded, g is copied N times: N^2 reads, every position
    read N + 1 times. In general a circuit of depth d and size s can have about s^(d-1)
    paths per input.
In both shapes the quantity that the proof needs small is the PATH COUNT
   paths(C) = number of input-to-output paths of C,
and it is N^2 while the gate count is O(N).

## 2. The natural fixes
(a) Random restrictions on the bottom XOR layer [by hand]: FAIL in general. Fixing a
    variable of an XOR gate does not kill the gate, it only shortens it. If each variable
    stays free with probability p, a gate of fan-in f keeps about p f free inputs, and
    about p N variables stay free; the number of reads per free variable is about
    (p W)/(p N) = W/N, where W is the number of wires into the bottom layer: UNCHANGED.
    A restriction helps only if it can be aimed at variables with few reads, and in shape
    1(a) every variable has N. So restrictions reduce the bottom layer to the 392 setting
    exactly when W = O(N log log N), i.e. when size is counted in WIRES there; with the
    gate measure they do not. (That 392's hard inputs survive a restriction to zeros on
    the complement is fine: the proof already works on a restricted set I [392].)
(b) Unfolding depth-d circuits of size s into formulas, size up to about s^d [by hand]:
    FAIL for s = O(N): N^d against the N log log N that the method affords. It works
    exactly when the unfolded formula is small, see Section 3.
(c) Barrington-style simulation by a program over a monoid [by hand]: same count as (b).
    A program is a sequence of reads with a bounded state; it cannot store the value of a
    shared gate except by recomputing it, so its length is the number of leaves of the
    unfolded formula. No saving from sharing.
(d) Literature on circuits (not formulas) of near-linear size by algebraic or
    combinatorial methods [search; papers NOT read]: P. Pudlak, "A nonlinear bound on the
    number of wires in bounded depth circuits" (ECCC TR05-122), whose abstract is reported
    as proving that conjunction cannot be computed by bounded-depth circuits with modular
    gates with a linear number of WIRES; M. Koucky, P. Pudlak, D. Therien, "Bounded-depth
    circuits: separating wires from gates" (STOC 2005, pp. 257-265), content not seen. Both
    count wires. I found nothing for the gate measure with wide bottom parities. These are
    the papers to read next; I assert nothing about their methods.

## 3. A partial statement in a restricted class [by hand; rests on 392's Corollary 2]
Call a constant-depth circuit C with AND, OR and MOD gates READ-FEW with parameter k if
paths(C) <= N k (the number of input-to-output paths is at most k per input on average).
CLAIM. For every depth and every set of moduli there is kappa' > 0 such that no read-few
circuit with parameter k <= kappa' log log N computes MCSP[n^c, 2n^c] (c > 2, n large).
Reason: unfold C into a formula; it has paths(C) <= N k leaves; apply 392's Corollary 2
(formulas with size counted in leaves), which itself rests on the cited translation from
formulas to programs that I have not checked. So this is the SAME theorem restated for
circuits whose sharing and bottom fan-ins are too limited to matter: in particular
circuits whose bottom XOR gates have O(N log log N) wires in total and no sharing above.
It does not cover: bottom XOR gates with total fan-in beyond N log log N; any gate with
fan-out greater than 1 that lies on many paths.

## 4. The surviving obstacle, precisely
The Barrington-Straubing method bounds the number of input READS along the unfolded
computation (paths), and its Ramsey steps need most inputs to be read O(log log N) times.
The target class allows N^2 paths with O(N) gates in two independent ways: one wide XOR
layer (1a) and one shared gate (1b). A lower bound for that class must therefore argue
about gates or wires of a DAG directly. In the logic of 392 NOTES 3a this is exactly the
gap between the formula bound (proved, and not known to be nonlocalizable) and the
circuit bound (which would be nonlocalizable): the oracle circuits of the magnification
theorem use precisely a shared, wide bottom XOR layer.
Not done here: reading the two wire-bound papers in 2(d); checking whether their method
handles MCSP's gap instances; any DAG version of the chain argument.

## 5. Second pass (2026-12-21 21:17:26 UTC): the wire-count route, after reading the two papers
Sources read: KPT = papers/kpt.txt (Koucky, Pudlak, Therien, STOC 2005; lines cited);
Pud = papers/pudlak-tr05-122.pdf page 1 (image). T = the locality paper as before.
Correction first [per review, T 1971-1973 read by me earlier]: for PLAIN AC0 circuits the
question is settled far beyond N log log N: T's Theorem 52 gives MCSP[n^c, n^2c] outside
AC0_d[poly(N)] even with oracle gates; so 392's novelty is only for bounded-width programs
and formulas with MOD gates, and everything below is about the XOR (MOD) bottom layer.

5.1 What the method is [cited]
- Pud, Theorem 1: "For every eps > 0 and every integer d >= 1, there exists delta > 0 such
  that for all n, if G has depth d, n inputs and it is eps-inseparable, then it has at
  least delta n lambda_d(n) edges", with lambda_1(n) = ceil(log2 n) and lambda_(d+1) the
  iterated-lambda_d function. "eps-inseparable": no set X of at least two inputs has a
  vertex set S of size at most eps |X| meeting, for every two inputs of X and every vertex
  v, one of any two paths from them to v. The paper's application: "conjunction cannot be
  computed by bounded depth circuits with modular gates that have linear number of wires".
- KPT 520-545 (their Theorem 7, citing Pudlak): a depth-2d graph with input and output
  sets of size n and the "DR property" (for the relevant pairs of index sets X, Y of size
  k, at least eps k vertex-disjoint paths) has at least c n lambda_d(n) edges.
- KPT 458-470 and their cut lemma: disjoint paths come from communication complexity: an
  (X, Y)-cut of small size gives a short protocol for the function restricted to X and Y,
  because AND, OR and MOD_q gates of ANY fan-in have constant communication complexity;
  "we could obtain non-linear circuit lower bounds for bounded-depth circuits which
  contain also a small number of gates of non-constant communication complexity".
- KPT 771-776 (Theorem 14): for regular languages with a neutral letter, linear wires in
  AC0 iff unambiguous; in ACC0 iff the syntactic monoid is in DO and Ab. The lower bounds
  use restrictions that turn the language into an equality-type function between blocks
  at every scale (KPT 764-770 and the passage before it).
So: this IS a lower-bound method for circuits (DAGs, sharing allowed), it handles XOR and
MOD gates of unbounded fan-in, and it counts WIRES. The bound is n times an extremely slow
function. [by hand] An oracle gate of fan-in f has communication complexity up to f, so the
method tolerates few or small oracle gates only; that is the right kind of sensitivity.

5.2 What it would need from gap-MCSP [by hand]
For many pairs of disjoint sets of table positions X, Y of size k, AT EVERY SCALE k from
constants up to about N, after fixing the other positions: the gap problem restricted to
(X, Y) must need about eps k bits of two-party communication.

5.3 Why gap-MCSP does not supply it [by hand; the core of this pass]
Let s = n^c. For a table T(x, y) that is fixed outside X and Y (say to 0), with X, Y
intervals: C(T(x, y)) <= C(T(x, 0)) + C(T(0, y)) + O(n), and C(T(x, y)) >= C(T(x, 0)) - O(n)
(select or mask an interval with O(n) gates).
(i) Small scales. If k <= s/(2n), every assignment gives at most 2k ones, hence complexity
    at most about 2kn <= s: all inputs are YES, the restricted problem is trivial, no
    communication is needed, and no paths are forced. The DR property fails at every scale
    below about s/n.
(ii) Large scales. A row x with C(T(x, 0)) > s + O(n) contains no YES instance at all;
    likewise columns. Alice and Bob can each announce this with one bit. On the remaining
    rows and columns C(T(x, y)) <= 2s + O(n). So with the gap exactly [s, 2s], a NO instance
    must have both parts of complexity within O(n) of s AND be additive up to O(n): an
    essentially exact direct sum for circuit size. No such pairs are known to exist, and
    counting only gives additivity up to a constant factor. Unless they exist, a 2-bit
    protocol is correct on every promise input. So for the gap 2 the restricted problem
    cannot be shown to need more than O(1) communication, at any scale.
(iii) A smaller gap does not rescue the method. For MCSP[s, rho s] with rho < 2,
    equality-type fooling sets do exist by counting (parts of complexity about 0.8 s, equal
    contents against independent contents), but only at the single scale where a generic
    part has complexity about s, i.e. k about s log s = poly(n). At larger scales generic
    parts are all-NO rows (handled by one bit), so the communication stays O(s log s),
    not eps k.
Conclusion: on any pair of blocks, gap-MCSP with size parameter s = poly(n) carries at
most about s log s = polylog(N) bits of "interaction", concentrated at one scale. The
Pudlak / KPT theorem needs linear interaction at all scales to force n lambda_d(n) wires.
So a wire-count lower bound for MCSP[n^c, 2n^c] against AC0-XOR is NOT within reach of
this method. I do not see a version of the graph theorem that turns one polylogarithmic
scale into a superlinear wire bound; I have not proved that none exists.
This is the same phenomenon as locality, seen from the other side: with a small size
parameter the problem depends on its input through a polylog-size "kernel" of
information, which is exactly why small-fan-in oracle circuits solve it (T's A1_O) and why
cut arguments find nothing to cut.

5.4 Theorem 52 and bottom XOR gates [cited + by hand]
T's Theorem 52 is proved with pseudorandom restrictions that make AND/OR circuits
collapse; T itself notes (the remark after it, T 1978-1980) that "a lower bound result for
an explicit problem with parameters similar to Theorem 52 is not known for AC0 oracle
circuits extended with parity gates". [by hand] The reason is the one in Section 2(a): a
restriction shortens an XOR gate but never fixes it, so nothing collapses.

5.5 Where this leaves the formulas-to-circuits step
- Reads/paths method (392): stops at formulas and read-few circuits (Sections 1-4).
- Wire/cut method (Pudlak, KPT): right model, wrong problem: gap-MCSP at small size
  parameter has no multi-scale communication structure (5.3).
- Restriction method (T Theorem 52): right problem, wrong gates: XOR survives (5.4).
Each of the three known tools fails for a different reason, and the failures are
complementary; I have no fourth. A nonlocalizable circuit bound for MCSP[n^c, 2n^c] in
AC0-XOR therefore needs an idea outside these three. Nothing here is a lower bound, and
nothing bears on NP.
Not read: the rest of Pudlak's report (proof), KPT's proofs, Barrington-Therien and
Straubing-Therien-Thomas (on file for the unchecked translation step of 392).
