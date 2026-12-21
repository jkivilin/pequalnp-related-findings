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
(a) Wide bottom XOR gates, no sharing at all [by hand]. Shape: N XOR gates over N DISTINCT
    subsets of the inputs, each of size about N/2, and one AND on top. It is a tree with N + 1 gates, so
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
    1(a) every variable has N. So the bottom layer is in the 392 setting
    exactly when W = O(N log log N), i.e. when size is counted in WIRES there (and then
    Markov's inequality alone gives N/2 positions with few reads, no restriction needed);
    with the gate measure it is not. (That 392's hard inputs survive a restriction to zeros on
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
circuit with at most kappa' N log2 log2 N input-to-output paths (for instance: at most
that many wires into the bottom layer and fan-out 1 above the inputs) computes
MCSP[n^c, 2n^c] (c > 2, n large).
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
theorem use a shared, wide bottom XOR layer [my reading of T's A1_O statement; the
construction itself not checked].
Not done here: reading the two wire-bound papers in 2(d); checking whether their method
handles MCSP's gap instances; any DAG version of the chain argument.

## 5. Second pass: the wire-count route (2026-12-21 21:24:37 UTC; rewritten after the review, first
version in NOTES-v1.md)
Sources read: KPT = papers/kpt.txt (Koucky, Pudlak, Therien, STOC 2005); Pud =
papers/pudlak-tr05-122.pdf page 1 (image). T = the locality paper. Line numbers marked
[per review] were supplied by the reviewer and not all re-read by me.

5.0 Theorem 52, recorded both ways [per review]
Printed statement (T p. 37; t.txt 1971-1973): "There is a constant c such that for all
eps > 0, constants d, and O_1..O_d such that prod O_i <= N/(log N)^omega(1), MCSP[n^c, n^2c]
is not in AC0_d[O_1..O_d][poly(N)]". The proof's quantitative form (page image p. 39,
read by me): S = Omega(N^(log N)) gates, i.e. N^(Omega(log N)), superpolynomial, for one
fixed constant c. (An earlier version said "Omega(N log N)": a misreading of the text
layer.) Remark 53 (t.txt 1975-1979): no such bound is known
"for AC0 oracle circuits extended with parity gates". Consequences: for plain AC0 the
question is settled far beyond N log log N (and for AND/OR formulas also by Theorem 59,
N^(2-eps), see sp392 PROOF.md), so 392's novelty is only for bounded-width
programs and formulas with MOD gates; and since an XOR gate is an oracle gate, XOR gates
are ALREADY covered by Theorem 52 when the product over levels of the maximum XOR
fan-in is at most N/(log N)^omega(1). Only WIDE XOR gates are open.

5.1 What the method is [cited]
- Pud, Theorem 1: "For every eps > 0 and every integer d >= 1, there exists delta > 0 such
  that for all n, if G has depth d, n inputs and it is eps-inseparable, then it has at
  least delta n lambda_d(n) edges" (inseparability is required of every set X of at least
  two inputs).
- KPT Theorem 7 (KPT 528-531, from Pudlak): a depth-2d graph with the eps, delta-DR property
  has at least c n lambda_d(n) edges. The DR property is "for every 1 <= k <= n" (KPT 513
  [per review]): for suitably spread distributions on pairs of k-sets the MEAN number of
  vertex-disjoint paths is at least eps k.
- Disjoint paths come from communication complexity across cuts: Lemma 4 (KPT 338-385
  [per review]) gives the gates' communication complexities (constant for AND, OR, MOD_q
  of any fan-in), Corollary 5 and Lemma 6 turn a communication lower bound into paths;
  "we could obtain non-linear circuit lower bounds for bounded-depth circuits which
  contain also a small number of gates of non-constant communication complexity".
- The equality-type restrictions are in the proof of Lemma 8 (KPT 540-547; Claim 10 at
  672), Lemma 11 (609-660) and Claim 22 (1050-1057) [per review]; Proposition 13
  (KPT 764-770) is the neutral-letter reduction. Theorem 14 (KPT 771-776): linear wires in
  AC0 iff unambiguous; in ACC0 iff the syntactic monoid is in "DO ∩ Ab".
- The prover CHOOSES the restriction z and the sets X, Y (Lemma 9 uses residue classes
  [per review]); they need not be intervals.
So this is a DAG method, it handles XOR and MOD gates of unbounded fan-in, and it bounds
WIRES: KPT's own theorem is that linear gates and linear wires differ (LC0 versus WLC0).

5.2 What it would need from gap-MCSP [by hand]
For every scale k, a choice of restriction z and sets X, Y of size k on which the
restricted gap problem has communication complexity about eps k (on average over the
method's distribution).

5.3 What gap-MCSP can supply [by hand, with the reviewer's two bounds]
Let s = n^c; T(x, y, z) is the table with x on X, y on Y, z elsewhere.
(A) Counting [per review; I agree]. For every z, X, Y the communication complexity of
    the promise problem is at most log2 #{T : C(T) <= s} + 1 = O(s log s): Alice names
    the YES table consistent with her part, if any. So no scale k beyond about s log s
    can have communication eps k.
(B) XOR shift [per review; checked by me]. As tables, T(x', y', z) = T(x, y, z) XOR
    T(x XOR x', 0, 0) XOR T(0, y XOR y', 0). So complexities of any two inputs differ by at
    most 2 L(k) + O(1), where L(k) is the largest complexity of a table supported on X
    (or on Y). If 2 L(k) + O(1) < s, YES and NO inputs cannot both occur: the promise
    problem is constant. For families whose masks are cheap (intervals, residue classes
    modulo 2^j) L(k) is about k / log k, so only O(1) dyadic scales near s log s survive.
    For ARBITRARY sets only L(k) <= k (n + O(1)) is known, which leaves the window
    [s/(C n), O(s log s)]: about log log N dyadic scales. Nothing here excludes
    communication eps k on that window.
(C) The exact gap 2 [by hand; valid for any z by masking]. A row whose own part has
    complexity above s + O(n) contains no YES; likewise columns; on the rest
    C <= 2s + O(n). So a NO instance needs both parts within O(n) of s and additivity up
    to O(n). Counting gives additivity only up to a factor 1 - O(1/log s), a loss far
    larger than n. Such pairs are not known to exist; unless they do, a 2-bit protocol is
    correct on all promise inputs. So for the gap exactly 2 the restricted problem is NOT
    KNOWN to need more than O(1) communication at any scale, on cheap-mask sets.
(D) A smaller gap [by hand, corrected]. For MCSP[s, rho s] with rho < 2 take parts of
    complexity alpha s with rho/2 < alpha < 1: equal contents give about alpha s <= s,
    independent contents about 2 alpha s >= rho s; the fooling set has size about
    2^((2 alpha - rho) s log s). Communication Omega(s log s), at the scales of (B) only.
(E) One scale forces nothing [per review, one-way]. A depth-2 graph with 2n edges has the
    DR property at any single k (hash the inputs and the outputs into k buckets). So
    O(1) scales give no superlinear bound. Whether a "windowed" DR theorem over about
    log log N scales gives a superlinear bound is OPEN; I do not know.
Conclusion, stated at the strength shown: the DR property for gap-MCSP at s = poly(n)
cannot be certified through KPT's Corollary 5 at any scale above about s log s (A) or,
for cheap-mask sets, away from O(1) scales (B); for arbitrary sets a window of about
log log N scales is not excluded; and for the gap exactly 2 even one scale is not known
(C). On present knowledge the wire-count route is not within reach; I have not shown it
is impossible.
Heuristic remark [by hand, not a statement]: with a small size parameter the problem
depends on its input through polylog-size information, which is why small-fan-in oracle
circuits solve it and why cut arguments find little to cut.

5.4 Restrictions and wide XOR [cited + by hand]
By 5.0, XOR gates of moderate fan-in are covered by Theorem 52's oracle budget. For wide
XOR gates the restriction argument gives nothing: a restricted XOR remains a parity of
its surviving inputs and does not shrink to a small-query decision tree, which is what
the collapse of AND/OR circuits provides.

5.5 Where this leaves the formulas-to-circuits step
- Reads/paths (392): stops at formulas and read-few circuits (Sections 1-4).
- Wires/cuts (Pudlak, KPT): right model, WRONG MEASURE and thin structure: it bounds
  wires, and a wire bound alone does not give the gate bound that would be
  nonlocalizable; and the multi-scale communication it needs is not certified (5.3).
- Restrictions (T Theorem 52): right problem; covers XOR gates up to its oracle budget;
  wide XOR survives (5.4).
A nonlocalizable gate bound for MCSP[n^c, 2n^c] in AC0-XOR is not reached by these three
as analysed here. Nothing here is a lower bound, and nothing bears on NP.
Not read: the rest of Pudlak's report, KPT's proofs.
