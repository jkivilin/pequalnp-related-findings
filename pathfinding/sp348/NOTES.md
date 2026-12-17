# 348: negation-limited circuits. Where the O(log log n) is lost, and what would be needed to remove it

Status: milestone 1. Nothing here improves Kardes's bounds. The results are a reformulation (Theorem A),
a barrier for the known technique (Proposition B), a reduction of the remaining gap to one concrete monotone
problem (Section 4) and one refuted candidate (Section 5).

Labels: [paper] = read today in papers/arxiv_2612.00464.txt (Kardes, v1, 30 Nov 2026, unrefereed);
[by hand] = my own proof, written out below; [Lean] = lean/Markov.lean compiles, standard axioms;
[computed] = scripts in scripts/, exhaustive where said; [mem] = from memory, not looked up.

## 0. Literature check (17 Dec 2026)
- arXiv 2612.00464 is still v1; no erratum found (arXiv listing fetched today).
- One follow-up: Cruz, ECCC TR26-361 (5 Dec), abstract read: "If a Boolean circuit with q NOT gates and s
  binary gates computes the OR of at least 2^q disjoint copies of a function f with f(0)=0, then f has a
  monotone circuit with at most s + max{q-1,0} binary gates", giving log2 N - 8 log2 ceil(log2 N) negations.
  Weaker than Kardes quantitatively, same kind of argument (disjoint copies). Body not read.
- Two web searches found nothing else. Not a full literature pass.

## 1. What the paper proves and how [paper]
- Lemma 2.1: T_0 = h, T_{j+1}(X,Y,Z) = Maj3(T_j(X), T_j(Y), h(Z)) on disjoint blocks. Then
  L_{<=j}(T_j) >= L_{<=0}(h): a circuit with j NOT gates for T_j is at least as large as the best monotone
  circuit for the seed h. T_j has 2^(j+1) - 1 copies of h.
- Theorem 3.2: seed = Harnik-Raz on m bits with monotone bound 2^(Omega(sqrt(m)/log m)), so m must be about
  (log n)^2 and j = log n - 2 log log n - (2+eps) log log log n.
- Theorem 5.2: every monotone f with a circuit of size s has, for each constant c, a circuit with
  ceil(log n) - c NOT gates and size n^(2^c + O(1)) (s+1). Proof: cut the weights into blocks of D = 2^c layers,
  compute f on each block by a monotone circuit of size n^(D+O(1)) (s+1) (Lemma 5.1), invert only the
  block-boundary thresholds.

## 2. Theorem A: circuits with r NOT gates are chains with 2^r levels [by hand; computed check]
Let f be any Boolean function on n bits.
(=>) If f has a circuit over AND, OR, NOT of size s with r NOT gates, then there are monotone circuits
u_1 >= u_2 >= ... >= u_K (pointwise), K = 2^r - 1, each of size at most r(s+1), and monotone circuits
M_0, ..., M_K, each of size at most s, such that f(x) = M_l(x) where l = l(x) is the number of u_t with
u_t(x) = 1.
(<=) If such u_t and M_j exist with total size S, then f has a circuit with ceil(log2(K+1)) NOT gates and
size S + O(K).

Proof of (=>). Order the NOT gates topologically; z_i(x) is the output of the i-th. The input of the i-th NOT
gate is g_i(x, z_1..z_{i-1}) for a monotone circuit g_i of size at most s; the output is o(x, z) with o
monotone. (1) For x <= y, z(x) >= z(y) lexicographically: at the first index i where they differ the earlier
coordinates agree, so g_i(x, .) <= g_i(y, .), hence z_i(x) = 1 and z_i(y) = 0. (2) For t in {0,1}^r let
g_i^t(x) = g_i(x, t_1..t_{i-1}) and define W_{r+1} = 0, W_i = g_i^t OR W_{i+1} if t_i = 1, W_i = g_i^t AND
W_{i+1} if t_i = 0. Then W_1(x) = [z(x) <lex t]: by induction from the top, if z agrees with t before
position i then z_i = NOT g_i^t(x), and the two cases are the definition of lexicographic order; where the
agreement assumption fails the value is masked (OR with 1, AND with 0). W_1 is monotone of size at most
r(s+1). (3) Take u_1 >= ... >= u_K to be the functions [z(x) <lex t] for t != 0^r in decreasing order of t, and
M_t(x) = o(x, t). On the set z(x) = t the circuit equals M_t.
Proof of (<=). f = OR_j (u_j AND NOT u_{j+1} AND M_j) with u_0 = 1, u_{K+1} = 0. A sorted sequence
s_1 >= ... >= s_K with K = 2^r - 1 is inverted with r NOT gates and O(K) gates: nu = NOT s_mid; the sorted
sequence t_i = (s_i AND nu) OR s_{mid+i} has length 2^(r-1) - 1; recursively invert it; then NOT s_i =
nu AND NOT t_i below mid, nu at mid, nu OR NOT t_i above.
Check [computed]: scripts/chain_check.py, 400 random circuits (n <= 6, r <= 3): lexicographic order, the
threshold circuits, the fibres and monotonicity of the hardwired pieces all hold; the inverter is checked for
K = 1, 3, 7, 15, 31.
Prior work: this is close to the decomposition of Blais, Canonne, Oliveira, Servedio and Tan (2015) for
functions computed with t negations [mem; not looked up]. I do not claim it is new.

Reading: a circuit with r negations is a monotone map l from the cube onto at most 2^r levels, with f
monotone-easy on every level set (fibre). Fibres are convex: x <= w <= y with l(x) = l(y) gives l(w) = l(x).
Kardes's Theorem 5.2 is the direction (<=) with l = weight blocks; her Lemma 2.1 and Lemma 6.2 are
lower bounds for (=>) [my reading of the paper].

## 3. Proposition B: the known lower-bound technique cannot lose less than log log n [by hand]
Every maximal chain has n + 1 points and l takes at most 2^r values on it, so some fibre contains x < y with
|y| - |x| >= (n+1)/2^r - 1, and then the whole subcube [x, y]. On that subcube f is computed by the
monotone circuit M_l. So
   L_{<=r}(f) >= min over monotone l with 2^r levels of max over subcubes Q inside one fibre of L_{<=0}(f|Q).
Lemma 2.1 of Kardes and the reduction of Cruz bound the right-hand side from below [my reading]: they find
a subcube inside a fibre on which the function is a copy of the hard seed.
Barrier. The right-hand side is at most D 2^D for D = ceil((n+1)/2^r): take l = weight blocks of D layers;
a subcube inside a block has dimension below D, and any monotone function of d bits has a monotone DNF of
size at most d 2^d. So a subcube argument gives a superpolynomial bound only when D = omega(log n), that is
   r <= log n - log log n - omega(1).
With a seed whose monotone bound is 2^(m^c) the technique gives exactly r = log n - (1/c) log log n -
o(log log n); c = 1/2 today, hence the 2 log log n. A strongly exponential monotone circuit bound (c = 1)
would give log n - (1 + o(1)) log log n and nothing more. Sharing input bits between the copies does not
help either: after j eliminations all other leaves of the recursion tree are fixed, so each of the 2^j leaf
seeds needs its own omega(log n) free bits.
So the loss has two parts: (2 - 1) log log n from the monotone bound being 2^(sqrt m) and not 2^m, and
(1 + o(1)) log log n that is inherent to arguments which find the hardness inside a subcube of one fibre.

## 4. What remains: thin convex fibres
To get within o(log log n) of Fischer's bound, the hard part of f inside a fibre cannot be a subcube: it
must be a convex set of height D <= log n on which f needs superpolynomial monotone size although every
subcube inside it is easy. For the weight chain this is the following problem.
  Thin interpolation. Let f be monotone with a circuit of size s, and let F be f on the weights a..a+D-1,
  0 below and 1 above. What is the monotone circuit size of F?
Known: at most n^(D+O(1)) (s+1) (Kardes Lemma 5.1 [paper]); polynomial for D = 1 (slice functions). From
Lemma 2.1 and Theorem 5.2 together: for the Kardes families some window of width about 2m needs monotone
size 2^(Omega(sqrt(m)/log m)) / poly(n) [by hand: otherwise Theorem 5.2's construction with blocks of that
width would contradict Lemma 2.1]. So the size is between 2^(D^(1/2 - o(1))) and n^(O(D)).
- If windows always cost 2^(O(D)) poly(n, s): every monotone family in P/poly has polynomial circuits with
  log n - log log n + O(1) negations, Theorem 1.3 of Kardes improves from "any constant c" to
  "log log n - O(1)", and by Proposition B that would be tight for subcube arguments up to the constant in c.
- If some monotone f in P/poly has windows of cost n^(omega(1)) for D = o(log n): the weight chain fails
  for it, but a negation lower bound still has to defeat every other chain l.
I could decide neither. Why the obvious recursions do not help [by hand]: a pseudo-complement for x_i on the
window must lie between F(x with x_i = 0) and F(x with x_i = 1); the choice in Lemma 5.1 is a window of
width D - 1 evaluated at n different points, which is the n^D. Splitting the window at a middle weight c
needs a monotone function that is 1 on the 1-points of f below c and 0 on the 0-points at or above c, a
monotone interpolant between light positives and heavy negatives; F itself is one, and I found no cheaper.

## 5. A refuted candidate [by hand; computed check]
Natural test family for a window lower bound: positives = k-cliques (weight C(k,2)); negatives = K_{k+1}
minus two disjoint edges (clique number k - 1, weight C(k,2) + k - 2). They lie in a window of width k - 1
of any monotone function that accepts graphs with a k-clique and rejects (k-1)-colourable graphs (Tardos's
function is one in P [mem]). I hoped separating them needs v^(Omega(k^eps)) monotone gates. It does not:
for a (k-1)-colouring c of the vertices, OR of the edges inside colour classes accepts every k-clique
(pigeonhole) and rejects every negative that c colours properly; a random c does so with probability
e^(-O(k)), so the AND over 2^(O(k)) log v colourings separates the two families with 2^(O(k)) v^2 log v
gates. Checked exhaustively for (v,k) = (8,3), (12,3), (16,3), (9,4), (12,4), (11,5)
(scripts/colorcode.py; for k = 3 the positives are triangles and the negatives 4-cycles).
This separates two test families only. It is not a circuit for the window function, which must be right on
every graph of the window. It shows that a window lower bound needs richer negatives.

## 6. Lean [Lean]
Two self-contained files on Mathlib, no sorry, axioms propext, Classical.choice, Quot.sound (both compiled
17 Dec with lake env lean, exit 0; Markov.lean printed one linter warning before a one-line fix, none after).
- NegComp r f (defined in both files, same text): f is monotone (r = 0), or f x = F (!g x) x with g
  monotone and F true, F false in NegComp r (the first-NOT-gate form), over any preorder.
- lean/Markov.lean, SP348.decreases_lt: NegComp r f -> for every monotone sequence c and all a, b, the
  number of i in [a, b) with f (c i) = true and f (c (i+1)) = false is less than 2^r.
- lean/MarkovConverse.lean, SP348c.negComp_of_noDrops: if no increasing chain has 2^r drops of f
  (HasDrops f (2^r) x fails for every x), then NegComp r f.
Together: NegComp r f iff every chain has fewer than 2^r drops, which is Markov's theorem
(r >= ceil(log2(d(f)+1))) in first-NOT-gate form. Caveats: (i) NegComp r is weaker than "a circuit with r NOT
gates": the two branches F true, F false need not share gates, so NegComp r f gives a circuit with r NOT
gates only through Markov's construction, which is not formalized; (ii) that a circuit of the hub's Circuit
type with r NOT gates is in NegComp r is not formalized; (iii) Fischer's inverter and Theorem A are not
formalized.

## 6a. Proposition B as a barrier statement [by hand]
Class of arguments. Call a lower-bound proof for L_{<=r}(f) a subcube-fibre argument if all it uses about a
circuit C with r NOT gates is: (i) the restriction of C to some subcube Q = [x, y], with the NOT outputs
replaced by constants, is a monotone circuit of size at most |C| computing f|Q; and (ii) the freedom to
choose Q among the subcubes on which the NOT outputs of C are constant.
Statement. For every monotone f on n bits and every r with 2^r <= n + 1, let D = ceil((n+1)/2^r). There is a
monotone map l onto at most 2^r levels (weight blocks of D layers) such that every subcube inside a level
has dimension at most D - 1, hence f|Q has a monotone circuit of size at most D 2^D for every such Q.
So no bound larger than D 2^D follows from (i) and (ii) alone, whatever f is: the level structure l is
consistent with everything a subcube-fibre argument knows about C. A superpolynomial bound needs
D = omega(log n), i.e. r <= log n - log log n - omega(1).
Which arguments are of this kind [my reading, proofs read in the paper for Kardes, abstract only for Cruz]:
Kardes Lemma 2.1 (each elimination step restricts to a subcube on which the first NOT gate is constant;
after j steps the subcube is one copy of h with all NOT gates constant) and Lemma 6.2; Cruz TR26-361 by its
abstract. Not of this kind: Amano-Maruoka 2005, which runs the approximation method on the whole circuit
[mem; not read].
What the statement does not say: l above need not come from a real small circuit for f. It bounds what the
argument can prove, not L_{<=r}(f).

## 6b. Thin interpolation against the slice-function literature [read: Jukna's note; rest mem]
Source read today: Jukna, "Monotone simulations of negations" (online supplement to his book, posted
16.01.2023, papers/jukna_ceilings.txt), which reports Dunne's results.
- Lemma 1 there (Dunne): for monotone f, h_i is a pseudo-complement of x_i (may replace the literal NOT x_i
  in every DeMorgan circuit for f) iff f|x_i=0 <= h_i <= f|x_i=1.
- Lemma 2 there (Dunne 1996, "Ceilings of monotone Boolean functions"): h is a ceiling of g if
  g|x_i=0 <= h|x_i=1 for all i; then F = (f AND g) OR h is monotone and C_+(F) <= C(F) + n C_+(h).
  Remark 1 there: "the term n C_+(h) ... can be replaced by the minimum size of a monotone circuit
  simultaneously computing all n subfunctions h|x_1=1, ..., h|x_n=1". With g = Th_k, h = Th_{k+1} this is
  Berkowitz's slice theorem (D = 1).
- Kardes's Lemma 5.1 is this lemma applied D times: the ceiling of the width-D window is the width-(D-1)
  window joined with a threshold, and its n restrictions are computed separately, one factor n per layer.
  So "Berkowitz extended layer by layer" gives exactly n^D [by hand].
- By Remark 1 the factor n per layer is the cost of computing the n restrictions G(x with x_i = 0),
  i = 1..n, of one window function G together. On one slice monotone and general size agree up to
  polynomials, so at D = 2 the question is close to: given a circuit of size s for f, how large is a
  circuit computing all n values f(x - e_i) at once? For arithmetic circuits all n partial derivatives cost
  O(s) (Baur-Strassen); I know no Boolean analogue [mem]. If that cost were O(s) and the argument iterated,
  windows would cost 2^(O(D)) poly. This is an upper-bound route only: other pseudo-complements may be
  cheaper.
- A D-slice generalization in print: I found none. Wegener, "More on the complexity of slice functions"
  (TCS 1986) relates the k-slice and the (k+1)-slice of one function (search snippet only, paper not read).
  Lokam's "2-slice functions" are slices at weight 2, a different notion (search snippet only).
- A superpolynomial monotone lower bound for a 2-layer window of a function with small general circuits
  would be new as far as I can tell, and is at least as hard as a superlinear bound for the "all deletions"
  problem above. I have no approach to it.

## 6c. Lean on the hub's circuit type [Lean]
lean/NegCircuit.lean (imports PEqualNP.Defs.CircuitLowerBounds and Mathlib; compiled 17 Dec, exit 0, no
warnings; axioms propext, Classical.choice, Quot.sound). It repeats the abstract bound and proves:
- SP348n.negComp_run: a gate list of the house Circuit type whose gates are AND, OR, NOT (any fan-in) with
  exactly r NOT gates computes, at every output wire, a function in NegComp r. Proof: cut at the first NOT
  gate; the gates before it are monotone (run_mono); replacing that gate by a constant gate (AND or OR of no
  inputs) gives a circuit with r - 1 NOT gates that agrees when the constant equals the gate's value.
- SP348n.circuit_drops_lt: for such a Circuit C on n inputs and any monotone sequence c of inputs, the number
  of i in [a, b) with C.eval (List.ofFn (c i)) = true and C.eval (List.ofFn (c (i+1))) = false is less than
  2 ^ (number of NOT gates). This is Markov's lower bound for real circuits of the hub.
lean/SortedInverter.lean (Mathlib only; compiled, exit 0; same axioms): SP348i.inv_spec: inv r s i = !s i
for every non-increasing s and i < 2^r - 1, where inv uses one Boolean negation per level, r in all. It is a
function, not a Circuit: the gate count and the embedding into the Circuit type are not formalized.
lean/LexChain.lean (Mathlib only; compiled, exit 0; axioms propext, Quot.sound): SP348l.lex_antitone: in the
sequential form (g i x z = monotone-in-x input of the i-th NOT gate, z = outputs so far), for x <= y the
vectors of the first r NOT outputs agree, or at the first difference x has true and y has false. This is
step (1) of Theorem A. Not formalized: that a hub Circuit has this sequential form, the threshold circuits
W_t and all size bounds.
Still open in Lean: the converse on the Circuit type (a function with fewer than 2^r drops has a Circuit
with r NOT gates; needs Markov's construction with shared NOT gates), Fischer's theorem with its size
bound, and Theorem A.

## 6e. What the merged hub library already has on NOT gates [read 17 Dec; statements and headers, not proofs]
I had not read this line before writing 6 and 6c. Read now: Defs/NotBracket.lean (header and definitions),
the theorem lists of Library/NotProfile{Composition,WeightBand,FirstDrop,PrescribedDrop,Block,Arity,Guard,
Extraction}.lean, the statements of L3397, L3398, L3402-L3406, and the statements of
Helpers/MarkedInversionRank.circuit_rank and Helpers/OrderedThresholdBank.decode.
- Markov's bound IS already there, as a helper: MarkedInversionRank.circuit_rank says that for a FanInTwo
  circuit C there is a monotone h into numbers below 2^(notCount C) such that for x <= y with h x = h y
  every wire true at x is true at y (inputs List.ofFn x ++ [false, true]). Its docstring: "The
  lexicographic number of NOT-driver bits is monotone and strictly rises whenever a wire falls". That is
  the level map of Theorem A and it implies the drop bound. So SP348n.circuit_drops_lt is not new to the
  hub in substance. What mine adds: unbounded fan-in AND/OR, plain inputs List.ofFn x, and the drop count
  stated directly. I added SP348n.fanInTwo_drops_lt, the same bound with NotBracket.notCount and
  MetaComplexity.FanInTwo (compiles, standard axioms).
- The sorted inverter IS already there, as circuits with a gate budget: OrderedThresholdBank.decode
  complements a bank of k < 2^b sorted thresholds with 4k + b gates and b NOT gates (reading of its
  signature Grow raw p q (4*k+b) b). SP348i.inv_spec is subsumed by it.
- Weight windows are there: NotProfileWeightBand.band f a w is f on weights a..a+w-1, false below, true
  above. This is the window F of Section 4, and band f j 1 is the slice. L3406 (majorityDrop) assumes all
  slices have monotone cost s and f has no monotone circuit of size cap (a recursion with factor q per
  halving), and concludes that some band split yields a function with a one-NOT circuit and no monotone
  circuit q times larger. Thin interpolation is the question L3406 leaves open: the monotone cost of
  band f a w for 1 < w, given cheap slices.
- L3397/L3398 are a composition step of the same kind as Kardes's Lemma 2.1: if h composed with f has a
  circuit with k+1 NOT gates and size s, then h has a monotone circuit of size s or f has one with k NOT
  gates; iterating h k times on n^(k+1) inputs with k NOT gates forces a monotone circuit for h. Kardes's
  recursive majority does the same with 2^(k+1) - 1 copies in place of n^(k+1) inputs. Both are
  subcube-fibre arguments in the sense of 6a [my reading of the statements].
- L3403/L3404 (firstDrop, prescribedDrop): a size gap between r NOT gates and none localizes to a gap
  between one NOT gate and none for some function on at most r more inputs.
Not on the hub as far as I saw: Markov's converse (6: negComp_of_noDrops, abstract only), the threshold
circuits of Theorem A with their size r(s+1), Proposition B, and the Kardes/Cruz parameters.
Amano-Maruoka: the coordinator reports that open hub question e9c0d8248a4f quotes their Theorem 3.2 (t NOT
gates give 2^(t+1) - 1 monotone functions whose boundaries cover those of f). That is another earlier form
of Theorem A (=>) [as reported to me; card and paper not read].
Consequences for the next Lean steps: Theorem A (<=) and Fischer's theorem should be built on
FiniteGateBank (Net, Grow) and OrderedThresholdBank.decode, not on my SortedInverter; Markov's converse on
the Circuit type should use decode for the shared NOT gates; statements should use Budget / notCount /
FanInTwo so they compose with L3397-L3406.

## 6d. The "all deletions" question [literature check 17 Dec: two web searches, nothing found either way]
Question AD. Given a circuit of size s over AND, OR, NOT for f on n bits, what is the least size A(f) of a
circuit with n outputs computing f(x with x_i set to 0) for i = 1..n? Trivially A <= n s.
Monotone slice version AD+. For a slice function G with monotone size t, what is the monotone size of the n
functions G(x with x_i set to 0)? This is the quantity in Jukna's Remark 1 for D = 2.
What I found: no Boolean analogue of Baur-Strassen, no conditional lower bound, no statement that it fails.
The searches returned only the arithmetic theorem (all partial derivatives of a size-s arithmetic circuit in
size O(s)) and unrelated sensitivity papers. So: not known to me to hold or to fail.
Why the arithmetic theorem does not transfer [by hand]: over F2 the change of a product under a flip of x_i
is D(ab) = Da b + a Db + Da Db. The last term makes the map from (Da, Db) to D(ab) non-linear, and the
reverse-mode accumulation behind Baur-Strassen needs linearity. The formal derivative of the F2-polynomial
computed by the circuit is linear, but it equals the flip only when the polynomial has degree at most 1 in
x_i, which a circuit need not respect (x_i^2 = x_i as a function, with formal derivative 0).
No fine-grained hypothesis is used here; given the reported refutations of ETH and SETH for fixed k, a
conditional bound for AD would have to name a hypothesis that still stands.

## 7. Next steps I would take
1. Thin interpolation at D = 2 and 3: is there a monotone circuit of size O(s + poly(n)) with no factor n
   per layer? Exact small cases by SAT on windows of small monotone functions.
2. Theorem A in Lean on the hub's circuit type, then Fischer's inverter.
3. A window lower bound with dense negatives (for instance complete (k-1)-partite graphs on s vertices,
   where colour-coding costs (k-1)^s), to see whether 2^(Theta(sqrt D)) or n^(Theta(D)) is the truth there.
