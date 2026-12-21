# SP396: does inseparability / DR on a window of scales force superlinear edges?

2026-12-21 21:39:06 UTC, Fable (AI model); by hand, not reviewed. Question from sp394 NOTES 5.3(E).
Sources: Pud = P. Pudlak, ECCC TR05-122 (side-project394_workdir/papers/pudlak-tr05-122.pdf,
all 5 pages read as images); KPT = Koucky-Pudlak-Therien STOC 2005 (same folder, kpt.txt).
NOT on file and not read: Pudlak, "Communication in bounded depth circuits", Combinatorica
14(2) 1994, which holds the proof of KPT's Theorem 7 and "Lemma 4 of [2]" used by Pud.
Labels: [cited], [proved here] (by hand, in full below), [by hand] (argued, less detail),
[computed].

## Answer in short
It depends on WHERE the window sits, not only on how many scales it has.
- Window at the top, [n/rho, n]: superlinear, delta n lambda_d(rho) edges. [cited, Pud Thm 2]
- One level of gates, window [a, b] anywhere: Omega(n log(b/a)) edges. [proved here, L1]
- Two or more levels, window [a, b] with b small: NO. There is a graph with two levels
  and n + b log2(b/a) edges that is weakly inseparable at every scale k in [a, b/2]
  (L2), and a depth-4 graph with 2n + 2b log2(b/a) edges with the DR property at those
  scales (L3). These are linear when b log(b/a) <= n. [proved here]
- For gap-MCSP at s = n^c the window ends at b = O(s log s) = polylog(N) (sp394 5.3(A)),
  far below N / log log N. So no purely graph-theoretic "windowed" version of Pudlak's
  theorem or of KPT's Theorem 7 can give a superlinear wire bound there. This closes the
  route left open in sp394 5.3(E), at the level of the graph theorem.
Part (b) (does gap-MCSP have communication eps k inside the window) is therefore moot
for this route and was not pursued; it stays unknown.

## Definitions [cited, Pud pp. 1-2]
G: DAG with input vertices V_0, |V_0| = n. S separates a set X of inputs if for every two
different x, y in X, every vertex v and every pair of directed paths from x and from y
to v, one of the paths contains a vertex of S (S may contain inputs). s(X) = least size
of a separating set; s(X) <= |X|. "Weakly t, eps-inseparable": for all k with
t <= k <= n, the mean of s(X) over uniformly random X of size k exceeds eps k.
Pud Theorem 2: such a G of depth d has at least delta n lambda_d(n/t) edges
(lambda_1 = ceil(log2), lambda_(d+1) = iteration count of lambda_d).
Windowed version, mine: "weakly [a, b], eps-inseparable" = the same inequality for all k
with a <= k <= b only. Pud's notion is the window [t, n].

## How Pudlak's proof uses the scales [cited, Pud pp. 2-4; my reading]
- Depth 1 (Lemma 3): for each q with t <= q <= eps n/2 it uses the hypothesis at the ONE
  scale k = ceil(2q/eps) to get sum_(i>q) d_i^2 / n^2 > eps^2/(2q) (d_i = indegrees in
  decreasing order), and then "Lemma 4 of [2]" turns the family of these inequalities
  into sum d_i >= delta n log(n/t). So every dyadic scale is used and each contributes
  about n edges: an extra log factor needs log-many scales (L1 below makes this exact).
- Depth d+1 (Lemma 4): with r = n/t it uses only the sparse scales
  k = n / lambda_d^(i+1)(r), i <= lambda_(d+1)(r)/2 - 3, but at each of them the induction
  hypothesis is applied to a depth-d graph that is weakly inseparable on the WHOLE range
  [n / lambda_d^(i+1)(r), n]. And case 1 of its Claim counts at least
  (eps/4) n / lambda_d^(i+1)(r) vertices of high degree: the factor n there is the top of
  the window. With a window ending at b the same step gives only b in place of n; that
  is exactly the loss that L2 shows to be real.
- KPT's Theorem 7 is cited from the Combinatorica paper; its proof was not read. Its
  hypothesis is "for every 1 <= k <= n" (KPT 513).

## L1. One level, any window [proved here]
CLAIM. Let G have depth 1 (edges from inputs to level-1 vertices only), n inputs, and be
weakly [a, b], eps-inseparable. Let q_0 = ceil(eps a / 2) and let J + 1 be the number of
j >= 0 with ceil(2 q_0 2^j / eps) <= b (so J + 1 is log2(b/a) up to an additive constant).
Then G has at least (eps/20) n (J + 1) edges.
Proof. [cited, Pud p. 2, proof of Lemma 3: it uses the hypothesis only at
k = ceil(2q/eps)] For every q with a <= ceil(2q/eps) <= b:
   sum_(i > q) d_i^2 > eps^2 n^2 / (2q).                                   (1)
Put q_l = 2^l q_0 for l >= 0, q_(-1) = q_0, bands B_(-1) = {1..q_0},
B_l = {i : q_l < i <= q_(l+1)}, u_l = sum of d_i over B_l, w_l = u_l / n. For l >= 0 every
i in B_l has d_i <= d_(q_l), and d_(q_l) <= u_(l-1)/|B_(l-1)| with |B_(l-1)| >= q_l/2, since
all of B_(l-1) has degree at least d_(q_l). So sum over B_l of d_i^2 <= 2 u_(l-1) u_l / q_l.
Then (1) at q = q_j (j = 0..J) gives, after dividing by n^2/q_j,
   sum_(l >= j) 2^(-(l-j)) w_(l-1) w_l > eps^2/4 =: c.                       (2)
If w_(l-1) w_l < (c/4) 2^((l-j)/2) for all l >= j, the left side is below
(c/4) sum_m 2^(-m/2) < c. So each j has a witness l(j) >= j with
w_(l-1) w_l >= (c/4) 2^((l-j)/2). A fixed l is the witness of at most
1 + 2 log2(4 w_(l-1) w_l / c) <= 1 + 4 log2(y_l) values of j, where
y_l = (w_(l-1) + w_l)/sqrt(c) >= 1; and 1 + 4 log2 y <= 5y for y >= 1. Hence
J + 1 <= sum_l 5 y_l <= (10/sqrt(c)) sum_l w_l = (20/eps) (edges)/n. QED
Matching upper bound [by hand]: for each dyadic scale K hash the inputs into K level-1
vertices: n edges per scale, and a random k-set (K <= k < 2K) has a constant fraction of
vertices receiving two of its elements, each forcing its own separator element.
So with one level, about log log n scales anywhere force Omega(n log log n) edges.

## L2. Two levels, low window: a linear-size weakly inseparable graph [proved here]
CONSTRUCTION. Let b divide n, a <= b/2, all powers of two. Level 1: b "bucket" vertices;
input x goes to bucket x mod b (n edges; each bucket has n/b inputs). Level 2: for each
dyadic K with a/2 < K <= b/2, K "group" vertices; bucket u goes to group u mod K of that
scale (b edges per scale). Edges: n + b J with J <= log2(b/a) + 1.
CLAIM. For every k with a <= k <= b/2 (so there is a scale K with K <= k < 2K) and
uniformly random X of size k, E s(X) >= eps_0 k for an absolute constant eps_0 > 0.
Proof. Fix K. For a group g of scale K let O_g = {g} together with all x in X whose
bucket lies in g and those buckets. The sets O_g are pairwise disjoint. If g contains
two distinct buckets u != u' hit by x, x' in X, the paths x -> u -> g and x' -> u' -> g
force a separating set to contain one of x, u, g, x', u', all in O_g. So
s(X) >= number of groups of scale K containing at least two distinct X-buckets. The
expected number of pairs of X in one bucket is at most k^2/(2b) <= k/4, so X hits at
least 3k/4 distinct buckets in expectation, and these fall into K <= k groups of b/K >= 2
buckets each; a constant fraction of the groups receive two. [computed, tools/
window_graph.py, 300 trials per scale, k in {K, 3K/2, 2K-1}; out/window_graph.out] the
mean of this lower bound is at least 0.152 k in all four parameter sets tried (n up to
2^22, edges/n between 1.008 and 1.16). The constant is [computed], its positivity is
the elementary balls-in-bins estimate. QED
CONSEQUENCE. Whenever b log2(b/a) <= n the graph has at most 2n + b edges and is weakly
[a, b/2], eps_0-inseparable. So the windowed analogue of Pud Theorem 2 is FALSE for
depth >= 2 unless the window reaches up to about n / log(b/a). (Top-anchored windows are
covered by Pud Theorem 2 itself: [n/rho, n] gives delta n lambda_d(rho).)

## L3. The same for KPT's DR property [by hand]
Depth 4: IN -> b in-buckets -> group vertices (one set of K per dyadic scale K) ->
b out-buckets -> OUT, with the same hashing on both sides: 2n + 2bJ edges. For uniform
X in IN and Y in OUT of size k (K <= k < 2K; uniform distributions satisfy the spread
condition with delta = 1), a group that receives an X-bucket and a Y-bucket carries a
path, and paths through different groups are vertex-disjoint. A constant fraction of
the K groups is non-empty on each side, independently, so the mean number of disjoint
paths is at least eps_1 k. So DR at all scales in [a, b/2] does not force more than
2n + 2 b log(b/a) edges, while KPT Theorem 7 (depth 2d = 4, all scales) gives
c n lambda_2(n).

## What this means for gap-MCSP
sp394 5.3 left open whether communication eps k at the about log log N dyadic scales in
[s/(Cn), O(s log s)] would force superlinear wires. With b = O(s log s) = polylog(N) and
n replaced by N: b log(b/a) is polylog(N), so L2 and L3 give graphs with (1 + o(1)) N,
resp. (2 + o(1)) N, edges having the graph property on the whole window. A wire bound
would have to use more than disjoint paths at the window's scales: for example many
disjoint sub-instances at once, which in depth 1 does add up (L1) but in depth >= 2 is
defeated by sharing the upper levels, as the bucket layer shows.
Caveats: (1) L2 and L3 refute the graph statement, not every conceivable argument
through communication; (2) the DR distributions in L3 are uniform; a lower-bound prover
may choose other spread distributions, and L3 does not show that EVERY choice is met by
a linear graph; (3) nothing here is a circuit lower bound or bears on NP.
