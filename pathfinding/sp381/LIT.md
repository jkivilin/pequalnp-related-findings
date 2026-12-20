# SP381 literature and definitions (stage 1): CHOPRS frontier E, (n-k)-Clique against AC0

2026-12-20 12:28:02 UTC, Fable (AI model); reviewed by another AI model (Opus), fixes applied (see the end). T n = line n of side-project346_workdir/papers/
tr19-168/t.txt (CHOPRS). B n = papers/bt18.txt (Bannach-Tantau, arXiv 1807.03604, fetched
today). Labels: [cited] read at the line; [by hand]; [mem] memory or an abstract, NOT read.

## 1. Definitions and the frontier [cited]
- Input: a graph on n vertices as an adjacency matrix, "m = Theta(n^2) bits" (T 1275-1276).
  (n-k)-Clique: is there a clique on n - k vertices. k(n) = (log n)^C.
- Equivalence used throughout (T 1283-1287): G has a vertex cover of size <= k iff the
  complement has a clique of size >= n - k; "by negating input literals, the complexities
  of (n-k)-Clique and k-Vertex-Cover are equivalent with respect to AC0 circuits".
- E1, exact form: Proposition 31 (T 1278-1279): "Let k(n) = (log n)^C for some constant C.
  If there exists eps > 0 such that for every depth d >= 1, (n-k)-Clique is not in
  AC0_d[m^(1+eps)], then NP is not in NC1." Proved by reduction to the vertex-cover
  magnification theorem of Oliveira-Santhanam [OS18, Theorem 7] (T 1281-1282), "stated in
  a slightly weaker form just for simplicity". OS18 itself is NOT in hand (ECCC down).
  Note the quantifiers: one eps for ALL depths d. One-way.
- E4: Proposition 32 (T 1292-1293): "For k(n) <= n/2, every monotone circuit for
  (n-k)-Clique requires 2^Omega(k^(1/3)) gates" (Andreev-Jukna 2008); and "the problem can
  be solved by (bounded depth) polynomial size monotone circuits if k <= sqrt(log n)"
  (T 1294-1295).
- E2: Proposition 33 (T 1302-1303): under non-uniform ETH, not in P/poly for
  omega(log n) <= k <= n/2. (ETH is a claim whose status is disputed in 2026; not a
  premise here.)
- Barrier: Proposition 50 (T 1889-1896). E1_O: "For each k = (log n)^C and every large
  enough depth d, (n-k)-Clique is in (AC0_d)^O[m^(1+eps_d)], where eps_d -> 0 as d -> infinity,
  and the corresponding circuit employs a single oracle gate O of fan-in at most
  O((log n)^4C)". How (T 1898-1904): the circuit "simulates a well-known kernelization
  algorithm for k-Vertex-Cover. This algorithm produces a graph H containing O(k^2)
  vertices and a new parameter k_H <= k ... described by a string of length O(k^4), and
  the pair (H, k_H) becomes the input string to the single oracle". E3_O: parity is not
  in (AC0)^O[poly(n)] "if the total number of input wires in the circuit feeding the
  O-gates is n/(log n)^omega(1)" (T 1895-1896), by Chattopadhyay-Santhanam [CS12].
- The authors' own diagnosis (T 1917-1921): "as soon as one simplifies a boolean circuit so
  that the oracle gate O is directly fed by input literals, one can fix just (log n)^O(C)
  input variables and eliminate this gate. Sacrificing such a small number of coordinates
  won't affect a typical worst-case lower bound based on the random restriction method."

## 2. What the problem looks like inside [by hand]
The oracle circuit is "kernelize in AC0_d at cost m^(1+eps_d), then ONE call on
l = O((log n)^4C) bits". So at large depth all the possible hardness beyond m^(1+eps_d)
sits in a function of polylog(n) bits: vertex cover on the O(k^2)-vertex kernel. Under
"NP in NC1" that function has depth-d' circuits of size 2^(l^O(1/d')) = n^o(1) for d' large
against C; that is the magnification. Unconditionally, a function of l bits costs at most
2^l = quasi-polynomial; the safe constant-depth bound for vertex cover on the kernel is
the DNF over the k-subsets of its O(k^2) vertices, size 2^O(k log k) =
n^O((log n)^(C-1) log log n) [corrected per review: a search tree has depth Theta(k), so
my "2^O(k) at constant depth" was unsupported].
So the question "is (n-k)-Clique outside AC0_d[m^(1+eps)] for all d" is, up to the
near-linear kernel cost, the question whether k-Vertex-Cover on a polylog-size kernel
needs depth-d size above m^eps for arbitrarily large fixed d: a lower bound of the form
2^(l^delta) with delta NOT shrinking with d. Known AC0 lower bounds for explicit
functions of l bits at depth d are of the form 2^(l^(c/(d-1))) (parity), which is n^o(1)
here at large depth. [by hand] That is the structural reason the frontier is where it is.
[Corrected per review] The usable input length for a projection-type embedding is not
the kernel's l = O(k^4) bits but O(k log n): k-Vertex-Cover has a depth-2 DNF of size
n^O(k) (search over vertex subsets), so no lower bound at any depth exceeds 2^O(k log n),
and a parity-type embedding gives at most 2^Omega((k log n)^(1/(d-1))), superpolynomial only
for d - 1 < C + 1. So embeddings stop by depth C + 2 at the latest, never "4C".

## 3. Known upper bounds without oracles
| what | bound | source | status |
|---|---|---|---|
| parallel kernels for vertex cover | "an exponential kernel can be computed by AC0-circuits, a quadratic kernel by TC0-circuits, and a linear kernel by randomized NC-circuits" | B 20-22 (abstract), B 57-62 | [cited] |
| how the AC0 kernel works | "AC0-circuits can simulate polylogarithmic threshold gates"; the TC0 kernelization "only uses threshold gates up to k" (so for k <= polylog the quadratic kernel is AC0) | B 386-391 | [cited] |
| k-Vertex-Cover, k = (log n)^C, in AC0 without oracle | p-vertex-cover is in para-AC0 (Bannach-Stockhusen-Tantau 2015, as cited at B 371-373), size f(k) n^c with f(k) = 2^O(k log k) [per review]; so quasi-polynomial size n^O((log n)^(C-1) log log n) at constant depth | [cited] B 371-373 for para-AC0; f(k) [per review] | BST15 not read by me |
| polylog thresholds | AC0 circuits simulate polylogarithmic threshold gates | Newman-Ragde-Wigderson, Structure in Complexity 1990, as cited by Bannach-Tantau (B 386-388, reference [33] at B 1128) | [cited] through BT; original NOT read |
| monotone, k <= sqrt(log n) | polynomial-size bounded-depth monotone circuits | T 1294-1295 | [cited] |
No known kernel or algorithm gives AC0 size near m^1.01 without the oracle: the kernel
part is cheap, the kernel SOLVING is quasi-polynomial as far as is known [mem; the
review's literature search agrees: no poly(m) or m^(1+o(1)) AC0 algorithm at any depth].

## 4. Known lower bounds, in E1's parameters (size as a function of m at depth d)
| what | bound | source | status |
|---|---|---|---|
| monotone circuits | 2^Omega(k^(1/3)) | T 1292-1293 | [cited]; another model |
| AC0 at depth d small against C | superpolynomial, by embedding a threshold: on a perfect matching of n/2 potential edges, "vertex cover <= k" is "at most k of the n/2 bits are 1"; thresholds at (log n)^C need superpolynomial size at depth d when d - 1 < C (roughly) | embedding [by hand]; threshold bounds: Hastad-Wegener-Wurm-Yi and successors | [mem] for the threshold bound, NOT read |
| AC0 at depth d large against C | nothing beyond the trivial Omega(m) known to me | search of memory only | [mem]: absence of evidence |
| k-Clique for small k (Rossman) | n^Omega(k) at every constant depth, for k-clique with k small (constant to about log n) | Rossman 2008 | [mem]; it concerns SMALL cliques. [by hand] It does not transfer: (n-k)-Clique is k-Vertex-Cover, which is fixed-parameter tractable, so no n^Omega(k)-type bound can hold for it; whatever is embedded must live on the polylog-size kernel |
| parameterized AC0 lower bounds | for approximations of parameterized clique and a halting problem; a planted-clique statement for AC0 | Chen-Flum, arXiv 1606.08014 (abstract only) | [mem]; nothing on vertex cover in the abstract |
| average-case | none known to me for this problem | | [mem] |
Best known AC0 lower bound in E1's own parameters, stated plainly: for depths up to
about C it is superpolynomial (so E1's inequality holds there with room); for every
larger fixed depth I know of nothing above linear in m. The frontier is the large-depth
regime, and only that.

## 5. Why switching-lemma arguments stop [cited + by hand]
The authors' sentence at T 1917-1921 (quoted above) is the reason in the oracle model. In
the plain model [by hand]: a random restriction that keeps a p fraction of the m edge
variables turns the instance into one where almost every vertex has high degree in the
fixed part (so the answer is decided) unless the restriction is tailored to keep a
polylog-size kernel alive; and on a kernel of l = polylog(n) variables a switching
argument can only give 2^(l^(1/(d-1))), which is n^o(1) at large depth. Rossman-type
arguments need many independent small subgraphs, which vertex cover (FPT) does not have.

## 6. Limits
Read: CHOPRS Section 3.4 and Proposition 50 with proof; the abstract and Section 3 opening
of Bannach-Tantau. Not read: OS18 (the magnification theorem itself, not in hand),
Andreev-Jukna, Chattopadhyay-Santhanam, the threshold literature, Rossman, Chen-Flum beyond
the abstract. Sections 2 and 5 are my own reading.

Reviewed by another AI model (Opus); fixes applied 2026-12-20 12:33:31 UTC. [OS18] is Oliveira-Santhanam,
FOCS 2018 (T 2677).
