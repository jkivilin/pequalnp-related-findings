# SP440 PROOF: Nechiporuk lower bounds for MKTP / MKtP at small thresholds

2026-12-22, executor claude-opus-5-5 (AI model), following PLAN.md (Fable). Version 2 (v1: PROOF-v1.md),
with the fixes from the independent review.
Status: AI-proved, AI-reviewed (two rounds), not refereed. An adaptation of CHMY's argument by padding; not MCSP;
implies nothing beyond itself.
T1, T2, T3 are proved for (C_lo log n) <= theta <= n - (C_hi log n). The KT results use one convention about the
universal machine, of the same kind CHMY use (assumption (A_KT), Section 3). The Kt results need no such
convention. Kill condition not met: no step needs theta near n, and G2 did not find the statement.
Novelty scope: "not found in the literature searched" is claimed only for deterministic, nondeterministic and
parity branching programs. For U2-formulas, OPS Thm 1.3 is stronger at polylog thresholds (Section 6). The
B2-formula corollary (Corollary G) carries no novelty claim.

Labels: [proved here], [quoted: source, place], [assumed]. log = log2. n = input length (the plan's N).
WHAT IT IS NOT: no MCSP result, no hardness-magnification consequence, not a path to P != NP (Section 7).

## 0. Sources (all read as text via pdftotext; untrusted copies)
- [CHMY-S] Cheraghchi, Hirahara, Myrisiotis, Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds
  for MCSP", STACS 2021, LIPIcs 187, art. 23. Text: side-project436_workdir/papers/chmy.txt (drops PDF). Its Section 4
  is the same text as rev436/dl/nsf2.txt (NSF copy) up to layout.
- [CHMY-F] full version as downloaded: rev436/dl/nsf1.pdf (27 pp., PDF created 2024-12-09), Section 6, pp. 20-22:
  Def 46, Thm 47, Thm 48, Lemma 49, Lemma 50, Cor 51 = STACS Def 24, Thm 25, Thm 26, Lemma 27, Lemma 28, Cor 29,
  same wording; Thm 47 adds one sentence: "In both of these results the value of m is n/O(log n)."
- [BGMS] Beame, Grosshans, McKenzie, Segoufin, "Nondeterminism and an abstract formulation of Nečiporuk's lower
  bound method", arXiv 1608.01932v1. Fetched to scratchpad ex440/bggms/.
- [Shen] A. Shen, "Around Kolmogorov complexity: basic notions and results", arXiv 1504.04955v1. Fetched to
  scratchpad ex440/shen/.
- [OPS] Oliveira, Pich, Santhanam, "Hardness magnification near state-of-the-art lower bounds", ToC 17(11), 2021.
  Text: rev436/dl/ops.txt. The 2018 preprint (rev440/dl_hm/hm.txt, dated September 8, 2018) has the same theorems
  numbered 1-5: preprint Thm 2 = ToC Thm 1.2, preprint Thm 3 = ToC Thm 1.3, same statements.
- [MMW] McKay, Murray, Williams, "Weak lower bounds on resource-bounded compression imply strong separations of
  complexity classes", STOC 2019. Text: rev436/dl/mmw.txt.
(rev436/, rev440/, ex440/ are local scratch directories holding the downloaded papers.)

## 1. Statements

Notation. For theta: N -> N, MKTP[theta] maps x in {0,1}^n to 1 iff KT(x) <= theta(n) (Q1).
Gap-MKTP[theta, theta+g]: YES = {KT(x) <= theta(n)}, NO = {KT(x) > theta(n) + g(n)}. MKtP[theta] and
Gap-MKtP[theta, theta+g]: the same with Kt (Q6). A branching program (BP) computes a promise problem if it accepts
every YES and rejects every NO instance [assumed: standard convention]. BP models and size (number of non-sink
states) as in BGMS (Q3). r_V(F) = number of distinct sub-functions of F on V (all assignments to [n] \ V).

Constants. a, e0, e1, e2 >= 1 depend only on the fixed machines and encodings (Section 4.0);
b := a + e0 + e1 + e2 + 4, D := a/2 + b + 4. For a gap g(n) >= 0 (g = 0 for the exact problems):
  s(n) := b log n + g(n),   v(n) := 2 ceil(s(n)) + 2   (so 2 s + 2 <= v <= 2 s + 4).

**Theorem A (T1).** [proved here; KT case under (A_KT)] Let n >= 2, F = MKTP[theta]_n or MKtP[theta]_n, and
    (a + 2b) log n + 5 <= theta(n) <= n - 4 b log n - 8.
Then for every interval V of v = v(n) consecutive positions (g = 0) there are restrictions rho^1, rho^2, ... of
[n] \ V, at least 2^(theta/2 - D log n) of them, inducing pairwise different sub-functions of F on V. All of them
are 0 outside the first L = theta - ceil(a log n) positions of [n] \ V. In particular r_V(F) >= 2^(theta/2 - D log n).

**Theorem B (T2).** [proved here from Theorem A and Nechiporuk (Q2)] There are absolute constants k1, k2 > 0 such
that for n >= 2 and
    4 D log n <= theta(n) <= n - 4 b log n - 8,
every deterministic BP computing MKTP[theta]_n or MKtP[theta]_n has size >= k1 n theta / (b log n log theta), and
every nondeterministic or parity BP computing one of them has size >= k2 n sqrt(theta) / (b log n). The
nondeterministic / parity bound also holds in the explicit form m (sqrt(theta/8) - 1), m = floor(n/v) (from BGMS).

**Theorem C (T3).** [proved here] Let g(n) >= 0 and
    4 D log n + 4 g(n) <= theta(n) <= n - 4 (b log n + g(n)) - 8.
Every deterministic BP computing Gap-MKTP[theta, theta+g] or Gap-MKtP[theta, theta+g] has size
>= k1 n theta / ((b log n + g) log theta). Every nondeterministic or parity BP computing one of them has size
>= k2 n sqrt(theta) / (b log n + g). For g = c log n these are the bounds of Theorem B, with constants depending on c.
Which variants: MKTP exact and gap under (A_KT); MKtP exact and gap with no assumption. The gap may grow up to
theta/4 - D log n with the stated loss.

**Proposition D (ceiling of the method; the standard sparsity cap, not a new result).** [proved here for
completeness] At most 2^(theta+1) strings are YES, and that caps the sub-function count. This is the same counting as the
argument behind "Nečiporuk gives at most n^2/log^2 n" (CHMY Thm 4 discussion, BGMS Thm 6.4), with the YES count 2^(theta+1) in place of 2^(n-|V|).
For every V subset of [n]: r_V(MKTP[theta]_n) <= 2^(theta+1),
and r_V(MKtP[theta]_n) <= (theta+1) 2^(theta+1) + 1. Hence for every partition of [n] into blocks (blocks with
r_i < 16 counted as contributing at most 2), with T := theta + 1 (Kt: T := theta + log(theta+1) + 2):
    sum_i log r_i / log log r_i <= n max(2, T / (log T - 1)^2),    sum_i sqrt(log r_i) <= n max(1.5, sqrt(T) / (log T - 1)).
So sub-function counting can give at most O(n theta / log^2 theta) (deterministic) and O(n sqrt(theta) / log theta)
(nondeterministic, parity) for MKTP[theta]. The same caps apply to every gap version, since MKTP[theta] itself is
a total function consistent with Gap-MKTP[theta, theta+g].

**Corollary E (displays).** [proved here from Theorems B, D] For theta = (log n)^d, d > 1 constant, n large:
deterministic Omega(n (log n)^(d-1) / (d log log n)); nondeterministic and parity Omega(n (log n)^(d/2 - 1)), which is
superlinear iff d > 2. Ceiling: O(n (log n)^d / (d log log n)^2) and O(n (log n)^(d/2) / (d log log n)). Theorem B
is below the ceiling by a factor Theta(log n / (d log log n)). For theta = n^beta, 0 < beta < 1: Omega(n^(1+beta) / (beta log^2 n))
and Omega(n^(1+beta/2) / log n). These match the ceiling up to factors depending only on beta.

**Proposition F (easy upper bound).** [proved here] MKTP[theta]_n has a deterministic BP of size <= n 2^(theta+1) + 2.

**Corollary G (B2-formulas; no novelty claim).** [proved here from Theorem A / Lemma 4.6 and the formula
Nečiporuk function quoted in Q3' (secondary source)] In the ranges of Theorems B / C, every formula over the
full binary basis B2 computing MKTP[theta]_n or MKtP[theta]_n, or one of their gap versions with gap g, has at least
n theta / (96 (b log n + g)) non-constant leaves. That is Omega(n theta / log n) for g = O(log n). Compare OPS
Thm 1.2(2) (B2-formulas N^(2-eps) at threshold N^(1-delta), via a PRG) and OPS Thm 1.3 (U2-formulas, Section 6).
Not searched separately for B2-formulas.

## 2. Imports, quoted and located

Q1 [quoted: CHMY-S Def 24, p. 23:14; = CHMY-F Def 46, p. 20] "Let U be an efficient universal Turing machine. For a
string x ∈ {0,1}*, the KT-complexity of x is defined as follows. KT(x) := min{|d| + t | U^d(i) outputs x_i in
time t for every i ∈ [|x| + 1]}. Here we define x_i as the ith bit of x if i <= |x| and ⊥ otherwise. For a
threshold θ : N -> N, we denote by MKTP[θ] the problem of deciding whether KT(x) <= θ(|x|) given a string
x ∈ {0,1}* as input."

Q2 [quoted: CHMY-S Sec. 4 and Thm 25, pp. 23:14-23:15; = CHMY-F Thm 47, p. 20] Setup: "we partition the input
variables [n] into disjoint blocks V_1, ..., V_m, where |V_i| = v for each i ∈ [m] and n = vm. ... For each
i ∈ [m], we define c_i(f) to be the number of distinct functions f↾ρ such that ρ : [n] -> {0,1,*} is a restriction
with ρ^(-1)(*) = V_i." "Theorem 25 (Nečiporuk [32]; cf. [24, Theorem 15.1]). The size of a branching program
computing f is at least Ω(Σ_{i=1}^m log c_i(f) / log log c_i(f)). The size of a non-deterministic branching
program or a parity branching program computing f is at least Ω(Σ_{i=1}^m sqrt(log c_i(f)))."
(Math re-typeset from the PDF text. Read as: the Ω constants are absolute [assumed: standard reading].)

Q3 [quoted: BGMS] Def 2.5-2.8 (pp. 7-8): an NBP is (X, s, t0, t1, A0, A1, var) with var labelling each non-sink
vertex by a variable; on input a the arcs are A[a] = {(u,w) ∈ A0 : a_var(u) = 0} ∪ {(u,w) ∈ A1 : a_var(u) = 1};
f(a) = 1 iff P[a] has a path s -> t1 (parity BP: an odd number of such paths); deterministic iff (X, A0 ∪ A1) is
acyclic and A0, A1 each have exactly one out-arc per non-sink vertex; size = "the number of non-sink states".
Prop 2.2 (p. 4): "Let V ⊆ [n] and W ⊆ V such that for all i ∈ W, f does not depend on x_i. Then for V' = V \ W,
r_V(f) = r_V'(f)." Lemma 2.1 (p. 4): "r_V(f) <= min{2^(2^|V|), 2^(n-|V|)}". Lemma 3.1 (p. 9): "For any n ∈ N, for
any n-ary Boolean function f on V that depends on all its inputs and any partition V_1, ..., V_p of V we have
NBP(f) >= Σ_{i=1}^p max{|V_i|, min{s ∈ N | N_sem(|V_i|, s) >= r_Vi(f)}}" (same for parity BPs with ⊕_sem).
Prop 3.3 (p. 11): "The function on N>0 -> N given by m ↦ ceil(sqrt(½ log2 m) - 1) is a simple Nečiporuk
function for NBP and for ⊕BP", i.e. (Def 3.1) Σ_i max{...} >= Σ_i ceil(sqrt(½ log r_Vi(f)) - 1).
Thm 6.4 (p. 23): any Nečiporuk bound for NBP or ⊕BP is O(n^(3/2) / log n).
Q3' [quoted: BGMS p. 13, a secondary citation; the primary source (Jukna, Boolean Function Complexity, Thm 6.16)
was not read] "the well-known Nečiporuk bounding function of m ↦ ¼ log2 m (see e.g. [7, Theorem 6.16])" for BFs.
BFs are binary formulas over all two-input gates, i.e. B2 (Def 2.9, p. 8), with size "the number |φ| of non-constant
leaves" (Def 2.10, p. 9). By Def 4.1 (p. 14), a Nečiporuk function b satisfies "for any n-ary Boolean function f and
any partition V_1, ..., V_p of [n], we have M(f) >= Σ_{i=1}^p b(r_Vi(f))". So L(f) >= ¼ Σ_i log r_Vi(f).

Q4 [quoted: CHMY-S p. 23:15, properties used for Thm 26, and footnote 7] "2. For any strings ρ_1, ..., ρ_m ∈ {0,1}^v
such that there exist distinct indices i ≠ j ∈ [m] such that ρ_i = ρ_j, we have KT(ρ_1 ⋯ ρ_m) <= (m - 1)·v +
O(log n). This is because each bit of the string ρ_1 ⋯ ρ_m can be described by the strings {ρ_1, ..., ρ_m} \ {ρ_j}
and the index j ∈ [m] in time O(log n)." Footnote 7: "Here we assume that the universal Turing machine is
efficient. If the universal Turing machine is slower and the time is polylog(n), we obtain a branching program
size lower bound of n^2/polylog(n)."

Q5 [quoted: Shen] Thm 1 (p. 3): "There exists an decompression algorithm U which is asymptotically not worse than
any other algorithm V", where "U is asymptotically not worse than ... V if C_U(x) <= C_V(x) + C for come constant C
and for all x"; C(x) := C_U(x). Thm 2 (p. 4): "(a) C(x) <= |x| + O(1)." "(c) For every computable function f there
exists a constant c such that C(f(x)) <= C(x) + c (for every x such that f(x) is defined)." Sec. 11 (pp. 9-10):
"We define complexity C(x, y) of pair of strings as C([x, y])" for a computable injective pairing, and
"C(x, y) = C(y, x)" (up to O(1)). Thm 8 (p. 10): "C(x, y) <= C(x) + 2 log C(x) + C(y) + O(1)", followed by
"Of course, p and q can be exchanged". Sec. 12 (pp. 10-11): C_D(x|y) = min{|p| : D(p, y) = x} for a fixed optimal
conditional decompressor D (Thm 9). Thm 11 (p. 12): "C(x, y) = C(x|y) + C(y) + O(log C(x) + log C(y))."

Q6 [quoted: OPS Def 2.1, 2.2, p. 10] "Kt(x) denotes the minimum of |<M>| + |a| + ceil(log t_M(a)) over pairs (M, a)
such that the machine M outputs x when it is given the input string a." Gap-MKtP[s1, s2]: "YES_N = {x ∈ {0,1}^N |
Kt(x) <= s1(N)}, and NO_N = {x ∈ {0,1}^N | Kt(x) > s2(N)}."

Q7 [quoted, for comparison only: CHMY-S Thm 4 p. 23:4; Thm 26, Lemma 27 p. 23:15; Lemma 28, Cor 29 p. 23:16]
Thm 4: "The size of a branching program computing MKTP is at least Ω(N^2/log^2 N). The size of a non-deterministic
branching program or a parity branching program computing MKTP is at least Ω(N^1.5/log N)." Thm 26: "Let
f : {0,1}^n -> {0,1} be MKTP[θ] on n-bit inputs for θ := n - 3c log n - 4, where c > 0 is a universal constant.
Then, for every i ∈ [m], it holds that c_i(f) = 2^Ω(n)." Lemma 28: "Let ρ' ∈ R be an arbitrary restriction and
define θ := n - v + c log n. If f↾ρ ≡ f↾ρ', then K(ρ_i | ρ') <= 2c log n + 1 for any i ∈ {2, ..., m}."
Cor 29: "For any P ⊆ R such that |P| < 2^(n/3-1), there exists a restriction ρ such that ρ ∈ R and f↾ρ ≢ f↾ρ'
for any ρ' ∈ P." The proof below follows this structure.

Q8 [quoted, for positioning only]
- OPS Thm 1.3 (ToC p. 5; preprint Thm 3, p. 5): "For every constant 0 < α < 2 there exists C > 1 such that
  Gap-MKtP[Cn^2, 2^((α/2)n-2)] ∉ U2-Formula[N^(2-α)]", where N = 2^n is the input length. So the thresholds are
  [C log^2 N, N^(α/2)/4].
- OPS Thm 1.2 (ToC p. 5): "For every ε > 0 there exists δ > 0 for which the following results hold: ...
  2. Gap-MKtP[2^((1-δ)n), 2^(n-1)] ∉ B2-Formula[N^(2-ε)]. 3. Gap-MKtP[2^((1-δ)n), 2^(n-1)] ∉ BP[N^(2-ε)]."
  Proof via OPS Thm 5.8 (p. 29), item "There is an explicit generator G_BP : {0,1}^r -> {0,1}^N using a seed of
  length r = s^(1/2+o(1)) that s^(-c)-fools the class BP[s(N)]".
- OPS Thm 1.1, item 7 (ToC p. 5): "If ... Gap-MKtP[2^(βn), 2^(βn) + cn] ∉ BP[N^(2+ε)], then EXP ⊄ BP[poly]."
- MMW Thm 1.7 (STOC'19, PDF p. 4), "Let p(N) >= log(N) be time constructible." Among its items: "If MKTP[p(N)] is
  not solvable by a poly(p(N))-space streaming algorithm with poly(p(N)) update time, then P ≠ NP." "If MKTP[p(N)]
  does not have N · poly(p(N))-size O(log(N))-depth circuits, then NP ⊄ NC1." "If MKtP[p(N)] does not have
  N · poly(p(N))-size O(log(N))-depth circuits, then EXP ⊄ NC1." (MMW's KT is "description length c ... given i,
  prints the i-th bit of x in at most t steps, where c + t <= p(N)".)

## 3. Assumptions
(A_KT) [assumed; the same kind of convention as Q4 and its footnote 7] There is a constant a >= 1 such that for
every n >= 2 and every padded string x = x(rho_k, rho) of Section 4.1: KT(x) <= L + a log n.
Why it is the convention of Q4: take d = (fixed program, self-delimiting header (n, s, v, L, (k-1)v), the L data
bits). On index i the program outputs ⊥ if i = n+1; d[h + (k-1)v + (i-s)] if s <= i < s+v; otherwise it sets
p = i (i < s) or p = i - v (i >= s+v) and outputs d[h + p - 1] if p <= L, else 0. That is: reading the O(log n)-bit
header from d, O(1) comparisons and additions of O(log n)-bit numbers, and one lookup in d. Q4 needs the same:
the parameters (j, v), one lookup, and a block index (a division by v = 4c log n + 4). So (A_KT) asks no more of U
than CHMY do. Not proved for any concrete machine. If the per-bit time is T(n) >= log n, for example
T = Theta(log^2 n) when the header is read through an index tape, see Remark 4.9.
(A_U) [assumed: standard] U in Q1 is a fixed machine, and U^d(i) is an effective computation from (d, i); so
d -> x is partial computable.

## 4. Proof

4.0 Constants. a: max of (A_KT) and Lemma 4.2. e0: Lemma 4.3. e1, e2: Lemma 4.4. b, D, s, v as in Section 1.
Always n >= 2, so log n >= 1, and b >= 4.

4.1 Padded strings. [proved here: definitions] Fix n, theta, g, v = v(n), an interval V = [s, s+v-1], and
L := theta - ceil(a log n). Assume v <= L <= n - 2v (Lemma 4.7 gives this from the ranges of Section 1).
tau := floor(L/v) >= 1. Let pi(1) < pi(2) < ... list [n] \ V. For rho in {0,1}^L and y in {0,1}^v let
x(y, rho) in {0,1}^n have y on V, rho_p at pi(p) for p <= L, and 0 elsewhere. For k <= tau let
rho_k := rho[(k-1)v+1 .. kv] (the k-th full data block). F_rho(y) := F(x(y, rho)) is a sub-function of F on V.
Remark: there may be one partial data block (L - tau v < v bits). It is needed. The NO side (Lemma 4.5) needs
theta - |data| <= v/2 - Omega(log n), while tau v alone can fall short of theta - a log n by up to v - 1. This
is a deviation from the plan's "tau v about theta".

Lemma 4.1 (YES side, KT). [proved here from (A_KT)] For all rho and k <= tau: KT(x(rho_k, rho)) <= theta.
Proof. KT <= L + a log n = theta - ceil(a log n) + a log n <= theta. ∎

Lemma 4.2 (YES side, Kt). [proved here from Q6] There is a constant a_t with Kt(x(rho_k, rho)) <= L + a_t log n.
Proof. A fixed machine M takes input a = (self-delimiting n, s, v, L, k) followed by rho, and prints x(rho_k, rho)
by the rule of (A_KT) for i = 1..n. That takes poly(n) steps. So |<M>| = O(1), |a| = L + O(log n),
ceil(log t_M(a)) = O(log n). Set a := max(a_KT, a_t). ∎

Lemma 4.3 (C below KT, Kt). [proved here from Q5 Thm 1, (A_U)] There is e0 such that for all x in {0,1}^n:
C(x) <= KT(x) + e0, and if Kt(x) <= n then C(x) <= Kt(x) + 2 log n + e0.
Proof. Let V1(d) run U^d(1), U^d(2), ... until ⊥ and output the bits. This is partial computable, and V1(d) = x
whenever d is a KT-witness for x. So C_V1(x) <= |d| <= KT(x), and Thm 1 gives C(x) <= KT(x) + O(1). Let
V2(m' 01 m a) := the output of the machine coded by m on input a, where m' is bin(|m|) with each bit doubled.
For a Kt-witness (M, a): C_V2(x) <= |<M>| + |a| + 2 log(|<M>| + 1) + 4 <= Kt(x) + 2 log(n+1) + 4. ∎

Lemma 4.4 (NO-side chain). [proved here from Q5 Thms 2(a), 2(c), 8, 11 and pair symmetry] There are e1, e2 such
that for all rho' in {0,1}^L and y in {0,1}^v: C(y | rho') <= C(x(y, rho')) - C(rho') + (e1 + e2) log n.
Proof. The map [x, alpha] -> [y, rho'], with alpha encoding (s, v, L) in O(log n) bits, is computable: read V and
pi(1..L). By Thm 2(c), C(y, rho') <= C(x, alpha) + O(1). By Thm 8 (exchanged form) and Thm 2(a),
C(x, alpha) <= C(x) + |alpha| + 2 log |alpha| + O(1) <= C(x) + e1 log n. By Thm 11 with (x, y) := (y, rho'),
C(y, rho') >= C(y | rho') + C(rho') - O(log C(y) + log C(rho')). By Thm 2(a), C(y), C(rho') <= n + O(1), so the
error is <= e2 log n. ∎

Counting facts. [proved here]
(K1) For every z and real s >= 0, #{y : C(y | z) <= s} <= 2^(floor(s)+1) - 1, because each p with |p| <= s gives at
most one y = D(p, z).
(K2) Let R := {rho in {0,1}^L : C(rho) >= L - 1}. At most 2^(L-1) - 1 strings have C <= L - 2, so
Pr_rho[rho not in R] < 1/2 for uniform rho.

Lemma 4.5 (NO side; analogue of CHMY Lemma 28). [proved here] Let rho' in R and rho in {0,1}^L. Suppose
(exact case) F_rho ≡ F_rho', or (gap case) rho and rho' are not distinguished, i.e. there is no y with x(y, rho)
YES and x(y, rho') NO, or the reverse. Then C(rho_k | rho') <= s(n) = b log n + g for every k <= tau.
Proof. By Lemma 4.1/4.2, x(rho_k, rho) is YES. In the exact case F_rho'(rho_k) = F_rho(rho_k) = 1, so
KT(x(rho_k, rho')) <= theta. In the gap case x(rho_k, rho') is not NO, so the bound is theta + g. (Same for Kt.
Note theta + g <= n in the ranges of Section 1, so Lemma 4.3 applies.) By Lemma 4.3,
C(x(rho_k, rho')) <= theta + g + e0 + 2 log n. Lemma 4.4 and C(rho') >= L - 1 give
C(rho_k | rho') <= theta + g + e0 + 2 log n + (e1+e2) log n - L + 1. Since theta - L = ceil(a log n) <= a log n + 1,
this is <= g + (a + e1 + e2 + 2) log n + e0 + 2 <= g + b log n. ∎

Lemma 4.6 (counting; analogue of CHMY Cor 29). [proved here] For every P subset of R with |P| < 2^(tau v/2 - 1)
there is rho in R such that, for every rho' in P, F_rho ≢ F_rho' (exact case), resp. rho is distinguished from
rho' (gap case).
Proof. Fix rho' in R. For uniform rho, the blocks rho_1, ..., rho_tau are independent and uniform on {0,1}^v.
By (K1) and v >= 2s + 2: Pr[C(rho_k | rho') <= s] <= (2^(floor(s)+1) - 1)/2^v < 2^(s+1-v) <= 2^(-v/2). By
Lemma 4.5 the bad event for rho' has probability < 2^(-tau v/2). Union bound with (K2):
Pr[rho not in R, or bad for some rho' in P] < 1/2 + |P| 2^(-tau v/2) < 1. ∎

Lemma 4.7 (ranges). [proved here] If (a + 2b) log n + 2g + 5 <= theta <= n - 4(b log n + g) - 8, then
v <= L <= n - 2v. If also V is a block of an aligned partition V_1, ..., V_m (m = floor(n/v)), then all data
positions lie in [mv] \ V, and m >= n/(2v) >= n/(6(b log n + g)).
Proof. L >= theta - a log n - 1 >= 2(b log n + g) + 4 >= v. L <= theta <= n - 2(2(b log n + g) + 4) <= n - 2v.
mv > n - v, so [mv] \ V has more than n - 2v >= L positions, and they come first in [n] \ V. n >= 2v gives
m >= n/v - 1 >= n/(2v). Finally v <= 2(b log n + g) + 4 <= 3(b log n + g), since b log n >= 4. ∎

Proof of Theorem A (and the count for Theorem C). [proved here] Run CHMY's greedy procedure: start from P = ∅ and
add the rho given by Lemma 4.6 while |P| < 2^(tau v/2 - 1). The result has |P| >= 2^(tau v/2 - 1), with pairwise
different (resp. pairwise distinguished) sub-functions. Now tau v > L - v >= theta - a log n - 1 - 2(b log n + g) - 4,
so log |P| >= tau v/2 - 1 > theta/2 - (a/2 + b) log n - g - 3.5 >= theta/2 - D log n - g. For g = 0 the range in
Lemma 4.7 is the range of Theorem A. ∎

Lemma 4.8 (fixing variables). [proved here, BGMS model] Fix variable x_t := c in a deterministic, nondeterministic
or parity BP P. For each state u with var(u) = t, set both arc sets of u to the old A_c(u) and relabel u with any
remaining variable. For every assignment a of the remaining variables, P'[a] = P[a, x_t = c]. So P' computes the
restricted function in the same model (determinism and acyclicity are kept). The number of non-sink states does
not change. ∎

Proof of Theorems B and C. [proved here, using Q2 and Q3]
(1) Let P compute F (exact) or the promise problem (gap), and let G be the total function P computes. Fix the
positions of R0 = [n] \ [mv] to 0 (Lemma 4.8). This gives a BP of no larger size for G'(y) = G(y 0^R0) on mv
variables.
(2) Use the aligned partition V_1, ..., V_m of [mv] (CHMY's setting n' = vm). For each j, the family P_j of
Theorem A / Lemma 4.6 consists of restrictions of [mv] \ V_j (Lemma 4.7). In the exact case G' = F restricted,
so their sub-functions are pairwise different. In the gap case, if rho and rho' are distinguished by y, then
G'_rho(y) != G'_rho'(y). So c_j(G') >= 2^(theta/2 - D log n - g).
(3) theta >= 4D log n + 4g gives theta/2 - D log n - g >= theta/4 >= e (theta >= 32).
(4) Q2 (deterministic). X -> X / log X is increasing for X >= e, so size >= k Σ_j log c_j / log log c_j
>= k m (theta/4) / log(theta/4) >= k m theta / (4 log theta) >= k n theta / (24 (b log n + g) log theta).
Q2 (nondeterministic, parity): size >= k' m sqrt(theta)/2 >= k' n sqrt(theta) / (12 (b log n + g)).
(5) Explicit form from BGMS. Let W be the variables G' does not depend on. Fixing them to 0 (Lemma 4.8) gives a
function on [mv] \ W that depends on all its inputs. Its sub-functions on V_j \ W are those of G' on V_j \ W,
because G' ignores W. By Prop 2.2 these number r_Vj(G'). Lemma 3.1 with Prop 3.3 then gives
NBP, ⊕BP >= Σ_j ceil(sqrt(½ log c_j) - 1) >= m (sqrt(theta/8) - 1). ∎

Remark 4.9 (slower U). [proved here, same proof] If (A_KT) only holds with a log n replaced by T(n) >= log n
(the per-bit time), then replace b log n by b T(n) throughout: v = Theta(T + g), range C T + 4g <= theta <=
n - C (T + g), bounds Omega(n theta / ((T + g) log theta)) and Omega(n sqrt(theta) / (T + g)). At theta ~ n with
T = polylog this gives n^2 / polylog, as in CHMY's footnote 7.
Example: T = Theta(log^2 n). This happens, e.g., if U reaches d only through an index (query) tape. Then each of the
Theta(log n) header bits (n, s, v, L, (k-1)v) costs one query with a Theta(log n)-bit address. With g = O(log n):
v = Theta(log^2 n), m = Theta(n / log^2 n), range C log^2 n <= theta <= n - C log^2 n.
- deterministic: Omega(n theta / (log^2 n log theta));
- nondeterministic / parity: Omega(n sqrt(theta) / log^2 n).
At theta = (log n)^d these are n (log n)^(d-2) / (d log log n) and n (log n)^(d/2 - 2). The deterministic bound is
superlinear only for d > 2, and the nondeterministic / parity bound only for d > 4. At theta ~ n they are
n^2 / log^3 n and n^1.5 / log^2 n. CHMY's property 2 (Q4) has the same issue: to output a bit in "time O(log n)"
their program must also read O(log n) bits of parameters (the index j, and v) from d. Under such a machine their
Theorem 4 degrades the same way (their footnote 7). The Kt results are unaffected: there the time enters only as
log t.

Remark 4.10 (CHMY Lemma 27 as printed). [proved here; side remark] As printed, Lemma 27 is stated more generally
than it holds (error c·log K(xy), for the concatenation xy). Example: x = 0^p, y = 0^q with K(p, q) ~ 2 log M
(p, q <= M). Then K(xy) <= log M + O(log log M), but K(x) + K(y | x) >= 2 log M - O(log log M). The lemma is true
with error O(log |xy|), since the split point costs O(log |xy|) bits; that is all CHMY use. This does not affect
their theorem. We use Shen's Thm 11 directly.

Proof of Proposition D. [proved here] A KT-witness d with |d| <= theta determines x, because the ⊥ at i = |x|+1
fixes the length. So #{x : KT(x) <= theta} <= 2^(theta+1) - 1. For Kt, pairs (<M>, a) of total length <= theta
number <= (theta+1) 2^(theta+1). If F|rho ≢ 0, rho is the restriction of some YES string, and every other rho gives
the 0 function. This proves the bounds on r_V. Per block i of size b_i, X_i := log r_i <= min(2^(b_i), T)
(BGMS Lemma 2.1). For X_i >= 4, X/log X is increasing, so the term is <= h(min(2^(b_i), T)) with h(X) = X/log X.
If 2^b <= T, then h(2^b)/b = 2^b/b^2. This is <= 1 for b <= 3 and increasing for b >= 3, so it is
<= T/(log T - 1)^2. If 2^b > T, then h(T)/b < T/log^2 T. Blocks with X_i < 4 contribute <= 2 <= 2 b_i. Summing
b_i * max(...) over the blocks gives the bound. The nondeterministic case is the same with 2^(b/2)/b, which is
<= 1.42 for b <= 3 and increasing after. Both maximisations were checked numerically (ex440/chk/chk.py). ∎

Proof of Proposition F. [proved here] At most Y <= 2^(theta+1) - 1 strings are YES. Read x_1, ..., x_n in order.
Level i has one state per length-(i-1) prefix of a YES string, and a non-extendable prefix goes to the reject
sink. That is <= nY + 2 states. ∎

Proof of Corollary E. [proved here] Substitute into Theorems B and D: log theta = d log log n (resp.
beta log n). Theorem B needs theta >= 4D log n, which holds for large n when d > 1 or beta > 0. ∎

Proof of Corollary G. [proved here from Q3'] Let phi be a B2-formula computing F (or the gap problem; G is the
total function it computes). Replacing the leaves on R0 by the constant 0 gives a formula for G' on [mv] with no
more non-constant leaves. Q3' with the partition V_1, ..., V_m of [mv], and steps (2)-(3) above, give
L(G') >= ¼ Σ_j log c_j(G') >= ¼ m theta/4 >= n theta / (96 (b log n + g)) (Lemma 4.7: m >= n/(6(b log n + g))). ∎

## 5. Sanity checks (G3)

| theta | Thm B det. | Thm B nondet./parity | ceiling (Prop D) det. / nondet. | literature |
|---|---|---|---|---|
| n - 4b log n - 8 (top of range) | n^2/log^2 n | n^1.5/log n | n^2/log^2 n / n^1.5/log n | CHMY Thm 4: same (Q7) |
| n^beta | n^(1+beta)/log^2 n | n^(1+beta/2)/log n | same up to beta | OPS Thm 1.2(3): N^(2-eps) det. at N^(1-delta) (PRG) |
| (log n)^d | n (log n)^(d-1)/log log n | n (log n)^(d/2-1) | larger by a factor log n/(d log log n) | BPs: none found; U2-formulas: OPS Thm 1.3 (stronger bound, large gap) |
| < (a+2b) log n | no claim | no claim | - | - |
(Constants dropped. Columns 2-4 shape-checked for n = 2^20, 2^40, 2^64 in ex440/chk/chk.py.)

Top end. At theta = n - 4b log n - 8, Theorem A gives log c_j >= n/2 - O(log n). CHMY Thm 26 gives n/3 - 1 at
theta = n - 3c log n - 4. Theorem B gives Omega(n^2/log^2 n) and Omega(n^1.5/log n), which is CHMY Thm 4 (Q7) up
to constants. It cannot exceed it: Proposition D caps any such count at the same orders (as CHMY state for
Nechiporuk's method in general, and BGMS Thm 6.4 for nondeterministic and parity BPs). The offset constants
differ (4b + 8/log n vs 3c + 4/log n), so this is the same regime theta = n - Theta(log n), not the same theta.
Neither proof reaches n - o(log n): the data must leave room for V, and theta - |data| must stay below v/2.

Bottom end. Below theta = (a + 2b) log n + 5 there is no restriction family (tau = 0) and Theorem A claims
nothing. Theorem B needs theta >= 4D log n. At that point it gives Theta(n / log log n) and Theta(n / sqrt(log n)).
Both are sublinear, so weaker than the bound n that holds for any function depending on all n inputs. Every bound
here is below Proposition F's n 2^(theta+1) + 2. For theta <= log log n that upper bound is near-linear (very small
thresholds make MKTP easy), and the theorems say nothing there. The statement degrades to weak, then to vacuous,
and nowhere contradicts an upper bound.

## 6. Literature (G2): not found
Searched 2026-12-22:
- CHMY full version Section 6: Thm 48 fixes θ := n - 3c log n - 4, with no remark on other thresholds.
- Works citing CHMY: OpenAlex (CHMY = W3046371957, 11 citing works; journal version ToCS 2022,
  doi 10.1007/s00224-022-10113-9, not read separately). Titles screened. I read the abstracts of the two closest:
  Volk 2026 (arXiv 2607.05944, read-once parity BPs, explicit function, no MKTP) and Li 2026 (zenodo 24054923,
  restricted BPs for MCSP_S, no MKTP, no Nechiporuk). The others (CHOPRS 2022, Glinskih-Riazanov 2022,
  Hirahara ToC 2023, compression algorithms 2024, constructive separations 2024, Allender survey 2021, two more
  zenodo MCSP items, one unrelated) are about other models or problems, judged from titles; for CHOPRS and
  Hirahara the local texts were grepped too.
- Local texts: OPS, CHOPRS, MMW, Hirahara ToC 2023.
- 5 web searches (Nechiporuk + MKtP/MKTP + threshold / polylog / padding variants).
- The ECCC page for TR20-103 was down for maintenance when fetched (not a refusal; no mirror used).
Nearest statements found:
(i) OPS Thm 1.2(3) (p. 5, proof in App. 5.2): "For every ε > 0 there exists δ > 0 ... Gap-MKtP[2^((1-δ)n),
2^(n-1)] ∉ BP[N^(2-ε)]". This is a deterministic BP bound at sublinear threshold N^(1-δ), via the IMZ generator
of seed s^(1/2+o(1)) (OPS Thm 5.8(3)). By my reading (not proved here), that route gives about theta^(2-o(1)) at
threshold theta. That is <= N for theta <= N^(1/2) and below Theorem B whenever theta <= N^(1-Omega(1)). It does
cover a much larger gap, which our method cannot. It says nothing about nondeterministic or parity BPs.
(ii) CHMY Thm 5 (MCSP, N^(1.5-o(1)) for nondeterministic, co-nondeterministic and parity BPs, large threshold,
PRG-based).
(iii) Hirahara ToC 2023 (p. 13) cites the N^1.5/log N MKtP bound of CHMY only at their threshold.
(iv) OPS Thm 1.3 (Q8): Gap-MKtP[C log^2 N, N^(α/2)/4] ∉ U2-Formula[N^(2-α)]. A formula for the exact MKtP[theta]
with C log^2 N <= theta < N^(α/2)/4 also solves this gap problem. So for U2 (de Morgan) formulas there are already
unconditional near-quadratic bounds at polylog thresholds, with a large gap. These are much stronger than anything
here, including Corollary G restricted to U2-formulas. They do not transfer to BPs: a formula of size s gives a BP of
size O(s), not the reverse [assumed: standard]. Hence the novelty scope stated in the header: deterministic,
nondeterministic and parity BPs only.
The reading of OPS Thm 1.3 and Thm 1.2(2) was added in v2, after review. The v1 search did not list them as nearest
statements for formulas because it looked only for BP statements.

## 7. G1 record: where CHMY use theta near n; deviations from the plan
Places where CHMY's proof uses the size of theta (CHMY-S pp. 23:15-23:16):
1. The Thm 26 / Lemma 28 statements fix θ = n - v + c log n.
2. Lemma 28, YES side: KT(ρ_i ρ_2 ⋯ ρ_m) <= (m-1) v + c log n <= θ. The whole restriction is data. Replaced by
   padding (Lemma 4.1).
3. Lemma 28, NO side: K(ρ') >= n - v - 1 is subtracted from θ. This needs θ - K(restriction) <= v/2 - Ω(log n). It
   ties θ to the length of the random part, not to n. With padding the random part has length
   L = theta - ceil(a log n) (Lemma 4.5).
4. Counting over m - 1 independent blocks (exponent n/2 - v/2). Replaced by tau = floor(L/v) blocks (exponent tau v/2).
None of these needs theta near n essentially.
Deviations from PLAN.md:
(a) The data length is exactly theta - ceil(a log n), using one partial block (Section 4.1 remark).
(b) The top of the range is n - C_hi log n, not n.
(c) T1 covers intervals of v = Theta(log n) consecutive positions, not arbitrary position sets. Describing an
    arbitrary set costs about v log n bits, which exceeds the slack.
(d) The NO side uses plain complexity C and Shen's Thm 11 instead of CHMY's K and Lemma 27 (Remark 4.10).
(e) "d > 2" is needed only for the nondeterministic / parity bound. The deterministic bound is superlinear for
    every d > 1.
Where it sits (statements in Q8):
- OPS Thm 1.1(7): BP magnification needs Gap-MKtP[N^β, N^β + c log N] ∉ BP[N^(2+ε)]. This is above the ceiling of
  Proposition D, O(N^(1+β)/log^2 N) at theta = N^β.
- MMW Thm 1.7: magnification for MKTP[p] / MKtP[p] from lower bounds against N·poly(p(N))-size O(log N)-depth
  circuits and against streaming algorithms with poly(p) space and update time. Using it needs lower bounds above
  N·p(N)^k for every constant k, in those models. Our ceiling at theta = p is O(N p / log^2 p), below N·p already.
  And BP bounds reach those models only through simulations that cost more [assumed: standard]: depth c log N
  gives formulas of size N^c, hence BPs of size O(N^c); space S gives BPs of size N·2^S.
- OPS Thm 1.3 (U2-formulas at polylog thresholds, Section 6 (iv)) is unconditional and stronger than ours in its
  model.
So these bounds magnify nothing.

## 8. Not checked at source; gaps
- Nečiporuk's paper and Jukna's Thm 15.1 were not read. The deterministic half of Q2 is taken as CHMY state it,
  with the Ω constant read as absolute. The nondeterministic / parity half is also checked against BGMS
  (explicit constants, Q3). The formula Nečiporuk function behind Corollary G (Jukna Thm 6.16) is known here only
  through BGMS's citation (Q3').
- The simulations used in Section 7 (depth to formula size, formula to BP, streaming to BP) are standard facts that
  were not checked at a source.
- CHMY do not define BPs or their size. BGMS definitions are used (non-sink states). Other size measures
  (labelled edges, switching-and-rectifier networks) differ by constant factors per BGMS Remark 2.2; not checked
  further.
- (A_KT) is an assumption about U, of the same kind as CHMY's property 2. It is not proved for any concrete
  machine model. The Kt results do not use it.
- The constants a, e0, e1, e2 (hence b, D, C_lo, C_hi) are not computed.
- The OPS / PRG comparison in Section 6 is a reading, not a theorem here.
- The literature search covered OpenAlex citations, local texts and 5 web searches. It did not use Google Scholar,
  the ECCC site (down) or the journal version.
- No independent review yet.
