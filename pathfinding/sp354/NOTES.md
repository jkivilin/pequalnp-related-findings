# 354 NOTES: does Hu-Lu-Oliveira's proof of Theorem 34 give SAT in RP^MINnKT?

Status: ready for independent review. Verdict: **confirmed** (Section 6). No step fails; only internal
polynomials change and the final measure becomes pK with (non-adaptive) oracle access to MINnKT.

Sources (all in `papers/`, each download in its own directory):
- TR25-203 original, "November 24, 2025" (`eccc_TR25-203/`, the copy read in 353). All page numbers
  below are the printed page numbers of this PDF; they equal the PDF page index. Formulas used here were
  read from the rendered PDF pages 14, 15, 17, 18, 27, 31, 32, 33, 34, 35 (the text extraction garbles
  super- and subscripts).
- TR25-203 revision 2, accepted 5 July 2026 (`eccc_TR25-203r2/`, sha256 8b2e993c...) and the CCC 2026
  version, LIPIcs.CCC.2026.9 (`lipics_CCC2026_9/`, sha256 621528e4...). Statement numbers are the same in
  all three. A sentence-level diff of Section 4.2 (Lemma 41 to the end of the proof of Theorem 34),
  original vs revision 2: identical except a new proof outline before the proof of Lemma 46 and
  equation numbers shifted by +2 from Lemma 46 on ((17)-(27) become (19)-(29)). The Lemma 41 typo of
  T2.1 and the sentence "We can store the program of D ..." are in all three versions.
- TR26-253 (Goldberg-Hu-Lu-Lyu-Oliveira, October 13, 2026), from `side-project347_workdir/papers/`.
- TR25-215 revision 1 (Goldberg-Hu-Lu-Lyu-Oliveira, "Synergies Between Complexity Theory and
  Nondeterministic Kolmogorov Complexity", `eccc_TR25-215/`, sha256 61f3ff61...).
- Goldberg-Kabanets, APPROX/RANDOM 2024, LIPIcs 51 (`lipics_APPROX-RANDOM2024_51/`), cited as GK24.
- arXiv 2610.20188 (Goldberg-Hu-Lu-Lyu-Oliveira, October 13, 2026), grepped only.

Labels: [cited: place] exact quote; [by hand] my derivation; [mem] from memory, not checked here.
O always denotes the language MINnKT given as an exact oracle unless said otherwise.

---------------------------------------------------------------------------------------------------

## 0. The claim under test

(R1) SAT is in RP^O for O = MINnKT.
(R2) Hence MINnKT in P/poly <=> NP subseteq P/poly.

The paper states neither. Its only remark on reductions [cited: p. 4, Section 1.2.1, after Theorem 1]:
"In order to establish Theorem 1, we rely on a new approach that explores a delicate regime of
parameters of the MINnKT instances. We explain this in more detail in Section 1.2.3, where we also
discuss its relevance to average-case complexity. We note that, due to the use of non-black-box
techniques from meta-complexity, our result does not provide a Karp-reduction from an NP-complete
problem to MINnKT. In any case, the equivalence established in Theorem 1 is sufficient when exploring
implications to average-case complexity (see Section 1.2.3)."

Where the hypothesis occurs [by hand, grep of "MINnKT ∈ BPP" over the text and reading of Section 4.2]:
in the statements of Theorem 34 (p. 25), Lemma 41 (p. 27), Lemma 46 (p. 31), Lemma 47 (p. 34), and once
inside the proof of Lemma 46 (p. 32: "By Lemma 41, MINnKT ∈ BPP implies MINℓ-nKT ∈ prBPP."). It is
used only in the proof of Lemma 41 and in that one place of Lemma 46. Lemma 47 and Theorem 34 pass it on.

## 1. T1: the oracle model

### 1.1 Definition 12, as printed [cited: p. 14, Section 2.2]

Sentence before: "We are ready to introduce the concept of strongly efficient computational model."
"Definition 12 (Strongly Efficient Computational Model). We say that a computational model and
corresponding program encoding are strongly efficient if the following properties hold:
(P1) Efficient Simulation: The computational model can be efficiently simulated by Turing machines.
More precisely, there exists a polynomial p and a Turing machine M with four input tapes and one output
tape, such that for any program Π, if Π(x; w; r) = y in time t, then M(Π; x; w; r) outputs y in
p(t + |Π|) steps.
(P2) Efficient Universality: The computational model can efficiently simulate Turing machines. More
precisely, for every Turing machine M with four input tapes and one output tape, there is a polynomial
p_M such that if M(α; x; w; r) outputs y in t steps, then there exists a program Π of size at most
|α| + log p_M(|α|) such that Π(x; w; r) = y in time p_M(t).
(P3) Randomness and Non-Determinism Extension: For any program Π, suppose Π(x; w; r) = y in time t. If
|w| ≥ t, then for any w′ ∈ {0,1}*, Π(x; w ◦ w′; r) = y in time t. Similarly, if |r| ≥ t, then for any
r′ ∈ {0,1}*, Π(x; w; r ◦ r′) = y in time t.
(P4) Efficient Composition: There exists a polynomial p such that the following holds. For any
x, y, z, r ∈ {0,1}*, if (x; r) → y can be computed non-deterministically in time t1 by a program of size
s1, and y → z can be computed non-deterministically in time t2 by a program of size s2, then (x; r) → z
can be computed non-deterministically in time t1 + p(t2) + p(|x| + |y| + |z|) by a program of size
s1 + s2 + log p(|x| + |y| + |z|)."
Sentence after: "As alluded to above, for completeness, in Appendix A we provide an example of a
computational model that satisfies the aforementioned properties." Footnote 10: "In fact, our results
only need relaxed forms of these properties."

Time is counted in program steps [cited: p. 15]: "we measure time complexity as the number of steps in
the execution of a program Π, as opposed to the number of steps that a universal machine U takes to
simulate Π for t steps".

### 1.2 Oracle programs in the paper

The paper already uses programs with oracles, without fixing their mechanics:
- [cited: p. 15] "Definition 13 (K^t). For x, y ∈ {0,1}*, t ∈ N, and an oracle O, we define the
  t-time-bounded Kolmogorov complexity of x conditioning on y and given oracle O as
  K^{t,O}(x | y) := min_{Π∈{0,1}*} { |Π| : Π^O(y; ε; ε) outputs x within t steps }.
  We can consider the case where the oracle calls are non-adaptive. In this case, we will write
  K^{t,∥O}(x | y). Next, we will define other variants of the time-bounded Kolmogorov complexity measure.
  For simplicity, we will define only the basic versions without oracles. These can easily be
  generalized to settings where an oracle is present."
- [cited: p. 15] "Definition 14 (pK^t). For x, y ∈ {0,1}*, λ ∈ [0,1], t ∈ N, the probabilistic
  t-time-bounded Kolmogorov complexity of x conditioning on y is defined as pK^t_λ(x | y) :=
  min { s ∈ N : Pr_{r∼{0,1}^t} [∃Π ∈ {0,1}^s s.t. Π(y; ϵ; r) outputs x within t steps] ≥ λ }.
  We define pK^t_λ(x) as pK^t_λ(x | ϵ). We omit the subscript λ when λ = 2/3."
- [cited: p. 6] "We extend the definitions of rnK^t and pnK^t to their corresponding oracle versions in
  the natural way, i.e., by giving to the program oracle access to the corresponding set O ⊆ {0,1}*.
  We write rnK^{t,O} and pnK^{t,O}, respectively."
- Lemma 23 and Corollary 24 (p. 17) bound pK^{·,∥D}, with oracle access to the distinguisher D;
  Lemma 29 (p. 19-20) is stated "for any oracle O" and adds "Notice that if the original program makes
  parallel queries to O, then so does the new program."; Lemma 31 (p. 20) builds programs "with only
  oracle access to O".
So the unrelativized proof of Lemma 46 already needs oracle programs in the strongly efficient model
(Corollary 24 gives pK^{p_DP(t),∥D}(y), and Eq. (25) turns it into pK^{q2(t)}(y | x)).

Definitions used below [by hand, the "natural" generalization the paper refers to]:
- pK^{t,O}_λ(y | x) := min { s : Pr_{r∼{0,1}^t} [∃Π ∈ {0,1}^s : Π^O(x; ε; r) outputs y within t steps]
  ≥ λ }; pK^{t,∥O} the same with programs whose oracle queries are non-adaptive.
- nK^t, pnK^t, ℓ-nK^t_γ stay exactly as in Definitions 15, 17, 35: no oracle.

Which measure needs the oracle [by hand]: only pK, the measure of the final description of a witness
y given x (Eq. (25), Lemma 46's conclusion, Lemma 47, Proposition 26). The oracle-free ones are:
nK^t, which defines the language MINnKT itself; ℓ-nK, which defines k (Eq. (17)), s (Eq. (22)) and the
MINℓ-nKT instances; pnK, in Eq. (26) and Lemma 44. If any of these had to carry the oracle, the oracle
would have to be MINnKT^O and the argument would be circular. None does (T2).

### 1.3 What each property must mean for oracle programs

Charging of queries: the paper does not say. Lemma 22 counts queries separately from steps ("runs in at
most p(nmk) steps, makes at most p(nmk) queries to D"). I fix the standard oracle-machine convention
[by hand]: the query is written on a query tape (one step per symbol), the answer arrives in one step.
Then a program that runs t steps asks only queries of length at most t. Any convention in which a query
of length L costs between 1 and poly(L) steps gives the same results below, because on the oracle side
only polynomial slack is used (1.4).

- (P1)^O: a universal oracle machine U^O simulates Π^O and forwards each query to its own oracle; the
  overhead is polynomial, as for (P1). Needed: by USamp^O (Prop. 26) and by B^O.
- (P2)^O: for every oracle Turing machine M there is a program Π with Π^O(x; w; r) = M^O(α; x; w; r),
  size |α| + log p_M(|α|), time p_M(t). Needed: to turn the description procedure of Eq. (25) into a
  program.
- (P3)^O: unchanged; the run on r ◦ r′ is the same run, with the same queries. Needed: monotonicity of
  pK^{t,O} in t (Lemma 47, "t_i ≤ t_n").
- (P4)^O: holds in the model below, but is NOT needed: the additive time overhead of (P4) is used only
  for nK and ℓ-nK (Lemmas 39, 42, 44), which stay oracle-free.

Appendix A [cited: p. 45]: "We consider multi-tape Turing machines over the alphabet Σ = {0, 1, ⊥}. In
addition to the usual input tape and work tapes, we allow a machine to access three additional tapes:
one holding an auxiliary string, one holding a non-deterministic guess, and one holding the randomness.
We assume that the machine has sequential access (i.e., no random access) to the randomness tape and the
non-deterministic tape." A program is "Π := ((M1, α1), . . . , (Mℓ, αℓ))", and [cited: p. 46]
"Proposition 57. The computational model described above is strongly efficient, as specified by
Definition 12." The model has no oracle tape. Extension [by hand]: give every Mi a query tape and a
query state for one fixed oracle O, and let the universal machine U of Appendix A be an oracle machine
that forwards queries. Each part of the proof of Proposition 57 (simulation by U; sequential access for
extension; the pair (M′, (M, α0)) for universality; appending (M, (Π2, m)) for composition) makes no use
of the absence of an oracle and goes through as written. Stop condition "Definition 12 cannot be met by
oracle machines": not triggered.

### 1.4 Summary of T1 [by hand]

The relativized reading needs: (P1)^O, (P2)^O, (P3)^O for programs with oracle MINnKT, with polynomial
overheads; the strongly efficient model (all of P1-P4, additive overheads) only for oracle-free programs,
exactly as in the paper. This is no more than the paper itself presupposes when it uses pK^{·,∥D}.

---------------------------------------------------------------------------------------------------

## 2. T2: line-by-line relativization

Throughout, O = MINnKT is an exact oracle (a language, answers on every instance).

### 2.1 Lemma 41 [cited: p. 27]

Statement: "Lemma 41. If MINnKT ∈ BPP, then MINℓ-nKT ∈ prBPP." with Definition 40 [cited: p. 27]: YES
if ℓ-nK^t_{b/a}(x) ≤ s, NO if ℓ-nK^t_{(b−1)/a}(x) > s, on inputs (x, 1^s, 1^t, 1^ℓ, 1^a, 1^b).
Proof, as printed: "Let A be a probabilistic polynomial-time algorithm that decides MINnKT with error
1/3. Let A^m denote the algorithm that runs A for m times and takes a majority vote. By Chernoff bound,
the error of A^m on any given input is bounded by 2^{−m/18}. Our algorithm B for deciding MINℓ-nKT works
as follows: it first defines k = 18a^2, then it takes k independent samples R1, . . . , Rk ∼ Uℓ. Next,
for each i ∈ [k], it computes Xi = A^{⌈36 log k⌉}(x ◦ Ri, 1^s, 1^t). Finally, it computes
V = (Σ_{i=1}^k Xi)/k, and accepts if and only if V ≥ (b − 1/2)/a."

Typo [by hand; two-line fix, clearly right]: Definition 35 compares nK^t(x ◦ r) with s + ℓ, and the
proof itself writes "Pr_{r∼Uℓ}[nK^t(x ◦ r) ≤ s + ℓ] ≥ b/a" for YES. The query must be
(x ◦ Ri, 1^{s+ℓ}, 1^t), not (x ◦ Ri, 1^s, 1^t). Present in all three versions (CCC text line
"Xi = A^{⌈36 log k⌉}(x ◦ Ri, 1^s, 1^t)").

Relativized [by hand]: B^O asks Xi = O(x ◦ Ri, 1^{s+ℓ}, 1^t) for i ∈ [k], k = 18a^2. Then Xi = Yi
exactly, Eq. (12) is not needed, and Eq. (13) (Chernoff on the i.i.d. Yi) gives error ≤ e^{−4} on YES;
on NO, Pr[ΣYi ≥ k(b − 1/2)/a] ≤ exp(−2k/(4a^2)) = e^{−9}. Hence MINℓ-nKT ∈ prBPP^{∥O}.
For error 1/n^4 (needed in Lemma 46, a = n^3): majority of O(log n) independent runs, i.e. O(a^2 log n) =
O(n^6 log n) queries, all non-adaptive (the Ri are chosen before any query). Query lengths:
|x| + ℓ + (s + ℓ) + t + O(1) symbols (tuple encoding), time poly(|x|, s, t, ℓ, a).
Status: changed (runs of A replaced by queries; bound on queries as above).

### 2.2 Lemma 22, Lemma 23, Corollary 24 [cited: p. 17]

"Lemma 22 (DPG Reconstruction [Hir21]). There exists a pair of algorithms Recon^O and Ad, and a
polynomial p, such that for any n, m, k ∈ N+, we have the following. 1. For any r ∈ {0,1}^{p(nmk)}, any
a ∈ {0,1}^k, and any D: {0,1}^{nk+k} → {0,1}, Recon^D(1^n, 1^m, 1^k, r, a) runs in at most p(nmk)
steps, makes at most p(nmk) queries to D, and outputs a string x ∈ {0,1}^n. Furthermore, the queries to
D are non-adaptive; that is, Recon generates the full list of positions to query before receiving any
answers. [...] 3. For any x ∈ {0,1}^n and any function D that (1/m)-distinguishes between DP_k(x, U_nk)
and U_{nk+k}, we have Pr_{r∼U_{p(nmk)}} [Recon^D(1^n, 1^m, 1^k, r, Ad(1^n, 1^m, 1^k, x, r)) = x] ≥
1/p(nmk)."
"Corollary 24 (pK^t Reconstruction with a Randomized Distinguisher). There is a polynomial p such that
the following holds. For every n, m, k, t ∈ N+, and any string x ∈ {0,1}^n, let D be a function
D: {0,1}^t × {0,1}^{nk+k} → {0,1} satisfying E_{w∼U_t, r∼U_nk, r′∼U_{nk+k}} [D(w, DP_k(x; r)) −
D(w, r′)] ≥ 1/m. Then we have pK^{p(nmkt),∥D}(x) ≤ k + log p(nmkt)." Proof: "we can first sample
w ∼ U_t, then make all queries to D(w, ·)."

Meaning of "∥D" [by hand, from Lemma 22 item 1 and the proof of Corollary 24]: the description program
gets oracle access to the function (w, z) ↦ D(w, z); it computes its whole query list before any answer;
D's own randomness w is taken once from the description's random string and shared by all queries.
What reconstruction needs from D: a signed advantage ≥ 1/m in expectation over w; at most p(nmk)
non-adaptive queries per run; success 1/p(nmk) per random string, amplified to 2/3 by the pK version of
Lemma 29 (as the paper does). Nothing else: D may be arbitrary outside the two distributions.
Both statements quantify over every function D, so they apply verbatim to D(w, z) := D^O(w, z) for the
fixed oracle O. Status: unchanged.

### 2.3 Lemma 46 [cited: p. 31-33], line by line

Statement [cited: p. 31]: "Lemma 46 (Main Lemma). Suppose MINnKT ∈ BPP. Then there exists a polynomial p
and an integer N0 ∈ N+ such that the following holds. For any n, m, τ, ℓ, t, b ∈ N+ and any string
x ∈ {0,1}^n, y ∈ {0,1}^m satisfying the following constraints: • 2/3 < b/n^3 < 1, • N0 ≤ n ≤ m ≤ τ.
• τ ≤ ℓ ≤ τ^4, • t ≥ 2p(τ), we have pK^{p(t)}(y | x) ≤ pnK^τ_{1−1/n^3}(y | x) +
ℓ-nK^{t−p(τ)}_{(b+1)/n^3}(x) − (ℓ + τ^3)-nK^{t+p(τ)}_{(b−2)/n^3}(x) + log p(t)."

Lemmas used, checked to be stated and proved without the hypothesis [by hand, statements and proofs
read on p. 25-31]: Lemma 36 (counting of programs), Lemma 37 ((P2)), Lemma 38 ((P3)), Lemma 39 ((P2),
(P4)), Lemma 42 ((P2), (P4)), Lemma 43 (probability only), Lemma 44 ((P1), (P2), (P3), (P4)). None
mentions an algorithm for MINnKT; none has a pK term.

- Eq. (17), definition of k: ℓ-nK terms and ⌈log p3(τ^8)⌉ + ⌈log p2(τ^6)⌉ + 1. Oracle-free. Unchanged.
- Eq. (18), k ≥ 1: Lemmas 39, 38. Unchanged.
- Eq. (19), (20), upper bound on k: Lemma 44. Unchanged. (q1 is a polynomial in τ only.)
- Loose bound k ≤ 3τ and Eq. (21), lower bound on k: Lemmas 36, 37, 39. Unchanged.
- Eq. (22), threshold s = ℓ-nK^{t−p3(nmkℓ)}_{b/n^3}(x ◦ y) + mk + ⌊log p3(nmkℓ)⌋. Unchanged.
- Definition of D [cited: p. 32]: "By Lemma 41, MINnKT ∈ BPP implies MINℓ-nKT ∈ prBPP. Let B be the
  polynomial-time algorithm that decides MINℓ-nKT with error 1/n^4. We define the distinguisher D, which
  depends on x, as follows: 1. D gets input z ∈ {0,1}^{mk+k}. 2. D outputs B(x ◦ z, 1^s, 1^t, 1^ℓ,
  1^{n^3}, 1^b)." Relativized: D^O(w, z) := B^O(x ◦ z, 1^s, 1^t, 1^ℓ, 1^{n^3}, 1^b; w) with B^O from 2.1
  (error 1/n^4). Changed: D is an oracle procedure.
- Eq. (23) [cited: p. 33]: "Pr_{w∼U_mk, Randomness of D} [D(DP_k(y; w)) = 1] ≥ 1 − 1/n^4", from Lemma 42 and
  Eq. (22): every x ◦ DP_k(y; w) is a YES instance. Uses only that B^O errs ≤ 1/n^4 on YES. Unchanged.
- Eq. (24) [cited: p. 33]: "Pr_{w∼U_{mk+k}, Randomness of D} [D(w) = 1] ≤ 1 − 1/n^3 + 1/n^4", from Lemma 43,
  Eq. (21), Eq. (22): with probability ≥ 1/n^3 the input is a NO instance. Uses only the NO error of B^O.
  Unchanged.
- Advantage 1/n^3 − 2/n^4 ≥ 1/n^4; Corollary 24 with D^O gives pK^{p_DP(t),∥D}(y) ≤ k + log p_DP(t).
  Unchanged (2.2).
- The step under test [cited: p. 33]: "We can store the program of D in the description, as well as t, n,
  m, k, s, ℓ, b, which takes no more than O(log t) bits in total. If we have x, then we can simulate D,
  which runs in time poly(t), and answer the oracle queries. Therefore, when q2 is a large enough
  polynomial, we have pK^{q2(t)}(y | x) ≤ k + log q2(t). (25)"
  Relativized [by hand]. The description of y given x, for a random string ρ: Recon's code, the advice
  a = Ad(y, ρ1) (k bits), the code of B^O (a fixed oracle algorithm, O(1) bits), and t, n, m, k, s, ℓ, b
  (O(log t) bits; s ≤ poly(τ) and s ≥ mk − 3 by Lemma 36). It splits ρ into Recon's randomness ρ1 and D's
  randomness w, which contains all the samples R_i of B^O. It computes Recon's query list z_1, ..., z_P
  (P ≤ p_DP(t), non-adaptive), then the list of all O-queries (x ◦ z_j ◦ R_i, 1^{s+ℓ}, 1^t) for j ≤ P and
  i ≤ k_B = O(n^6 log n), asks them, computes D^O(w, z_j) for every j, finishes Recon, outputs y.
  Every O-query is computed before any O-answer is received: the access is non-adaptive. Time:
  P · k_B queries of length ≤ n + mk + k + 2ℓ + s + t + O(1) ≤ poly(t) each, plus poly(t) for Recon and
  the counting, so some polynomial q2′(t); by (P2)^O this procedure is a program of size
  k + O(log t). Result:
      pK^{q2′(t),∥O}(y | x) ≤ k + log q2′(t).                                              (25^O)
  The code of D is not charged by its size in a way that depends on O: B^O is a fixed oracle algorithm.
  Status: changed bound, q2 → q2′ (both polynomials) and pK → pK^{∥O}.
- "Putting It All Together" [cited: p. 33]: combine (20) and (25); then choose p large enough. With
  (25^O): p′ := a polynomial with p′ ≥ q1, p′ ≥ q2′, p′(z) ≥ p3(z^8) + p1(z^6), log q1(τ) + log q2′(t) ≤
  log p′(t). The time shifts t ± q1(τ) → t ± p′(τ) use Lemma 38 (ℓ-nK is non-increasing in t; the
  first term grows, the subtracted term shrinks), and pK^{q2′(t),∥O} → pK^{p′(t),∥O} uses (P3)^O.

Lemma 46^O [by hand]: with O = MINnKT as an oracle and no hypothesis, there are a polynomial p′ and
N0 such that, under the same constraints with "t ≥ 2p′(τ)",
    pK^{p′(t),∥O}(y | x) ≤ pnK^τ_{1−1/n^3}(y | x) + ℓ-nK^{t−p′(τ)}_{(b+1)/n^3}(x)
                            − (ℓ + τ^3)-nK^{t+p′(τ)}_{(b−2)/n^3}(x) + log p′(t).
Every term on the right is oracle-free.

### 2.4 Lemma 47 [cited: p. 34-35]

Statement [cited: p. 34]: "Lemma 47 (Witness compression). Let L = SAT, and define Ln = L ∩ {0,1}^n.
Suppose L ∈ NTIME[n^c]. For a given x ∈ {0,1}^n, define Ax ⊆ {0,1}^{n^c} to be the set of witnesses for
x. If MINnKT ∈ BPP, then there exists a polynomial p such that for any n, any x ∈ Ln and any y ∈ Ax, we
have pK^{p(n)}(y | x) ≤ log |Ax| + log p(n)."

- Eq. (26) [cited: p. 34]: "pnK^{p1(n)}_{1−1/n^3}(y | x) ≤ log |Ax| + log p1(n)", from Theorem 4, "Since Ax
  is decidable in time n^c given x", and Lemma 29. Theorem 4 (p. 6, both proofs p. 21) and Lemma 29
  (p. 19) are unconditional; the second proof of Theorem 4 uses only Proposition 28 (hashing).
  Oracle-free. Unchanged.
- Sequences [cited: p. 34]: "ℓ0 = τ^3; ℓi = ℓi−1 + τ^3", "t0 = 2p2(τ) + p3(τ^6); ti = ti−1 + 2p2(τ)",
  "b0 = ⌊3n^3/4⌋; bi = bi−1 − 3", with p2 "the polynomial stated in Lemma 46". Relativized: p2 := p′ of
  Lemma 46^O. The constraints hold as before [by hand]: b_n/n^3 ≥ 3/4 − 3/n^2 − 1/n^3 > 2/3 and
  (b_0 + 1)/n^3 < 1; ℓ_n = (n+1)τ^3 ≤ τ^4 as τ ≥ n^d ≥ n + 1; t_i ≥ 2p2(τ). Changed polynomial only.
- Eq. (27): Lemma 46^O at the n+1 triples (ℓi, ti, bi). Changed: pK^{p2(ti),∥O} on the left.
- Telescoping and averaging [cited: p. 34-35]: identities ℓ_{i+1} = ℓ_i + τ^3, t_{i+1} − p2(τ) =
  t_i + p2(τ), b_{i+1} + 1 = b_i − 2; bounds by Lemma 37 ("at most 1.5n") and Lemma 36 ("= O(1)");
  "By averaging, there must be some i ∈ {0, . . . , n − 1} such that [...] ≤ 2." All on ℓ-nK.
  Oracle-free. Unchanged.
- "Note that ti ≤ tn. Then the above yields pK^{p2(tn)}(y | x) ≤ pnK^τ_{1−1/n^3}(y | x) + log p2(tn) + 2."
  [cited: p. 35] Relativized: needs pK^{T,∥O}(y | x) ≤ pK^{T′,∥O}(y | x) for T ≥ T′. Proof [by hand]:
  for r ∈ {0,1}^T write r = r′ ◦ r″ with |r′| = T′; a program that outputs y within T′ steps on r′
  does the same on r by (P3)^O, with the same (non-adaptive) queries, and so within T steps; the event
  over r′ has probability ≥ 2/3. Also log p2(ti) ≤ log p2(tn) as p2 is monotone. Unchanged.
- Conclusion: "tn ≤ (2n+2)p2(τ) + p3(τ^6) = (2n+2)p2(p1(n)) + p3(p1^6(n)), which is polynomially
  bounded by n" [cited: p. 35] holds with p2 = p′. Result, Lemma 47^O [by hand]: there is a polynomial
  p″ such that for all n, x ∈ Ln and y ∈ Ax:
      pK^{p″(n),∥O}(y | x) ≤ log |Ax| + log p″(n).
  (For the finitely many n below N0, B hardcodes the answers, as in the paper.)

### 2.5 Definition 25 and Proposition 26 [cited: p. 18]

"Definition 25 (Universal Time-Bounded Sampler). Let m, t ∈ N and x ∈ {0,1}*. The universal sampler
USamp(1^m, 1^t, x) does the following. 1. Pick a uniformly random k ∼ [O(m)]. 2. Pick a uniformly random
r ∼ {0,1}^t. 3. Pick a uniformly random Π ∼ {0,1}^k. 4. Let y be the output of Π(x; r) after running for
t steps. 5. Output y." Then "Note that USamp runs in polynomial time. The following proposition follows
easily from the definitions of pK^t and USamp." "Proposition 26. For every m, t, k ∈ N, y ∈ {0,1}^m and
x ∈ {0,1}*, if pK^t(y | x) ≤ k, then USamp(1^m, 1^t, x) outputs y with probability Ω(1/(m · 2^k))".

USamp^O [by hand]: step 4 runs Π^O(x; r) for t steps on the oracle simulator of (P1)^O, forwarding the
queries; time p(t + O(m)), at most t queries, each of length at most t.
Proposition 26^O [by hand]: if pK^{t,O}(y | x) = k′ ≤ k and k′ lies in the range [O(m)], then
Pr[output y] ≥ (1/O(m)) · (2/3) · 2^{−k′} = Ω(1/(m 2^k)): pick k′, pick a good r, pick the program that
works for r. The oracle does not enter the probability. pK^{t,∥O} ≤ k implies pK^{t,O} ≤ k (a
non-adaptive program is an oracle program). In our use k′ ≤ log |Ax| + log p″(n) ≤ n^c + log p″(n),
inside [O(m)] for m = n^c. Status: unchanged (time now counts oracle steps).

### 2.6 Proof of Theorem 34 [cited: p. 35]

"Our randomized polynomial-time algorithm B for deciding L = SAT works as follows: 1. B gets
x ∈ {0,1}^n as input. 2. B takes a sample y from USamp(1^{n^c}, 1^{p(n)}, x). 3. B checks if y is a
witness for x. 4. B repeats steps 2 and 3 for O(n^c · p(n)) rounds. If at any round, y is indeed a
witness for x, B accepts; otherwise B rejects. If x ∉ Ln, then Ax = ∅, so B never accepts x. If x ∈ Ln,
then by Lemma 47 and Proposition 26, for any y ∈ Ax, the probability that USamp(1^{n^c}, 1^{p(n)}, x) = y
is at least Ω(1/(n^c · p(n) · |Ax|)). [...] Therefore, if we sample O(n^c · p(n)) times, we can obtain
some y ∈ Ax with probability Ω(1). Hence B accepts x with probability Ω(1). Since this probability can be
easily amplified, we conclude that L ∈ BPP."

B^O [by hand]: the same with USamp^O(1^{n^c}, 1^{p″(n)}, x) and O(n^c p″(n)) rounds.
- One-sided: step 3 is the oracle-free SAT verifier. If x ∉ SAT, B^{O′} rejects for EVERY oracle O′,
  correct or not. If x ∈ SAT and O′ = MINnKT, B^O accepts with probability Ω(1), amplified to ≥ 1/2 (or
  ≥ 1 − 2^{−n}) by repetition; on acceptance it outputs a witness.
- Rounds: O(n^c p″(n)). Queries: per round at most p″(n), each of length at most p″(n); total
  O(n^c p″(n)^2).
- Adaptivity: the sampled programs are arbitrary oracle programs, so in general adaptive. Remark [by hand,
  not needed for (R1)]: if pK^{t,∥O} is defined syntactically (a program first outputs its query list,
  then gets the answers), the description of 2.3 is of that form, USamp can sample only such programs,
  and B^O becomes non-adaptive (all rounds are independent). This gives a randomized polynomial-time
  truth-table reduction with one-sided error.
Status: unchanged structure; changed polynomial.

### 2.7 Table of all changed bounds (old → new), O = MINnKT exact

| step | paper | with oracle O | status |
|---|---|---|---|
| Lemma 41 | MINnKT ∈ BPP ⇒ MINℓ-nKT ∈ prBPP; k = 18a^2 samples, ⌈36 log k⌉ runs of A each; call A(x◦Ri, 1^s, 1^t) | MINℓ-nKT ∈ prBPP^{∥O}; 18a^2 queries O(x◦Ri, 1^{s+ℓ}, 1^t), error ≤ e^{−4}; error 1/n^4 with O(a^2 log n) = O(n^6 log n) queries | changed (typo 1^s → 1^{s+ℓ}) |
| Lemma 22, 23, Cor. 24 | for every function D | for D = D^O(w, ·) | unchanged |
| Lemma 46, Eq. (17)-(24) | oracle-free | oracle-free | unchanged |
| Lemma 46, D | B(x◦z, 1^s, 1^t, 1^ℓ, 1^{n^3}, 1^b) | B^O(same), non-adaptive, O(n^6 log n) queries | changed |
| Lemma 46, Eq. (25) | pK^{q2(t)}(y∣x) ≤ k + log q2(t) | pK^{q2′(t),∥O}(y∣x) ≤ k + log q2′(t); ≤ p_DP(t)·O(n^6 log n) queries of length ≤ n+mk+k+2ℓ+s+t+O(1) | changed bound |
| Lemma 46, conclusion | polynomial p; t ≥ 2p(τ) | polynomial p′ ≥ p; t ≥ 2p′(τ); pK^{p′(t),∥O} | changed bound |
| Lemma 47, Eq. (26) | pnK^{p1(n)}_{1−1/n^3}(y∣x) ≤ log∣Ax∣ + log p1(n) | same | unchanged |
| Lemma 47, sequences | t0 = 2p2(τ)+p3(τ^6), step 2p2(τ) | p2 := p′; tn ≤ (2n+2)p′(p1(n)) + p3(p1(n)^6) | changed polynomial |
| Lemma 47, telescoping | ℓ-nK only | same | unchanged |
| Lemma 47, ti ≤ tn | (P3) | (P3)^O | unchanged |
| Lemma 47, conclusion | pK^{p(n)}(y∣x) ≤ log∣Ax∣ + log p(n) | pK^{p″(n),∥O}(y∣x) ≤ log∣Ax∣ + log p″(n) | changed bound |
| Prop. 26 | Ω(1/(m 2^k)) | Ω(1/(m 2^k)); time counts oracle steps | unchanged |
| Thm 34, B | O(n^c p(n)) rounds, one-sided | B^O: O(n^c p″(n)) rounds, one-sided for every oracle; ≤ O(n^c p″(n)^2) queries of length ≤ p″(n) | changed polynomial |

No row fails. Stop conditions: no step charges for the algorithm's code in a way the oracle breaks; the
hypothesis never bounds an nK-type quantity (it is used only through D's acceptance probabilities on YES
and NO instances of MINℓ-nKT).

---------------------------------------------------------------------------------------------------

## 3. T3: the final statements

### 3.1 (a) Statement of (R1) [by hand, from Section 2]

Model condition: MINnKT is defined in a strongly efficient model (Definition 12) whose programs can be
given an oracle so that (P1), (P2), (P3) hold for oracle programs with polynomial overheads (Appendix A
with query tapes has this, 1.3).

(R1) There is a probabilistic polynomial-time oracle machine B such that for every n and every
formula x of length n:
- if x ∉ SAT, then B^{O′}(x) rejects with probability 1, for every oracle O′;
- if x ∈ SAT, then B^{MINnKT}(x) accepts with probability ≥ 1/2 and outputs a satisfying assignment.
Kind of reduction: randomized polynomial-time Turing reduction with one-sided error (SAT ∈ RP^{MINnKT},
so NP ⊆ RP^{MINnKT}), witness-finding. The queries are made by programs that B samples uniformly at
random (USamp); B itself never constructs a MINnKT instance from x. Number of queries: polynomial,
O(n^c p″(n)^2); lengths at most p″(n). Adaptive in general; non-adaptive under the syntactic definition
of 2.6. The good programs (those whose existence Lemma 47^O proves) ask only instances
(x ◦ z ◦ R, 1^{s+ℓ}, 1^t) with z ∈ {0,1}^{mk+k}, R ∈ {0,1}^ℓ: the SAT instance itself is the prefix of
every query string, and t is at most the running time of the querying program.

In words: MINnKT is NP-hard under randomized polynomial-time Turing reductions with one-sided error.
(R1) implies Theorem 34 (MINnKT ∈ BPP ⇒ NP ⊆ BPP), since BPP^{BPP} = BPP [mem].

### 3.2 (b) (R2): MINnKT ∈ P/poly ⇔ NP ⊆ P/poly

(⇒) [by hand] Assume MINnKT has circuits of size N^d on inputs of length N. Run B^O (3.1) n + 1 times
independently: one-sided error < 2^{−n} on every x ∈ {0,1}^n, time T(n) = poly(n). A union bound over the
2^n inputs gives one random string ρ_n that is correct for all of them. B^O(·; ρ_n) is a deterministic
oracle computation of T(n) steps with queries of length ≤ T(n); convert it into a circuit of size
poly(T(n)) and replace each oracle query by a block that evaluates the MINnKT circuits for all lengths
N ≤ T(n) and selects by the query length: size poly(T(n)) · Σ_{N ≤ T(n)} N^d = poly(n). The advice is
ρ_n together with these circuits. So SAT ∈ P/poly, and NP ⊆ P/poly because P/poly is closed under Karp
reductions. Contrapositive: NP ⊄ P/poly ⇒ MINnKT ∉ P/poly.

(⇐) [by hand] [cited: p. 25, Theorem 33's proof: "(x, 1^s, 1^t) ∈ MINnKT ⇐⇒ nK^t(x) ≤ s ⇐⇒ ∃Π, |Π| ≤ s,
{∀w ∈ {0,1}^t, Π(ϵ; w; ϵ) outputs x or ⊥ in t steps, ∃w ∈ {0,1}^t, Π(ϵ; w; ϵ) outputs x in t steps.
The last condition can be checked by a Σp2-machine in time poly(s, t)."] The inner condition "some
w ∈ {0,1}^t makes Π not output x or ⊥ within t steps" is an NP predicate N(Π, x, 1^t). If NP ⊆ P/poly,
N has polynomial-size circuits E. Then MINnKT = {(x, 1^s, 1^t) : ∃(Π, w0) [|Π| ≤ s, Π(ϵ; w0; ϵ) = x in
t steps, E(Π, x, 1^t) = 0]} is in NP/poly (advice: E for all input lengths up to the instance length).
NP/poly ⊆ P/poly when NP ⊆ P/poly: L(z) = L′(z, a_{|z|}) with L′ = {(z, a) : ∃u V(z, u, a)} ∈ NP ⊆
P/poly; hardwire a_{|z|}. So MINnKT ∈ P/poly. Contrapositive: MINnKT ∉ P/poly ⇒ NP ⊄ P/poly. (This
direction holds for every language in PH [mem: NP ⊆ P/poly ⇒ PH ⊆ P/poly, same induction].)

Together: MINnKT ∈ P/poly ⇔ NP ⊆ P/poly, equivalently MINnKT ∉ P/poly ⇔ NP ⊄ P/poly. Size version of
(⇒): if MINnKT has circuits of size S(N), then SAT has circuits of size poly(n) · S(poly(n)).

### 3.3 (c) What (R1) does not give [by hand]

- No Karp (many-one) reduction, and no reduction whose queries are built from x by a fixed map: the
  queries come from randomly sampled programs. Consistent with the paper's Karp remark (Section 0).
- No deterministic reduction: B samples programs and random strings; Lemma 22's reconstruction and
  pK are randomized. A deterministic version would need a hitting set for the good (program, random
  string) pairs; nothing in the paper gives one.
- Nothing for MINKT (deterministic K^t): Eq. (26) is language compression for pnK, and Lemma 44 runs a
  nondeterministic program; neither has a K^t analogue in the paper (353 NOTES D2 (ii)).
- Nothing about gap versions (Gap-MINnKT, Gap-MINpnKT) or about average-case oracles: Lemma 41 needs exact
  answers on instances whose YES and NO sides have the same s and t and differ only in the probability
  threshold b/a against (b − 1)/a. A bounded-error oracle (BPP-type) works after amplification, as in the
  paper; an oracle that is correct only on a gap promise is not covered.
- MINnKT is not shown to be in NP; (R1) is hardness, not completeness. Since MINnKT ∈ Σ2^p, the inclusion
  NP ⊆ RP^{Σ2^p} is trivial; the content of (R1) is that this particular Σ2^p language suffices.
- MINpnKT (Appendix C, Theorem 9; the analogous sentence "We can store the program of D in the
  description, as well as t, s, ℓ [...] answer the oracle queries" is on p. 58, Eq. (55)) was not
  checked; it is a promise problem, so oracle answers outside the promise would need care.

### 3.4 (d) Sanity check against stated barriers

- The paper: only the Karp remark (Section 0) and [cited: p. 4] "this result provides the first
  non-conditional, non-oracle, non-partial version of a natural meta-computational problem whose hardness
  characterizes NP ⊈ BPP." No statement that MINnKT is not known to be NP-hard under randomized Turing
  reductions. No conflict.
- Revision 2 (July 2026), new outline before the proof of Lemma 46 [cited: TR25-203 rev. 2, PDF p. 33]:
  "Roughly speaking, we want to define k ≈ (ℓ + nk)-nK^{t−poly(n)}(x ◦ y) − (ℓ + nk + k)-nK^t(x), (18)
  which would allow us to distinguish DP_k(y, U_nk) from U_{nk+k} when given x and access to MINℓ-nKT."
  The authors themselves phrase the use as "access to MINℓ-nKT". Supports the reading.
- TR26-253 (same group) explains why the hypothesis-as-algorithm removes an oracle in its own proof
  [cited: TR26-253, p. 8]: "Although the complexity measure tested by A allows its programs to query SAT,
  the algorithm A itself has no oracle access. Consequently, if A can be used as a distinguisher in a
  reconstruction argument, the resulting reconstruction procedure is also an ordinary probabilistic
  procedure. It therefore yields a bound on the unrelativized complexity pK^{poly(t)}(y | x), rather than
  merely on pK^{poly(t),SAT}(y | x)." There the conclusion must be oracle-free, because it is fed back
  into a meta-complexity statement. Here it need not be: the final pK bound is only used by the sampler,
  which can carry the oracle (2.5). This is the structural reason the reading works for Theorem 34 and
  is not a general fact about such proofs [by hand].
- TR26-253's relativization is of the other kind [cited: p. 38]: "As usual, this is obtained by providing
  oracle access to all machines involved in the computation." and [cited: p. 40] "It is
  straightforward to check that the proof of Lemma 3.4 extends to Lemma 6.4. The key point is that all
  techniques employed in the proof relativize. We omit the details." Its barrier (Theorem 1.3, p. 5)
  concerns Gap vs Mild-Gap MINpKT^PH, not a reduction from SAT to MINnKT. No conflict.
- Known barriers for randomized reductions to time-bounded Kolmogorov problems need the reduction to run
  in time below the time bound of its queries [cited: GK24, p. 51:3]: "Saks and Santhanam showed that
  NE = coNE if approximating Kt-complexity is NP-hard under randomized non-adaptive polynomial-time
  reductions (with some caveats, including a derandomization assumption and that the time-bound t in the
  superscript of Kt must be greater than the running time of the reduction) [39]." and GK24's Item 1
  (abstract) is for reductions "running in time polynomially less than t". B^O's good programs write 1^t
  into their queries, so t is below the running time: those results do not apply. They are also about K^t,
  not nK^t. Oracle-independent reductions [cited: GK24, p. 51:2, footnote 1]: "One result of [26] deals
  with one-query randomized reductions to MCSP^O working for every oracle O, which may be seen as an
  exception." (R1) makes polynomially many queries. [by hand, sketch, not checked line by line] Running the
  whole proof with an extra oracle A given to all nK, pnK and ℓ-nK programs seems to give the same B with
  oracle MINnKT^A for every A, so the reduction looks oracle-independent in that sense; with many queries
  the one-query result does not apply.
- Ko's oracle results for MINKT [mem; Ko91 not read, cited second hand in 353 NOTES D2 (ii)] concern
  deterministic K^t. Not applicable.
No conflict found.

---------------------------------------------------------------------------------------------------

## 4. T4: novelty search

Statements searched: (S1) "MINnKT ∈ P/poly iff NP ⊆ P/poly" in any circuit form; (S2) "SAT reduces to
MINnKT under randomized (Turing) reductions" / "NP ⊆ BPP^MINnKT" / "MINnKT is NP-hard".

| source | result |
|---|---|
| TR25-203 original | not found. Read: Sections 1-1.3, 2.2-2.5, 3.1-3.2, 4 in full, App. A; grep of the whole text for "Karp", "reduc", "oracle", "P/poly", "SIZE", "black-box", "NP-hard". Only the Karp remark (Section 0). |
| TR25-203 rev. 2 (July 2026) | not found; same Karp remark (PDF p. 4); new phrase "access to MINℓ-nKT" (3.4). Read: intro p. 1-14 skimmed, Section 4.2 diffed against the original. |
| CCC 2026 (LIPIcs.CCC.2026.9) | not found; same Karp remark (PDF p. 3); same Lemma 41 and Lemma 46 text. grep only. |
| TR26-253 | not found. Read: Sections 1.2-1.3, 3.1, 6; grep for "P/poly", "reduc", "MINnKT". Mentions MINnKT only as "[HLO26], which shows that if MINnKT ∈ BPP, then NP ⊆ BPP" (p. 20). |
| TR25-215 rev. 1 | not found for MINnKT. Closest: [cited: TR25-215 rev. 1, p. 4] "Since MnKtP ∈ P^NEXP ⊆ NEXP/poly and every language in NEXP non-uniformly reduces to MnKtP [AKRR11], it follows that MnKtP ∉ SIZE[poly] if and only if NEXP ⊈ SIZE[poly]." That is the analogous circuit characterization for the Levin-type measure nKt and NEXP, not for MINnKT and NP. grep only, plus the paragraph of the quote and the paragraph on [HLO25] (p. 15). |
| arXiv 2610.20188 | not found; cites [HLO26] for language compression and conditional coding only. grep only. |
| GK24 | about K^t and K; no nK. Barrier quotes in 3.4. |
| web | 3 searches: "Hardness of Computing Nondeterministic Kolmogorov Complexity" CCC 2026 LIPIcs; MINnKT NP-hard randomized reduction nondeterministic time-bounded Kolmogorov complexity; "nondeterministic Kolmogorov" MINnKT "P/poly" OR "SIZE[poly]" ...; plus one on "SAT reduces to" ... Hu Lu Oliveira. No source states S1 or S2. |

Conclusion: neither (S1) nor (S2) found in print. Absence after this search is not proof of novelty; the
authors may regard it as evident from the proof. Any public statement should credit Hu, Lu and Oliveira
for the proof and call (R1)/(R2) a reading of their proof.

---------------------------------------------------------------------------------------------------

## 5. Minor issues in the paper noticed on the way (none affects the verdict)

- Lemma 41: the query should carry 1^{s+ℓ} (2.1). All versions.
- Lemma 47, p. 34: "(τ^3)-nK^{p3(τ^6)}_{(b0+1)/n}(x)" should read "(b0+1)/n^3". Typo.
- Lemma 47 applies Lemma 46 with "t ≥ p2(τ)" (p. 34), Lemma 46 requires "t ≥ 2p(τ)"; the ti satisfy
  ti ≥ 2p2(τ), so the application is fine.
- Proposition 26 is stated "For every m, t, k ∈ N" but the proof needs pK^t(y | x) inside the range
  [O(m)] of step 1 of USamp; true where it is used.

## 6. Verdict

Confirmed: (R1) SAT ∈ RP^{MINnKT} and (R2) MINnKT ∈ P/poly ⇔ NP ⊆ P/poly follow from the proof of
Theorem 34 of TR25-203, read with MINnKT as an exact oracle [by hand]. Every step relativizes; the changes
are new polynomials (table 2.7) and the final measure pK^{·,∥MINnKT}. Model condition: oracle programs
with (P1)-(P3) at polynomial overhead, which the paper's own use of pK^{·,∥D} already presupposes.
Sharper than the posted item 5: one-sided error for every oracle, witness-finding, non-adaptive under a
syntactic definition of non-adaptive programs.

To double-check in review:
1. Eq. (25^O): that the description is non-adaptive and runs in poly(t) under the chosen query charging.
2. The choice of p′ in "Putting It All Together" (q1 in τ, q2′ in t) and that Lemma 47's sequences stay
   valid with p2 = p′.
3. Proposition 26^O and (P1)^O: USamp^O runs sampled oracle programs on an oracle simulator.
4. The Appendix A extension with query tapes (1.3), especially that (P3)^O holds.
5. The (⇐) direction of (R2): the Σ2 form of MINnKT and NP/poly ⊆ P/poly under NP ⊆ P/poly.
