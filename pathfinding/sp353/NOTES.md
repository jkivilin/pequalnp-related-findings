# 353 NOTES: Hu-Lu-Oliveira, "Hardness of Computing Nondeterministic Kolmogorov Complexity"

Source: ECCC TR25-203 (dated November 24, 2025), copy in `papers/eccc_TR25-203/` (`.txt` and `.pdf`).
Page numbers below are the printed page numbers of that PDF; formulas of Theorem 1, Lemma 41,
Lemma 46 and Lemma 47 were checked against the rendered PDF pages 4, 27, 31, 34.
Follow-up used for D2: Goldberg-Hu-Lu-Lyu-Oliveira, "The Gap Between Average-Case and Worst-Case
Complexity", ECCC TR26-253 (October 13, 2026), cited there as [HLO26] for this paper; Hirahara,
"NP-Hardness of Learning Programs and Partial MCSP", ECCC TR22-119. Both from
`side-project347_workdir/papers/` (already downloaded; nothing new fetched).

Labels: [cited: paper, place] exact quote; [by hand] my reading or derivation; [Lean] proved in
`lean/HLOCore.lean`; [hub] a hub record read with `ogx show`; [mem] from memory, not checked here.

Notation: `x ◦ y` concatenation; `U_ℓ` uniform on {0,1}^ℓ; `DP_k(y; z)` the direct product generator
(Definition 21: `DP_k(x, z1 ◦ ... ◦ zk) = (z1 ◦ ... ◦ zk ◦ x·z1 ◦ ... ◦ x·zk)`).

---------------------------------------------------------------------------------------------------

## D1. The theorem and its proof map

### The statement

[cited: TR25-203, p. 4, Section 1.2.1] Definition, as printed:
"For x ∈ {0,1}* and t ∈ N, the t-time-bounded nondeterministic Kolmogorov complexity of x is defined
as nK^t(x) := min_{program Π} { |Π| : • ∀w ∈ {0,1}^t, Π(w) outputs x or ⊥ in t steps
• ∃w ∈ {0,1}^t, Π(w) outputs x in t steps }."
"Let MINnKT be the following problem: Given (x, 1^s, 1^t), where x ∈ {0,1}* and s, t ∈ N, decide
whether nK^t(x) ≤ s."

[cited: TR25-203, p. 4] Sentence before: "Main Contribution. We are ready to state the main result
of this paper." Theorem: "Theorem 1 (Characterizing NP ⊈ BPP by the Worst-Case Hardness of nK^t).
The following equivalence holds. MINnKT ∈ BPP ⇐⇒ NP ⊆ BPP." Sentences after: "Recall that it is a
longstanding open problem to show the hardness of MINKT [Ko91]. Theorem 1 can be interpreted as a
solution to this problem in the setting of nondeterministic time-bounded Kolmogorov complexity. In
contrast with prior work, such as [Hir20c, ACM+21, Hir22b, Hir22c, LP22, HIR23, Ila23], this result
provides the first non-conditional, non-oracle, non-partial version of a natural meta-computational
problem whose hardness characterizes NP ⊈ BPP."

[cited: TR25-203, p. 24] "Proof of Theorem 1. The theorem follows directly from Theorem 33 and
Theorem 34, stated and proved in Section 4.1 and Section 4.2, respectively."

Quantifiers [by hand]: MINnKT is a language (no promise); "MINnKT ∈ BPP" is worst-case, two-sided
error 1/3 on every input (x, 1^s, 1^t), all s and t. The paper itself uses BPP (not prBPP) here
and prBPP for the promise problems MINℓ-nKT (Definition 40) and MINpnKT (Theorem 9). The program
size |Π| is the length of the program's description in a fixed encoding (see (a)).

### (a) Computational model and the "mild conditions on encodings"

[cited: p. 4] Sentence before Theorem 1: "Theorem 1 stated below requires a computational model that
behaves well with respect to the time and description length overhead of composing computations.
We refer to Section 1.3 and Section 2 for more details about the mild conditions imposed on the
encodings of programs. (We note that the conditions we need are often implicitly assumed in the
literature on meta-complexity and time-bounded Kolmogorov complexity.)"

[cited: p. 13-14, Section 2.2] "A program Π is a partial function mapping three strings
(corresponding to input, non-determinism, and randomness, respectively) to another string." and
"We say that a program Π computes (x; r) → y non-deterministically in time t, if • ∀w ∈ {0,1}^t,
Π(x; w; r) outputs either y or ⊥ in time t, and • ∃w ∈ {0,1}^t, Π(x; w; r) outputs y in time t."

[cited: p. 14] "Definition 12 (Strongly Efficient Computational Model). We say that a computational
model and corresponding program encoding are strongly efficient if the following properties hold:
(P1) Efficient Simulation: [...] there exists a polynomial p and a Turing machine M with four input
tapes and one output tape, such that for any program Π, if Π(x; w; r) = y in time t, then
M(Π; x; w; r) outputs y in p(t + |Π|) steps.
(P2) Efficient Universality: [...] for every Turing machine M with four input tapes and one output
tape, there is a polynomial p_M such that if M(α; x; w; r) outputs y in t steps, then there exists a
program Π of size at most |α| + log p_M(|α|) such that Π(x; w; r) = y in time p_M(t).
(P3) Randomness and Non-Determinism Extension: For any program Π, suppose Π(x; w; r) = y in time t.
If |w| ≥ t, then for any w′ ∈ {0,1}*, Π(x; w ◦ w′; r) = y in time t. Similarly, if |r| ≥ t, then for
any r′ ∈ {0,1}*, Π(x; w; r ◦ r′) = y in time t.
(P4) Efficient Composition: There exists a polynomial p such that the following holds. For any
x, y, z, r ∈ {0,1}*, if (x; r) → y can be computed non-deterministically in time t1 by a program of
size s1, and y → z can be computed non-deterministically in time t2 by a program of size s2, then
(x; r) → z can be computed non-deterministically in time t1 + p(t2) + p(|x| + |y| + |z|) by a
program of size s1 + s2 + log p(|x| + |y| + |z|)."
Footnote 10: "In fact, our results only need relaxed forms of these properties."

[cited: p. 15] The non-standard point: "in order to have precise control over running times, we
measure time complexity as the number of steps in the execution of a program Π, as opposed to the
number of steps that a universal machine U takes to simulate Π for t steps (which could be for
instance of order t · poly(log t))."

[cited: p. 45, Appendix A] An explicit model: "multi-tape Turing machines over the alphabet
Σ = {0, 1, ⊥}" with "three additional tapes: one holding an auxiliary string, one holding a
non-deterministic guess, and one holding the randomness. We assume that the machine has sequential
access (i.e., no random access) to the randomness tape and the non-deterministic tape." A program is
"Π := ((M1, α1), . . . , (Mℓ, αℓ))", run left to right on the remaining guess and random bits, each
pair encoded as "s1 01 ⟨M⟩ s2 01 α" with lengths "with each bit duplicated". "Proposition 57. The
computational model described above is strongly efficient, as specified by Definition 12."

[cited: p. 25] Scope of the assumption: "Throughout this subsection, we will assume that the
underlying computational model is strongly efficient, as defined in Section 2.2. We will prove the
hard direction of Theorem 1." (The easy direction does not need it.)

Where each property is used [by hand, from the proofs]: (P2) in Lemmas 37, 39, 42, 44; (P4) in
Lemmas 39, 42, 44; (P3) in Lemmas 38, 44 (monotonicity in t, reusing the random string of ℓ-nK as
the random string of pnK); (P1) in Lemma 44 (simulating the pnK program). The additive time
overhead t1 + p(t2) + p(|x|+|y|+|z|) in (P4) is what makes the telescoping of Lemma 47 work.

### (b) The easy direction; is MINnKT in NP?

[cited: p. 25] Sentence before: "4.1 The Easy Direction. Here we prove the following."
"Theorem 33. If NP ⊆ BPP, then MINnKT ∈ BPP.
Proof. By [Ko82], we know that NP ⊆ BPP implies PH ⊆ BPP. Therefore, it suffices to prove that
MINnKT ∈ PH. By definition, we have (x, 1^s, 1^t) ∈ MINnKT ⇐⇒ nK^t(x) ≤ s ⇐⇒ ∃Π, |Π| ≤ s,
{∀w ∈ {0,1}^t, Π(ϵ; w; ϵ) outputs x or ⊥ in t steps, ∃w ∈ {0,1}^t, Π(ϵ; w; ϵ) outputs x in t steps.
The last condition can be checked by a Σp2-machine in time poly(s, t). Therefore,
MINnKT ∈ Σp2 ⊆ PH ⊆ BPP." Sentence after: "4.2 The Hard Direction".
Also [cited: p. 5] "Indeed, MINnKT can be solved in NP using two non-adaptive calls to an NP oracle,
so it is in NP^NP = Σ^P_2."

Answer [by hand]: the paper places MINnKT in Σ2^p, not in NP. The existential witness is the pair
(Π, w0) with |Π| ≤ s and Π(ϵ; w0; ϵ) = x within t steps; the condition "every guess w ∈ {0,1}^t
gives x or ⊥" is a universal (coNP-type) check over 2^t guesses, and no NP certificate for it is
given or claimed. So the easy direction is not "MINnKT ∈ NP, apply NP ⊆ BPP"; it needs the collapse
NP ⊆ BPP ⇒ PH ⊆ BPP [Ko82, as cited]. Contrast: MINKT (deterministic K^t) is in NP with the
program as witness; on the hub this is the accepted record dc59d5d7e0da, item (2) "MINKT U q in NP
for every polynomial q" [hub].

### (c) The hard direction

[cited: p. 25] "Theorem 34. If MINnKT ∈ BPP, then NP ⊆ BPP." Sentence after: "We will first define
a technical measure of Kolmogorov complexity, namely ℓ-nK. We then prove several properties of ℓ-nK.
Finally, we use the measure and its properties to establish Theorem 34."

Proof map [by hand, each step quoted where it matters]:

1. Lifted measure. [cited: p. 25] "Definition 35 (ℓ-nK^t_γ). For any t, ℓ ∈ N, any γ ∈ (0,1), and
   any string x ∈ {0,1}*, we define ℓ-nK^t_γ(x) as ℓ-nK^t_γ(x) = min { s ∈ Z : Pr_{r∼U_ℓ}
   [nK^t(x ◦ r) ≤ s + ℓ] ≥ γ }." Promise problem MINℓ-nKT [cited: p. 27, Definition 40]:
   YES if ℓ-nK^t_{b/a}(x) ≤ s, NO if ℓ-nK^t_{(b−1)/a}(x) > s.
2. Lemma 41 [cited: p. 27]: "If MINnKT ∈ BPP, then MINℓ-nKT ∈ prBPP." By sampling k = 18a^2
   strings R_i ∼ U_ℓ and majority-amplified calls to the MINnKT algorithm. [by hand] Typo: the
   printed call is "A^{⌈36 log k⌉}(x ◦ R_i, 1^s, 1^t)", while Definition 35 compares nK^t(x ◦ r)
   with s + ℓ; the call should carry 1^{s+ℓ}. Harmless.
3. Bounds on ℓ-nK (p. 25-31): Lemma 36 (lower bound by counting: "ℓ-nK^t_γ(x) ≥ −⌈log 1/γ⌉ − 1"),
   Lemma 37 (upper bound |x| + log p(|x|+ℓ)), Lemma 38 (monotone in γ and t), Lemma 39 (monotone in
   ℓ and x, at time t + p(...)), Lemma 42 ("DP computation overhead":
   "ℓ-nK^{t+p(nmkℓ)}_γ(x ◦ DP_k(y; z)) ≤ ℓ-nK^t_γ(x ◦ y) + mk + log p(nmkℓ)"), Lemma 43 ("Highly
   efficient weak symmetry of information surrogate": "Pr_{w∼U_m}[ℓ-nK^t_γ(x ◦ w) ≥
   (ℓ + m)-nK^t_{γ−α}(x) + m] ≥ α"), Lemma 44 (chain rule:
   "ℓ-nK^t_γ(x ◦ y) ≤ ℓ-nK^{t1}_{γ′}(x) + pnK^{t2}_λ(y | x) + log p(|x| + |y| + ℓ)" under
   "t2 ≤ ℓ", "t ≥ t1 + p(|x| + |y| + ℓ)", "(1 − γ) ≥ (1 − γ′) + (1 − λ)").
4. Main Lemma [cited: p. 31] "Lemma 46 (Main Lemma). Suppose MINnKT ∈ BPP. Then there exists a
   polynomial p and an integer N0 ∈ N+ such that the following holds. For any n, m, τ, ℓ, t, b ∈ N+
   and any string x ∈ {0,1}^n, y ∈ {0,1}^m satisfying the following constraints: • 2/3 < b/n^3 < 1,
   • N0 ≤ n ≤ m ≤ τ. • τ ≤ ℓ ≤ τ^4, • t ≥ 2p(τ), we have pK^{p(t)}(y | x) ≤ pnK^τ_{1−1/n^3}(y | x)
   + ℓ-nK^{t−p(τ)}_{(b+1)/n^3}(x) − (ℓ + τ^3)-nK^{t+p(τ)}_{(b−2)/n^3}(x) + log p(t)."
   Proof: a distinguisher D for DP_k(y; U_mk) versus U_{mk+k}, "D outputs
   B(x ◦ z, 1^s, 1^t, 1^ℓ, 1^{n^3}, 1^b)" with B the MINℓ-nKT algorithm; DP inputs are accepted with
   probability ≥ 1 − 1/n^4 (Lemma 42), uniform inputs with probability ≤ 1 − 1/n^3 + 1/n^4 (Lemma 43
   and Eq. (21)); then reconstruction [cited: p. 33] "Then by Corollary 24, there exists some
   polynomial pDP such that pK^{pDP(t),∥D}(y) ≤ k + log pDP(t). We can store the program of D in the
   description, as well as t, n, m, k, s, ℓ, b, which takes no more than O(log t) bits in total. If
   we have x, then we can simulate D, which runs in time poly(t), and answer the oracle queries."
5. Witness compression [cited: p. 34] "Lemma 47 (Witness compression). Let L = SAT, and define
   Ln = L ∩ {0,1}^n. Suppose L ∈ NTIME[n^c]. For a given x ∈ {0,1}^n, define Ax ⊆ {0,1}^{n^c} to be
   the set of witnesses for x. If MINnKT ∈ BPP, then there exists a polynomial p such that for any
   n, any x ∈ Ln and any y ∈ Ax, we have pK^{p(n)}(y | x) ≤ log |Ax| + log p(n)."
   Proof: Eq. (26) "pnK^{p1(n)}_{1−1/n^3}(y | x) ≤ log |Ax| + log p1(n)" from Theorem 4 (language
   compression for pnK) and Lemma 29; Lemma 46 at the n+1 parameter triples "ℓ0 = τ^3;
   ℓi = ℓi−1 + τ^3", "t0 = 2p2(τ) + p3(τ^6); ti = ti−1 + 2p2(τ)", "b0 = ⌊3n^3/4⌋; bi = bi−1 − 3";
   telescoping: "By averaging, there must be some i ∈ {0, . . . , n − 1} such that [...] ≤ 2."
6. [cited: p. 35] "Proof of Theorem 34 from Lemma 47. Our randomized polynomial-time algorithm B for
   deciding L = SAT works as follows: 1. B gets x ∈ {0,1}^n as input. 2. B takes a sample y from
   USamp(1^{n^c}, 1^{p(n)}, x). 3. B checks if y is a witness for x. 4. B repeats steps 2 and 3 for
   O(n^c · p(n)) rounds. If at any round, y is indeed a witness for x, B accepts; otherwise B
   rejects." Then "Finally, since L = SAT is NP-complete, we conclude that NP ⊆ BPP."

Answers to (c) [by hand]:
- NP-complete problem: SAT, through its witness sets Ax (Lemma 47). No SAT instance is mapped to a
  MINnKT instance.
- Kind of reduction: none is constructed. The SAT algorithm B is the universal sampler USamp plus
  the SAT verifier; it never calls the MINnKT algorithm. The hypothesis "MINnKT ∈ BPP" is used only
  in the analysis: it makes the distinguisher D a short polynomial-time program, so that the
  reconstruction yields short pK descriptions of every witness. In the paper's words [cited: p. 4]:
  "We note that, due to the use of non-black-box techniques from meta-complexity, our result does not
  provide a Karp-reduction from an NP-complete problem to MINnKT. In any case, the equivalence
  established in Theorem 1 is sufficient when exploring implications to average-case complexity (see
  Section 1.2.3)." Non-black-box in this sense: the code of the hypothesized algorithm and its
  running time enter the length and time bound of the witness descriptions (the polynomial p of
  Lemma 46 depends on the algorithm's running time).
  The SAT algorithm B has one-sided error ("If x ∉ Ln, then Ax = ∅, so B never accepts x"), so the
  proof gives NP ⊆ RP directly.
- [by hand, UNVERIFIED, not stated in the paper] Reading the proof with programs that have oracle
  access to MINnKT (the paper defines oracle versions K^{t,O}, pnK^{t,O} of its measures, p. 6, 15)
  seems to give SAT ∈ BPP^{MINnKT}: the only uses of the hypothesis are Lemma 41 and the step "We can
  store the program of D in the description", both of which go through with an exact oracle, and
  USamp can sample oracle programs. That would be a randomized polynomial-time Turing reduction (the
  queries are made by randomly sampled programs), consistent with the paper's remark that it gives
  no Karp reduction. The follow-up TR26-253 says its analogous worst-case correspondence relativizes
  [cited: TR26-253, p. 10: "the relativized worst-case correspondence would imply NP^O ⊆ BPP^O [...]
  Most of the work goes into the verification that the techniques employed to establish these
  correspondences relativize."], which supports but does not prove this reading. Needs a second
  reader before any use.
- Parameter regime: inside D the MINnKT instances are strings x ◦ z ◦ r with |x| = n (the SAT
  instance), z ∈ {0,1}^{mk+k} (m = n^c, 1 ≤ k ≤ 3τ), r ∈ {0,1}^ℓ uniform with τ^3 ≤ ℓ ≤ (n+1)τ^3,
  τ = p1(n) ≥ n^d; the time bounds are t_i = t_0 + 2i·p2(τ) (additive steps); the size threshold
  is s + ℓ with s = ℓ-nK^{t−p3}_{b/n^3}(x ◦ y) + mk + ⌊log p3(nmkℓ)⌋. YES and NO of MINℓ-nKT have
  the same s and the same t and differ only in the probability threshold, b/n^3 against
  (b−1)/n^3. So the random suffix r dominates the length, there is no gap in s and the time bounds
  of the analysis differ by additive polynomials. This is what the paper calls "a delicate regime of
  parameters" [cited: p. 4: "In order to establish Theorem 1, we rely on a new approach that explores
  a delicate regime of parameters of the MINnKT instances."].
- Where nondeterminism is used, and why it fails for MINKT:
  * Eq. (26), from Theorem 4: the description of a witness y given x stores a k-bit hash value v,
    guesses y′, outputs y′ if "x′ ∈ An" and h(y′) = v, else ⊥ [cited: p. 10-11: "let x′ be a
    nondeterministic input string of length n. If h(x′) = v and x′ ∈ An, we output x′; otherwise we
    output ⊥."]. A deterministic program cannot reject wrong guesses this way. This is the
    unconditional compression the whole proof rests on.
  * Lemma 44: the composed program runs the nondeterministic pnK program for y on its guesses.
  * The tester: D needs to recognize low ℓ-nK, which MINnKT supplies (Lemma 41).
  For MINKT, replacing nK by K throughout: the analogue of Lemma 46 would bound pK(y | x) by
  pK^τ(y | x), which carries no information, and the analogue of Eq. (26) is language compression for
  pK^t of polynomial-time witness sets, which is not known: [cited: p. 7] "Theorem 5 rules out
  language compression without nondeterminism (even on average) for sets decidable in polynomial
  time (under the assumption that Unary-NP ⊈ BPP). The latter case is of interest in the proof of
  Theorem 1." and [cited: TR26-253, p. 20] "It is not known whether pKt admits a language
  compression property as stated in Equation (5)." The nondeterministic measure is exactly what
  makes compression of witnesses free; the MINnKT algorithm is what converts nondeterministic
  compression into probabilistic deterministic compression (pnK to pK, Lemma 46).

### (d) The stated limits

- MINKT. [cited: p. 4] "Recall that it is a longstanding open problem to show the hardness of MINKT
  [Ko91]. Theorem 1 can be interpreted as a solution to this problem in the setting of
  nondeterministic time-bounded Kolmogorov complexity." [cited: p. 8] "Thus, showing that this
  "small-gap" version (known as Gap-MINKT) is NP-hard would also rule out Heuristica. However,
  currently we do not know even if MINKT is hard, let alone Gap-MINKT."
- Deterministic or Karp reduction. [cited: p. 4] "due to the use of non-black-box techniques from
  meta-complexity, our result does not provide a Karp-reduction from an NP-complete problem to
  MINnKT." Contrast in footnote 2 [cited: p. 5]: "In fact, [Hir20c] showed the stronger result that
  P^NP reduces to MINcKT^SAT under deterministic polynomial-time reductions."
- Average case, the "seemingly minor extension". [cited: p. 3] "we show that a seemingly minor
  extension of our hardness results would have a significant consequence to the average-case
  complexity of the polynomial hierarchy." Made precise [cited: p. 9]: "(i) If MINpnKT ∈ prBPP then
  NP ⊆ BPP (Theorem 9). (ii) If (MINnKT, U) ∈ AvgBPP then Gap-MINpnKT ∈ prBPP (see Proposition 58 in
  Appendix B). [...] Therefore, if we could replace MINpnKT with Gap-MINpnKT in Item (i) (or replace
  Gap-MINpnKT with MINpnKT in Item (ii)), it would follow that NP ⊆ BPP (and consequently
  PH ⊆ BPP). In other words, the seemingly minor distinction between MINpnKT and Gap-MINpnKT is
  currently the only issue preventing us from excluding PH-Heuristica by showing that if
  DistΣP2 ⊆ AvgBPP then PH ⊆ BPP (see Corollary 59 in Appendix B)." Formal version [cited: p. 47-48]
  "Corollary 59. Suppose Gap-MINpnKT ∈ prBPP =⇒ NP ⊆ BPP. Then DistΣP2 ⊆ AvgBPP =⇒ NP ⊆ BPP."
  The gap problem [cited: p. 46]: "decide whether pnK^t(x) ≤ s or pnK^{τ(t)}(x) > s + log τ(t)".
  The paper's two readings [cited: p. 9]: optimistic, "we are close to excluding PH-Heuristica, since
  this merely requires the hardness of Gap-MINpnKT"; pessimistic, "our results and techniques simply
  suggest a fundamental distinction between establishing the hardness of MINnKT and MINpnKT compared
  with the variants of these problems with a small gap".
- Average-case side results [cited: p. 4-5]: "Theorem 2 [...] (MINnKT, U) ∈ AvgBPP =⇒
  DistNP ⊆ AvgBPP." and "Theorem 3 [...] (MINnKT, U) ∈ AvgBPP =⇒ NP ⊆ RTIME[2^{O(n/ log n)}]."
  followed by "However, the reverse direction remains unclear." and "it is unknown if ΣP2 is
  average-case easy under the assumption that NP is average-case easy."
- Open technical points: [cited: p. 11-12] on the efficient symmetry of information that Eq. (6)
  would need: "It is unclear to us how to establish this result."; [cited: p. 8] "The only missing
  property is worst-case symmetry of information, which we leave as an interesting open problem."
- Conditional gap version is settled: [cited: p. 9] "Theorem 10. The following holds.
  Gap-Cond-MINnKT ∈ prBPP ⇐⇒ NP ⊆ BPP." with "Corollary 11. [...] MINnKT ∈ BPP ⇐⇒
  Cond-MINnKT ∈ BPP ⇐⇒ Gap-Cond-MINnKT ∈ prBPP."

---------------------------------------------------------------------------------------------------

## D2. Where the route to P vs NP stops

Summary of directions [by hand unless marked]:

| # | statement | source |
|---|-----------|--------|
| 1 | MINnKT ∈ BPP ⇒ NP ⊆ BPP; contrapositive NP ⊄ BPP ⇒ MINnKT ∉ BPP | [cited: Thm 1/34] |
| 2 | NP ⊆ BPP ⇒ MINnKT ∈ BPP; contrapositive MINnKT ∉ BPP ⇒ NP ⊄ BPP | [cited: Thm 1/33] |
| 3 | P = NP ⇒ MINnKT ∈ P; contrapositive MINnKT ∉ P ⇒ P ≠ NP | [by hand] from MINnKT ∈ Σ2^p (Thm 33 proof) and P = NP ⇒ PH = P |
| 4 | MINnKT ∈ P ⇒ NP ⊆ BPP (indeed NP ⊆ RP); contrapositive NP ⊄ BPP ⇒ MINnKT ∉ P | [by hand] from 1 and P ⊆ BPP; RP from the one-sided algorithm of Thm 34 |
| 5 | MINnKT ∈ P and BPP = P ⇒ P = NP | [by hand] from 4 |
| 6 | NP ⊆ P/poly ⇒ MINnKT ∈ P/poly; contrapositive MINnKT ∉ P/poly ⇒ NP ⊄ P/poly | [by hand] PH ⊆ P/poly when NP ⊆ P/poly; holds for every language in PH |

Chain: NP ⊄ BPP ⇔ MINnKT ∉ BPP ⇒ MINnKT ∉ P ⇒ P ≠ NP. Under BPP = P all four are equivalent.

### What "MINnKT ∉ P" would and would not imply

- Would imply: P ≠ NP (row 3). This uses only MINnKT ∈ Σ2^p; it holds for every problem in PH and
  owes nothing to the hard direction of Theorem 1.
- Would not imply (by anything in the paper): NP ⊄ BPP, MINnKT ∉ BPP, NP-hardness of MINnKT, any
  statement about MINKT, any circuit lower bound. Theorem 1 speaks about BPP; a P lower bound for
  MINnKT is weaker than the BPP lower bound that Theorem 1 equates with NP ⊄ BPP.
- Converse: P ≠ NP is not known to imply MINnKT ∉ P (it does under BPP = P, row 4 contrapositive).
- So a proof of P ≠ NP through MINnKT has to prove a lower bound for a specific Σ2^p problem against
  P, at least as hard as P ≠ NP itself (row 3); against BPP it is exactly as hard as NP ⊄ BPP
  (rows 1-2). Theorem 1 is an equivalence; it moves no target.

### (i) BPP replaced by P on both sides: "MINnKT ∈ P ⇔ P = NP"

- ⇐ holds unconditionally (row 3) [by hand].
- ⇒ is not given by the proof; the proof gives NP ⊆ BPP (row 4). Randomness is built in at four
  places [by hand]: (1) the target measure is pK^t, defined by a probability over a random string;
  the final SAT algorithm samples random programs (Proposition 26, USamp); (2) language compression
  (Theorem 4) uses a random hash as the random string of pnK; (3) the DPG reconstruction (Lemma 22,
  "Yao's hybrid argument" and "the Goldreich–Levin local list-decoding algorithm", p. 17) is
  randomized and yields pK, not K; (4) MINℓ-nKT is defined by a probability over r, so even a
  deterministic MINnKT algorithm gives only a prBPP algorithm for MINℓ-nKT (Lemma 41).
- Which step breaks first: step (2)/(1). A deterministic version needs language compression for
  deterministic nK^t with O(log n) overhead; the known deterministic bound is weaker [cited: p. 6]:
  "there is a polynomial p(·) such that for every set A := {An ⊆ {0,1}^n}n∈N, and for all n ∈ N and
  x ∈ An, nK^{p(n),An}(x) ≤ log |An| + O(√(log |An| · log n))" ([Lee06, Theorem 4.1.4], as quoted),
  [by hand] With that bound in place of Theorem 4 in Eq. (26), the sampler of Theorem 34 would
  succeed with probability 2^{-O(√(log |Ax| · log n))}, superpolynomially small when
  log |Ax| = n^{Ω(1)}; the random hash seed of pnK is what brings the overhead to O(log n).
  Even with K^t-compression of every witness to log |Ax| + O(log n) bits, a
  deterministic search must still find one good program among |Ax| · poly(n) programs, which is a
  derandomization (hitting set) problem [by hand].
- Covering result: the paper only gives NP ⊆ BPP ⇒ PH ⊆ BPP [cited: p. 25, "By [Ko82]"]. Under
  BPP = P the two statements coincide (row 5). [mem] BPP = P follows from strong circuit lower
  bounds for E (Impagliazzo-Wigderson); not checked here. The follow-up TR26-253 has a deterministic
  analogue for its PH-oracle problems, not for MINnKT [cited: TR26-253, p. 5]: "There is a
  deterministic analogue of the characterization: replacing pK^{t,PH} by deterministic K^{t,PH} and
  replacing randomized algorithms by deterministic algorithms gives the corresponding equivalence
  between DistPH ⊆ AvgP =⇒ PH ⊆ P and the implication from the deterministic standard gap version
  of MINKT^PH to its deterministic mild gap version."

### (ii) nK^t replaced by K^t: "MINKT ∈ BPP ⇔ NP ⊆ BPP"

- Not given. ⇐ holds (MINKT ∈ NP) [by hand; hub record dc59d5d7e0da proves MINKT ∈ NP for its
  model]. ⇒ is the open problem the paper names (D1(d)).
- Step that breaks: Eq. (26) (language compression of witnesses), see D1(c). The paper's evidence
  that nondeterminism is needed there: [cited: p. 6-7] "Theorem 5. Item 1 implies Item 2 [...]
  (i) (Average-Case pKt Language Compression for P.) [...] (ii) Unary-NP ⊆ BPP." So the
  deterministic compression needed is itself an NP-easiness statement (for unary NP), not an
  available lemma.
- Known barrier: for the related program-learning problem MINLT, Ko proved a relativization barrier
  [cited: TR22-119, p. 2: "Ko gave a formal evidence for this statement, by proving that there
  exists no relativizing proof that shows NP-hardness of MINLT."]; for MINKT itself, Ko's oracle
  result is cited second-hand [cited: Liu-Mazor-Pass, ECCC TR26-051, p. 13: "Ko [Ko91] showed that a version of
  MKTP is not NP complete with respect to an oracle"]; [Ko91] itself not read. For partial
  MINKT under deterministic reductions [cited: TR22-119, p. 5]: "it would be extremely difficult to
  prove NP-hardness of MKTP∗ and MINKT∗ under deterministic reductions, as there are few proof
  techniques of showing a lower bound of the time-bounded Kolmogorov complexity of an explicit
  string."

### (iii) Total replaced by gap or partial versions

- Gap, non-conditional: Gap-MINnKT / Gap-MINpnKT hardness is not given; the paper says this is the
  step that would exclude PH-Heuristica (D1(d)). Step that breaks [by hand]: the telescoping of
  Lemma 47 needs the NO side at time t + p(τ) (additive). A gap problem lets the NO side use time
  τ(t) = poly(t); n successive polynomial time increases give a superpolynomial final time bound, and
  the Lemma 43 tail (a 1/n^3 fraction of random extensions exceed the threshold by 1) does not give
  an excess of log τ(t). The paper names the obstacle [cited: p. 11]: "Gap-MINnKT ∈ prBPP =⇒
  pK^{poly(t)}(y | x) ≤ pnK^t(y | x) + pK^t(x) − pK^{poly(t)}(x) + O(log n)." with "the inequality
  in the conclusion has the extra term pK^t(x) − pK^{poly(t)}(x), which for some strings x and
  choices of t might be significantly larger than O(log n)."
  Barrier covering the gap [cited: TR26-253, p. 4-5]: "Theorem 1.1 (Main Equivalence). The following
  statements are equivalent: 1. (Exclusion of PH Heuristica). DistPH ⊆ AvgBPP =⇒ PH ⊆ BPP.
  2. (Gap Reduction for pK^PH). Gap-MINpKT^PH ∈ prBPP =⇒ Mild-Gap-MINpKT^PH ∈ prBPP." and
  "Theorem 1.3 (Relativization Barrier). There is an oracle O such that Gap-MINpKT^{PH^O,O} ∈ prBPP^O
  but Mild-Gap-MINpKT^{PH^O,O} ∉ prBPP^O." with "the mild gap keeps the YES threshold t and moves the
  NO threshold to t + poly(n)" (abstract). So closing the time gap is equivalent to excluding
  PH-Heuristica (for pK with PH oracles) and needs non-relativizing techniques. This is about pK^PH,
  not literally Gap-MINpnKT; the mechanism is the same (additive versus polynomial time gap).
- Gap, conditional: settled, Theorem 10 (D1(d)).
- Partial: partial versions are already NP-hard by other means [cited: TR22-119, p. 5, after Theorem 1.2: "In
  particular, MCSP∗, NC1-MCSP∗, MKTP∗, and MINKT∗ are NP-hard under randomized polynomial-time
  reductions."]. HLO's point is the total version; the paper motivates it [cited: p. 3]:
  "Unfortunately, for such computational problems worst-case to average-case reductions remain
  unknown. This further motivates the task of establishing the hardness of "total"
  meta-computational problems". A partial version of MINnKT is not discussed in the paper.

### (iv) Non-uniform

- Row 6 (NP ⊆ P/poly ⇒ MINnKT ∈ P/poly) holds [by hand].
- MINnKT ∈ P/poly ⇒ NP ⊆ P/poly is not given by the paper. The written proof stores the program of
  D in an O(log t)-bit description; a polynomial-size advice string does not fit [by hand]. If the
  oracle reading of D1(c) is right (SAT ∈ BPP^{MINnKT}), then MINnKT ∈ P/poly would give
  NP ⊆ BPP^{P/poly} ⊆ P/poly, hence MINnKT ∈ P/poly ⇔ NP ⊆ P/poly [by hand, conditional on that
  UNVERIFIED reading]. Not for publication without a check.

---------------------------------------------------------------------------------------------------

## D3. The finite combinatorial core

### Verdict

There is no covering-type core ("an instance has a small description iff a small cover exists") in
the hard direction, and none should be invented [by hand]. Reasons:
1. No instance of an NP-complete problem is mapped to a MINnKT instance. The NP algorithm (proof of
   Theorem 34) is the universal sampler plus the SAT verifier; the MINnKT algorithm appears only in
   the analysis.
2. The MINnKT instances that do occur (inside D, Lemma 46) are x ◦ z ◦ r with z = DP_k(y; w) for an
   unknown witness y, or z uniform. YES and NO are separated one-sidedly and probabilistically: every
   DP extension is YES (Lemma 42), at least a 1/n^3 fraction of uniform extensions is NO (Lemma 43
   with Eq. (21)). No combinatorial object of the SAT instance (clauses, a cover, a hitting set)
   appears; the witness y is opaque.
3. The step that carries the NP content, Lemma 46, turns a tester into short descriptions by
   Goldreich-Levin list decoding (Lemma 22) and uses the composition properties (P1)-(P4) of the
   machine model; it is computational, not a finite statement about descriptions.

### What is machine-free, and proved [Lean]

`lean/HLOCore.lean`, 379 lines, compiled from `pequalnp-proofs/lean` with `lake env lean`, no
warnings, no sorry, no native_decide; `#print axioms` gives only propext, Classical.choice,
Quot.sound (log: `lean/HLOCore.compile.log`; sha256 dca794da...c08ef). Imports Mathlib only; the hub
Defs have no Kolmogorov or nondeterministic-description notions to reuse. New definitions: 4
(`Describes`, `guessCheck`, `goodCount`, `LeC`) plus one Decidable instance, about 20 lines.

Abstract nondeterministic description system: `out : D → W → Option X` (description, guess ↦ output
or ⊥); the time bound is absorbed into `out`. `Describes out d x := (∀ w, out d w = none ∨
out d w = some x) ∧ ∃ w, out d w = some x` is the paper's two-bullet condition.

| Lean name | paper step | statement |
|-----------|------------|-----------|
| `describes_unique` | basis of Lemma 36 | a description describes at most one string |
| `card_described_le` | Lemma 36 counting | a finite set Ds of descriptions describes at most #Ds strings |
| `guessCheck_describes` | Theorem 4, deterministic part | if g separates x from A \ {x}, the value g x describes x in the system "guess w, output w iff w ∈ A and g w = v" |
| `hash_isolation` | Theorem 4, union bound, Eq. (8) | collision fraction ≤ 2^-k per y ≠ x and 4·#A ≤ 2^k ⇒ at most a quarter of the seeds fail to separate x |
| `language_compression_core` | Theorem 4 | ≥ 3/4 of the seeds i: the k-bit value h_i x describes x in the guess-and-check system of (A, h_i) |
| `linear_collision` | Proposition 28 (replacement) | seeds k×n matrices over ZMod 2, hash M x: #{M : M y = M x}·2^k ≤ #matrices for y ≠ x |
| `language_compression_linear` | Theorem 4, concrete | the two above combined: no hypothesis left besides x ∈ A and 4·#A ≤ 2^k |
| `LeC`, `LeC_mono` | Definition 35 | `LeC c ℓ γ y s` ⇔ ℓ-c_γ(y) ≤ s for any c : strings → ℕ; upward closed in s |
| `lemma43_threshold` | Lemma 43 | if Pr_w[ℓ-c_γ(x∘w) ≤ s] ≥ 1−α (0 ≤ α, 0 ≤ γ ≤ 1) then (m+ℓ)-c_{γ−α}(x) ≤ s − m |
| `lemma43` | Lemma 43 as printed | if (m+ℓ)-c_{γ−α}(x) > s − m then Pr_w[ℓ-c_γ(x∘w) > s] > α (strict; the paper has ≥) |
| `lemma36_bound` | Lemma 36 | if #{z ∈ T : c z ≤ L} ≤ 2^(L+1) for all finite T, then ℓ-c_γ(x) ≤ s forces γ·2^ℓ ≤ 2^((s+ℓ).toNat+1) |
| `telescope` | Lemma 47 averaging | a 0 − a n ≤ 2n, n > 0 ⇒ some i < n has a i − a (i+1) ≤ 2 |

Observations from the formalization [by hand, checked by the Lean statements]:
- Lemma 43 holds for every complexity function c; it uses no property of programs. The paper's
  "symmetry of information surrogate" is pure averaging.
- Theorem 4's description is the hash value alone: with the seed (the random string of pnK) and
  the decider for A fixed, the descriptions are the 2^k values v, so `card_described_le` caps the
  isolated strings at 2^k, matching log |A| + 2 bits. Pairwise independence is not needed, only the
  collision bound; the linear family without offset suffices.
- What the Lean does not contain: description lengths in a machine model (the O(log n) overhead),
  time bounds, Lemma 42 and Lemma 44 (they need (P2)/(P4)), Lemma 46 (reconstruction), and the
  sampler. These are where the paper's work is.

### Comparison with the hub

- L-meta-047 (statement read): the sparse partial MCSP instance of a set family F, rows
  (0, false) and (1_S, true) for S ∈ F, "is a member exactly when the family has a hitting set of
  size at most s + 1". L-meta-054: the same with an explicit table of length 2^n, hitting set of size
  at most k. L-meta-055: SAT as an explicit partial MCSP instance of exponential length. These are
  exact, deterministic, many-one "small description iff small cover" statements [hub]. HLO has no
  statement of this kind (verdict above).
- 18b0353f5827 (open survey: audit of Hirahara's partial MCSP reduction with a randomized
  completion): Hirahara's partial-function reductions do have a covering-type core. [cited: TR22-119,
  p. 11] "Now, our goal is to reduce CMMSA to MINKT∗. [...] If there is an assignment
  α : [n] → {0,1} that satisfies all the formulas ϕj in Φ, then there exists a program of size
  ≲ Σ_{i=1}^n α(i) · λ (that takes {fi | α(i) = 1} as hard-wired input) that computes b on input x for
  every (x, b) ∈ supp(E). If there is no assignment of small weight that satisfies a ∆^{−ε}-fraction
  of Φ, then there is no small program that computes b on input x with probability 1/2 + 2∆^{−ε} over
  a random choice of (x, b) ∼ E." That is the probabilistic "small program iff small satisfying
  assignment" core, and it also uses DP_k to hide the fi. So the hub's partial-MCSP line (047, 054,
  055, the 18b0353f5827 audit) sits on Hirahara's route; HLO reaches a total problem by a different
  route (witness compression plus DPG reconstruction) with no such core [by hand].
- Hub records with a K^t definition (not merged into the library): dc59d5d7e0da and cbbdb81db546 fix
  a clocked universal bit-query simulator U and a predicate Gen U prog arg t x [hub]. An nK^t card
  can reuse that interface with one extra guess argument (texts/cards.txt, card 1).

---------------------------------------------------------------------------------------------------

## D5. Toy computation (optional) [computed]

A TOY: no time bounds, no machine model; it only illustrates the counting core of Theorem 4 /
`language_compression_linear`. Script `scripts/toy_isolation.py` (python3 -I, run under fate,
8 GB cap), output `scripts/toy_isolation.out`. System, fixed before the run: strings in {0,1}^12, a
set A (decider free), a seed = uniform k × 12 matrix M over GF(2) (free, as the random string of
pnK), a description = the k-bit value v; v describes x for seed M iff x is the only member of A with
M x = v. Toy complexity tk(x) = least k with Pr_M[M isolates x in A] ≥ 2/3, computed exactly
(integer counts over all matrices by a dynamic program over rows). Sets: four 3-CNF witness sets
from a fixed generator (rule: least clause count m ≥ 30 with |A| ≤ 32) and the weight-2 strings on
the first 8 coordinates. A first version with larger sets (|A| = 44..66) was stopped after one set
for running time, and the sets were then reduced as described in the script's docstring.

| set | |A| | log2 |A| | tk(x) for all x in A | min over x of Pr[isolated] at k = ⌈log2 |A|⌉ + 2 |
|-----|-----|----------|----------------------|------------------------------------------|
| 3-CNF seed 1, 39 clauses | 18 | 4.170 | 6 (all 18) | 0.8748 at k = 7 |
| 3-CNF seed 2, 35 clauses | 31 | 4.954 | 7 (all 31) | 0.7885 at k = 7 |
| 3-CNF seed 3, 44 clauses | 32 | 5.000 | 7 (all 32) | 0.7821 at k = 7 |
| 3-CNF seed 4, 30 clauses | 30 | 4.907 | 7 (all 30) | 0.7953 at k = 7 |
| weight 2, first 8 coords | 28 | 4.807 | 7 (all 28) | 0.8077 at k = 7 |

Reading [computed, then by hand]: every member gets a k-bit nondeterministic description with
k − log2 |A| between 1.83 and 2.19, matching the paper's choice "k := ⌈log |An|⌉ + 2"; the
union-bound guarantee of the Lean theorem (≥ 3/4 at k = ⌈log2 |A|⌉ + 2) holds with actual minima
0.78-0.87, so the union bound is not far from tight on these sets. Within each set all members
have the same tk.
