# SP385: a hardness-profile lemma for the tree route at constant depth

2026-12-21 09:30:16 UTC, Fable (AI model); by hand; reviewed by another AI model (Opus), this is the version
after its fixes (the first version is kept as LEMMA-v1.md). It makes the "depth cost" of
Korten's remark and of Huang-Li-Zhong's Open Problems 2-3 quantitative. Nothing here
crosses the boundary it describes; no new lower bound or algorithm.
Sources: HLZ = Huang, Li, Zhong, "Range Avoidance and Remote Point: New Algorithms and
Hardness", ECCC TR25-049 revision 5 (papers/review-fetched/r5.txt; published ITCS 2026 per
the review); v1 = papers/tr25-049.txt; RSWf = the full version of Ren-Santhanam-Wang
(papers/review-fetched/rsw_full.txt).

## Setting
- Instance: G : {0,1}^n -> {0,1}^(n^(1+eps)), an unbounded fan-in circuit of depth d and
  total size n^t (so t >= 1 + eps).
- Tree [cited, HLZ 988-993 Theorem 3.1; v1 943-962]: arity q = n^eps, height k. Output
  length l = n^(1+k eps). Every y in the range, as a truth table on m = log2 l =
  (1 + k eps) log2 n bits, has a circuit of size at most c0 k n^t [cited: "at most
  O(s_C k)"] and depth D_k = (d + 2) k + 2 [cited, v1 1148 and 1160; revision 5 keeps "k =
  O(1)" without the formula]. Both are UPPER bounds from this construction.
- The source of hardness is a language L in E^NP, so that its truth table on m = O(log n)
  inputs is computable in FP^NP. Its hardness profile: for each depth D a function S_D(m)
  such that L on m inputs has no depth-D circuits of size S_D(m) (all large m). S_D is a
  LOWER bound on L's complexity, not its exact value. Two shapes: exponential,
  S_D(m) = 2^(tau_D m), 0 < tau_D <= 1; sub-exponential, S_D(m) = 2^(m^(delta_D)),
  0 < delta_D < 1.
- The complexity certificate at height k: S_(D_k)(m) > c0 k n^t for all large n, with
  m = (1 + k eps) log2 n. When it holds, the truth table of L on m inputs is outside the
  range of the tree, and the walk back finds a non-image of G [cited, HLZ Lemma 3.2].
  When it does not hold, this accounting gives nothing; the truth table may still lie
  outside the range. So everything below is about when the certificate exists, not a
  bound on all reductions.

## Lemma
(a) Exponential shape. The certificate holds at height k if tau_(D_k) (1 + k eps) > t and
    does not hold if tau_(D_k) (1 + k eps) < t (at equality it depends on c0 k).
    Proof. S = 2^(tau m) = n^(tau (1 + k eps)); compare with c0 k n^t; k is a constant.
(b) Sub-exponential shape. For every fixed k the certificate does not hold for large n.
    Proof. S = 2^(m^delta) and c0 k n^t >= n^t = 2^(t m / (1 + k eps)). It would need
    m^delta > t m / (1 + k eps), i.e. m^(1 - delta) < (1 + k eps) / t, false once
    m = (1 + k eps) log2 n exceeds ((1 + k eps)/t)^(1/(1 - delta)).
(c) Hence, for L in E^NP with an exponential profile: the certificate holds at some
    constant height iff, for some k,
        tau_D (1 + eps (D - 2)/(d + 2)) > t   at D = (d + 2) k + 2          (*)
    (up to the equality case). For fixed d and eps, it is available for ALL polynomial
    sizes t iff sup tau_D D = infinity over the depths D = 2 mod (d + 2); for all d, over
    each such progression. If tau_D is non-increasing in D (true for the best profile of
    L, since more depth never hurts), the restriction to a progression does not matter.
    A uniform tau (tau_D >= tau > 0 for all D) suffices: take k > (t/tau - 1)/eps. A
    profile with tau_D = a/D gives no certificate for any t > a eps/(d+2) + a/2.
    [by hand; the reviewer found it fair] So HLZ's Theorem 3.4 uses its hypothesis in the
    uniform sense, one tau for all constant depths, or at least with tau_D D unbounded:
    the proof takes "2^(tau n) size C circuits" and then chooses k (r5 1130-1142), and the
    depth of the circuits to beat grows with k. The converse direction (their Theorem
    2.8, r5 784) supplies a uniform tau. No error in the paper is claimed.
(d) Parity gives no certificate at any height. [mem / per review, standard] Parity on m
    bits has depth-D circuits of size poly(m) 2^(O(m^(1/(D-1)))). With m = (1 + k eps)
    log2 n and D_k - 1 = (d+2)k + 1 >= d + 3:
        m^(1/(D_k - 1)) <= (1 + k eps)^(1/((d+2)k+1)) (log2 n)^(1/(d+3))
                        <= exp(eps/(d+2)) (log2 n)^(1/(d+3)),
    so parity's truth table has depth-D_k complexity at most poly(k log n) n^(o(1)), which
    is below n^t for every constant k (indeed for all k up to n^(t/2)). Since the true
    complexity is below the size of the range circuits, no lower bound S can certify
    anything, uniformly in k. (The first version argued this from a lower-bound profile,
    which was backwards.)

## What the NC1 consequence needs
[cited, RSWf 2559-2568, Corollary 5.4] "Suppose that there is a constant b >= 1 such that for
every depth constant d >= 1, there is an FP^NP algorithm for AC0_d-Avoid with input length N
and output length 2^(log^b N). Then E^NP is not contained in NC1." Its proof: the algorithm
gives "E^NP does not have AC0_d circuits of size 2^(n^delta) for some fixed delta > 0 and any
depth d", and "for every delta > 0, there is some depth d >= 1 such that NC1 is contained in
AC0_d[2^(n^delta)]". Note: ONE delta at EVERY depth.
In profile terms [per review; I agree after rechecking]: if L were in NC1, with formula
depth c log n, the simulation gives depth-D circuits of size 2^(n^(a c / D)) for a constant
a; c depends on L and is unknown. A sub-exponential profile contradicts this at depth D
only if delta_D > a c / D. So "delta_D D large at one depth" rules out only formulas of
size about n^(delta_D D / a); to rule out all of NC1 one needs sup_D delta_D D = infinity
(a fixed delta at every depth, as in the corollary, is a special case). Parity has
delta_D D -> 1, bounded, as it must since parity is in NC1. (My first version said one
depth with delta_D D above a constant suffices; that was wrong.)

## Comparison: the quantitative form of the "depth cost"
- NC1 consequence: a SUB-exponential profile 2^(m^(delta_D)) with sup delta_D D = infinity.
- Tree route at constant height: an EXPONENTIAL profile 2^(tau_D m) with
  sup tau_D D = infinity.
- The two conditions have the same shape in D. The gap is the FORM of the bound:
  sub-exponential hardness suffices for the consequence, but the certificate needs
  exponential hardness, by (b). Amplification from the first form to the second is what
  the tree cannot supply at constant height.
- Remaining mathematical question, unchanged and open: HLZ Open Problem 2 (equivalence at
  quasi-polynomial stretch) and Open Problem 3.1 (amplification for restricted classes;
  "the answer could be negative", r5 1836-1838).

## A known limit on amplification, not an answer
[per review; not read by me] Shaltiel and Viola (STOC 2008) show that black-box hardness
amplification proofs need majority, hence cannot be carried out in AC0. That is about
average-case amplification; it limits one family of techniques and does not answer Open
Problem 3.1, which is worst-case to worst-case.

## What is and is not established
[by hand] (a)-(d) are arithmetic on the quoted statements (size O(s_C k), depth (d+2)k+2,
length n^(1+k eps)) and concern the existence of the complexity certificate in this
construction only. They are not lower bounds on other reductions. Not checked: the quoted
statements' proofs; the simulation constant a; parity's upper bound (standard, from memory).
