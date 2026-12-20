# SP379 stage 5: can the n^(K/log log n) loss be removed for MCSP[(log n)^d]? No, not this way

2026-12-20 12:03:20 UTC. Written by an AI model (Fable); reviewed by another AI model (Opus), fixes applied 2026-12-20 12:08:28 UTC. Paper: Chen-Jin-Williams STOC 2020,
papers/tr20-065/dl, R n = line n of t_raw.txt. Read for this stage: the overview of the
generator (R 484-528), Theorem 3.1-3.2 and their statements (R 764-812), Lemma 3.5's
statement (R 932-941), the end of its proof (R 1076-1097), the proof of Theorem 3.2
(R 1099-1140 and R 1040-1075), Theorem 4.4 (R 1425-1430), Theorem 5.2 and the proof of
Theorem 1.5 (R 1503-1523), the start of the proof of Theorem 1.9 (R 1345-1348).
NOT available: the proof of Theorem 4.4 ("in the full version", R 1429-1430).
Outcome: the target n^2/polylog(n) for MCSP[(log n)^d] is NOT reachable by enlarging the
stages (what is traded is the hardwired table, not the seed; see 2(i)); the reason is named below. A smaller refinement looks available and
is stated as a candidate, by hand and unverified. No proof written, no Lean.

## 1. The chain, with the place of each loss [cited unless marked]
(1) One stage (Lemma 3.5, R 932-941): "Let k >= 2 and q := k^(-1/2). There is a
    pseudorandom restriction phi ... samplable using O(log k + log log n) random bits":
    E[L(F|phi)] <= O(q^2 L(F) + q sqrt(L(F))), and phi is "q-regular pairwise
    1/k^18-dependent". It is built from a table (f_1..f_S), S = poly(1/q), of restrictions
    on poly(1/q) variables, composed with a hash [n] -> [poly(1/q)] (R 513-527). Cost:
    "After computing (f_1, ..., f_S) in 2^O(k^8) time, a restriction ... can be computed in
    poly(n, k) time given the seed s. After fixing a seed, we can also implement the
    function that maps indices i ... to phi(i) ... using a poly(log n, k)-size circuit (the
    tuple (f_1, ..., f_S) can be hardwired into the circuit)" (R 1084-1089).
    LOSS A: the constant in the O(): "E[L(F|phi)] <= c (q^2 L(F) + q sqrt(L(F))) for a
    constant c > 1" (R 1139). It comes from Theorem 3.1 (shrinkage, stated with O()) and
    the decomposition into m = O(L(F)/k) pieces of size at most k (Lemma 3.3, R 836;
    R 1039-1047).
(2) r independent stages (proof of Theorem 3.2, R 1121-1136): "Set k := (log n)^(1/10),
    q := k^(-1/2), and p := q^r, where r = log(p^-1)/log(q^-1) <= O(log n/log log n)";
    seed r O(log log n) = O(log n); "Since 2^O(k^8) = 2^o(log n), each phi can be sampled
    in poly(n) time".
    LOSS B: the constants multiply: "E[L(F|rho)] <= O(c^r q^(2r) L(F) + c^r q^(r-1)
    sqrt(L(F))) <= (p^2 L(F) + p sqrt(L(F))) n^(O(1/log log n))" (R 1066-1074). So the
    n^(C/log log n) of Theorem 3.2 is c^r up to polylog factors: the sqrt term carries an
    extra q^(-1) = k^(1/2) from the split point u, and in Theorem 1.9 it is the sqrt term
    that binds [per review]. At k = n^(Omega(1/log log n)) that extra factor would itself
    be a second n^(Omega(1/log log n)) loss.
(3) Hitting sets. Theorem 1.9's proof IS in hand (R 1342-1367): formulas of size
    n^(2 - K/log log n)/s(n)^2, restriction with p := 20 s(n)/n, K := 4C; "By Markov's
    inequality, with at least 2/3 probability over the choice of rho, we have
    E_F[L(F|rho)] <= 1/6, which (again by Markov's inequality) implies Pr_F[L(F|rho) < 1]
    >= 5/6". So the formulas of the distribution are averaged over (expectations
    swapped, Markov twice), not union-bounded, and the shrinkage enters only through
    K = 4C. Theorem 4.4 (R 1425-1428) is the sharper /b(n) version; its proof is not in
    this version.
(4) Theorem 5.2 (R 1503-1509): if every string of a hitting set with B(n) exceptions "has
    circuit size at most A(n), then Gap-MCSP[A(n), log B(n) / (10 log log B(n))]" is not
    in the class. Proof of Theorem 1.5 (R 1520-1523): the strings come from an O(log n)-bit
    seed, "so they all have Kt complexity O(log n). And, these strings all have circuit
    size polylog n."

## 2. The three obstructions
(i) Fewer, larger stages: PASSES as a mechanism, FAILS for the target. [by hand; the
    arithmetic was checked by the review]
    What is traded is NOT the seed: the seed is r O(log k + log log n) = O(log n) for every
    k >= polylog(n), so a polylog seed is never used. What grows with k is the hardwired
    table (S = O(k^5) restrictions on K = k^20 variables, R 920-921, 965) and the 2^O(k^8)
    search for it. Lemma 3.5 is stated for every k >= 2; k = (log n)^(1/10) is forced only
    by the search time (polynomial-time sampling, Kt for MKtP). For MCSP the table is
    hardwired (R 1089), so k may be any value whose stage circuit fits in s(n); a table
    lookup puts a floor of about k^25 on that circuit [by hand, per review].
    The loss is c^r (up to polylog) with r = log(1/p)/log(1/q) = 2 log(1/p)/log k, that is
        loss = (1/p)^(2 log c / log k) = n^(Theta(1/log k)) for p = n^(-Omega(1)).
    With k = (log n)^a the loss is n^(Theta(1/(a log log n))): the constant improves, the
    form n^(1/log log n) stays; with the k^25 floor, d must be about 25a or more, so
    K' is about 50 log c / d. A polylogarithmic loss needs r = O(log log n), i.e.
    k = n^(Omega(1/log log n)), and then the stage circuit is far above (log n)^d (and
    the sqrt term adds its own loss, 1(2)). So within "compose r stages, each with a
    constant-factor shrinkage bound", MCSP[(log n)^d] cannot get below
    n^(Theta(1/(d log log n))) loss.
(ii) Local computability: PASSES. [cited] Theorem 5.2 asks exactly for hitting strings of
    circuit size at most A(n), and the one-stage circuit has size poly(log n, k) with
    the table hardwired; r stages multiply by r. [by hand] The exponent of that poly is
    not stated, so the relation between a and d is only "d = O(a) + O(1)".
(iii) The step over the formulas of the distribution: the visible pattern has NO
    k-dependence. [cited, corrected after review; my first version called this "open"
    because I had looked only at Theorem 4.4.] In Theorem 1.9's proof the formulas are
    averaged over and shrinkage enters only through K = 4C (1(3)). So Theorem 1.9 +
    Lemma 3.5 with general k + Theorem 5.2 should give the candidate of Section 4 at size
    /s(n)^2 WITHOUT Theorem 4.4; still to be checked there: that the hitting strings
    x_(rho,i) have small circuits and that Theorem 5.2's hypothesis holds. Only the /s(n)
    version needs Theorem 4.4. (This also answers the open item in STAGE4's Limits about
    where K/log log n comes from.)

## 3. What would be needed for n^2/polylog [by hand; corrected per review]
A polylogarithmic total loss needs c^r = polylog, i.e. c <= 1 + O(log log n / r); at
k = polylog that is c = 1 + delta with delta = O((log log n)^2/log n). (My first version
said 1 + O(1/r), which is sufficient, not necessary.) The constant c is not only the
constant of Theorem 3.1: it also contains the 36 of the decomposition Lemma 3.3, the
Chernoff slack, and the step q sqrt(L(G)) >= q^2 L(G) per piece (R 1052). So a sharper
shrinkage theorem alone cannot give 1 + delta; the stage analysis would have to change.
[mem / per review] Tal's bound for truly random restrictions also has a constant above 1.
The alternative, a single stage: pseudorandom shrinkage in the style of
Impagliazzo-Meka-Zuckerman needs about 1/q^2-wise independence per stage, so one stage at
p = n^(-Omega(1)) needs poly(n)-wise independence, hence a poly(n) seed and poly(n)-size
circuits; no single-stage generator with polylog seed and polylog loss is known to the
reviewer or to me [mem].

## 4. Candidate refinement (NOT proved; by hand; depends on the full version)
If Theorem 4.4's proof goes through with a general k (obstruction (iii)), then for every
K' > 0 there is d such that MCSP[(log n)^d] has no probabilistic formulas of size
n^(2 - K'/log log n) (times the same 1/s(n) factor as in Theorem 1.5), and more generally
for size parameters s(n) between polylog and n^o(1) the loss would be n^(O(1/log s(n)))
instead of n^(K/log log n): for example 2^(O(sqrt(log n))) at s = 2^sqrt(log n).
This is a parameter variant not stated in the paper (a routine reparametrization), not
a new idea; everything else is the paper's. It moves no threshold and no conclusion: still below n^2, still below the
locality wall. For s = n^alpha the paper's Theorem 1.6 is already stronger.
To turn it into a statement one needs the full version (for Theorem 4.4 and the exact
polynomial in "poly(log n, k)").

## 5. Decision (coordinator, after review)
The main question is answered negatively, and the review made the answer a little
stronger. The candidate of Section 4 is not pursued: it moves no threshold. No Lean, no
note.

## Limits
One AI reader; the proof of Lemma 3.5 was read only at its end; Theorem 4.4's proof not
available; Section 3 (a) is from memory about what is known on the shrinkage constant.
