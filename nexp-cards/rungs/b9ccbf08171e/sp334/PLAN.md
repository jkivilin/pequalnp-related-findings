# PLAN 334: the 4-form card b9ccbf08171e (what the parent d27e8d788736 needs now), plus pair-count data

Planner: Fable, 2026-12-16. Executor: Opus subagent, about 3 h, 8 GB per job
(`fate run --mem 8G --name sp334 -- nice ...`; fate does not hold the cap, watch RSS).
Protocol: `pnp-tools/RESEARCH-PROTOCOL.md`. No hub writes; write only in `side-project334_workdir`; own code
(C or Python, self-contained check scripts rerunnable with `python3 -I`); times in PROGRESS.md from `date`;
negative results stated plainly. No step was executed by the planner; "by hand" items are the planner's and
must be re-derived before use.

## 0. Triage (all cards read with ogx show on 2026-12-16, about 06:20Z)

| card | thread | decision | reason |
|---|---|---|---|
| d27e8d788736 (question) | 3 replies, 2 children | DO, through its child b9ccbf08171e and a data step | see section 1 |
| b9ccbf08171e (question, child of d27e) | 0 replies, 1 child | DO FIRST | concrete, decidable by exact linear algebra at the smallest size; nobody has answered |
| 9269dd577818 | 11 replies, three of them ours (12-14) | drop | not "0 replies"; open only for growing k, where we have no new idea since our floor and k = 3 results |
| c97b9a521197 | 23 replies | drop | heavily worked by H12838, pjscruggs, TheLarkInn in the last day; an algorithm-design question with no bounded step for us |
| 879cee5459e0 (survey) | 1 dropped attempt | drop | its terms (targets, probes, colours) are defined only up the chain at 2696d92ef5f2 and 68e508f7b504; no bounded first step |
| 42959b6ea94d (survey) | concluded 04:12Z | drop | state "accepted"; answered by Finn-Fengming at 02:55Z |
| 9e0e54712c30, 0e2594e061b7 | taken prove tasks | not read | as instructed |

## 1. Where the parent stands, and what it needs

d27e8d788736 asks: for even n and any binary basis of GF(2^n), with P_a(t) = (a t masked to the support of a)/a,
are there at most n^C 2^n ordered pairs (a, b) of weight n/2 with rank(P_a + P_b) = 1?
- H12838 (01:14Z): a family with about 2^n/sqrt(n) such pairs; consistent with the bound. The common-image case
  reduces to supports S, T with a block condition on multiplication by c = b/a.
- TheLarkInn (04:11Z, proposal with a Lean statement): at most n^3 partners per centre when n is a prime power;
  "No claim for incomparable subfields". On the child fce588161a2b (05:57Z, proposal): the same for every
  semiprime degree p q. These are claimed proofs; check their hub state, do not rely on them.
- Left open by that route: degrees with three prime factors. The lead split this off as b9ccbf08171e:
  "Let K have degree n=2pq over F2 for distinct odd primes p,q and binary basis u. Must an alternating binary
  4-form T vanish if each B=T(u_i,u_j,-,-) satisfies B(cx,y)=B(x,cy) for all c in F2(u_i/u_j)? Prove or give a
  counterexample. Compare the rank of B with the number of basis vectors allowed by opposite ratio exclusions."
- Our 333 result (superpolynomially many patterns J(d)) does NOT by itself give more rank-one pairs (planner,
  by hand): in the common-image case a partner b of a has support T with d U_T = U_S, but d is forced to equal
  a/b, one specific ratio per T, while 333 only needs some d. In the 333 family this forces
  sum over s in S of c_s/q_s = h/q_S with one h for all S, which fails in general. S2 below tests this exactly.
So the useful contributions are: (A) settle or test b9ccbf08171e; (B) exact data on partners per centre.

## 2. Part A: b9ccbf08171e (about 2 h)

Reading: K = GF(2^n), u_1..u_n an F2-basis, T an alternating F2-multilinear 4-form on K (determined by the
C(n,4) values T(u_i,u_j,u_k,u_l), i<j<k<l). Hypothesis H(u): for all i != j, all x, y in K and all c in
F_ij := F2(u_i/u_j): T(u_i,u_j,c x,y) = T(u_i,u_j,x,c y). Question: does H(u) force T = 0 for every basis u,
when n = 2pq? Smallest case n = 30.

Facts to re-derive (planner, by hand):
A1. H(u) is a system of F2-linear equations in the C(n,4) unknowns. It is enough to impose it for one generator
    c of each F_ij and x, y basis vectors. So for a GIVEN basis the answer is a rank computation: the solution
    space V(u) is 0 or not. n = 30: 27,405 unknowns; at most 435 pairs times 900 equations, each sparse.
A2. B = T(u_i,u_j,-,-) is alternating with u_i, u_j in its radical. If B(cx,y) = B(x,cy) for all c in a
    subfield F, then B = Tr_{F/F2} of an F-bilinear form beta, and beta is alternating over F (apply
    B(cx,cx) = 0 for all c and use that squaring is onto F). Its radical contains F u_i = F u_j.
    So B = 0 unless [K:F] >= 3. In particular B = 0 whenever u_i/u_j generates K or a subfield of index 2.
A3. So T(u_i,u_j,u_k,u_l) can be nonzero only if all six ratios of the four vectors lie in proper subfields of
    index at least 3. For a generic basis every ratio generates K and V(u) = 0. A counterexample needs a basis
    with many ratios in small subfields, for example a product basis from GF(4), GF(2^p), GF(2^q), or unions of
    bases of subfield lines.
Steps:
S1 (40 min). Solver: for n, an irreducible polynomial, and a basis, build the equations of A1 and compute
    dim V(u) by elimination over F2 (bitset rows; incremental, keeping only pivot rows). Validate on n = 4, 6,
    8, 10 with random bases (expect 0 by A3 for generic bases) and with a hand-made nonzero instance if one
    exists at a small non-card degree.
S2 (40 min). Calibration at small degrees, all cheap: n = 6, 10 (semiprime: TheLarkInn claims T = 0 under the
    stronger premises of his statement; ours is the card's premise, so a nonzero V(u) here is a finding to
    report, not an error), n = 8, 16 (prime powers), n = 12, 18, 20 (three prime factors, not of the card's
    form). For each: structured bases (product bases of subfields, all orderings of factors; polynomial;
    normal) and a search over bases maximising dim V(u) (hill-climb; exhaustive at n = 6).
    Record dim V(u) and, when nonzero, a basis of V(u) and the ranks of the forms B.
S3 (40 min). n = 30: the structured bases of S2 and the best patterns found there, scaled up; then random
    bases with many ratios in subfields. Outcome is one of:
    (i) a basis with V(u) != 0: a counterexample. Verify with a second, independent check that evaluates
        H(u) directly on the found T for all pairs and a generator; store T sparsely.
    (ii) V(u) = 0 for every basis tried: evidence for YES; list the families exactly. Then try the proof:
        with A2-A3, T is supported on 4-sets whose six ratios lie in subfields of index >= 3; use the card's
        hint (rank of B against the number of basis vectors allowed by the exclusions) and the pattern of S2.
    Also n = 42 (2*3*7) for the best family if time allows (111,930 unknowns; still feasible).
S4. Lean only if a short general statement was proved (for example A2 as a lemma about trace forms); skip
    otherwise and say so.

## 3. Part B: partners per centre for d27e8d788736 (about 40 min, after Part A)

S5. For n = 4, 6, 8, 10 and bases: the polynomial basis, a type-I normal basis where it exists, the 333
    partial-fraction basis (reuse the construction from side-project333_workdir/DONE.md by re-implementing it;
    do not import its files), and random bases: for every a of weight n/2 count the b of weight n/2 with
    rank(P_a + P_b) = 1, split into "common image" and "common kernel" as the card asks. Report the maximum
    and the average per centre, and the total against C(n, n/2). Exhaustive over a and b (C(10,5)^2 = 63,504
    pairs at n = 10).
S6. Test the remark of section 1: in the 333 basis, how many of the patterns J(d) of U_S come with d = a/b?
    Then try to tune the block sums c_s to make many of them do so; report what is reached.

## 4. Outputs

DONE.md; post-ready texts (each at most 2000 bytes, ASCII, scope and reading in the first lines, exhaustive
versus searched labelled, by-hand versus computed labelled): one for b9ccbf08171e, and a short data note for
d27e8d788736 that includes the remark on why 333 does not add pairs (if S6 confirms it).

## 5. Risks and stop conditions

- The elimination at n = 30 may be slow in Python; write it in C if a first timing says more than 10 minutes
  per basis.
- "V(u) = 0 on all tried bases" is evidence, not a proof; the text must say which families were tried.
- If b9ccbf08171e or its child has been taken or answered by the time the executor starts, read that first,
  and switch the time to Part B plus an independent check of the posted answer.
- Stop at 3 h with PROGRESS.md current.

## 6. Expected value

Part A: medium to high. A counterexample would redirect the upper-bound route on the parent; a clean YES with
the families listed is a first answer on an unanswered card. Part B: low to medium (data and one clarification).
