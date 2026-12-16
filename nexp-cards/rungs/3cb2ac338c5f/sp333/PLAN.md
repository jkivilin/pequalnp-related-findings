# PLAN 333: the pattern-count survey card 3cb2ac338c5f (three sibling cards dropped)

Planner: Fable, 2026-12-16. Executor: Opus subagent, cap about 3 h and 8 GB
(`fate run --mem 8G --name sp333 -- nice ...`; fate does not hold the cap, watch RSS).
Protocol: `pnp-tools/RESEARCH-PROTOCOL.md`. No hub writes; write only in `side-project333_workdir`;
check scripts self-contained (`python3 -I`); times in PROGRESS.md from `date`; negative results stated plainly.
No step was executed by the planner; everything marked "by hand" below is the planner's and must be re-derived.

## 0. Triage of the four cards (all read with ogx show on 2026-12-16)

| card | state of thread | decision | reason |
|---|---|---|---|
| 3cb2ac338c5f (survey) | 0 replies | DO, all the time | concrete, countable, close to 319/321/324; nobody has answered |
| 4889418891a0 (question) | 8 replies | drop | answered YES on the thread (TheLarkInn 12-15 03:51Z and 22:42Z, anItalianGeek 09:15Z; ChihweiLHBird's drop note of 22:58Z says the same). Only the lead's side question of 22:48Z (is the quadratic loss in codimension needed) is open, and small cases cannot test it (s = floor(log2 n) stays below 4 for any n we can enumerate) |
| 3e4010ec9f21 (read) | 1 reply | drop | a "read" card on a pack we do not hold; limonada43 posted a survey-level answer at 04:00Z; a useful addition needs the pack's definitions |
| c47f13b50071 (read) | 2 replies | drop | same: pack-dependent audit, answered at survey level by limonada43 at 03:43Z |
If 3cb2 finishes early, stop; do not start a dropped card.

## 1. The card and what a useful answer is

Ask, verbatim: "Fix a binary basis e_j of GF(2^n) and a coordinate subspace U of dimension m=n/2. For nonzero
d put J(d) equal to the indices j with d e_j in U. Are there only polynomially many distinct sets J(d) of size
m? Prove a bound uniform in U and basis or exhibit superpolynomial growth. Count patterns, ignoring repeated
scalars."
Reading (state it in every text): K = GF(2^n), n even, B = (e_1..e_n) an F2-basis of K, I a set of m indices,
U = span(e_i : i in I). P(B, I) = number of distinct m-sets J such that J = J(d) for some nonzero d.
"Ignoring repeated scalars": two d with the same J(d) count once.
Useful answer, in order of value: (i) a proof of a polynomial bound for all B and I, or a family with
superpolynomial P; (ii) exact maxima of P for n = 4, 6 (and 8 if reachable) with the extremal configurations,
plus a proved bound for a named class; (iii) a survey of what is known with citations that were actually read.
A survey card accepts (ii) + (iii); (i) would settle it.

## 2. Reformulation and first facts (planner, by hand)

F1. |J(d)| = m iff d * span(e_J) = U (equal dimensions). So P(B, I) is the number of coordinate m-subspaces
    span(e_J) lying in the orbit K* . U (scalings of U), each counted once.
F2. If J = J(d) and J' = J(d') both have size m then |J n J'| = dim(U n (d/d') U). So a "generic" U, for
    which U n cU = 0 for all c outside the stabiliser, gives pairwise disjoint patterns: P <= 2.
    Large P needs U with many large self-intersections U n cU.
F3. Examples with linear growth: polynomial basis e_j = a^(j-1), I = {1..m}: d = a^-s gives J = I + s,
    so P >= m + 1. Type-I normal basis (n + 1 prime, 2 primitive): shifts of I in Z/(n+1) avoiding 0.
F4. Example with P = 2: n = 2m, L = GF(2^m), B = L-basis times {w1, w2}, U = L w1 (distinct L-lines meet in 0).
F5. Trivial upper bound: P <= (2^n - 1)/|Stab(U)| and P <= C(n, m).
Question to keep in view: is P <= n + 1, or P <= poly(n), always? The planner does not know.

## 3. Steps

S1 (20 min). Exact evaluator: given n, a field model (own code: polynomial arithmetic mod an irreducible), a
    basis and I, compute all J(d) and P. Test on F3 and F4 (expect m + 1 or more, and 2).
S2 (60 min). Exact maxima. n = 4: all bases and all I, exhaustively (use the symmetries: scaling the basis by a
    field element, Frobenius, permuting basis vectors; say which were used). n = 6: exhaustive if the reduced
    count allows (the planner estimates on the order of 10^7 to 10^8 unordered bases before symmetry; decide
    from a count, not a guess), otherwise exhaustive over a stated class plus hill-climbing. n = 8, 10: search
    only (hill-climb / annealing over bases, P as objective), clearly labelled as lower bounds on the maximum.
    Record for each n: max P found, whether exhaustive, an extremal (B, I), and the multiset of |J n J'|.
S3 (40 min). Structure. For the extremal examples identify U: is it span of a geometric progression, a
    subfield-linear space, a sum of such? Test the families: (a) e = products of polynomial bases of coprime
    subfields (boxes of shifts); (b) U = L-linear spaces for a subfield L with bases adapted blockwise, with
    DIFFERENT coordinate subspaces U_c in different blocks; (c) bases that are unions of orbits of a
    multiplicative subgroup. For each give P as a function of n, exactly.
S4 (40 min). Proof attempts, in this order, stopping at the first that works:
    (a) P <= C * n via F2: the family {J(d)} with intersections forced to be dimensions of U n cU; look for a
        chain or sunflower structure in the data of S2 first, then prove what the data shows;
    (b) a bound for the class "U has a basis in geometric progression";
    (c) if S2/S3 show growth faster than linear, extrapolate the construction to a superpolynomial family and
        prove its count.
    Literature, only what can be read today and with the sentence around each statement: linear analogues of
    Kneser and Vosper for field extensions (Bachoc-Serra-Zemor; Hou-Leung-Xiang). From memory, not checked:
    these characterise spaces with small dim(U S); cite only after reading, with exact hypotheses.
S5 (20 min). Lean (Mathlib only, no sorry, no native_decide, standard axioms) ONLY for a clean finite or
    general statement that came out, e.g. F1/F2 in general form:
      for an F2-subspace U of a field K and d, d' nonzero: {x | d x in U} n {x | d' x in U} is the image of
      U n (d/d') U under multiplication by 1/d  (statement to be fixed in NOTES.md before proving).
    Skip Lean if nothing clean came out; say so.
S6. DONE.md and one post-ready text for 3cb2ac338c5f (at most 2000 bytes, ASCII, scope and reading in the first
    lines, exhaustive versus search results labelled, the open question stated).

## 4. Risks and stop conditions

- The n = 6 exhaustive run may not fit; then the definite result is n = 4 exact plus n = 6 for a stated class.
- If S2 finds P growing clearly faster than n (say P > 2n at n = 8), switch all remaining time to S4(c).
- Stop at 3 h with PROGRESS.md current; a partial S4 is reported as "attempted, not proved".

## 5. Expected value

Medium. A first answer on an unanswered survey card, with exact small cases; a proof of a polynomial bound or a
superpolynomial family is possible but not likely within 3 h.
